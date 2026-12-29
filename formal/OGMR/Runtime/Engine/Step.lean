import OGMR.Runtime.Engine.State

/-!
  # OGMR.Engine.Step — Invariant-Preserving Primitives & 4-Stage Deterministic Runtime Step

  Implements the complete Pure-Callback Core runtime engine over `CoreGraph`.
  Every primitive and stage operates on `VerifiedRun` and preserves the full unified `RunInv`
  (open-system ledger balance against derived `physicalHeld`, non-negativity, `ClosedOutZeroQ`,
  and collision-free `ChannelIdInv`) in a single pass.
-/

namespace OGMR
open scoped FieldOps

/-! ## Internal Buffer, Pool-Locus & Channel Update Helpers -/

/-- One interval of constant discharge, in units of the available queue balance. -/
structure PipePiece where
  remDt : Rat
  spanDt : Rat
  amount : Rat
  deriving Repr

/-- A pulse has no duration. Continuous support cannot extend beyond this tick. -/
def pipeArrival {L : Type} (loc : L) (q rem span : Rat) : IntArrival L :=
  ⟨clampNonneg rem, fmin (clampNonneg span) (clampNonneg rem), q, loc⟩

def recordArrival {L : Type} (loc : L) (q rem span : Rat) (xs : List (IntArrival L)) :=
  if q > 0 then pipeArrival loc q rem span :: xs else xs

/-- Record raw weighted loci. The adapter is unused here. Only a positive discharge
    (`dq > 0`) can merge a pipe pool, once if it has at least two positive entries. -/
def addToIntBuf {nM nC nCV : Nat} {W Locus : Type}
    (_adp : Adapter nM nC W Locus) (w : W)
    (edgeId : Nat) (m0 : Fin nM) (share : Rat) (locus : Locus) (remDt span : Rat) :
    List (IntBuf nM nCV Locus) → Option (W × List (IntBuf nM nCV Locus))
  | [] => none
  | ib :: ibs =>
    if ib.edgeId = edgeId ∧ ib.measureId = m0 then
      let pool' :=
        if ib.q > 0 then
          let base := if ib.pendingLoci.isEmpty then [(ib.locus, ib.q)] else ib.pendingLoci
          base ++ [(locus, share)]
        else [(locus, share)]
      let loc' := if ib.q > 0 then ib.locus else locus
      let avail' := fmax ib.availDt (clampNonneg remDt)
      some (w, { ib with q := ib.q + share, locus := loc', pendingLoci := pool', availDt := avail', arrivals := recordArrival locus share remDt span ib.arrivals } :: ibs)
    else
      (addToIntBuf _adp w edgeId m0 share locus remDt span ibs).map (fun p => (p.1, ib :: p.2))

theorem addToIntBuf_sum {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w w' : W)
    (edgeId : Nat) (m0 : Fin nM) (share : Rat) (locus : Locus) (remDt span : Rat)
    (bufs bufs' : List (IntBuf nM nCV Locus)) (m : Fin nM)
    (h : addToIntBuf adp w edgeId m0 share locus remDt span bufs = some (w', bufs')) :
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
    · cases hgo : addToIntBuf adp w edgeId m0 share locus remDt span ibs with
      | none => rw [hgo] at h; cases h
      | some p =>
        rw [hgo] at h
        cases h
        simp only [sumIntBufs_cons, ih p.1 p.2 hgo, Rat.add_assoc]

theorem addToIntBuf_nonneg {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w w' : W)
    (edgeId : Nat) (m0 : Fin nM) {share : Rat} (hs : (0 : Rat) ≤ share) (locus : Locus) (remDt span : Rat)
    (bufs bufs' : List (IntBuf nM nCV Locus)) (hb0 : ∀ b ∈ bufs, (0 : Rat) ≤ b.q)
    (h : addToIntBuf adp w edgeId m0 share locus remDt span bufs = some (w', bufs')) :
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
    · cases hgo : addToIntBuf adp w edgeId m0 share locus remDt span ibs with
      | none => rw [hgo] at h; cases h
      | some p =>
        rw [hgo] at h; cases h
        intro b hb
        cases hb with
        | head => exact hb0 ib (List.Mem.head _)
        | tail _ hmem => exact ih p.1 p.2 (fun y hy => hb0 y (List.Mem.tail _ hy)) hgo b hmem

/-- Extract positive `(locus, scale * weight)` entries for `N`-ary `mergeLoci`. -/
def tokenWeightedLoci {nM nCV : Nat} {Locus : Type}
    (t : Token nM nCV Locus) (scale : Rat := 1) : List (Locus × Rat) :=
  let raw := match t.lociWeights with
    | [] => [(t.locus, t.amount)]
    | ws => ws
  (raw.map (fun p => (p.1, scale * p.2))).filter (fun p => decide (p.2 > 0))

/-- Unified `N`-ary scalar-pool locus merge over positive weights (0 positive entries → fallback,
    1 positive entry → direct, ≥ 2 positive entries → `mergeLoci`). -/
def resolvePoolLocus {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (fallback : Locus)
    (existing : Option (Locus × Rat)) (incoming : List (Locus × Rat)) : W × Locus :=
  let base : List (Locus × Rat) := match existing with
    | some (eloc, ew) => if decide (ew > 0) then [(eloc, ew)] else []
    | none => []
  let posIn : List (Locus × Rat) := incoming.filter (fun p => decide (p.2 > 0))
  match base ++ posIn with
  | [] => (w, fallback)
  | [(loc, _)] => (w, loc)
  | ps => adp.mergeLoci w ps

/-- Integrate the exact piecewise-constant queue over descending remaining times.
    A queue draining while fed has two slopes, first at capacity and then at inflow. -/
def pipeWalk (xs : List PipePiece) (bw : Bandwidth Rat) (backlog r : Rat) :
    List Rat → List PipePiece
  | [] => []
  | stop :: rest =>
    let w := r - stop
    let q := xs.foldl (fun s a =>
      if a.spanDt = 0 ∧ a.remDt = r then s + a.amount else s) backlog
    let inflow := xs.foldl (fun s a =>
      if a.spanDt > 0 ∧ r ≤ a.remDt ∧ a.remDt - a.spanDt ≤ stop
      then s + a.amount * (w / a.spanDt) else s) 0
    let avail := q + inflow
    let cap := match bw with | .infinite => avail | .finite b => b * w
    let dq := fmin avail cap
    let out : List PipePiece :=
      if dq ≤ 0 then []
      else match bw with
        | .infinite => [⟨r, w, dq⟩]
        | .finite b =>
          if inflow > 0 ∧ q > 0 ∧ avail < cap then
            let drain := q / (b - inflow / w)
            let first := b * drain
            [⟨r, drain, first⟩, ⟨r - drain, w - drain, dq - first⟩]
          else if inflow = 0 ∧ dq < cap ∧ b > 0 then [⟨r, fmin w (dq / b), dq⟩]
          else [⟨r, w, dq⟩]
    out ++ pipeWalk xs bw (avail - dq) stop rest

/-- Adjacent intervals at the same output rate form one continuous stream, even
    when an arrival boundary inside it changed the backlog. -/
def joinPipePieces (xs : List PipePiece) : List PipePiece :=
  xs.foldr (fun a tail =>
    match tail with
    | [] => [a]
    | b :: rest =>
      if a.remDt - a.spanDt = b.remDt ∧ a.amount * b.spanDt = b.amount * a.spanDt then
        ⟨a.remDt, a.spanDt + b.spanDt, a.amount + b.amount⟩ :: rest
      else a :: tail) []

/-- Bound the full list even for externally constructed buffers whose arrival metadata
    disagrees with the ledger. On consistent inputs the bounds are already satisfied. -/
def boundPipe (left : Rat) : List PipePiece → List PipePiece
  | [] => []
  | a :: rest =>
    let q := fclamp a.amount 0 left
    if q = 0 then boundPipe left rest
    else { a with amount := q } :: boundPipe (left - q) rest

def pipeVolume : List PipePiece → Rat
  | [] => 0
  | a :: rest => a.amount + pipeVolume rest

theorem boundPipe_valid (xs : List PipePiece) {left : Rat} (hl : 0 ≤ left) :
    pipeVolume (boundPipe left xs) ≤ left ∧ ∀ p ∈ boundPipe left xs, 0 ≤ p.amount := by
  induction xs generalizing left with
  | nil => exact ⟨hl, fun _ h => by cases h⟩
  | cons a xs ih =>
    simp only [boundPipe]
    split
    · exact ih hl
    · have hq := r_fclamp_bounds (x := a.amount) hl
      have ht := ih (r_sub_nonneg hq.2)
      refine ⟨?_, ?_⟩
      · simp only [pipeVolume]
        rw [Rat.add_comm]
        apply Rat.le_trans (Rat.add_le_add_right.mpr ht.1)
        rw [r_sub_add_cancel]
        exact Rat.le_refl
      · intro p hp
        cases hp with
        | head => exact hq.1
        | tail _ h => exact ht.2 p h

/-- Normalize amounts and bandwidth by the same positive balance before integrating.
    All ratios and timestamps are exact. The residual carry starts at the tick boundary. -/
def pipeSchedule {nM nCV : Nat} {L : Type} (b : IntBuf nM nCV L) : List PipePiece :=
  let incoming := b.arrivals.map fun a => PipePiece.mk a.remDt a.spanDt (a.amount / b.q)
  let carry := clampNonneg (1 - pipeVolume incoming)
  let xs := (PipePiece.mk b.availDt 0 carry :: incoming).filter (fun a => decide (a.amount > 0))
  let times := kernelSort ((xs.flatMap fun a => [a.remDt, clampNonneg (a.remDt - a.spanDt)]).filter
    (fun r => decide (r > 0))) (fun a b => decide (b ≤ a))
  let bw := match b.bandwidth with
    | .finite rate => Bandwidth.finite (clampNonneg (rate / b.q))
    | .infinite => .infinite
  if b.q > 0 then
    match times.eraseReps with
    | [] => []
    | r :: rs => boundPipe 1 (joinPipePieces (pipeWalk xs bw 0 r (rs ++ [0])))
  else []

theorem pipeSchedule_valid {nM nCV : Nat} {L : Type} (b : IntBuf nM nCV L) :
    pipeVolume (pipeSchedule b) ≤ 1 ∧ ∀ p ∈ pipeSchedule b, 0 ≤ p.amount := by
  have h : (0 : Rat) ≤ 1 := by decide +kernel
  unfold pipeSchedule
  dsimp only
  split
  · split
    · exact ⟨h, fun _ h => by cases h⟩
    · exact boundPipe_valid _ h
  · exact ⟨h, fun _ h => by cases h⟩

def pipeToken {nM nCV : Nat} {L : Type} (b : IntBuf nM nCV L) (loc : L)
    (a : PipePiece) : Token nM nCV L :=
  { targetNode := b.targetNode, measureId := b.measureId, amount := b.q * a.amount
    refScale := b.q * a.amount, locus := loc, isContinuous := true
    streamKey := .intEdge b.edgeId, remDt := a.remDt, spanDt := a.spanDt, cleanCredit := true }

theorem pipeTokens_sum {nM nCV : Nat} {L : Type} (b : IntBuf nM nCV L) (loc : L)
    (xs : List PipePiece) (m : Fin nM) :
    sumTokens (xs.map (pipeToken b loc)) m = if b.measureId = m then b.q * pipeVolume xs else 0 := by
  induction xs with
  | nil => simp [sumTokens, pipeVolume, Rat.mul_zero]
  | cons a xs ih =>
    simp only [List.map_cons, sumTokens_cons, ih, pipeVolume, pipeToken, Rat.mul_add]
    split <;> first | rfl | exact Rat.zero_add _

def stepOneIntBufList {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (targetEdgeId : Nat) :
    List (IntBuf nM nCV Locus) → W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus)
  | [] => (w, [], [])
  | b :: rest =>
    if b.edgeId = targetEdgeId then
      let pieces := pipeSchedule b
      let dq := b.q * pipeVolume pieces
      let q' := b.q - dq
      if dq = 0 then
        (w, { b with q := q', arrivals := [], availDt := 0 } :: rest, [])
      else
        let rawPool := if b.pendingLoci.isEmpty then [(b.locus, b.q)] else b.pendingLoci
        let (w', loc') := resolvePoolLocus adp w b.locus none rawPool
        let pool' := if q' > 0 then [(loc', q')] else []
        let bs'' := { b with q := q', locus := loc', pendingLoci := pool', arrivals := [], availDt := 0 } :: rest
        let ts'' := pieces.map (pipeToken b loc')
        (w', bs'', ts'')
    else
      let (w', bs', ts') := stepOneIntBufList adp w targetEdgeId rest
      (w', b :: bs', ts')

theorem stepOneIntBufList_sum {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (targetEdgeId : Nat)
    (bs : List (IntBuf nM nCV Locus)) (m : Fin nM) :
    let p := stepOneIntBufList adp w targetEdgeId bs
    sumIntBufs p.2.1 m + sumTokens p.2.2 m = sumIntBufs bs m := by
  induction bs with
  | nil => simp [stepOneIntBufList, sumIntBufs, sumTokens, Rat.add_zero]
  | cons b rest ih =>
    dsimp only [stepOneIntBufList]
    split
    · by_cases hdq0 : b.q * pipeVolume (pipeSchedule b) = 0
      · simp only [hdq0, ↓reduceIte, sumIntBufs_cons, sumTokens, List.foldl_nil, Rat.add_zero]
        have hqeq : b.q - 0 = b.q := by rw [r_sub_eq_add_neg]; exact Rat.add_zero b.q
        rw [hqeq]
      · simp only [hdq0, ↓reduceIte, sumIntBufs_cons, pipeTokens_sum]
        have hq_add : (b.q - b.q * pipeVolume (pipeSchedule b)) +
            b.q * pipeVolume (pipeSchedule b) = b.q := r_sub_add_cancel _ _
        by_cases hm : b.measureId = m
        · simp only [hm, ↓reduceIte]
          rw [Rat.add_assoc (b.q - _), Rat.add_comm (sumIntBufs rest m), ← Rat.add_assoc (b.q - _), hq_add]
        · simp [hm, Rat.add_zero]
    · simp only [sumIntBufs_cons, Rat.add_assoc]
      rw [ih]

theorem stepOneIntBufList_nonneg {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (targetEdgeId : Nat)
    (bs : List (IntBuf nM nCV Locus)) (hb0 : ∀ b ∈ bs, (0 : Rat) ≤ b.q) :
    (∀ b ∈ (stepOneIntBufList adp w targetEdgeId bs).2.1, (0 : Rat) ≤ b.q) ∧
    (∀ t ∈ (stepOneIntBufList adp w targetEdgeId bs).2.2, (0 : Rat) ≤ t.amount) := by
  induction bs with
  | nil => simp [stepOneIntBufList]
  | cons b rest ih =>
    have hih := ih (fun x hx => hb0 x (List.Mem.tail _ hx))
    have hbq := hb0 b (List.Mem.head _)
    simp only [stepOneIntBufList]
    by_cases he : b.edgeId = targetEdgeId
    · simp only [he, ↓reduceIte]
      have hsb := Rat.mul_le_mul_of_nonneg_left (pipeSchedule_valid b).1 hbq
      rw [Rat.mul_one] at hsb
      by_cases hdq0 : b.q * pipeVolume (pipeSchedule b) = 0
      · simp only [hdq0, ↓reduceIte]
        refine ⟨?_, fun _ h => by cases h⟩
        intro x hx; cases hx with
        | head => exact r_sub_nonneg hbq
        | tail _ hm => exact hb0 x (List.Mem.tail _ hm)
      · simp only [hdq0, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro x hx; cases hx with
          | head => exact r_sub_nonneg hsb
          | tail _ hm => exact hb0 x (List.Mem.tail _ hm)
        · intro t ht
          rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
          exact Rat.mul_nonneg hbq ((pipeSchedule_valid b).2 p hp)
    · simp only [he, ↓reduceIte]
      refine ⟨?_, hih.2⟩
      intro x hx
      cases hx with
      | head => exact hbq
      | tail _ hm => exact hih.1 x hm

/-- Duration of the continuous input starting at the token's arrival. -/
def Token.effSpan {nM nCV : Nat} {Locus : Type} (t : Token nM nCV Locus) : Rat :=
  if t.spanDt > 0 then fmin t.spanDt t.remDt else t.remDt

/-- Clip continuous terminal feeds to active support. Impulses keep the available window. -/
def Token.terminalDt {nM nCV : Nat} {Locus : Type} (t : Token nM nCV Locus) (availDt : Rat) : Rat :=
  let avail := clampNonneg availDt
  if t.isContinuous then fmin t.effSpan avail else avail

def Token.blockedAt {nM nCV : Nat} {Locus : Type} [DecidableEq Locus]
    (t : Token nM nCV Locus) (v : Fin nCV) : Bool :=
  t.zeroRejected.contains (.node v) || t.zeroRejected.contains (.matchVisit v t.locus)

/-- A positive clean refill earns one attempt for the combined channel. -/
def refillRejections {α : Type} [DecidableEq α] (q amount : Rat) (old incoming : List α) : List α :=
  if q > 0 then
    if amount > 0 then
      if old.isEmpty || incoming.isEmpty then [] else (old ++ incoming).eraseDups
    else old
  else incoming

def refillOutCh {nM nC nCV : Nat} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (w : W) (t : Token nM nCV Locus) (tickDt : Rat) :
    List (OutChState nM nC nCV Locus) → Option (W × List (OutChState nM nC nCV Locus) × ChannelId)
  | [] => none
  | c :: cs =>
    if t.isContinuous ∧ !c.closed ∧ c.nodeId = t.targetNode ∧ c.measureId = t.measureId ∧ c.streamKey = some t.streamKey then
      let hadQ := decide (c.q > 0)
      let (w', inLoc') :=
        resolvePoolLocus adp w (if hadQ then c.inLocus else t.locus)
          (if hadQ then some (c.inLocus, c.q) else none) (tokenWeightedLoci t 1)
      let availCand := clampNonneg (fmin t.remDt tickDt)
      let avail' := fmax c.availDt availCand
      let span := fmin t.effSpan availCand
      let active := if c.q > 0 then fmax c.activeSpan span else span
      let zh' := if c.q > 0 then max c.zeroHops t.zeroHops else t.zeroHops
      let rs' := if c.q > 0 then fmax c.refScale t.refScale else t.refScale
      let zr' := refillRejections c.q t.amount c.zeroRejected t.zeroRejected
      some (w', { c with q := c.q + t.amount, refScale := rs', inLocus := inLoc'
                       , fedThisTick := true
                       , arrivals := recordArrival t.locus t.amount availCand span c.arrivals
                       , availDt := avail', activeSpan := active, zeroHops := zh', zeroRejected := zr' } :: cs, c.channelId)
    else
      (refillOutCh adp w t tickDt cs).map (fun p => (p.1, c :: p.2.1, p.2.2))

theorem refillOutCh_sum_nonneg {nM nC nCV : Nat} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (w w' : W)
    (t : Token nM nCV Locus) (ht : (0 : Rat) ≤ t.amount) (tickDt : Rat)
    (cs cs' : List (OutChState nM nC nCV Locus)) (cid : ChannelId)
    (hO : ∀ c ∈ cs, (0 : Rat) ≤ c.q)
    (h : refillOutCh adp w t tickDt cs = some (w', cs', cid)) :
    (∀ m : Fin nM, sumOutBufs cs' m = sumOutBufs cs m + (if t.measureId = m then t.amount else 0)) ∧
    (∀ c ∈ cs', (0 : Rat) ≤ c.q) ∧
    ((∀ c ∈ cs, c.closed = true → c.q = 0) → ∀ c ∈ cs', c.closed = true → c.q = 0) ∧
    cs'.map OutChState.channelId = cs.map OutChState.channelId := by
  induction cs generalizing w' cs' cid with
  | nil => cases h
  | cons c cs ih =>
    unfold refillOutCh at h
    split at h
    · rename_i hcond
      cases h
      refine ⟨?_, ?_, ?_, rfl⟩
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
        refine ⟨?_, ?_, ?_, by simp [hih.2.2.2]⟩
        · intro m; simp only [sumOutBufs_cons, hih.1 m, Rat.add_assoc]
        · intro x hx
          cases hx with
          | head => exact hO c (List.Mem.head _)
          | tail _ hm => exact hih.2.1 x hm
        · intro hCl x hx hxc
          cases hx with
          | head => exact hCl c (List.Mem.head _) hxc
          | tail _ hm => exact hih.2.2.1 (fun y hy => hCl y (List.Mem.tail _ hy)) x hm hxc

theorem refillOutCh_preserves_outLocus {nM nC nCV : Nat} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (w w' : W)
    (t : Token nM nCV Locus) (tickDt : Rat)
    (cs cs' : List (OutChState nM nC nCV Locus)) (cid : ChannelId)
    (h : refillOutCh adp w t tickDt cs = some (w', cs', cid)) :
    cs'.map OutChState.outLocus = cs.map OutChState.outLocus ∧
    cs'.map OutChState.hasCustomOutLocus = cs.map OutChState.hasCustomOutLocus ∧
    cs'.map (fun c => if c.hasCustomOutLocus then some c.effOutLocus else none) =
      cs.map (fun c => if c.hasCustomOutLocus then some c.effOutLocus else none) := by
  induction cs generalizing w' cs' cid with
  | nil => cases h
  | cons c cs ih =>
    unfold refillOutCh at h
    split at h
    · cases h
      refine ⟨rfl, rfl, ?_⟩
      simp only [List.map_cons, OutChState.effOutLocus]
      cases c.hasCustomOutLocus <;> rfl
    · cases hr : refillOutCh adp w t tickDt cs with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; cases h
        have hih := ih p.1 p.2.1 p.2.2 hr
        exact ⟨by simp [hih.1], by simp [hih.2.1], by simp [hih.2.2]⟩

def splitActiveOutCh {nM nC nCV : Nat} {Locus : Type} (targetChId : Nat) :
    List (OutChState nM nC nCV Locus) →
    Option (List (OutChState nM nC nCV Locus) × OutChState nM nC nCV Locus × List (OutChState nM nC nCV Locus))
  | [] => none
  | c :: cs =>
    if c.channelId = targetChId ∧ !c.closed then some ([], c, cs)
    else (splitActiveOutCh targetChId cs).map (fun (pre, hit, suf) => (c :: pre, hit, suf))

theorem splitActiveOutCh_eq {nM nC nCV : Nat} {Locus : Type}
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

/-! ## Unhandled Terminal Sink & Invariant-Preserving Core Primitives -/

def emitUnhandled {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (nextId : ChannelId)
    (chs : List (UnhandledChState nM Locus))
    (m : Fin nM) (dTau amt : Rat) (locus : Locus)
    (persistKey : Option UnhandledKey) (srcTag : Nat := 0) :
    W × ChannelId × List (UnhandledChState nM Locus) :=
  if amt ≤ 0 then (w, nextId, chs)
  else
    match persistKey with
    | none =>
      let chId := nextId
      let (w1, _) := adp.outChannelPulse w
        { channelId := chId, measureId := m, conceptId := none
        , params := [], budget := amt
        , inLocus := locus, outLocus := locus, sourceTag := srcTag }
      (w1, nextId + 1, chs)
    | some key =>
      match chs.find? (fun c => !c.closed ∧ c.key = key ∧ c.measureId = m) with
      | some existing =>
        let (w1, loc') :=
          if existing.pendingAmt > 0 then
            adp.mergeLoci w [(existing.inLocus, existing.pendingAmt), (locus, amt)]
          else (w, locus)
        let dt' := fmax existing.pendingDt (clampNonneg dTau)
        let chs' := chs.map (fun c =>
          if c.channelId = existing.channelId then
            { c with inLocus := loc', fedThisTick := true
                   , pendingAmt := c.pendingAmt + amt, pendingDt := dt' }
          else c)
        (w1, nextId, chs')
      | none =>
        let chId := nextId
        let newU : UnhandledChState nM Locus :=
          { channelId := chId, key := key, measureId := m, inLocus := locus
          , fedThisTick := true, closed := false
          , pendingAmt := amt, pendingDt := clampNonneg dTau }
        (w, nextId + 1, chs ++ [newU])

theorem emitUnhandled_idsValid {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (nextId : ChannelId)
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
        have hmap : ∀ (eid : Nat) (loc' : Locus) (dt' : Rat),
            (chs.map (fun (c : UnhandledChState nM Locus) =>
              if c.channelId = eid then { c with inLocus := loc', fedThisTick := true, pendingAmt := c.pendingAmt + amt, pendingDt := dt' } else c)).map
              UnhandledChState.channelId = chs.map UnhandledChState.channelId := by
          intro eid loc' dt'; rw [List.map_map]
          apply List.map_congr_left
          intro c _; dsimp only [Function.comp]; split <;> rfl
        rw [hmap]; exact h
      · dsimp only
        rw [List.map_append]; exact idsValid_snoc_end h

theorem emitUnhandled_preserves_unhandledNonneg {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W) (nextId : ChannelId)
    (chs : List (UnhandledChState nM Locus))
    (hnn : ∀ u ∈ chs, (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt)
    (m : Fin nM) (dTau amt : Rat) (locus : Locus)
    (persistKey : Option UnhandledKey) (srcTag : Nat) :
    ∀ u ∈ (emitUnhandled adp w nextId chs m dTau amt locus persistKey srcTag).2.2,
      (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt := by
  unfold emitUnhandled
  by_cases hle : amt ≤ 0
  · simp only [hle, ↓reduceIte]; exact hnn
  · simp only [hle, ↓reduceIte]
    have hamt0 : (0 : Rat) ≤ amt := Rat.le_of_lt (Rat.not_le.mp hle)
    cases persistKey with
    | none => exact hnn
    | some key =>
      dsimp only
      split
      · rename_i existing _
        intro u hu; dsimp only at hu
        rw [List.mem_map] at hu
        rcases hu with ⟨c, hc, rfl⟩
        have hc0 := hnn c hc
        by_cases hid : c.channelId = existing.channelId
        · simp only [hid, ↓reduceIte]
          exact ⟨Rat.add_nonneg hc0.1 hamt0,
                 Rat.le_trans (clampNonneg_nonneg dTau) (le_fmax_right (α := Rat) _ _)⟩
        · simp only [hid, ↓reduceIte]; exact hc0
      · intro u hu; dsimp only at hu
        rw [List.mem_append, List.mem_singleton] at hu
        cases hu with
        | inl h1 => exact hnn u h1
        | inr h2 => rw [h2]; exact ⟨hamt0, clampNonneg_nonneg dTau⟩

/-- Primitive 1: Inject inflow `s ≥ 0` from an `IN` channel into `pendingTokens` + `ledgerInflow`. -/
def vrInflow {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (target : Fin nCV) (m0 : Fin nM) (s : Rat)
    (locus : Locus) (isCont : Bool) (sk : StreamKey) (remDt : Rat)
    (hs : (0 : Rat) ≤ s) : VerifiedRun cg W Locus :=
  let tok : Token nM nCV Locus :=
    { targetNode := target, measureId := m0, amount := s, refScale := s, locus := locus
    , isContinuous := isCont, streamKey := sk, remDt := remDt, spanDt := if isCont then remDt else 0, cleanCredit := true }
  let r' : RunState nM nC nCV Locus :=
    { vr.run with pendingTokens := tok :: vr.run.pendingTokens
                , ledger := ledgerInflow vr.run.ledger m0 s }
  { world := vr.world
  , run := r'
  , inv := by
      have hHeld : ∀ m : Fin nM, physicalHeld cg r' m =
          if m = m0 then physicalHeld cg vr.run m + s else physicalHeld cg vr.run m := by
        intro m
        simp only [r', physicalHeld, sumTokens_cons, tok]
        by_cases hm : m = m0
        · subst hm; simp only [↓reduceIte]
          rw [Rat.add_comm s (sumTokens vr.run.pendingTokens m), ← Rat.add_assoc]
        · have hne : m0 ≠ m := fun h => hm h.symm
          simp only [hm, hne, ↓reduceIte, Rat.zero_add]
      have hT' : ∀ t ∈ r'.pendingTokens, (0 : Rat) ≤ t.amount := by
        intro t ht
        cases ht with
        | head => exact hs
        | tail _ hm => exact vr.inv.2.1.2.2.2.1 t hm
      exact ⟨ledgerInflow_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 m0 s hHeld,
             ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, hT',
              ledgerInflow_nonneg vr.run.ledger vr.inv.2.1.2.2.2.2.1 m0 hs, vr.inv.2.1.2.2.2.2.2⟩,
             vr.inv.2.2.1, vr.inv.2.2.2⟩ }

/-- Primitive 2: Execute one conversion hop `e : ConvEdge nM Rat` on the head of `pendingTokens`. -/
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
    let eu := emitUnhandled adp vr.world vr.run.nextChannelId vr.run.unhandledChs e.u (t.terminalDt dTau) waste t.locus pKey vr.run.sourceTag
    let t' : Token nM nCV Locus :=
      { t with measureId := e.v, amount := rate' * t.amount, refScale := rate' * t.refScale
             , lociWeights := t.lociWeights.map (fun p => (p.1, rate' * p.2)) }
    let r' : RunState nM nC nCV Locus :=
      { vr.run with nextChannelId := eu.2.1
                  , unhandledChs := eu.2.2
                  , transientOrigins := if t.isContinuous then vr.run.transientOrigins
                      else recordTransientRange vr.run.transientOrigins vr.run.nextChannelId eu.2.1 t.targetNode.val
                  , pendingTokens := t' :: ts
                  , ledger := ledgerConvertHop vr.run.ledger e.u e.v rate' loss' t.amount }
    { world := eu.1
    , run := r'
    , inv := by
        have hHeld : ∀ m : Fin nM, physicalHeld cg r' m =
            let h1 := if m = e.u then physicalHeld cg vr.run m - t.amount else physicalHeld cg vr.run m
            if m = e.v then h1 + rate' * t.amount else h1 := by
          intro m
          dsimp only
          simp only [r', physicalHeld, h, sumTokens_cons, hmu, t']
          by_cases hmu_eq : m = e.u <;> by_cases hmv_eq : m = e.v
          · subst hmu_eq
            have huv : e.u = e.v := hmv_eq
            simp only [↓reduceIte, huv.symm]
            have hsub : ∀ (B S : Rat), B + (rate' * t.amount + S) = (B + (t.amount + S) - t.amount) + rate' * t.amount :=
              fun B S => by
                rw [Rat.add_comm t.amount S, ← Rat.add_assoc B S t.amount, r_add_sub_cancel,
                    Rat.add_comm (rate' * t.amount) S, ← Rat.add_assoc]
            exact hsub _ _
          · subst hmu_eq
            have hne : e.v ≠ e.u := fun he => hmv_eq he.symm
            simp only [↓reduceIte, hmv_eq, hne, Rat.zero_add]
            rw [Rat.add_comm t.amount (sumTokens ts e.u), ← Rat.add_assoc, r_add_sub_cancel]
          · subst hmv_eq
            have hne : e.u ≠ e.v := fun he => hmu_eq he.symm
            simp only [↓reduceIte, hmu_eq, hne, Rat.zero_add]
            rw [Rat.add_comm (rate' * t.amount) (sumTokens ts e.v), ← Rat.add_assoc]
          · have hne1 : e.u ≠ m := fun he => hmu_eq he.symm
            have hne2 : e.v ≠ m := fun he => hmv_eq he.symm
            simp only [hmu_eq, hmv_eq, hne1, hne2, ↓reduceIte, Rat.zero_add]
        have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
        have hr0 : (0 : Rat) ≤ rate' := clampNonneg_nonneg e.rate
        have hlb := r_fclamp_bounds (x := e.loss) (show (0 : Rat) ≤ 1 by decide +kernel)
        have hT' : ∀ x ∈ r'.pendingTokens, (0 : Rat) ≤ x.amount := by
          intro x hx
          cases hx with
          | head => exact Rat.mul_nonneg hr0 ht0
          | tail _ hm => exact vr.inv.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hm)
        exact ⟨ledgerConvertHop_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 e.u e.v rate' loss' t.amount hHeld,
               ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, hT',
                ledgerConvertHop_nonneg vr.run.ledger vr.inv.2.1.2.2.2.2.1 e.u e.v hr0 hlb.1 hlb.2 ht0,
                emitUnhandled_preserves_unhandledNonneg adp vr.world vr.run.nextChannelId vr.run.unhandledChs vr.inv.2.1.2.2.2.2.2 e.u (t.terminalDt dTau) waste t.locus pKey vr.run.sourceTag⟩,
               vr.inv.2.2.1,
               emitUnhandled_idsValid adp vr.world vr.run.nextChannelId _ _ vr.run.unhandledChs e.u (t.terminalDt dTau) waste t.locus pKey vr.run.sourceTag vr.inv.2.2.2⟩ }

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

/-- Clean charge earns retries through nodeCleanAcc. Retain the history of
    all rejected contributions until their accumulator drains. -/
def mergeRejections {α : Type} [DecidableEq α] (after kept : Rat) (old incoming : List α) :=
  if after > 0 then
    if kept > 0 && !incoming.isEmpty then (old ++ incoming).eraseDups else old
  else if kept > 0 then incoming else []

/-- Primitive 3: Accumulate head token into `.lif` node `nodeAcc[v]` with continuous-inflow
    `β` ODE attenuation and unified `N`-ary `mergeLoci`. -/
def vrAccumulateHeadToNode {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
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
      if t.isContinuous && decide (gamma > 0) && decide (t.effSpan > 0) then
        fclamp (decay.eval gamma t.effSpan).2 0 1
      else 1
    let keptAmt := beta * t.amount
    let leakAmt := t.amount - keptAmt
    let oldA := vr.run.nodeAcc v
    let (w0, batchLoc) :=
      if decide (leakAmt > 0) || !(decide (oldA > 0) && decide (keptAmt > 0)) then
        resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1)
      else (vr.world, t.locus)
    let eu := emitUnhandled adp w0 vr.run.nextChannelId vr.run.unhandledChs m0 t.effSpan leakAmt batchLoc (some (.nodeLeak v.val)) vr.run.sourceTag
    let (w', newLoc) :=
      if oldA > 0 ∧ keptAmt > 0 then
        let existingOpt := match vr.run.nodeLocus v with
          | some oldL => some (oldL, oldA)
          | none => none
        let (w1, ml) := resolvePoolLocus adp eu.1 batchLoc existingOpt (tokenWeightedLoci t beta)
        (w1, some ml)
      else if oldA > 0 then (eu.1, vr.run.nodeLocus v)
      else (eu.1, some batchLoc)
    let r' : RunState nM nC nCV Locus :=
      { vr.run with nextChannelId := eu.2.1
                  , unhandledChs := eu.2.2
                  , nodeCleanAcc := fun u => if u = v ∧ (t.cleanCredit && t.zeroRejected.isEmpty) then
                      vr.run.nodeCleanAcc u + keptAmt else vr.run.nodeCleanAcc u
                  , nodeZeroRejected := fun u => if u = v then
                      mergeRejections oldA keptAmt (vr.run.nodeZeroRejected u) t.zeroRejected
                      else vr.run.nodeZeroRejected u
                  , nodeAcc := fun u => if u = v then vr.run.nodeAcc u + keptAmt else vr.run.nodeAcc u
                  , nodeLocus := fun u => if u = v then newLoc else vr.run.nodeLocus u
                  , pendingTokens := ts
                  , ledger := ledgerUnhandled vr.run.ledger m0 leakAmt }
    { world := w'
    , run := r'
    , inv := by
        have hHeld : ∀ m : Fin nM, physicalHeld cg r' m =
            if m = m0 then physicalHeld cg vr.run m - leakAmt else physicalHeld cg vr.run m := by
          intro m
          simp only [r', physicalHeld, h, sumTokens_cons, hm, sumNodesAcc_update, m0]
          by_cases hm_eq : m = (cg.nodes v).measure
          · subst hm_eq
            simp only [v, ↓reduceIte]
            rw [r_shift_d4]
            have hkl : keptAmt + leakAmt = t.amount := by
              dsimp only [leakAmt]; rw [Rat.add_comm keptAmt, r_sub_add_cancel]
            have hfin : ∀ (B S : Rat), B + (keptAmt + S) = (B + (t.amount + S)) - leakAmt := fun B S => by
              rw [← hkl, Rat.add_assoc keptAmt leakAmt S, Rat.add_comm leakAmt S, ← Rat.add_assoc keptAmt S leakAmt,
                  ← Rat.add_assoc B (keptAmt + S) leakAmt, r_add_sub_cancel]
            exact hfin _ _
          · have hne : (cg.nodes v).measure ≠ m := fun he => hm_eq he.symm
            simp only [v, hm_eq, hne, ↓reduceIte, Rat.zero_add, Rat.add_zero]
        have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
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
        have hN' : ∀ u : Fin nCV, (0 : Rat) ≤ r'.nodeAcc u ∧
            0 ≤ r'.nodeCleanAcc u ∧ r'.nodeCleanAcc u ≤ r'.nodeAcc u := by
          intro u; dsimp only [r']
          obtain ⟨ha, hc, hca⟩ := vr.inv.2.1.1 u
          by_cases hu : u = v
          · simp only [hu, true_and, ↓reduceIte] at *
            refine ⟨r_add_nonneg ha hkept0, ?_⟩
            split
            · exact ⟨r_add_nonneg hc hkept0, Rat.add_le_add_right.mpr hca⟩
            · refine ⟨hc, Rat.le_trans hca ?_⟩
              simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := vr.run.nodeAcc v)).mpr hkept0
          · simp only [hu, false_and, ↓reduceIte]; exact ⟨ha, hc, hca⟩
        have hT' : ∀ x ∈ r'.pendingTokens, (0 : Rat) ≤ x.amount :=
          fun x hx => vr.inv.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
        exact ⟨ledgerUnhandled_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 m0 leakAmt hHeld,
               ⟨hN', vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, hT',
                ledgerUnhandled_nonneg vr.run.ledger vr.inv.2.1.2.2.2.2.1 m0 hleak0,
                emitUnhandled_preserves_unhandledNonneg adp w0 vr.run.nextChannelId vr.run.unhandledChs vr.inv.2.1.2.2.2.2.2 m0 t.effSpan leakAmt batchLoc (some (.nodeLeak v.val)) vr.run.sourceTag⟩,
               vr.inv.2.2.1,
               emitUnhandled_idsValid adp w0 vr.run.nextChannelId _ _ vr.run.unhandledChs m0 t.effSpan leakAmt batchLoc (some (.nodeLeak v.val)) vr.run.sourceTag vr.inv.2.2.2⟩ }

/-- Primitive 4: Leak (continuous pooled) or dead-state flush (discrete) `delta` from `nodeAcc[v]`. -/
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
                  , transientOrigins := if isCont then vr.run.transientOrigins
                      else recordTransientRange vr.run.transientOrigins vr.run.nextChannelId eu.2.1 v.val
                  , nodeAcc := fun u => if u = v then vr.run.nodeAcc u + (-d) else vr.run.nodeAcc u
                  , nodeCleanAcc := fun u => if u = v then
                      fmin (vr.run.nodeCleanAcc u) (vr.run.nodeAcc u - d) else vr.run.nodeCleanAcc u
                  , nodeZeroRejected := fun u => if u = v ∧ vr.run.nodeAcc u - d = 0 then []
                      else vr.run.nodeZeroRejected u
                  , ledger := ledgerUnhandled vr.run.ledger m0 d }
    { world := eu.1
    , run := r'
    , inv := by
        have hHeld : ∀ m : Fin nM, physicalHeld cg r' m =
            if m = m0 then physicalHeld cg vr.run m - d else physicalHeld cg vr.run m := by
          intro m
          simp only [r', physicalHeld, sumNodesAcc_update, m0]
          by_cases hm : m = (cg.nodes v).measure
          · subst hm; simp only [↓reduceIte, r_sub_eq_add_neg]
            exact r_shift_end4 _ _ _ _ _
          · have hne : (cg.nodes v).measure ≠ m := fun he => hm he.symm
            simp only [hm, hne, ↓reduceIte, Rat.add_zero]
        have hdb := r_fclamp_bounds (x := delta) (vr.inv.2.1.1 v).1
        have hN' : ∀ u : Fin nCV, (0 : Rat) ≤ r'.nodeAcc u ∧
            0 ≤ r'.nodeCleanAcc u ∧ r'.nodeCleanAcc u ≤ r'.nodeAcc u := by
          intro u; dsimp only [r']
          by_cases huv : u = v
          · subst u; simp only [↓reduceIte, ← r_sub_eq_add_neg]
            have hn := r_sub_nonneg hdb.2
            exact ⟨hn, le_fmin (α := Rat) (vr.inv.2.1.1 v).2.1 hn, fmin_le_right (α := Rat) _ _⟩
          · simp only [huv, ↓reduceIte]; exact vr.inv.2.1.1 u
        exact ⟨ledgerUnhandled_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 m0 d hHeld,
               ⟨hN', vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, vr.inv.2.1.2.2.2.1,
                ledgerUnhandled_nonneg vr.run.ledger vr.inv.2.1.2.2.2.2.1 m0 hdb.1,
                emitUnhandled_preserves_unhandledNonneg adp vr.world vr.run.nextChannelId vr.run.unhandledChs vr.inv.2.1.2.2.2.2.2 m0 dTau d loc pKey vr.run.sourceTag⟩,
               vr.inv.2.2.1,
               emitUnhandled_idsValid adp vr.world vr.run.nextChannelId _ _ vr.run.unhandledChs m0 dTau d loc pKey vr.run.sourceTag vr.inv.2.2.2⟩ }

def continuousSpan (isCont : Bool) (dt : Rat) : Rat :=
  if isCont then dt else 0

def arrivalSpan (isCont : Bool) (rem : Rat) (span : Option Rat) :=
  continuousSpan isCont (span.getD rem)

def routeAllocated {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (m0 : Fin nM) (locus : Locus) (isCont : Bool) (sk : StreamKey) (remDt : Rat)
    (allocs : List (CoreEdge nCV × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (nextZeroHops : Nat := 0) (refScale : Rat := 0) (zeroRej : List (ZeroVisit nCV Locus) := [])
    (spanDt : Option Rat := none) (cleanCredit : Bool := true) :
    W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) :=
  match allocs with
  | [] => (w, bufs, toks)
  | (e, share) :: rest =>
    if share = 0 then
      routeAllocated adp w m0 locus isCont sk remDt rest bufs toks nextZeroHops refScale zeroRej spanDt cleanCredit
    else
      match e.bandwidth with
      | .infinite =>
        routeAllocated adp w m0 locus isCont sk remDt rest bufs
          ({ targetNode := e.toNode, measureId := m0, amount := share, refScale := refScale
           , locus := locus, isContinuous := isCont, streamKey := sk, remDt := remDt
           , spanDt := spanDt.getD (continuousSpan isCont remDt)
           , zeroHops := nextZeroHops, zeroRejected := zeroRej
           , cleanCredit := cleanCredit && zeroRej.isEmpty } :: toks)
          nextZeroHops refScale zeroRej spanDt cleanCredit
      | .finite b =>
        match addToIntBuf adp w e.edgeId m0 share locus remDt (arrivalSpan isCont remDt spanDt) bufs with
        | some (w1, bufs') =>
          routeAllocated adp w1 m0 locus isCont sk remDt rest bufs' toks nextZeroHops refScale zeroRej spanDt cleanCredit
        | none =>
          let newBuf : IntBuf nM nCV Locus :=
            { edgeId := e.edgeId, targetNode := e.toNode
            , measureId := m0, bandwidth := .finite (clampNonneg b), q := share
            , locus := locus, pendingLoci := [(locus, share)], availDt := clampNonneg remDt
            , arrivals := recordArrival locus share remDt (arrivalSpan isCont remDt spanDt) [] }
          routeAllocated adp w m0 locus isCont sk remDt rest (bufs ++ [newBuf]) toks nextZeroHops refScale zeroRej spanDt cleanCredit

theorem routeAllocated_sum {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (m0 : Fin nM) (locus : Locus) (isCont : Bool) (sk : StreamKey) (remDt : Rat)
    (allocs : List (CoreEdge nCV × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (m : Fin nM) (nextZeroHops : Nat := 0) (refScale : Rat := 0) (zeroRej : List (ZeroVisit nCV Locus) := [])
    (spanDt : Option Rat := none) (cleanCredit : Bool := true) :
    let res := routeAllocated adp w m0 locus isCont sk remDt allocs bufs toks nextZeroHops refScale zeroRej spanDt cleanCredit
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
        cases hadd : addToIntBuf adp w e.edgeId m0 share locus remDt (arrivalSpan isCont remDt spanDt) bufs with
        | some p1 =>
          rw [ih, addToIntBuf_sum adp w p1.1 e.edgeId m0 share locus remDt (arrivalSpan isCont remDt spanDt) bufs p1.2 m hadd]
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
    (nextZeroHops : Nat := 0) (refScale : Rat := 0) (zeroRej : List (ZeroVisit nCV Locus) := [])
    (spanDt : Option Rat := none) (cleanCredit : Bool := true) :
    let res := routeAllocated adp w m0 locus isCont sk remDt allocs bufs toks nextZeroHops refScale zeroRej spanDt cleanCredit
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
        cases hadd : addToIntBuf adp w e.edgeId m0 share locus remDt (arrivalSpan isCont remDt spanDt) bufs with
        | some p1 =>
          exact ih p1.1 hrest p1.2 (addToIntBuf_nonneg adp w p1.1 e.edgeId m0 hs locus remDt (arrivalSpan isCont remDt spanDt) bufs p1.2 hb0 hadd) toks ht0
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
  -- Positive credit authorizes this retry. Only a fully funded pulse carries credit onward.
  let emitRej := if vr.run.nodeCleanAcc v > 0 then [] else vr.run.nodeZeroRejected v
  let emitClean := decide (vr.run.nodeCleanAcc v ≥ amt) && emitRej.isEmpty
  let rt := routeAllocated adp vr.world m0 locus false sk dTau allocs vr.run.intBufs vr.run.pendingTokens 0 amt emitRej none emitClean
  let w1 := rt.1; let bufs' := rt.2.1; let toks' := rt.2.2
  let eu := emitUnhandled adp w1 vr.run.nextChannelId vr.run.unhandledChs m0 dTau rem locus none vr.run.sourceTag
  let r' : RunState nM nC nCV Locus :=
    { vr.run with nextChannelId := eu.2.1
                , unhandledChs := eu.2.2
                , transientOrigins := recordTransientRange vr.run.transientOrigins vr.run.nextChannelId eu.2.1 v.val
                , nodeAcc := fun u => if u = v then vr.run.nodeAcc u + (-amt) else vr.run.nodeAcc u
                , nodeCleanAcc := fun u => if u = v then
                    clampNonneg (vr.run.nodeCleanAcc u - amt) else vr.run.nodeCleanAcc u
                , nodeZeroRejected := fun u =>
                    if u = v ∧ vr.run.nodeAcc v - amt = 0 then [] else vr.run.nodeZeroRejected u
                , intBufs := bufs'
                , pendingTokens := toks'
                , ledger := ledgerUnhandled vr.run.ledger m0 rem }
  { world := eu.1
  , run := r'
  , inv := by
      have hHeld : ∀ m : Fin nM, physicalHeld cg r' m =
          if m = m0 then physicalHeld cg vr.run m - rem else physicalHeld cg vr.run m := by
        intro m
        have halloc := allocateEdges_sum es amt
        have hroute := routeAllocated_sum adp vr.world m0 locus false sk dTau allocs vr.run.intBufs vr.run.pendingTokens m 0 amt emitRej none emitClean
        dsimp only [m0] at halloc hroute
        simp only [r', physicalHeld, sumNodesAcc_update, m0, bufs', toks', rt]
        rw [r_rearr4 _ (sumIntBufs _ m) (sumOutBufs vr.run.outChannels m) (sumTokens _ m), hroute]
        by_cases hm : m = (cg.nodes v).measure
        · subst hm; simp only [↓reduceIte]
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
          exact (r_rearr4 _ _ _ _).symm
      have hal_nn := allocateEdges_nonneg es hamt.1
      have hrt_nn := routeAllocated_nonneg adp vr.world m0 locus false sk dTau allocs hal_nn.1
        vr.run.intBufs vr.inv.2.1.2.1 vr.run.pendingTokens vr.inv.2.1.2.2.2.1 0 amt emitRej none emitClean
      have hN' : ∀ u : Fin nCV, (0 : Rat) ≤ r'.nodeAcc u ∧
            0 ≤ r'.nodeCleanAcc u ∧ r'.nodeCleanAcc u ≤ r'.nodeAcc u := by
        intro u; dsimp only [r']
        by_cases huv : u = v
        · subst u; simp only [↓reduceIte, ← r_sub_eq_add_neg]
          have hn := r_sub_nonneg hamt.2
          refine ⟨hn, clampNonneg_nonneg _, ?_⟩
          by_cases hp : 0 ≤ vr.run.nodeCleanAcc v - amt
          · rw [clampNonneg_of_nonneg hp]
            exact sub_le_sub_right (α := Rat) amt (vr.inv.2.1.1 v).2.2
          · rw [clampNonneg_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hp))]
            exact hn
        · simp only [huv, ↓reduceIte]; exact vr.inv.2.1.1 u
      exact ⟨ledgerUnhandled_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 m0 rem hHeld,
             ⟨hN', hrt_nn.1, vr.inv.2.1.2.2.1, hrt_nn.2,
              ledgerUnhandled_nonneg vr.run.ledger vr.inv.2.1.2.2.2.2.1 m0 hal_nn.2,
              emitUnhandled_preserves_unhandledNonneg adp w1 vr.run.nextChannelId vr.run.unhandledChs vr.inv.2.1.2.2.2.2.2 m0 dTau rem locus none vr.run.sourceTag⟩,
             vr.inv.2.2.1,
             emitUnhandled_idsValid adp w1 vr.run.nextChannelId _ _ vr.run.unhandledChs m0 dTau rem locus none vr.run.sourceTag vr.inv.2.2.2⟩ }

/-- Helper: drop head token to unhandled sink preserving unified `RunInv`. -/
def vrDropHeadUnhandled {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : vr.run.pendingTokens = t :: ts) (dTau : Rat) (pKey : Option UnhandledKey) :
    VerifiedRun cg W Locus :=
  let eu := emitUnhandled adp vr.world vr.run.nextChannelId vr.run.unhandledChs t.measureId dTau t.amount t.locus pKey vr.run.sourceTag
  let r1 : RunState nM nC nCV Locus :=
    { vr.run with nextChannelId := eu.2.1, unhandledChs := eu.2.2
                , transientOrigins := if pKey.isNone then
                    recordTransientRange vr.run.transientOrigins vr.run.nextChannelId eu.2.1 t.targetNode.val
                  else vr.run.transientOrigins
                , pendingTokens := ts
                , ledger := ledgerUnhandled vr.run.ledger t.measureId t.amount }
  { world := eu.1
  , run := r1
  , inv := by
      have hHeld : ∀ m : Fin nM, physicalHeld cg r1 m =
          if m = t.measureId then physicalHeld cg vr.run m - t.amount else physicalHeld cg vr.run m := by
        intro m
        simp only [r1, physicalHeld, h, sumTokens_cons]
        by_cases hm : m = t.measureId
        · subst hm; simp only [↓reduceIte]
          rw [Rat.add_comm t.amount (sumTokens ts t.measureId), ← Rat.add_assoc, r_add_sub_cancel]
        · have hne' : t.measureId ≠ m := fun he => hm he.symm
          simp only [hm, hne', ↓reduceIte, Rat.zero_add]
      have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
      have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
        fun x hx => vr.inv.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
      exact ⟨ledgerUnhandled_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r1) vr.inv.1 t.measureId t.amount hHeld,
             ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, hts0,
              ledgerUnhandled_nonneg vr.run.ledger vr.inv.2.1.2.2.2.2.1 t.measureId ht0,
              emitUnhandled_preserves_unhandledNonneg adp vr.world vr.run.nextChannelId vr.run.unhandledChs vr.inv.2.1.2.2.2.2.2 t.measureId dTau t.amount t.locus pKey vr.run.sourceTag⟩,
             vr.inv.2.2.1,
             emitUnhandled_idsValid adp vr.world vr.run.nextChannelId _ _ vr.run.unhandledChs t.measureId dTau t.amount t.locus pKey vr.run.sourceTag vr.inv.2.2.2⟩ }

/-- Primitive 5B: Route head token of `pendingTokens` through a stateless `.router` node
    (flushing sub-`qEps * t.refScale` relative dust on contractive zero-latency cycles). -/
def vrRouteHeadInternal {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dTau qEps : Rat)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts) : VerifiedRun cg W Locus :=
  match h : vr.run.pendingTokens with
  | [] => False.elim (by rcases htok with ⟨t, ts, heq⟩; rw [h] at heq; cases heq)
  | t :: ts =>
    let v := t.targetNode
    let m0 := t.measureId
    if decide (t.zeroHops ≥ nCV) && decide (qEps > 0) && decide (t.amount < qEps * t.refScale) then
      let pKey := if t.isContinuous then some (.routerSpill v.val t.streamKey) else none
      vrDropHeadUnhandled adp vr t ts h (t.terminalDt dTau) pKey
    else
      let es := coreOutEdges cg v
      let al := allocateEdges es t.amount
      let allocs := al.1
      let rem := al.2
      let rt := routeAllocated adp vr.world m0 t.locus t.isContinuous t.streamKey dTau allocs vr.run.intBufs ts (t.zeroHops + 1) t.refScale t.zeroRejected (some (fmin t.spanDt dTau)) (t.cleanCredit && t.zeroRejected.isEmpty)
      let w1 := rt.1; let bufs' := rt.2.1; let toks' := rt.2.2
      let pKey := if t.isContinuous then some (.routerSpill v.val t.streamKey) else none
      let eu := emitUnhandled adp w1 vr.run.nextChannelId vr.run.unhandledChs m0 (t.terminalDt dTau) rem t.locus pKey vr.run.sourceTag
      let r' : RunState nM nC nCV Locus :=
        { vr.run with nextChannelId := eu.2.1
                    , unhandledChs := eu.2.2
                    , transientOrigins := if t.isContinuous then vr.run.transientOrigins
                        else recordTransientRange vr.run.transientOrigins vr.run.nextChannelId eu.2.1 v.val
                    , intBufs := bufs'
                    , pendingTokens := toks'
                    , ledger := ledgerUnhandled vr.run.ledger m0 rem }
      { world := eu.1
      , run := r'
      , inv := by
          have hHeld : ∀ m : Fin nM, physicalHeld cg r' m =
              if m = m0 then physicalHeld cg vr.run m - rem else physicalHeld cg vr.run m := by
            intro m
            have halloc := allocateEdges_sum es t.amount
            have hroute := routeAllocated_sum adp vr.world m0 t.locus t.isContinuous t.streamKey dTau allocs vr.run.intBufs ts m (t.zeroHops + 1) t.refScale t.zeroRejected (some (fmin t.spanDt dTau)) (t.cleanCredit && t.zeroRejected.isEmpty)
            dsimp only [m0] at halloc hroute
            simp only [r', physicalHeld, h, sumTokens_cons, m0, bufs', toks', rt]
            rw [r_rearr4 _ (sumIntBufs _ m) (sumOutBufs vr.run.outChannels m) (sumTokens _ m), hroute]
            by_cases hm : m = t.measureId
            · subst hm; simp only [↓reduceIte]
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
              simp only [hm, hne, ↓reduceIte, Rat.zero_add, Rat.add_zero]
              exact (r_rearr4 _ _ _ _).symm
          have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
          have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
            fun x hx => vr.inv.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
          have hal_nn := allocateEdges_nonneg es ht0
          have hrt_nn := routeAllocated_nonneg adp vr.world m0 t.locus t.isContinuous t.streamKey dTau allocs hal_nn.1
            vr.run.intBufs vr.inv.2.1.2.1 ts hts0 (t.zeroHops + 1) t.refScale t.zeroRejected (some (fmin t.spanDt dTau)) (t.cleanCredit && t.zeroRejected.isEmpty)
          exact ⟨ledgerUnhandled_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 m0 rem hHeld,
                 ⟨vr.inv.2.1.1, hrt_nn.1, vr.inv.2.1.2.2.1, hrt_nn.2,
                  ledgerUnhandled_nonneg vr.run.ledger vr.inv.2.1.2.2.2.2.1 m0 hal_nn.2,
                  emitUnhandled_preserves_unhandledNonneg adp w1 vr.run.nextChannelId vr.run.unhandledChs vr.inv.2.1.2.2.2.2.2 m0 (t.terminalDt dTau) rem t.locus pKey vr.run.sourceTag⟩,
                 vr.inv.2.2.1,
                 emitUnhandled_idsValid adp w1 vr.run.nextChannelId _ _ vr.run.unhandledChs m0 (t.terminalDt dTau) rem t.locus pKey vr.run.sourceTag vr.inv.2.2.2⟩ }

/-- Primitive 6: Step one finite-bandwidth internal Skorokhod buffer (`targetEdgeId`) once for its `availDt`,
    Zero discharge leaves the pool untouched. On positive discharge (`dq > 0`), two or more
    positive entries trigger one `mergeLoci` call with the full list. Fewer trigger none. -/
def vrStepOneIntBuf {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (targetEdgeId : Nat) : VerifiedRun cg W Locus :=
  let st := stepOneIntBufList adp vr.world targetEdgeId vr.run.intBufs
  let w' := st.1
  let newBufs := st.2.1
  let emittedToks := st.2.2
  let r' : RunState nM nC nCV Locus :=
    { vr.run with intBufs := newBufs, pendingTokens := emittedToks ++ vr.run.pendingTokens }
  { world := w'
  , run := r'
  , inv := by
      have hHeld : ∀ m : Fin nM, physicalHeld cg r' m = physicalHeld cg vr.run m := by
        intro m
        have hs := stepOneIntBufList_sum adp vr.world targetEdgeId vr.run.intBufs m
        dsimp only at hs
        simp only [r', physicalHeld, sumTokens_append, newBufs, emittedToks, st]
        have hfin : ∀ (N I' O E T0 I0 : Rat), I' + E = I0 →
            N + I' + O + (E + T0) = N + I0 + O + T0 := fun N I' O E T0 I0 he => by
          rw [← Rat.add_assoc (N + I' + O) E T0]
          congr 1
          rw [Rat.add_assoc (N + I') O E, Rat.add_comm O E,
              ← Rat.add_assoc (N + I') E O, Rat.add_assoc N I' E, he]
        exact hfin _ _ _ _ _ _ hs
      have hst_nn := stepOneIntBufList_nonneg adp vr.world targetEdgeId vr.run.intBufs vr.inv.2.1.2.1
      have hT' : ∀ t ∈ r'.pendingTokens, (0 : Rat) ≤ t.amount := by
        intro t ht; rw [List.mem_append] at ht
        cases ht with
        | inl h1 => exact hst_nn.2 t h1
        | inr h2 => exact vr.inv.2.1.2.2.2.1 t h2
      exact ⟨ledgerPureMove_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 hHeld,
             ⟨vr.inv.2.1.1, hst_nn.1, vr.inv.2.1.2.2.1, hT', vr.inv.2.1.2.2.2.2⟩,
             vr.inv.2.2.1, vr.inv.2.2.2⟩ }

/-- Pure computational body of `vrFeedHeadToOutCh` (separated from `.inv` for fast kernel evaluation). -/
def vrFeedHeadToOutChWorldRun {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat) :
    W × RunState nM nC nCV Locus :=
  let v := t.targetNode
  let m0 := t.measureId
  match refillOutCh adp vr.world t tickDt vr.run.outChannels with
  | some (w1, chs', _) =>
    (w1, { vr.run with outChannels := chs', pendingTokens := ts })
  | none =>
    let cid := vr.run.nextChannelId
    let fk : FlowKind := if t.isContinuous then .continuous else .pulse
    let fsk : StreamKey := if t.isContinuous then t.streamKey else .outFlow cid
    let (w0, openInLoc) := resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1)
    let openInfo : OutChannelOpenInfo nM nC Locus :=
      { channelId := cid, flowKind := fk
      , measureId := m0, conceptId := conceptId
      , params := params, topologyBandwidth := topoB, inLocus := openInLoc
      , sourceTag := vr.run.sourceTag }
    let (w1, reply) := adp.outChannelOpen w0 openInfo
    let bEff : Bandwidth Rat := clampBandwidth reply.bandwidth
    let w1b := match reply.bandwidth with
      | .infinite => w1
      | .finite b =>
        if b < 0 then
          adp.onDiagnostic w1 { code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := vr.run.sourceTag }
        else w1
    let (outLoc, hasCustom) := match reply.newOutLocus with
      | some ol => (ol, true)
      | none    => (openInLoc, false)
    let emitLoc := if hasCustom then outLoc else openInLoc
    let avail0 := clampNonneg (fmin t.remDt tickDt)
    let span0 := if t.isContinuous then fmin t.effSpan avail0 else 0
    if reply.shouldClose then
      let restEdges := coreExitEdges cg v .rest
      let restAl := allocateEdges restEdges t.amount
      let restRej := (.node v :: t.zeroRejected).eraseDups
      let restRef := fmax t.refScale t.amount
      let rt := routeAllocated adp w1b m0 emitLoc t.isContinuous fsk avail0 restAl.1 vr.run.intBufs ts (t.zeroHops + 1) restRef restRej (if t.isContinuous then some span0 else none) false
      let restPKey := if t.isContinuous then some (.restSpill v.val fsk) else none
      let spillDt := if t.isContinuous then span0 else avail0
      let eu := emitUnhandled adp rt.1 (cid + 1) vr.run.unhandledChs m0 spillDt restAl.2 emitLoc restPKey vr.run.sourceTag
      let wClose := adp.outChannelClose eu.1
        { channelId := cid, measureId := m0, conceptId := conceptId
        , reason := .byWorld, params := params
        , inLocus := openInLoc, outLocus := emitLoc, sourceTag := vr.run.sourceTag }
      let closedCh : OutChState nM nC nCV Locus :=
        { channelId := cid, nodeId := v, measureId := m0, conceptId := conceptId
        , params := params, flowKind := fk, bandwidth := bEff, q := 0, refScale := t.refScale
        , inLocus := openInLoc, outLocus := outLoc, hasCustomOutLocus := hasCustom
        , streamKey := if t.isContinuous then some t.streamKey else none
        , flowStreamKey := fsk
        , fedThisTick := true, steppedThisTick := false, closed := true
        , availDt := avail0, activeSpan := span0, arrivals := []
        , zeroHops := t.zeroHops, zeroRejected := [] }
      (wClose,
        { vr.run with nextChannelId := eu.2.1
                    , unhandledChs := eu.2.2
                    , transientOrigins := if t.isContinuous then vr.run.transientOrigins
                        else recordTransientRange vr.run.transientOrigins (cid + 1) eu.2.1 v.val
                    , intBufs := rt.2.1
                    , outChannels := vr.run.outChannels ++ [closedCh]
                    , pendingTokens := rt.2.2
                    , ledger := ledgerUnhandled vr.run.ledger m0 restAl.2 })
    else
      let newCh : OutChState nM nC nCV Locus :=
        { channelId := cid, nodeId := v, measureId := m0, conceptId := conceptId
        , params := params, flowKind := fk, bandwidth := bEff, q := t.amount, refScale := t.refScale
        , inLocus := openInLoc, outLocus := outLoc, hasCustomOutLocus := hasCustom
        , streamKey := if t.isContinuous then some t.streamKey else none
        , flowStreamKey := fsk
        , fedThisTick := true, steppedThisTick := false, closed := false
        , availDt := avail0, activeSpan := span0
        , arrivals := recordArrival t.locus t.amount avail0 span0 []
        , zeroHops := t.zeroHops, zeroRejected := t.zeroRejected }
      (w1b,
        { vr.run with nextChannelId := cid + 1
                    , outChannels := vr.run.outChannels ++ [newCh]
                    , pendingTokens := ts })

private theorem vrFeedHeadToOutChWorldRun_inv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : vr.run.pendingTokens = t :: ts)
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat) :
    RunInv cg (vrFeedHeadToOutChWorldRun adp vr t ts conceptId params topoB tickDt).2 := by
  have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
  have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
    fun x hx => vr.inv.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
  unfold vrFeedHeadToOutChWorldRun
  dsimp only
  cases href : refillOutCh adp vr.world t tickDt vr.run.outChannels with
  | some p =>
    rcases p with ⟨w1, chs', cid⟩
    dsimp only
    have hrp := refillOutCh_sum_nonneg adp vr.world w1 t ht0 tickDt vr.run.outChannels chs' cid
      vr.inv.2.1.2.2.1 href
    let r' : RunState nM nC nCV Locus := { vr.run with outChannels := chs', pendingTokens := ts }
    have hHeld : ∀ m : Fin nM, physicalHeld cg r' m = physicalHeld cg vr.run m := by
      intro m
      simp only [r', physicalHeld, h, sumTokens_cons, hrp.1 m]
      rw [← Rat.add_assoc (sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m) (sumOutBufs vr.run.outChannels m),
          Rat.add_assoc]
    exact ⟨ledgerPureMove_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 hHeld,
           ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, hrp.2.1, hts0, vr.inv.2.1.2.2.2.2⟩,
           hrp.2.2.1 vr.inv.2.2.1,
           channelIdInv_of_same_ids vr.run r' rfl rfl hrp.2.2.2 rfl vr.inv.2.2.2⟩
  | none =>
    dsimp only
    let v := t.targetNode
    let m0 := t.measureId
    let cid := vr.run.nextChannelId
    let fk : FlowKind := if t.isContinuous then .continuous else .pulse
    let fsk : StreamKey := if t.isContinuous then t.streamKey else .outFlow cid
    let pLoc := resolvePoolLocus adp vr.world t.locus none (tokenWeightedLoci t 1)
    let w0 := pLoc.1; let openInLoc := pLoc.2
    let openInfo : OutChannelOpenInfo nM nC Locus :=
      { channelId := cid, flowKind := fk
      , measureId := m0, conceptId := conceptId
      , params := params, topologyBandwidth := topoB, inLocus := openInLoc
      , sourceTag := vr.run.sourceTag }
    let op := adp.outChannelOpen w0 openInfo
    let reply := op.2
    let bEff : Bandwidth Rat := clampBandwidth reply.bandwidth
    let w1b := match reply.bandwidth with
      | .infinite => op.1
      | .finite b =>
        if b < 0 then
          adp.onDiagnostic op.1 { code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := vr.run.sourceTag }
        else op.1
    let (outLoc, hasCustom) := match reply.newOutLocus with
      | some ol => (ol, true)
      | none    => (openInLoc, false)
    let emitLoc := if hasCustom then outLoc else openInLoc
    let avail0 := clampNonneg (fmin t.remDt tickDt)
    let span0 := if t.isContinuous then fmin t.effSpan avail0 else 0
    let restEdges := coreExitEdges cg v .rest
    let restAl := allocateEdges restEdges t.amount
    let restRej := (.node v :: t.zeroRejected).eraseDups
    let restRef := fmax t.refScale t.amount
    let rt := routeAllocated adp w1b m0 emitLoc t.isContinuous fsk avail0 restAl.1 vr.run.intBufs ts (t.zeroHops + 1) restRef restRej (if t.isContinuous then some span0 else none) false
    let restPKey : Option UnhandledKey := if t.isContinuous then some (.restSpill v.val fsk) else none
    let spillDt := if t.isContinuous then span0 else avail0
    let eu := emitUnhandled adp rt.1 (cid + 1) vr.run.unhandledChs m0 spillDt restAl.2 emitLoc restPKey vr.run.sourceTag
    let wClose := adp.outChannelClose eu.1
      { channelId := cid, measureId := m0, conceptId := conceptId
      , reason := .byWorld, params := params
      , inLocus := openInLoc, outLocus := emitLoc, sourceTag := vr.run.sourceTag }
    let closedCh : OutChState nM nC nCV Locus :=
      { channelId := cid, nodeId := v, measureId := m0, conceptId := conceptId
      , params := params, flowKind := fk, bandwidth := bEff, q := 0, refScale := t.refScale
      , inLocus := openInLoc, outLocus := outLoc, hasCustomOutLocus := hasCustom
      , streamKey := if t.isContinuous then some t.streamKey else none
      , flowStreamKey := fsk
      , fedThisTick := true, steppedThisTick := false, closed := true
      , availDt := avail0, activeSpan := span0, arrivals := []
      , zeroHops := t.zeroHops, zeroRejected := [] }
    let rClose : RunState nM nC nCV Locus :=
      { vr.run with nextChannelId := eu.2.1
                  , unhandledChs := eu.2.2
                  , transientOrigins := if t.isContinuous then vr.run.transientOrigins
                      else recordTransientRange vr.run.transientOrigins (cid + 1) eu.2.1 v.val
                  , intBufs := rt.2.1
                  , outChannels := vr.run.outChannels ++ [closedCh]
                  , pendingTokens := rt.2.2
                  , ledger := ledgerUnhandled vr.run.ledger m0 restAl.2 }
    let newCh : OutChState nM nC nCV Locus :=
      { channelId := cid, nodeId := v, measureId := m0, conceptId := conceptId
      , params := params, flowKind := fk, bandwidth := bEff, q := t.amount, refScale := t.refScale
      , inLocus := openInLoc, outLocus := outLoc, hasCustomOutLocus := hasCustom
      , streamKey := if t.isContinuous then some t.streamKey else none
      , flowStreamKey := fsk
      , fedThisTick := true, steppedThisTick := false, closed := false
      , availDt := avail0, activeSpan := span0
      , arrivals := recordArrival t.locus t.amount avail0 span0 []
      , zeroHops := t.zeroHops, zeroRejected := t.zeroRejected }
    let rOpen : RunState nM nC nCV Locus :=
      { vr.run with nextChannelId := cid + 1, outChannels := vr.run.outChannels ++ [newCh], pendingTokens := ts }
    change RunInv cg (if reply.shouldClose then (wClose, rClose) else (w1b, rOpen)).2
    cases reply.shouldClose with
    | true =>
      change RunInv cg rClose
      have hHeld : ∀ m : Fin nM, physicalHeld cg rClose m =
          if m = m0 then physicalHeld cg vr.run m - restAl.2 else physicalHeld cg vr.run m := by
        intro m
        have halloc := allocateEdges_sum restEdges t.amount
        have hroute := routeAllocated_sum adp w1b m0 emitLoc t.isContinuous fsk avail0 restAl.1 vr.run.intBufs ts m (t.zeroHops + 1) restRef restRej (if t.isContinuous then some span0 else none) false
        have hout0 : sumOutBufs (vr.run.outChannels ++ [closedCh]) m = sumOutBufs vr.run.outChannels m := by
          rw [sumOutBufs_append, sumOutBufs_cons]
          have hnil : sumOutBufs ([] : List (OutChState nM nC nCV Locus)) m = 0 := rfl
          rw [hnil, Rat.add_zero]
          have hq0 : closedCh.q = 0 := rfl
          rw [hq0]; split <;> exact Rat.add_zero _
        dsimp only [m0] at halloc hroute ⊢
        simp only [rClose, physicalHeld, h, sumTokens_cons, hout0, rt, m0]
        rw [r_rearr4 _ (sumIntBufs _ m) (sumOutBufs vr.run.outChannels m) (sumTokens _ m), hroute]
        by_cases hm : m = t.measureId
        · subst hm; simp only [↓reduceIte]
          rw [r_rearr4 (sumNodesAcc cg vr.run.nodeAcc _) (sumIntBufs vr.run.intBufs _) (sumOutBufs vr.run.outChannels _) (t.amount + sumTokens ts _)]
          have hA_eq : restAl.1.foldl (fun acc p => acc + p.2) 0 = t.amount + -restAl.2 := by
            have := congrArg (fun z => z - restAl.2) halloc
            rw [r_add_sub_cancel] at this; rw [this, r_sub_eq_add_neg]
          rw [hA_eq, r_sub_eq_add_neg]
          have hfin : ∀ (NO I S : Rat), NO + (I + S + (t.amount + -restAl.2)) = NO + (I + (t.amount + S)) + -restAl.2 :=
            fun NO I S => by
              rw [← Rat.add_assoc (I + S) t.amount (-restAl.2), ← Rat.add_assoc NO]
              congr 1; rw [Rat.add_assoc I S t.amount, Rat.add_comm S t.amount]
          exact hfin _ _ _
        · have hne : t.measureId ≠ m := fun he => hm he.symm
          simp only [hm, hne, ↓reduceIte, Rat.zero_add, Rat.add_zero]
          exact (r_rearr4 _ _ _ _).symm
      have hal_nn := allocateEdges_nonneg restEdges ht0
      have hrt_nn := routeAllocated_nonneg adp w1b m0 emitLoc t.isContinuous fsk avail0 restAl.1 hal_nn.1
        vr.run.intBufs vr.inv.2.1.2.1 ts hts0 (t.zeroHops + 1) restRef restRej (if t.isContinuous then some span0 else none) false
      have hO' : ∀ c ∈ rClose.outChannels, (0 : Rat) ≤ c.q := by
        intro c hc; rw [List.mem_append, List.mem_singleton] at hc
        cases hc with
        | inl h1 => exact vr.inv.2.1.2.2.1 c h1
        | inr h2 => rw [h2]; exact Rat.le_refl
      have hIds1 : IdsValid (cid + 1) (vr.run.inChannels.map InChState.channelId ++ (vr.run.outChannels ++ [closedCh]).map OutChState.channelId ++ vr.run.unhandledChs.map UnhandledChState.channelId) := by
        rw [List.map_append]; exact idsValid_snoc_mid vr.inv.2.2.2
      refine ⟨ledgerUnhandled_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg rClose) vr.inv.1 m0 restAl.2 hHeld,
              ⟨vr.inv.2.1.1, hrt_nn.1, hO', hrt_nn.2,
               ledgerUnhandled_nonneg vr.run.ledger vr.inv.2.1.2.2.2.2.1 m0 hal_nn.2,
               emitUnhandled_preserves_unhandledNonneg adp rt.1 (cid + 1) vr.run.unhandledChs vr.inv.2.1.2.2.2.2.2 m0 spillDt restAl.2 emitLoc restPKey vr.run.sourceTag⟩,
              ?_, ?_⟩
      · intro c hc hcl'
        rw [List.mem_append, List.mem_singleton] at hc
        cases hc with
        | inl h1 => exact vr.inv.2.2.1 c h1 hcl'
        | inr h2 => rw [h2]
      · unfold ChannelIdInv allRunChannelIds; dsimp only [rClose]
        exact emitUnhandled_idsValid adp rt.1 (cid + 1) _ _ vr.run.unhandledChs m0 spillDt restAl.2 emitLoc restPKey vr.run.sourceTag hIds1
    | false =>
      change RunInv cg rOpen
      have hHeld : ∀ m : Fin nM, physicalHeld cg rOpen m = physicalHeld cg vr.run m := by
        intro m
        simp only [rOpen, physicalHeld, h, sumTokens_cons, sumOutBufs_append, sumOutBufs_cons, newCh, m0]
        change sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m +
               (sumOutBufs vr.run.outChannels m + ((if t.measureId = m then t.amount else 0) + 0)) +
               sumTokens ts m =
               sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m +
               sumOutBufs vr.run.outChannels m + ((if t.measureId = m then t.amount else 0) + sumTokens ts m)
        rw [Rat.add_zero,
            ← Rat.add_assoc (sumNodesAcc cg vr.run.nodeAcc m + sumIntBufs vr.run.intBufs m) (sumOutBufs vr.run.outChannels m),
            Rat.add_assoc]
      have hO' : ∀ c ∈ rOpen.outChannels, (0 : Rat) ≤ c.q := by
        intro c hc; rw [List.mem_append, List.mem_singleton] at hc
        cases hc with
        | inl h1 => exact vr.inv.2.1.2.2.1 c h1
        | inr h2 => rw [h2]; exact ht0
      refine ⟨ledgerPureMove_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg rOpen) vr.inv.1 hHeld,
              ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, hO', hts0, vr.inv.2.1.2.2.2.2⟩, ?_, ?_⟩
      · intro c hc hcl'
        rw [List.mem_append, List.mem_singleton] at hc
        cases hc with
        | inl h1 => exact vr.inv.2.2.1 c h1 hcl'
        | inr h2 => rw [h2] at hcl'; cases hcl'
      · unfold ChannelIdInv allRunChannelIds; dsimp only [rOpen, newCh]
        rw [List.map_append]; exact idsValid_snoc_mid vr.inv.2.2.2

/-- A blocked stream returns to its persistent REST sink without opening a concept channel. -/
def vrDropBlockedOutHead {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : vr.run.pendingTokens = t :: ts) (tickDt : Rat) : VerifiedRun cg W Locus :=
  let avail0 := clampNonneg (fmin t.remDt tickDt)
  let sinkDt := t.terminalDt avail0
  let pKey := if t.isContinuous then some (.restSpill t.targetNode.val t.streamKey) else none
  vrDropHeadUnhandled adp vr t ts h sinkDt pKey

/-- Primitive 7: Feed head token into an `OutCh` on `.worldOut` node `v`. -/
def vrFeedHeadToOutCh {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts)
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat)
    (tickDt : Rat) : VerifiedRun cg W Locus :=
  match h : vr.run.pendingTokens with
  | [] => False.elim (by rcases htok with ⟨t, ts, heq⟩; rw [h] at heq; cases heq)
  | t :: ts =>
    if t.blockedAt t.targetNode then vrDropBlockedOutHead adp vr t ts h tickDt
    else
      let wr := vrFeedHeadToOutChWorldRun adp vr t ts conceptId params topoB tickDt
      { world := wr.1
      , run := wr.2
      , inv := vrFeedHeadToOutChWorldRun_inv adp vr t ts h conceptId params topoB tickDt }

def routeMatchList {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (originChId : ChannelId)
    (m0 : Fin nM) (isCont : Bool) (sk : StreamKey) (remDt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (slotIdx : Nat := 0) (nextZeroHops : Nat := 0) (refScale : Rat := 0) (spanDt : Option Rat := none)
    (visits : List (ZeroVisit nCV Locus) := []) :
    W × List (IntBuf nM nCV Locus) × List (Token nM nCV Locus) × List (Locus × Rat) × Rat :=
  match items with
  | [] => (w, bufs, toks, [], 0)
  | (rep, mu) :: rest =>
    let al := allocateEdges matchEdges mu
    let slotSk := StreamKey.matchSlot originChId sk slotIdx
    let rt := routeAllocated adp w m0 rep.hitLocus isCont slotSk remDt al.1 bufs [] nextZeroHops refScale visits spanDt visits.isEmpty
    let rm := routeMatchList adp rt.1 originChId m0 isCont sk remDt matchEdges rest rt.2.1 toks (slotIdx + 1) nextZeroHops refScale spanDt visits
    (rm.1, rm.2.1, rt.2.2 ++ rm.2.2.1, (rep.hitLocus, al.2) :: rm.2.2.2.1, al.2 + rm.2.2.2.2)

theorem routeMatchList_sum {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (originChId : ChannelId)
    (m0 : Fin nM) (isCont : Bool) (sk : StreamKey) (remDt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat))
    (bufs : List (IntBuf nM nCV Locus)) (toks : List (Token nM nCV Locus))
    (m : Fin nM) (slotIdx : Nat := 0) (nextZeroHops : Nat := 0) (refScale : Rat := 0) (spanDt : Option Rat := none)
    (visits : List (ZeroVisit nCV Locus) := []) :
    let res := routeMatchList adp w originChId m0 isCont sk remDt matchEdges items bufs toks slotIdx nextZeroHops refScale spanDt visits
    sumIntBufs res.2.1 m + sumTokens res.2.2.1 m + (if m0 = m then res.2.2.2.2 else 0) =
    sumIntBufs bufs m + sumTokens toks m + (if m0 = m then sumList (items.map (·.2)) else 0) := by
  induction items generalizing w bufs toks slotIdx with
  | nil => simp only [routeMatchList, List.map_nil, sumList]; rfl
  | cons item rest ih =>
    rcases item with ⟨rep, mu⟩
    simp only [routeMatchList, List.map_cons, sumList, sumTokens_append]
    have halloc := allocateEdges_sum matchEdges mu
    have hroute := routeAllocated_sum adp w m0 rep.hitLocus isCont (.matchSlot originChId sk slotIdx) remDt (allocateEdges matchEdges mu).1 bufs [] m nextZeroHops refScale visits spanDt visits.isEmpty
    have hnil : sumTokens ([] : List (Token nM nCV Locus)) m = 0 := rfl
    rw [hnil, Rat.add_zero] at hroute
    have hih := ih (routeAllocated adp w m0 rep.hitLocus isCont (.matchSlot originChId sk slotIdx) remDt (allocateEdges matchEdges mu).1 bufs [] nextZeroHops refScale visits spanDt visits.isEmpty).1
                   (routeAllocated adp w m0 rep.hitLocus isCont (.matchSlot originChId sk slotIdx) remDt (allocateEdges matchEdges mu).1 bufs [] nextZeroHops refScale visits spanDt visits.isEmpty).2.1
                   toks (slotIdx + 1)
    dsimp only at halloc hroute hih
    let rt := routeAllocated adp w m0 rep.hitLocus isCont (.matchSlot originChId sk slotIdx) remDt (allocateEdges matchEdges mu).1 bufs [] nextZeroHops refScale visits spanDt visits.isEmpty
    let R := routeMatchList adp rt.1 originChId m0 isCont sk remDt matchEdges rest rt.2.1 toks (slotIdx + 1) nextZeroHops refScale spanDt visits
    by_cases hm : m0 = m
    · subst hm
      simp only [↓reduceIte] at hroute hih ⊢
      change sumIntBufs R.2.1 m0 + (sumTokens rt.2.2 m0 + sumTokens R.2.2.1 m0) + ((allocateEdges matchEdges mu).2 + R.2.2.2.2) =
             sumIntBufs bufs m0 + sumTokens toks m0 + (mu + sumList (rest.map (·.2)))
      have hrearr :
          sumIntBufs R.2.1 m0 + (sumTokens rt.2.2 m0 + sumTokens R.2.2.1 m0) + ((allocateEdges matchEdges mu).2 + R.2.2.2.2) =
          (sumIntBufs R.2.1 m0 + sumTokens R.2.2.1 m0 + R.2.2.2.2) + (sumTokens rt.2.2 m0 + (allocateEdges matchEdges mu).2) := by
        rw [Rat.add_comm (sumTokens rt.2.2 m0) (sumTokens R.2.2.1 m0),
            ← Rat.add_assoc (sumIntBufs R.2.1 m0) (sumTokens R.2.2.1 m0),
            Rat.add_comm (allocateEdges matchEdges mu).2 R.2.2.2.2,
            ← Rat.add_assoc, Rat.add_assoc (sumIntBufs R.2.1 m0 + sumTokens R.2.2.1 m0),
            Rat.add_comm (sumTokens rt.2.2 m0) R.2.2.2.2,
            ← Rat.add_assoc (sumIntBufs R.2.1 m0 + sumTokens R.2.2.1 m0),
            Rat.add_assoc]
      rw [hrearr, hih]
      have hfin : ∀ (B1 T S1 Tr U : Rat),
          (B1 + T + S1) + (Tr + U) = (B1 + Tr + U) + T + S1 := fun B1 T S1 Tr U => by
        rw [Rat.add_assoc (B1 + T) S1 (Tr + U), Rat.add_comm S1 (Tr + U),
            ← Rat.add_assoc (B1 + T) (Tr + U) S1,
            Rat.add_assoc B1 T (Tr + U), Rat.add_comm T (Tr + U),
            ← Rat.add_assoc B1 (Tr + U) T, ← Rat.add_assoc B1 Tr U]
      rw [hfin, hroute, Rat.add_assoc (sumIntBufs bufs m0), halloc]
      rw [Rat.add_assoc (sumIntBufs bufs m0) mu (sumTokens toks m0),
          Rat.add_comm mu (sumTokens toks m0),
          ← Rat.add_assoc (sumIntBufs bufs m0) (sumTokens toks m0) mu,
          Rat.add_assoc (sumIntBufs bufs m0 + sumTokens toks m0) mu]
    · simp only [hm, ↓reduceIte, Rat.add_zero] at hroute hih ⊢
      change sumIntBufs R.2.1 m + (sumTokens rt.2.2 m + sumTokens R.2.2.1 m) = sumIntBufs bufs m + sumTokens toks m
      rw [Rat.add_comm (sumTokens rt.2.2 m) (sumTokens R.2.2.1 m),
          ← Rat.add_assoc (sumIntBufs R.2.1 m) (sumTokens R.2.2.1 m),
          hih, Rat.add_assoc (sumIntBufs rt.2.1 m), Rat.add_comm (sumTokens toks m) (sumTokens rt.2.2 m),
          ← Rat.add_assoc (sumIntBufs rt.2.1 m) (sumTokens rt.2.2 m), hroute]

theorem routeMatchList_nonneg {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (originChId : ChannelId)
    (m0 : Fin nM) (isCont : Bool) (sk : StreamKey) (remDt : Rat) (matchEdges : List (CoreEdge nCV))
    (items : List (MatchReport Locus × Rat)) (hit0 : ∀ p ∈ items, (0 : Rat) ≤ p.2)
    (bufs : List (IntBuf nM nCV Locus)) (hb0 : ∀ b ∈ bufs, (0 : Rat) ≤ b.q)
    (toks : List (Token nM nCV Locus)) (ht0 : ∀ t ∈ toks, (0 : Rat) ≤ t.amount)
    (slotIdx : Nat := 0) (nextZeroHops : Nat := 0) (refScale : Rat := 0) (spanDt : Option Rat := none)
    (visits : List (ZeroVisit nCV Locus) := []) :
    let res := routeMatchList adp w originChId m0 isCont sk remDt matchEdges items bufs toks slotIdx nextZeroHops refScale spanDt visits
    (∀ b ∈ res.2.1, (0 : Rat) ≤ b.q) ∧ (∀ t ∈ res.2.2.1, (0 : Rat) ≤ t.amount) ∧ (0 : Rat) ≤ res.2.2.2.2 := by
  induction items generalizing w bufs toks slotIdx with
  | nil => exact ⟨hb0, ht0, Rat.le_refl⟩
  | cons item rest ih =>
    rcases item with ⟨rep, mu⟩
    have hmu0 : (0 : Rat) ≤ mu := hit0 (rep, mu) (List.Mem.head _)
    have hal := allocateEdges_nonneg matchEdges hmu0
    let rt := routeAllocated adp w m0 rep.hitLocus isCont (.matchSlot originChId sk slotIdx) remDt (allocateEdges matchEdges mu).1 bufs [] nextZeroHops refScale visits spanDt visits.isEmpty
    have hrt := routeAllocated_nonneg adp w m0 rep.hitLocus isCont (.matchSlot originChId sk slotIdx) remDt (allocateEdges matchEdges mu).1 hal.1
      bufs hb0 [] (fun _ h => by cases h) nextZeroHops refScale visits spanDt visits.isEmpty
    have hih := ih rt.1 (fun q hq => hit0 q (List.Mem.tail _ hq)) rt.2.1 hrt.1 toks ht0 (slotIdx + 1)
    refine ⟨hih.1, ?_, r_add_nonneg hal.2 hih.2.2⟩
    intro t ht
    simp only [routeMatchList] at ht
    rw [List.mem_append] at ht
    cases ht with
    | inl h1 => exact hrt.2 t h1
    | inr h2 => exact hih.2.1 t h2

private theorem zip_snd_of_length_eq {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length → (xs.zip ys).map (·.2) = ys
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.zip_cons_cons, List.map_cons, zip_snd_of_length_eq xs ys h]

private theorem normalizeGains_length (gs : List Rat) :
    (normalizeGains gs).length = gs.length := by
  unfold normalizeGains; dsimp only; split <;> simp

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
  (allocateEdges es dq).1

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
  have hsum := allocateEdges_sum es dq
  have hW0 : (0 : Rat) ≤ cleanWeightSum es := cleanWeightSum_nonneg es
  unfold fclamp
  rw [fmax_eq_right (α := Rat) hW0]
  unfold allocateFlow cleanWeightSum
  unfold allocateEdges at hsum ⊢
  dsimp only at hsum ⊢
  by_cases hW : (es.map (fun e => (e, clampNonneg e.weight))).foldl (fun acc p => acc + p.2) 0 ≤ 1
  · simp only [hW, ↓reduceIte] at hsum ⊢
    rw [fmin_eq_right (α := Rat) hW]
    grind
  · simp only [hW, ↓reduceIte] at hsum ⊢
    rw [fmin_eq_left (α := Rat) (Rat.le_of_lt (Rat.not_le.mp hW))]
    grind

theorem allocateFlow_nonneg {nCV : Nat} (es : List (CoreEdge nCV)) {dq : Rat} (hdq : (0 : Rat) ≤ dq) :
    ∀ p ∈ allocateFlow es dq, (0 : Rat) ≤ p.2 :=
  (allocateEdges_nonneg es hdq).1

def hasReadyLifNode {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) : Bool :=
  (List.finRange nCV).any (fun v =>
    match cg.nodes v with
    | .lif _ theta _ => decide (theta > 0 ∧ r.nodeAcc v ≥ theta)
    | _ => false)

def indexFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: indexFrom (i + 1) xs

def isInstantPulseCh {nM nC nCV : Nat} {Locus : Type} (ch : OutChState nM nC nCV Locus) : Bool :=
  ch.flowKind == .pulse && decide (ch.bandwidth = .infinite)

def vrCallOutStep {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (w : W)
    (isPulse : Bool) (cid : ChannelId) (m0 : Fin nM) (cId : Fin nC) (params : List Rat)
    (dt budget : Rat) (inLoc outLoc : Locus) (srcTag : Nat) :
    W × OutStepReply Locus :=
  let stRes :=
    if isPulse then
      adp.outChannelPulse w
        { channelId := cid, measureId := m0, conceptId := some cId
        , params := params, budget := budget
        , inLocus := inLoc, outLocus := outLoc, sourceTag := srcTag }
    else
      adp.outChannelStream w
        { channelId := cid, measureId := m0, conceptId := some cId
        , params := params, dTau := dt, budget := budget
        , inLocus := inLoc, outLocus := outLoc, sourceTag := srcTag }
  let stepRep := stRes.2
  let c' := fclamp stepRep.consumed 0 budget
  let w1b :=
    if decide (stepRep.consumed < 0) || decide (stepRep.consumed > budget) then
      adp.onDiagnostic stRes.1 { code := .consumedClamped, channelId := cid
                               , reported := stepRep.consumed, clamped := c'
                               , sourceTag := srcTag }
    else stRes.1
  let matchHasNeg := stepRep.matchList.any (fun r => decide (r.gain < 0))
  let matchPosSum := sumList (stepRep.matchList.map (fun r => clampNonneg r.gain))
  let w1 :=
    if matchHasNeg || decide (matchPosSum > 1) then
      adp.onDiagnostic w1b { code := .matchGainClamped, channelId := cid
                           , reported := matchPosSum, clamped := fclamp matchPosSum 0 1
                           , sourceTag := srcTag }
    else w1b
  (w1, stepRep)

@[inline] def letIn {α β : Type} (x : α) (f : α → β) : β := f x

theorem pred_letIn_snd {W R α : Type} (P : R → Prop) (x : α) (f : α → W × R)
    (h : ∀ a, a = x → P (f a).2) : P (letIn x f).2 :=
  h x rfl

/-- Pure pre-callback bandwidth-sliced geometry for `vrSettleOutChWorldRun` (zero Adapter calls). -/
structure SettleOutPre (nCV : Nat) where
  dt         : Rat
  flowEdges  : List (CoreEdge nCV)
  matchEdges : List (CoreEdge nCV)
  restEdges  : List (CoreEdge nCV)
  wFlow      : Rat
  isPulse    : Bool
  dq         : Rat
  budget     : Rat

/-- Remaining per-tick bandwidth slice for an `OUT(concept)` channel:
    for infinite bandwidth returns `q`; for finite bandwidth `b` caps discharge at
    `max(0, b * max(0, dTau) - max(0, alreadyDischarged))`. -/
def sliceQtyRemaining (q dTau : Rat) (bw : Bandwidth Rat) (alreadyDischarged : Rat) : Rat :=
  match bw with
  | .infinite => q
  | .finite b =>
    let cap := clampNonneg (b * clampNonneg dTau - clampNonneg alreadyDischarged)
    fmin q cap

theorem sliceQtyRemaining_bounds {q dTau d : Rat} (bw : Bandwidth Rat) (hq : (0 : Rat) ≤ q) :
    (0 : Rat) ≤ sliceQtyRemaining q dTau bw d ∧
    sliceQtyRemaining q dTau bw d ≤ q ∧
    (∀ b : Rat, bw = .finite b →
      sliceQtyRemaining q dTau bw d ≤ clampNonneg (b * clampNonneg dTau - clampNonneg d)) := by
  cases bw with
  | infinite => exact ⟨hq, Rat.le_refl, fun _ h => by cases h⟩
  | finite b =>
    dsimp only [sliceQtyRemaining]
    refine ⟨le_fmin (α := Rat) hq (clampNonneg_nonneg _), fmin_le_left (α := Rat) q _, fun b' hb => ?_⟩
    injection hb with h; subst h
    exact fmin_le_right (α := Rat) q _

/-- Readiness predicate for Stage-2 scheduling of `OUT(concept)` channels:
    an open, unheld, positive-buffer channel is ready if it has infinite bandwidth, has not yet
    discharged this tick (`dischargedThisTick = 0`, preserving `B_eff = 0` sealed-hold and
    `dt = 0` single visits), or retains strictly positive per-tick finite bandwidth capacity. -/
def outChReadyForStage2 {nM nC nCV : Nat} {Locus : Type}
    (c : OutChState nM nC nCV Locus) : Bool :=
  !c.closed && !c.steppedThisTick && decide (c.q > 0) &&
  match clampBandwidth c.bandwidth with
  | .infinite => true
  | .finite b =>
    decide (c.dischargedThisTick = 0) ||
    decide (b * clampNonneg c.availDt > c.dischargedThisTick)

def mkSettleOutPre {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (ch : OutChState nM nC nCV Locus)
    (dTau : Rat) : SettleOutPre nCV :=
  let dt := clampNonneg dTau
  let flowEdges := coreExitEdges cg ch.nodeId .flow
  let wFlow : Rat := fclamp (cleanWeightSum flowEdges) 0 1
  let isPulse := isInstantPulseCh ch
  let dq := sliceQtyRemaining ch.q dt (clampBandwidth ch.bandwidth) ch.dischargedThisTick
  let budget := (1 - wFlow) * dq
  { dt, flowEdges
  , matchEdges := coreExitEdges cg ch.nodeId .match_
  , restEdges := coreExitEdges cg ch.nodeId .rest
  , wFlow, isPulse, dq, budget }

/-- Pure post-callback settlement plan for `vrSettleOutChWorldRun` (zero Adapter calls). -/
structure SettleOutPost (nM nC nCV : Nat) (Locus : Type) where
  outLoc1      : Locus
  hasCustom1   : Bool
  emitLoc      : Locus
  rawGains     : List Rat
  dq'          : Rat
  consumed     : Rat
  out          : ChannelStepOut Rat
  closing      : Bool
  closeReason  : CloseReason
  isDelayed    : Bool
  flowCont     : Bool
  matchCont    : Bool
  exitSpan     : Rat
  exitRemDt    : Rat
  spillDt      : Rat
  exitZeroHops : Nat
  outRef       : Rat
  matchPairs   : List (MatchReport Locus × Rat)
  visits       : List (ZeroVisit nCV Locus)
  exitZeroRej  : List (ZeroVisit nCV Locus)
  flowAllocs   : List (CoreEdge nCV × Rat)
  restAllocs   : List (CoreEdge nCV × Rat)
  restRem      : Rat
  chNext       : OutChState nM nC nCV Locus

def mkSettleOutPost {nM nC nCV : Nat} {Locus : Type} [DecidableEq Locus]
    (ch : OutChState nM nC nCV Locus) (p : SettleOutPre nCV)
    (stepRep : OutStepReply Locus) : SettleOutPost nM nC nCV Locus :=
  let (outLoc1, hasCustom1) := match stepRep.newOutLocus with
    | some ol => (ol, true)
    | none    => (ch.outLocus, ch.hasCustomOutLocus)
  let emitLoc := if hasCustom1 then outLoc1 else ch.inLocus
  let rawGains := stepRep.matchList.map (·.gain)
  let closing := p.isPulse || stepRep.shouldClose
  let closeReason : CloseReason := if p.isPulse then .depleted else .byWorld
  let cv := sanitizedControlVolumeStep ch.q p.wFlow p.dq stepRep.consumed rawGains closing
  let out := cv.1
  let dq' := cv.2.1
  let consumed := cv.2.2
  let qAfter := ch.q - dq'
  let isDelayed := !p.isPulse && decide (p.dt > 0) && decide (dq' > 0) && (decide (qAfter > 0) || !ch.fedThisTick)
  let flowCont := !p.isPulse && (ch.flowKind == .continuous || decide (p.dt > 0))
  let matchCont := !p.isPulse && ((!closing) || (decide (qAfter = 0) && ch.flowKind == .continuous))
  let exitSpan := if ch.streamKey.isSome && decide (ch.activeSpan > 0) then fmin ch.activeSpan p.dt else p.dt
  let exitRemDt : Rat := if closing && isDelayed then 0 else p.dt
  let spillDt : Rat := if matchCont then exitSpan else exitRemDt
  let exitZeroHops : Nat := if isDelayed then 0 else ch.zeroHops + 1
  let outRef : Rat := if isDelayed then dq' else fmax ch.refScale ch.q
  let matchPairs := stepRep.matchList.zip out.mu_matches
  let hasPosMatch : Bool := matchPairs.any (fun mp => decide (mp.2 > 0))
  let visits := if !isDelayed && decide (consumed = 0) then
      (.matchVisit ch.nodeId ch.inLocus :: .matchVisit ch.nodeId ch.effOutLocus :: .matchVisit ch.nodeId emitLoc :: ch.zeroRejected).eraseDups
    else []
  let exitZeroRej : List (ZeroVisit nCV Locus) :=
    if isDelayed then []
    else if decide (consumed = 0) then
      if hasPosMatch then visits else (.node ch.nodeId :: ch.zeroRejected).eraseDups
    else []
  let restAl := allocateEdges p.restEdges out.mu_rest
  { outLoc1, hasCustom1, emitLoc, rawGains, dq', consumed, out, closing, closeReason
  , isDelayed, flowCont, matchCont, exitSpan, exitRemDt, spillDt
  , exitZeroHops, outRef, matchPairs, visits, exitZeroRej
  , flowAllocs := allocateFlow p.flowEdges dq'
  , restAllocs := restAl.1, restRem := restAl.2
  , chNext := { ch with q := out.q_next, outLocus := outLoc1, hasCustomOutLocus := hasCustom1
                      , closed := closing, arrivals := []
                      , steppedThisTick := !closing && decide (out.q_next > 0)
                      , dischargedThisTick := ch.dischargedThisTick + dq'
                      , zeroRejected := if closing || decide (out.q_next = 0) then [] else ch.zeroRejected } }

/-- Pure computational body of `vrSettleOutChAt` (separated from `.inv` for fast kernel evaluation). -/
def vrSettleOutChWorldRun {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (pre : List (OutChState nM nC nCV Locus)) (ch : OutChState nM nC nCV Locus) (suf : List (OutChState nM nC nCV Locus))
    (dTau : Rat) :
    W × RunState nM nC nCV Locus :=
  let v := ch.nodeId
  let m0 := ch.measureId
  let sk := ch.flowStreamKey
  let p := mkSettleOutPre cg ch dTau
  letIn (vrCallOutStep adp vr.world p.isPulse ch.channelId m0 ch.conceptId ch.params p.dt p.budget ch.inLocus ch.effOutLocus vr.run.sourceTag) fun outCall =>
  let q := mkSettleOutPost ch p outCall.2
  letIn (routeAllocated adp outCall.1 m0 q.emitLoc q.flowCont sk p.dt q.flowAllocs vr.run.intBufs vr.run.pendingTokens q.exitZeroHops q.outRef q.exitZeroRej (if q.flowCont then some q.exitSpan else none) q.exitZeroRej.isEmpty) fun rt1 =>
  letIn (routeMatchList adp rt1.1 ch.channelId m0 q.matchCont sk q.exitRemDt p.matchEdges q.matchPairs rt1.2.1 rt1.2.2 0 q.exitZeroHops q.outRef (if q.matchCont then some q.exitSpan else none) q.visits) fun rm2 =>
  letIn (routeAllocated adp rm2.1 m0 q.emitLoc q.matchCont sk q.exitRemDt q.restAllocs rm2.2.1 rm2.2.2.1 q.exitZeroHops q.outRef q.exitZeroRej (if q.matchCont then some q.exitSpan else none) q.exitZeroRej.isEmpty) fun rt3 =>
  letIn ((indexFrom 0 rm2.2.2.2.1).foldl (fun (acc : W × ChannelId × List (UnhandledChState nM Locus)) ip =>
      let mpk := if q.matchCont then some (.matchSpill v.val ip.1 sk) else none
      emitUnhandled adp acc.1 acc.2.1 acc.2.2 m0 q.spillDt ip.2.2 ip.2.1 mpk vr.run.sourceTag)
      (rt3.1, vr.run.nextChannelId, vr.run.unhandledChs)) fun eu2 =>
  let restPKey := if q.matchCont then some (.restSpill v.val sk) else none
  letIn (emitUnhandled adp eu2.1 eu2.2.1 eu2.2.2 m0 q.spillDt q.restRem q.emitLoc restPKey vr.run.sourceTag) fun eu3 =>
  let w5 :=
    if q.closing then
      adp.outChannelClose eu3.1
        { channelId := ch.channelId, measureId := m0
        , conceptId := ch.conceptId, reason := q.closeReason, params := ch.params
        , inLocus := ch.inLocus, outLocus := q.emitLoc, sourceTag := vr.run.sourceTag }
    else eu3.1
  let r' : RunState nM nC nCV Locus :=
    { vr.run with nextChannelId := eu3.2.1
                , unhandledChs := eu3.2.2
                , transientOrigins := if q.matchCont then vr.run.transientOrigins
                    else recordTransientRange vr.run.transientOrigins vr.run.nextChannelId eu3.2.1 v.val
                , intBufs := rt3.2.1
                , outChannels := pre ++ (q.chNext :: suf)
                , pendingTokens := rt3.2.2
                , ledger := ledgerWorldSettle vr.run.ledger m0 q.consumed (rm2.2.2.2.2 + q.restRem) }
  (w5, r')

private theorem vrSettleOutChWorldRun_inv {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (targetChId : ChannelId)
    (pre : List (OutChState nM nC nCV Locus)) (ch : OutChState nM nC nCV Locus) (suf : List (OutChState nM nC nCV Locus))
    (hsp : splitActiveOutCh targetChId vr.run.outChannels = some (pre, ch, suf))
    (dTau : Rat) :
    RunInv cg (vrSettleOutChWorldRun adp vr pre ch suf dTau).2 := by
        unfold vrSettleOutChWorldRun
        dsimp only
        apply pred_letIn_snd (RunInv cg); intro outCall _
        apply pred_letIn_snd (RunInv cg); intro rt1 hrt1
        apply pred_letIn_snd (RunInv cg); intro rm2 hrm2
        apply pred_letIn_snd (RunInv cg); intro rt3 hrt3
        apply pred_letIn_snd (RunInv cg); intro eu2 heu2
        apply pred_letIn_snd (RunInv cg); intro eu3 heu3
        let v := ch.nodeId
        let m0 := ch.measureId
        let Q := ch.q
        let sk := ch.flowStreamKey
        let p := mkSettleOutPre cg ch dTau
        let q := mkSettleOutPost ch p outCall.2
        let keptRot : Rat := q.flowAllocs.foldl (fun a x => a + x.2) 0 +
                             (sumList q.out.mu_matches - rm2.2.2.2.2) +
                             q.restAllocs.foldl (fun a x => a + x.2) 0
        let kept := keptRot + q.out.q_next
        let unh := rm2.2.2.2.2 + q.restRem
        let r' : RunState nM nC nCV Locus :=
          { vr.run with nextChannelId := eu3.2.1
                      , unhandledChs := eu3.2.2
                      , transientOrigins := if q.matchCont then vr.run.transientOrigins
                          else recordTransientRange vr.run.transientOrigins vr.run.nextChannelId eu3.2.1 v.val
                      , intBufs := rt3.2.1
                      , outChannels := pre ++ (q.chNext :: suf)
                      , pendingTokens := rt3.2.2
                      , ledger := ledgerWorldSettle vr.run.ledger m0 q.consumed unh }
        change RunInv cg r'
        have hcs_eq := splitActiveOutCh_eq targetChId vr.run.outChannels pre suf ch hsp
        have hch_mem : ch ∈ vr.run.outChannels := by
          rw [hcs_eq, List.mem_append]; exact Or.inr (List.Mem.head _)
        have hQ0 : (0 : Rat) ≤ Q := vr.inv.2.1.2.2.1 ch hch_mem
        have hcv := controlVolume_adversarial_safety Q p.wFlow p.dq outCall.2.consumed q.rawGains q.closing hQ0
        have hWf : (0 : Rat) ≤ p.wFlow ∧ p.wFlow ≤ 1 :=
          r_fclamp_bounds (show (0 : Rat) ≤ 1 by decide +kernel)
        have hWf_idem : fclamp p.wFlow 0 1 = p.wFlow :=
          fclamp_eq_self (α := Rat) hWf.1 hWf.2
        have hflow_sum : q.flowAllocs.foldl (fun a x => a + x.2) 0 + (0 : Rat) = q.out.mu_flow := by
          rw [Rat.add_zero]
          change (allocateFlow p.flowEdges q.dq').foldl (fun a x => a + x.2) 0 =
                 fclamp p.wFlow 0 1 * q.dq'
          rw [allocateFlow_sum, hWf_idem]; rfl
        have hrest_sum := allocateEdges_sum p.restEdges q.out.mu_rest
        dsimp only at hrest_sum
        have hcons : (((q.out.mu_flow + q.consumed) + sumList q.out.mu_matches) + q.out.mu_rest) + q.out.q_next = Q :=
          hcv.2.2.2.2.2.2.2.2.2.1
        have hQ_eq : (q.consumed + kept) + unh = Q := by
          have hunh0 : unh = (0 : Rat) + rm2.2.2.2.2 + q.restRem := by dsimp only [unh]; rw [Rat.zero_add]
          rw [hunh0]
          change (q.consumed + (((q.flowAllocs.foldl (fun a x => a + x.2) 0 + (sumList q.out.mu_matches - rm2.2.2.2.2)) +
                 q.restAllocs.foldl (fun a x => a + x.2) 0) + q.out.q_next)) + (((0 : Rat) + rm2.2.2.2.2) + q.restRem) = Q
          rw [r_settle_lhs, hflow_sum, r_sub_add_cancel]
          change (((q.out.mu_flow + q.consumed) + sumList q.out.mu_matches) +
                 ((allocateEdges p.restEdges q.out.mu_rest).1.foldl (fun a x => a + x.2) 0 + (allocateEdges p.restEdges q.out.mu_rest).2)) +
                 q.out.q_next = Q
          rw [hrest_sum]
          exact hcons
        have hHeld : ∀ m : Fin nM, physicalHeld cg r' m =
            if m = m0 then (physicalHeld cg vr.run m - Q) + kept else physicalHeld cg vr.run m := by
          intro m
          have hrout1 := routeAllocated_sum adp outCall.1 m0 q.emitLoc q.flowCont sk p.dt q.flowAllocs vr.run.intBufs vr.run.pendingTokens m q.exitZeroHops q.outRef q.exitZeroRej (if q.flowCont then some q.exitSpan else none) q.exitZeroRej.isEmpty
          have hrout2 := routeMatchList_sum adp rt1.1 ch.channelId m0 q.matchCont sk q.exitRemDt p.matchEdges q.matchPairs rt1.2.1 rt1.2.2 m 0 q.exitZeroHops q.outRef (if q.matchCont then some q.exitSpan else none) q.visits
          have hrout3 := routeAllocated_sum adp rm2.1 m0 q.emitLoc q.matchCont sk q.exitRemDt q.restAllocs rm2.2.1 rm2.2.2.1 m q.exitZeroHops q.outRef q.exitZeroRej (if q.matchCont then some q.exitSpan else none) q.exitZeroRej.isEmpty
          rw [← hrt1] at hrout1
          rw [← hrm2] at hrout2
          rw [← hrt3] at hrout3
          dsimp only [m0] at hrout1 hrout2 hrout3
          have hzip : q.matchPairs.map (·.2) = q.out.mu_matches := by
            apply zip_snd_of_length_eq
            dsimp only [q, mkSettleOutPost, sanitizedControlVolumeStep, controlVolumeStep]
            rw [List.length_map, normalizeGains_length, List.length_map]
          rw [hzip] at hrout2
          simp only [r', physicalHeld, hcs_eq, sumOutBufs_append, sumOutBufs_cons, m0]
          rw [r_rearr4 _ (sumIntBufs rt3.2.1 m) _ (sumTokens rt3.2.2 m)]
          have hchM : q.chNext.measureId = ch.measureId := rfl
          have hchQ : q.chNext.q = q.out.q_next := rfl
          by_cases hm : m = ch.measureId
          · subst hm
            simp only [hchM, hchQ, ↓reduceIte] at hrout1 hrout2 hrout3 ⊢
            rw [r_rearr4 (sumNodesAcc cg vr.run.nodeAcc _) (sumIntBufs vr.run.intBufs _)
                         (sumOutBufs pre _ + (ch.q + sumOutBufs suf _)) (sumTokens vr.run.pendingTokens _)]
            have h2' : sumIntBufs rm2.2.1 ch.measureId + sumTokens rm2.2.2.1 ch.measureId =
                       sumIntBufs rt1.2.1 ch.measureId + sumTokens rt1.2.2 ch.measureId + (sumList q.out.mu_matches - rm2.2.2.2.2) := by
              have := congrArg (fun z => z - rm2.2.2.2.2) hrout2
              rw [r_add_sub_cancel] at this
              exact this.trans (by rw [r_sub_eq_add_neg, Rat.add_assoc, ← r_sub_eq_add_neg])
            have hbuf3 : sumIntBufs rt3.2.1 ch.measureId + sumTokens rt3.2.2 ch.measureId =
                         sumIntBufs vr.run.intBufs ch.measureId + sumTokens vr.run.pendingTokens ch.measureId + keptRot := by
              rw [hrout3, h2', hrout1]; dsimp only [keptRot]
              rw [Rat.add_assoc, Rat.add_assoc]; congr 1; exact (Rat.add_assoc _ _ _).symm
            rw [hbuf3]; dsimp only [Q, kept]
            have hfin : ∀ N P S B qn chQ kr : Rat,
                N + (P + (qn + S)) + (B + kr) = ((N + (P + (chQ + S)) + B) - chQ) + (kr + qn) :=
              fun N P S B qn chQ kr => by grind
            exact hfin _ _ _ _ _ _ _
          · have hne : ch.measureId ≠ m := fun he => hm he.symm
            simp only [hchM, hm, hne, ↓reduceIte, Rat.zero_add, Rat.add_zero] at hrout1 hrout2 hrout3 ⊢
            rw [r_rearr4 (sumNodesAcc cg vr.run.nodeAcc m) (sumIntBufs vr.run.intBufs m)
                         (sumOutBufs pre m + sumOutBufs suf m) (sumTokens vr.run.pendingTokens m)]
            rw [hrout3, hrout2, hrout1]
        have hfl_nn := allocateFlow_nonneg p.flowEdges hcv.1
        have hrt1_nn := routeAllocated_nonneg adp outCall.1 m0 q.emitLoc q.flowCont sk p.dt q.flowAllocs hfl_nn
          vr.run.intBufs vr.inv.2.1.2.1 vr.run.pendingTokens vr.inv.2.1.2.2.2.1 q.exitZeroHops q.outRef q.exitZeroRej (if q.flowCont then some q.exitSpan else none) q.exitZeroRej.isEmpty
        rw [← hrt1] at hrt1_nn
        have hmp_nn : ∀ mp ∈ q.matchPairs, (0 : Rat) ≤ mp.2 :=
          fun mp hmp => hcv.2.2.2.2.2.2.1 mp.2 (zip_snd_mem _ _ hmp)
        have hrm2_nn := routeMatchList_nonneg adp rt1.1 ch.channelId m0 q.matchCont sk q.exitRemDt p.matchEdges q.matchPairs hmp_nn
          rt1.2.1 hrt1_nn.1 rt1.2.2 hrt1_nn.2 0 q.exitZeroHops q.outRef (if q.matchCont then some q.exitSpan else none) q.visits
        rw [← hrm2] at hrm2_nn
        have hrest_nn := allocateEdges_nonneg p.restEdges hcv.2.2.2.2.2.2.2.1
        have hrt3_nn := routeAllocated_nonneg adp rm2.1 m0 q.emitLoc q.matchCont sk q.exitRemDt q.restAllocs hrest_nn.1
          rm2.2.1 hrm2_nn.1 rm2.2.2.1 hrm2_nn.2.1 q.exitZeroHops q.outRef q.exitZeroRej (if q.matchCont then some q.exitSpan else none) q.exitZeroRej.isEmpty
        rw [← hrt3] at hrt3_nn
        have hO' : ∀ c ∈ r'.outChannels, (0 : Rat) ≤ c.q := by
          intro c hc
          rw [List.mem_append, List.mem_cons] at hc
          cases hc with
          | inl hpre =>
            exact vr.inv.2.1.2.2.1 c (by rw [hcs_eq, List.mem_append]; exact Or.inl hpre)
          | inr hcs2 =>
            cases hcs2 with
            | inl hch' => rw [hch']; exact hcv.2.2.2.2.2.2.2.2.1
            | inr hsuf =>
              exact vr.inv.2.1.2.2.1 c (by rw [hcs_eq, List.mem_append]; exact Or.inr (List.Mem.tail _ hsuf))
        have hunh0 : (0 : Rat) ≤ unh := r_add_nonneg hrm2_nn.2.2 hrest_nn.2
        have hunh_nn : UnhandledNonneg r' := by
          dsimp only [r', UnhandledNonneg]
          rw [heu3, heu2]
          apply emitUnhandled_preserves_unhandledNonneg
          exact foldl_preserves
            (fun (a : W × ChannelId × List (UnhandledChState nM Locus)) => ∀ u ∈ a.2.2, (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt)
            (fun a ip =>
              let mpk := if q.matchCont then some (.matchSpill v.val ip.1 sk) else none
              emitUnhandled adp a.1 a.2.1 a.2.2 m0 q.spillDt ip.2.2 ip.2.1 mpk vr.run.sourceTag)
            (fun a ip ha => emitUnhandled_preserves_unhandledNonneg adp a.1 a.2.1 a.2.2 ha m0 q.spillDt ip.2.2 ip.2.1 _ vr.run.sourceTag)
            (indexFrom 0 rm2.2.2.2.1) (rt3.1, vr.run.nextChannelId, vr.run.unhandledChs) vr.inv.2.1.2.2.2.2.2
        refine ⟨ledgerWorldSettle_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 m0 Q q.consumed kept unh hQ_eq hHeld,
                ⟨vr.inv.2.1.1, hrt3_nn.1, hO', hrt3_nn.2,
                 ledgerWorldSettle_nonneg vr.run.ledger vr.inv.2.1.2.2.2.2.1 m0 hcv.2.2.2.2.1 hunh0, hunh_nn⟩,
                ?_, ?_⟩
        · intro c hc hcl
          rw [List.mem_append, List.mem_cons] at hc
          cases hc with
          | inl hpre =>
            exact vr.inv.2.2.1 c (by rw [hcs_eq, List.mem_append]; exact Or.inl hpre) hcl
          | inr hcs2 =>
            cases hcs2 with
            | inl hch' =>
              rw [hch'] at hcl ⊢
              exact hcv.2.2.2.2.2.2.2.2.2.2.2 hcl
            | inr hsuf =>
              exact vr.inv.2.2.1 c (by rw [hcs_eq, List.mem_append]; exact Or.inr (List.Mem.tail _ hsuf)) hcl
        · have hout_map : (pre ++ (q.chNext :: suf)).map OutChState.channelId = vr.run.outChannels.map OutChState.channelId := by
            rw [hcs_eq, List.map_append, List.map_append]; rfl
          unfold ChannelIdInv allRunChannelIds
          dsimp only [r']
          rw [hout_map, heu3, heu2]
          have hfold : ∀ (items : List (Nat × (Locus × Rat))) (acc : W × ChannelId × List (UnhandledChState nM Locus)),
              IdsValid acc.2.1 (vr.run.inChannels.map InChState.channelId ++ vr.run.outChannels.map OutChState.channelId ++ acc.2.2.map UnhandledChState.channelId) →
              let eu := items.foldl (fun a ip =>
                let mpk := if q.matchCont then some (.matchSpill v.val ip.1 sk) else none
                emitUnhandled adp a.1 a.2.1 a.2.2 m0 q.spillDt ip.2.2 ip.2.1 mpk vr.run.sourceTag) acc
              IdsValid eu.2.1 (vr.run.inChannels.map InChState.channelId ++ vr.run.outChannels.map OutChState.channelId ++ eu.2.2.map UnhandledChState.channelId) := by
            intro items; induction items with
            | nil => intro _ ha; exact ha
            | cons it qs ih =>
              intro acc ha; simp only [List.foldl_cons]
              exact ih _ (emitUnhandled_idsValid adp acc.1 acc.2.1 _ _ acc.2.2 m0 q.spillDt it.2.2 it.2.1 _ vr.run.sourceTag ha)
          exact emitUnhandled_idsValid adp _ _ _ _ _ _ _ _ _ _ _
            (hfold (indexFrom 0 rm2.2.2.2.1) (rt3.1, vr.run.nextChannelId, vr.run.unhandledChs) vr.inv.2.2.2)

def vrSettleOutChAt {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (targetChId : ChannelId) (dTau : Rat) : VerifiedRun cg W Locus :=
  match hsp : splitActiveOutCh targetChId vr.run.outChannels with
  | none => vr
  | some (pre, ch, suf) =>
    let wr := vrSettleOutChWorldRun adp vr pre ch suf dTau
    { world := wr.1
    , run := wr.2
    , inv := vrSettleOutChWorldRun_inv adp vr targetChId pre ch suf hsp dTau }

/-! ## High-Level Core Runtime API (`createRunCore`, `stepRunCore`, `cancelRunCore`) -/

/-- Zero-callback Run creation: opens zero boundary channels during creation;
    entry `IN` channels open in canonical order on the first `stepRunCore` call. -/
def createRunCore {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (w0 : W) (initLocus : Locus) (sourceTag : Nat := 0) (runId : Nat := 1) :
    VerifiedRun cg W Locus :=
  let r0 : RunState nM nC nCV Locus :=
    { runId := runId
    , status := .active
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
      have hHeld0 : ∀ m : Fin nM, physicalHeld cg r0 m = (0 : Rat) := by
        intro m
        simp only [r0, physicalHeld, sumIntBufs, sumOutBufs, sumTokens]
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
      refine ⟨fun m => by rw [hHeld0 m]; exact zeroLedger_balanced, ?_, ?_, ?_⟩
      · dsimp only [RunNonneg, r0]
        refine ⟨fun _ => ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro _ h; cases h
        · intro _ h; cases h
        · intro _ h; cases h
        · intro _; exact ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
        · intro _ h; cases h
      · intro _ h; cases h
      · exact ⟨Nat.le_refl 1, (fun _ h => by cases h), List.Pairwise.nil⟩ }

/-- Step function for opening one automatic `IN` channel entry in canonical order. -/
def openAutoInStep {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (srcTag : Nat) (initLoc : Locus) (entryCount : Nat)
    (acc : W × List (InChState nM nCV Locus) × ChannelId) (p : InEntryDef nM nCV) :
    W × List (InChState nM nCV Locus) × ChannelId :=
  let cid := acc.2.2
  let entryIdx := acc.2.1.length
  let openInfo : InChannelOpenInfo nM Locus :=
    { channelId := cid, measureId := p.measure
    , entryIndex := entryIdx, entryCount := entryCount
    , topologyBandwidth := p.topoB, inLocus := initLoc, sourceTag := srcTag }
  let (w1, rep) := adp.inChannelOpen acc.1 openInfo
  let bEff := clampBandwidth rep.bandwidth
  let w1b := match rep.bandwidth with
    | .infinite => w1
    | .finite b =>
      if b < 0 then
        adp.onDiagnostic w1 { code := .bandwidthClamped, channelId := cid, reported := b, clamped := 0, sourceTag := srcTag }
      else w1
  let (outLoc, hasCustom) := match rep.newOutLocus with
    | some ol => (ol, true)
    | none    => (initLoc, false)
  let emitLoc := if hasCustom then outLoc else initLoc
  let w2 :=
    if rep.shouldClose then
      adp.inChannelClose w1b
        { channelId := cid, measureId := p.measure, reason := .byWorld
        , inLocus := initLoc, outLocus := emitLoc, sourceTag := srcTag }
    else w1b
  let ch : InChState nM nCV Locus :=
    { channelId := cid, targetNode := p.targetNode, measureId := p.measure
    , topoB := p.topoB, bandwidth := bEff, inLocus := initLoc, outLocus := outLoc
    , hasCustomOutLocus := hasCustom, closed := rep.shouldClose }
  (w2, acc.2.1 ++ [ch], cid + 1)

/-- Open all auto-`IN` entries once on the first `stepRunCore` call in canonical order. -/
def vrEnsureInEntriesOpened {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  if vr.run.inEntriesOpened then vr
  else
    let openStep := openAutoInStep adp vr.run.sourceTag vr.run.initLocus cg.inEntries.length
    let res := cg.inEntries.foldl openStep (vr.world, [], vr.run.nextChannelId)
    { world := res.1
    , run := { vr.run with inEntriesOpened := true, nextChannelId := res.2.2, inChannels := res.2.1 }
    , inv := by
        refine ⟨vr.inv.1, vr.inv.2.1, vr.inv.2.2.1, ?_⟩
        have h0 : IdsValid vr.run.nextChannelId
            (([] : List (InChState nM nCV Locus)).map InChState.channelId ++
             vr.run.outChannels.map OutChState.channelId ++
             vr.run.unhandledChs.map UnhandledChState.channelId) := by
          have hc := vr.inv.2.2.2
          refine ⟨hc.1, ?_, ?_⟩
          · intro cid0 hm
            simp only [List.map_nil, List.nil_append] at hm
            have hm0 : cid0 ∈ allRunChannelIds vr.run := by
              unfold allRunChannelIds; rw [List.append_assoc]; exact List.mem_append_right _ hm
            exact hc.2.1 cid0 hm0
          · simp only [List.map_nil, List.nil_append]
            have hnd := hc.2.2
            unfold allRunChannelIds at hnd
            rw [List.append_assoc] at hnd
            exact nodup_drop_prefix _ _ hnd
        have hf : ∀ (l : List (InEntryDef nM nCV)) (acc : W × List (InChState nM nCV Locus) × ChannelId),
            IdsValid acc.2.2 (acc.2.1.map InChState.channelId ++ vr.run.outChannels.map OutChState.channelId ++ vr.run.unhandledChs.map UnhandledChState.channelId) →
            let r1 := l.foldl openStep acc
            IdsValid r1.2.2 (r1.2.1.map InChState.channelId ++ vr.run.outChannels.map OutChState.channelId ++ vr.run.unhandledChs.map UnhandledChState.channelId) := by
          intro l; induction l with
          | nil => intro _ ha; exact ha
          | cons p ps ih =>
            intro acc ha; simp only [List.foldl_cons]
            apply ih; dsimp only [openStep, openAutoInStep]
            rw [List.map_append]; exact idsValid_snoc_front ha
        exact hf cg.inEntries (vr.world, [], vr.run.nextChannelId) h0 }

/-- Stage 1 single-channel helper: step one open `IN` channel regardless of `dt` (including `dt = 0`).
    `IN` channels are strictly continuous: `budget = 0` when `dt = 0`, else `B_eff * dt`;
    `supply` is clamped to `[0, budget]` with `SUPPLIED_CLAMPED`, and positive supply always emits a
    continuous token (`isContinuous = true`). -/
def stepInChOne {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (dt : Rat) (cur : VerifiedRun cg W Locus) (cid : ChannelId) :
    VerifiedRun cg W Locus :=
  match cur.run.inChannels.find? (fun c => c.channelId = cid ∧ !c.closed) with
  | none => cur
  | some ch =>
    let dtPos := clampNonneg dt
    let budget : Bandwidth Rat :=
      if dtPos ≤ 0 then .finite 0
      else match clampBandwidth ch.bandwidth with
        | .infinite => .infinite
        | .finite b => .finite (b * dtPos)
    let (wRaw, rep) := adp.inChannelStep cur.world
      { channelId := ch.channelId, measureId := ch.measureId
      , dTau := dtPos, budget := budget
      , inLocus := ch.inLocus, outLocus := ch.effOutLocus
      , sourceTag := cur.run.sourceTag }
    let (supplied, w1) := match budget with
      | .infinite =>
        let s := clampNonneg rep.supply
        let w' := if rep.supply < 0 then
            adp.onDiagnostic wRaw
              { code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := 0, sourceTag := cur.run.sourceTag }
          else wRaw
        (s, w')
      | .finite cap =>
        let s := fclamp rep.supply 0 cap
        let w' := if decide (rep.supply < 0) || decide (rep.supply > cap) then
            adp.onDiagnostic wRaw
              { code := .suppliedClamped, channelId := ch.channelId, reported := rep.supply, clamped := s, sourceTag := cur.run.sourceTag }
          else wRaw
        (s, w')
    let (outLoc1, hasCustom1) := match rep.newOutLocus with
      | some ol => (ol, true)
      | none    => (ch.outLocus, ch.hasCustomOutLocus)
    let emitLoc := if hasCustom1 then outLoc1 else ch.inLocus
    let isClosing := rep.shouldClose
    let w2 :=
      if isClosing then
        adp.inChannelClose w1
          { channelId := ch.channelId, measureId := ch.measureId
          , reason := .byWorld, inLocus := ch.inLocus, outLocus := emitLoc
          , sourceTag := cur.run.sourceTag }
      else w1
    let r2 : RunState nM nC nCV Locus :=
      { cur.run with inChannels := cur.run.inChannels.map (fun c =>
          if c.channelId = cid then
            { c with outLocus := outLoc1, hasCustomOutLocus := hasCustom1, closed := isClosing }
          else c) }
    let cur2 : VerifiedRun cg W Locus :=
      { world := w2
      , run := r2
      , inv := ⟨cur.inv.1, cur.inv.2.1, cur.inv.2.2.1,
                channelIdInv_of_same_ids cur.run r2 rfl
                  (by dsimp only [r2]; rw [List.map_map]; apply List.map_congr_left; intro c _; dsimp only [Function.comp]; split <;> rfl)
                  rfl rfl cur.inv.2.2.2⟩ }
    if hsup : supplied > 0 then
      vrInflow cur2 ch.targetNode ch.measureId supplied emitLoc true (.inCh ch.channelId) dtPos (Rat.le_of_lt hsup)
    else cur2

/-- Stage 1: Step all open `IN` channels (including at `dTau = 0`), clamping negative `supply` to `0`. -/
def vrStepInChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dTau : Rat) :
    VerifiedRun cg W Locus :=
  let dt := clampNonneg dTau
  let chIds := vr.run.inChannels.filterMap (fun c => if !c.closed then some c.channelId else none)
  chIds.foldl (stepInChOne adp dt) vr

/-- Per-node reachable live-upstream predicate. -/
def upstreamLiveFor {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (v : Fin nCV) : Bool :=
  (r.inChannels.any (fun c => !c.closed && coreReach cg c.targetNode v)) ||
  (r.intBufs.any (fun b => decide (b.q > 0) && coreReach cg b.targetNode v)) ||
  (r.pendingTokens.any (fun t => coreReach cg t.targetNode v)) ||
  (r.outChannels.any (fun c => !c.closed && decide (c.q > 0) &&
    (cg.edges.any (fun ce => decide (ce.fromNode = c.nodeId ∧ 0 < ce.weight) && coreReach cg ce.toNode v)))) ||
  ((List.finRange nCV).any (fun u => decide (u ≠ v) &&
    (match cg.nodes u with
     | .lif _ theta _ => decide (theta > 0 ∧ r.nodeAcc u ≥ theta)
     | _ => false) && coreReach cg u v))

def vrSetNodeDecayedDt {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (nd : Fin nCV → Rat) : VerifiedRun cg W Locus :=
  { world := vr.world
  , run := { vr.run with nodeDecayedDt := nd }
  , inv := vr.inv }

/-- One visit in the final decay pass, including a possible zero-duration dust flush. -/
def decayVisit {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (dTau : Rat) (useRemaining : Bool)
    (cur : VerifiedRun cg W Locus) (v : Fin nCV) : VerifiedRun cg W Locus :=
  let qEps := clampNonneg cfg.quantumEpsilon
  let effDt : Rat := if useRemaining then clampNonneg (dTau - cur.run.nodeDecayedDt v) else dTau
  if effDt ≤ 0 then
    match cg.nodes v with
    | .lif _ theta gamma =>
      let a := cur.run.nodeAcc v
      if gamma > 0 ∧ a > 0 ∧ a < theta ∧ !upstreamLiveFor cg cur.run v ∧
          qEps > 0 ∧ a < qEps * theta then vrLeakNode adp cur v a 0 true
      else cur
    | _ => cur
  else
    match cg.nodes v with
    | .lif _ theta gamma =>
      let curA := cur.run.nodeAcc v
      if gamma > 0 ∧ curA > 0 ∧ curA < theta then
        let (alpha, _) := cfg.decayModel.eval gamma effDt
        let a' := fclamp alpha 0 1
        let rawDelta := (1 - a') * curA
        let rem := curA - rawDelta
        let upLive := upstreamLiveFor cg cur.run v
        let delta := if !upLive ∧ qEps > 0 ∧ rem < qEps * theta then curA else rawDelta
        let cur1 := vrLeakNode adp cur v delta effDt true
        vrSetNodeDecayedDt cur1 (fun u => if u = v then dTau else cur1.run.nodeDecayedDt u)
      else cur
    | _ => cur

def vrDecayAllNodes {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (vr : VerifiedRun cg W Locus)
    (dTau : Rat) (useRemaining : Bool := false) : VerifiedRun cg W Locus :=
  if dTau ≤ 0 then vr
  else
    (List.finRange nCV).foldl (decayVisit adp cfg dTau useRemaining) vr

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

theorem vrDecaySingleLifNode_pendingTokens {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (v : Fin nCV) (theta gamma tau tickDt : Rat) :
    (vrDecaySingleLifNode adp cfg vr v theta gamma tau tickDt).run.pendingTokens =
      vr.run.pendingTokens := by
  unfold vrDecaySingleLifNode; dsimp only
  split
  · rfl
  · split
    · unfold vrLeakNode vrSetNodeDecayedDt; dsimp only; split <;> rfl
    · rfl

def Token.tailSpan {nM nCV : Nat} {Locus : Type} (t : Token nM nCV Locus) (remDt2 : Rat) : Rat :=
  if t.isContinuous then clampNonneg (t.effSpan - (t.remDt - remDt2)) else 0

def splitHeadTokenFirst {nM nCV : Nat} {Locus : Type}
    (t : Token nM nCV Locus) (amt1Raw tau0 : Rat) : Token nM nCV Locus :=
  let amt1 := fclamp amt1Raw 0 t.amount
  let frac1 : Rat := if t.amount > 0 then amt1 / t.amount else 0
  { t with amount := amt1, refScale := frac1 * t.refScale
         , lociWeights := t.lociWeights.map (fun p => (p.1, frac1 * p.2)), remDt := tau0, spanDt := if t.isContinuous then tau0 else 0 }

def splitHeadTokenTail {nM nCV : Nat} {Locus : Type}
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) (amt1Raw remDt2 : Rat) :
    List (Token nM nCV Locus) :=
  let amt1 := fclamp amt1Raw 0 t.amount
  let amt2 := t.amount - amt1
  let frac2 : Rat := if t.amount > 0 then amt2 / t.amount else 0
  let t2 : Token nM nCV Locus :=
    { t with amount := amt2, refScale := frac2 * t.refScale
           , lociWeights := t.lociWeights.map (fun p => (p.1, frac2 * p.2)), remDt := remDt2, spanDt := t.tailSpan remDt2 }
  if amt2 = 0 then ts else t2 :: ts

def vrSplitHeadToken {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (amt1Raw tau0 remDt2 : Rat)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts) : VerifiedRun cg W Locus :=
  match h : vr.run.pendingTokens with
  | [] => False.elim (by rcases htok with ⟨t, ts, heq⟩; rw [h] at heq; cases heq)
  | t :: ts =>
    have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
    have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
      fun x hx => vr.inv.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
    let amt1 := fclamp amt1Raw 0 t.amount
    let amt2 := t.amount - amt1
    let t1 := splitHeadTokenFirst t amt1Raw tau0
    let toks' : List (Token nM nCV Locus) := t1 :: splitHeadTokenTail t ts amt1Raw remDt2
    let r' : RunState nM nC nCV Locus := { vr.run with pendingTokens := toks' }
    { world := vr.world
    , run := r'
    , inv := by
        have hb1 := r_fclamp_bounds (x := amt1Raw) ht0
        have ha2 : (0 : Rat) ≤ amt2 := r_sub_nonneg hb1.2
        have hadd12 : amt1 + amt2 = t.amount := by
          dsimp only [amt2]; rw [Rat.add_comm amt1, r_sub_add_cancel]
        have hHeld : ∀ m : Fin nM, physicalHeld cg r' m = physicalHeld cg vr.run m := by
          intro m
          simp only [r', physicalHeld, h, sumTokens_cons]
          congr 1
          dsimp only [toks', t1, splitHeadTokenFirst, splitHeadTokenTail]
          rw [sumTokens_cons]
          change (if t.measureId = m then amt1 else 0) +
                 sumTokens (if amt2 = 0 then ts else
                   { targetNode := t.targetNode, measureId := t.measureId, amount := amt2
                   , refScale := (if t.amount > 0 then amt2 / t.amount else 0) * t.refScale
                   , locus := t.locus
                   , lociWeights := t.lociWeights.map (fun p => (p.1, (if t.amount > 0 then amt2 / t.amount else 0) * p.2))
                   , isContinuous := t.isContinuous, streamKey := t.streamKey
                   , remDt := remDt2, spanDt := t.tailSpan remDt2, zeroHops := t.zeroHops, zeroRejected := t.zeroRejected, cleanCredit := t.cleanCredit } :: ts) m =
                 (if t.measureId = m then t.amount else 0) + sumTokens ts m
          by_cases hz2 : amt2 = 0
          · have heq1 : amt1 = t.amount := by rw [← hadd12, hz2, Rat.add_zero]
            simp only [hz2, ↓reduceIte, heq1]
          · simp only [hz2, ↓reduceIte, sumTokens_cons]
            by_cases hm : t.measureId = m
            · simp only [hm, ↓reduceIte]; rw [← Rat.add_assoc amt1 amt2, hadd12]
            · simp only [hm, ↓reduceIte, Rat.zero_add]
        have hT' : ∀ x ∈ r'.pendingTokens, (0 : Rat) ≤ x.amount := by
          intro x hx; dsimp only [r', toks', t1, splitHeadTokenFirst, splitHeadTokenTail] at hx
          change x ∈ ({ t with amount := amt1, refScale := (if t.amount > 0 then amt1 / t.amount else 0) * t.refScale
                             , lociWeights := t.lociWeights.map (fun p => (p.1, (if t.amount > 0 then amt1 / t.amount else 0) * p.2))
                             , remDt := tau0, spanDt := if t.isContinuous then tau0 else 0 } ::
                      if amt2 = 0 then ts else
                        { t with amount := amt2, refScale := (if t.amount > 0 then amt2 / t.amount else 0) * t.refScale
                               , lociWeights := t.lociWeights.map (fun p => (p.1, (if t.amount > 0 then amt2 / t.amount else 0) * p.2))
                               , remDt := remDt2, spanDt := t.tailSpan remDt2 } :: ts) at hx
          by_cases hz2 : amt2 = 0
          · simp only [hz2, ↓reduceIte] at hx
            cases hx with | head => exact hb1.1 | tail _ hm => exact hts0 x hm
          · simp only [hz2, ↓reduceIte] at hx
            cases hx with
            | head => exact hb1.1
            | tail _ h2 =>
              cases h2 with | head => exact ha2 | tail _ hm => exact hts0 x hm
        exact ⟨ledgerPureMove_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 hHeld,
               ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, hT', vr.inv.2.1.2.2.2.2⟩,
               vr.inv.2.2.1, vr.inv.2.2.2⟩ }

theorem vrSplitHeadToken_pendingTokens {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} (vr : VerifiedRun cg W Locus) (amt1Raw tau0 remDt2 : Rat)
    (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : vr.run.pendingTokens = t :: ts) :
    (vrSplitHeadToken vr amt1Raw tau0 remDt2 ⟨t, ts, h⟩).run.pendingTokens =
      splitHeadTokenFirst t amt1Raw tau0 :: splitHeadTokenTail t ts amt1Raw remDt2 := by
  unfold vrSplitHeadToken
  split
  · rename_i hnil; rw [h] at hnil; cases hnil
  · rename_i t' ts' heq
    have hEq : t' = t ∧ ts' = ts := by rw [h] at heq; cases heq; exact ⟨rfl, rfl⟩
    rcases hEq with ⟨rfl, rfl⟩; rfl

/-- 32-step rational bisection for `StepMode.exactSubstep` `.lif` threshold crossing `τ₀ ∈ [0, dTau]`. -/
def bisectLifCrossing (decay : DecayModel) (availDecay : Rat)
    (theta gamma a0 amt dTau : Rat) : Rat :=
  if dTau ≤ 0 ∨ amt ≤ 0 then 0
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

/-! ### Two-Phase Cascade Helpers (`vrPromotePassThrough` + `vrCoalesceWithHead`) -/

def isPassThroughToken {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (t : Token nM nCV Locus) : Bool :=
  decide (t.measureId ≠ (cg.nodes t.targetNode).measure) ||
  match cg.nodes t.targetNode with
  | .router _ => true
  | _ => false

def extractFirst {α : Type} (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | x :: xs =>
    if p x then some (x, xs)
    else (extractFirst p xs).map (fun q => (q.1, x :: q.2))

private theorem extractFirst_sum {nM nCV : Nat} {Locus : Type}
    (p : Token nM nCV Locus → Bool) (ts : List (Token nM nCV Locus))
    (hit : Token nM nCV Locus) (rest : List (Token nM nCV Locus))
    (h : extractFirst p ts = some (hit, rest)) (m : Fin nM) :
    sumTokens (hit :: rest) m = sumTokens ts m := by
  induction ts generalizing hit rest with
  | nil => cases h
  | cons x xs ih =>
    unfold extractFirst at h
    split at h
    · cases h; rfl
    · cases hex : extractFirst p xs with
      | none => rw [hex] at h; cases h
      | some q =>
        rw [hex] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hih := ih q.1 q.2 hex
        simp only [sumTokens_cons] at hih ⊢
        rw [← Rat.add_assoc, Rat.add_comm (if q.1.measureId = m then q.1.amount else 0),
            Rat.add_assoc, hih]

private theorem extractFirst_mem {α : Type} (p : α → Bool) (xs : List α)
    (hit : α) (rest : List α) (h : extractFirst p xs = some (hit, rest)) :
    ∀ y ∈ (hit :: rest), y ∈ xs := by
  induction xs generalizing hit rest with
  | nil => cases h
  | cons x xs ih =>
    unfold extractFirst at h
    split at h
    · cases h; intro y hy; exact hy
    · cases hex : extractFirst p xs with
      | none => rw [hex] at h; cases h
      | some q =>
        rw [hex] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro y hy
        cases hy with
        | head => exact List.Mem.tail _ (ih q.1 q.2 hex q.1 (List.Mem.head _))
        | tail _ h2 =>
          cases h2 with
          | head => exact List.Mem.head _
          | tail _ h3 => exact List.Mem.tail _ (ih q.1 q.2 hex y (List.Mem.tail _ h3))

def vrPromoteByPred {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
    (pred : Token nM nCV Locus → Bool) (vr : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  match hex : extractFirst pred vr.run.pendingTokens with
  | none => vr
  | some (hit, rest) =>
    let r' : RunState nM nC nCV Locus := { vr.run with pendingTokens := hit :: rest }
    { world := vr.world
    , run := r'
    , inv := by
        have hHeld : ∀ m : Fin nM, physicalHeld cg r' m = physicalHeld cg vr.run m := by
          intro m; simp only [r', physicalHeld, extractFirst_sum _ _ hit rest hex m]
        have hT' : ∀ y ∈ r'.pendingTokens, (0 : Rat) ≤ y.amount :=
          fun y hy => vr.inv.2.1.2.2.2.1 y (extractFirst_mem _ _ hit rest hex y hy)
        exact ⟨ledgerPureMove_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 hHeld,
               ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, hT', vr.inv.2.1.2.2.2.2⟩,
               vr.inv.2.2.1, vr.inv.2.2.2⟩ }

def vrPromotePassThrough {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
    (vr : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  vrPromoteByPred cg (isPassThroughToken cg) vr

/-- True when an upstream pending world action or unstepped Stage-2 buffer can reach LIF node `v` (including
    same-SCC ready pipes) and can still deliver concurrently during the current tick (`EXACT_SUBSTEP`
    simultaneous-inflow rule). -/
def hasUpstreamReadyStage2 {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus)
    (steppedEdges : List Nat) (dt : Rat) (v : Fin nCV) : Bool :=
  (r.intBufs.any (fun b =>
    decide (dt > 0) && !(steppedEdges.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) &&
    coreReach cg b.targetNode v)) ||
  (r.outChannels.any (fun c =>
    outChReadyForStage2 c &&
    coreReach cg c.nodeId v)) ||
  (r.pendingTokens.any (fun t =>
    (match cg.nodes t.targetNode with | .worldOut _ _ _ _ => true | _ => false) &&
    coreReach cg t.targetNode v))

def isDeferredExactLifToken {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus)
    (steppedEdges : List Nat) (dt : Rat) (t : Token nM nCV Locus) : Bool :=
  if t.measureId ≠ (cg.nodes t.targetNode).measure then false
  else match cg.nodes t.targetNode with
    | .lif _ _ _ => hasUpstreamReadyStage2 cg r steppedEdges dt t.targetNode
    | _ => false

def canCoalesceToken {nM nC nCV : Nat} {Locus : Type} [DecidableEq Locus]
    (cg : CoreGraph nM nC nCV) (t t2 : Token nM nCV Locus) : Bool :=
  match cg.nodes t.targetNode with
  | .lif _ _ _ =>
    decide (t2.targetNode = t.targetNode ∧ t2.measureId = t.measureId ∧
            t2.isContinuous = t.isContinuous ∧ t2.remDt = t.remDt ∧ t2.spanDt = t.spanDt ∧
            t2.cleanCredit = t.cleanCredit ∧ t2.zeroRejected.isEmpty = t.zeroRejected.isEmpty)
  | .worldOut _ _ _ _ =>
    t.isContinuous && t2.isContinuous &&
    decide (t2.targetNode = t.targetNode ∧ t2.measureId = t.measureId ∧ t2.streamKey = t.streamKey ∧
            t2.remDt = t.remDt ∧ t2.spanDt = t.spanDt ∧
            t2.cleanCredit = t.cleanCredit ∧ t2.zeroRejected.isEmpty = t.zeroRejected.isEmpty ∧
            t2.blockedAt t2.targetNode = t.blockedAt t.targetNode ∧
            decide (t2.zeroHops ≥ nCV) = decide (t.zeroHops ≥ nCV))
  | .router _ => false

private theorem canCoalesceToken_measure {nM nC nCV : Nat} {Locus : Type} [DecidableEq Locus]
    (cg : CoreGraph nM nC nCV) (t t2 : Token nM nCV Locus)
    (h : canCoalesceToken cg t t2 = true) : t2.measureId = t.measureId := by
  unfold canCoalesceToken at h
  cases hnd : cg.nodes t.targetNode with
  | router _ => rw [hnd] at h; cases h
  | lif _ _ _ =>
    rw [hnd] at h; simp only [decide_eq_true_eq] at h; exact h.2.1
  | worldOut _ _ _ _ =>
    rw [hnd] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2.2.1

def splitCoalesce {nM nCV : Nat} {Locus : Type}
    (pred : Token nM nCV Locus → Bool) :
    List (Token nM nCV Locus) → List (Token nM nCV Locus) × List (Token nM nCV Locus)
  | [] => ([], [])
  | x :: xs =>
    let p := splitCoalesce pred xs
    if pred x then (x :: p.1, p.2) else (p.1, x :: p.2)

private theorem splitCoalesce_sum {nM nCV : Nat} {Locus : Type}
    (pred : Token nM nCV Locus → Bool) (xs : List (Token nM nCV Locus)) (m : Fin nM) :
    sumTokens (splitCoalesce pred xs).1 m + sumTokens (splitCoalesce pred xs).2 m = sumTokens xs m := by
  induction xs with
  | nil => simp [splitCoalesce, sumTokens, Rat.add_zero]
  | cons x xs ih =>
    simp only [splitCoalesce]
    by_cases hp : pred x = true
    · simp only [hp, ↓reduceIte, sumTokens_cons, Rat.add_assoc, ih]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, sumTokens_cons]
      rw [← Rat.add_assoc, Rat.add_comm (sumTokens (splitCoalesce pred xs).1 m), Rat.add_assoc, ih]

private theorem splitCoalesce_same_measure_sum {nM nCV : Nat} {Locus : Type}
    (m0 : Fin nM) (pred : Token nM nCV Locus → Bool)
    (hpm : ∀ x, pred x = true → x.measureId = m0)
    (xs : List (Token nM nCV Locus)) (m : Fin nM) :
    sumTokens (splitCoalesce pred xs).1 m =
    if m0 = m then (splitCoalesce pred xs).1.foldl (fun a x => a + x.amount) 0 else 0 := by
  induction xs with
  | nil => simp [splitCoalesce, sumTokens]
  | cons x xs ih =>
    simp only [splitCoalesce]
    by_cases hp : pred x = true
    · have hxm : x.measureId = m0 := hpm x hp
      simp only [hp, ↓reduceIte, sumTokens_cons, hxm, List.foldl_cons, Rat.zero_add]
      rw [foldl_add_shift (fun z : Token nM nCV Locus => z.amount) (splitCoalesce pred xs).1 x.amount, ih]
      by_cases hm : m0 = m
      · simp [hm]
      · simp [hm, Rat.add_zero]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem splitCoalesce_nonneg {nM nCV : Nat} {Locus : Type}
    (pred : Token nM nCV Locus → Bool) (xs : List (Token nM nCV Locus))
    (hxs : ∀ x ∈ xs, (0 : Rat) ≤ x.amount) :
    (0 : Rat) ≤ (splitCoalesce pred xs).1.foldl (fun a x => a + x.amount) 0 ∧
    (∀ x ∈ (splitCoalesce pred xs).2, (0 : Rat) ≤ x.amount) := by
  induction xs with
  | nil => exact ⟨Rat.le_refl, fun _ h => by cases h⟩
  | cons x xs ih =>
    have hx0 := hxs x (List.Mem.head _)
    have hih := ih (fun y hy => hxs y (List.Mem.tail _ hy))
    simp only [splitCoalesce]
    by_cases hp : pred x = true
    · simp only [hp, ↓reduceIte, List.foldl_cons, Rat.zero_add]
      rw [foldl_add_shift (fun z : Token nM nCV Locus => z.amount) (splitCoalesce pred xs).1 x.amount]
      exact ⟨r_add_nonneg hx0 hih.1, hih.2⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hih.1, ?_⟩
      intro y hy
      cases hy with
      | head => exact hx0
      | tail _ hmem => exact hih.2 y hmem

def rawTokenLoci {nM nCV : Nat} {Locus : Type} (t : Token nM nCV Locus) : List (Locus × Rat) :=
  match t.lociWeights with
  | [] => [(t.locus, t.amount)]
  | ws => ws

def coalesceHeadTokens {nM nC nCV : Nat} {Locus : Type} [DecidableEq Locus]
    (cg : CoreGraph nM nC nCV) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) :
    Token nM nCV Locus × List (Token nM nCV Locus) :=
  let sp := splitCoalesce (canCoalesceToken cg t) ts
  let ms := sp.1
  let os := sp.2
  match ms with
  | [] => (t, ts)
  | _ :: _ =>
    let addAmt := ms.foldl (fun a x => a + x.amount) 0
    let maxRef := ms.foldl (fun a x => fmax a x.refScale) t.refScale
    let maxZh := ms.foldl (fun a x => max a x.zeroHops) t.zeroHops
    let maxDt := ms.foldl (fun a x => fmax a x.remDt) t.remDt
    let allLoci := (t :: ms).flatMap rawTokenLoci
    let domLoc := maxWeightLocus t.locus allLoci
    let zr' := (t.zeroRejected ++ ms.flatMap (·.zeroRejected)).eraseDups
    let t' : Token nM nCV Locus :=
      { t with amount := t.amount + addAmt
             , refScale := maxRef
             , locus := domLoc
             , lociWeights := allLoci
             , remDt := maxDt
             , spanDt := ms.foldl (fun a x => fmax a x.spanDt) t.spanDt
             , zeroHops := maxZh
             , zeroRejected := zr' }
    (t', os)

theorem coalesceHeadTokens_meta {nM nC nCV : Nat} {Locus : Type} [DecidableEq Locus]
    (cg : CoreGraph nM nC nCV) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus)) :
    (coalesceHeadTokens cg t ts).1.targetNode = t.targetNode ∧
    (coalesceHeadTokens cg t ts).1.measureId = t.measureId := by
  unfold coalesceHeadTokens; dsimp only
  cases (splitCoalesce (canCoalesceToken cg t) ts).1 <;> exact ⟨rfl, rfl⟩

def vrCoalesceWithHead {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type} [DecidableEq Locus]
    (vr : VerifiedRun cg W Locus) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : vr.run.pendingTokens = t :: ts) : VerifiedRun cg W Locus :=
  let res := coalesceHeadTokens cg t ts
  let r' : RunState nM nC nCV Locus := { vr.run with pendingTokens := res.1 :: res.2 }
  { world := vr.world
  , run := r'
  , inv := by
      have ht0 : (0 : Rat) ≤ t.amount := vr.inv.2.1.2.2.2.1 t (by rw [h]; exact List.Mem.head _)
      have hts0 : ∀ x ∈ ts, (0 : Rat) ≤ x.amount :=
        fun x hx => vr.inv.2.1.2.2.2.1 x (by rw [h]; exact List.Mem.tail _ hx)
      have hsp_sum := splitCoalesce_sum (canCoalesceToken cg t) ts
      have hsp_m := splitCoalesce_same_measure_sum t.measureId (canCoalesceToken cg t) (canCoalesceToken_measure cg t) ts
      have hsp_nn := splitCoalesce_nonneg (canCoalesceToken cg t) ts hts0
      have hTokEq : ∀ m : Fin nM, sumTokens (res.1 :: res.2) m = sumTokens (t :: ts) m := by
        intro m
        dsimp only [res, coalesceHeadTokens]
        cases hms : (splitCoalesce (canCoalesceToken cg t) ts).1 with
        | nil => rfl
        | cons m1 ms1 =>
          simp only [sumTokens_cons]
          have h1 := hsp_sum m
          have h2 := hsp_m m
          rw [hms] at h1 h2
          rw [← h1, h2]
          by_cases hm : t.measureId = m
          · simp only [hm, ↓reduceIte, Rat.add_assoc]
          · simp only [hm, ↓reduceIte, Rat.zero_add]
      have hHeld : ∀ m : Fin nM, physicalHeld cg r' m = physicalHeld cg vr.run m := by
        intro m; simp only [r', physicalHeld, h, hTokEq m]
      have hT' : ∀ x ∈ r'.pendingTokens, (0 : Rat) ≤ x.amount := by
        intro x hx
        dsimp only [r', res, coalesceHeadTokens] at hx
        cases hms : (splitCoalesce (canCoalesceToken cg t) ts).1 with
        | nil =>
          simp only [hms] at hx
          cases hx with | head => exact ht0 | tail _ hm => exact hts0 x hm
        | cons m1 ms1 =>
          simp only [hms] at hx
          cases hx with
          | head =>
            have hadd0 := hsp_nn.1
            rw [hms] at hadd0
            exact r_add_nonneg ht0 hadd0
          | tail _ hm => exact hsp_nn.2 x hm
      exact ⟨ledgerPureMove_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 hHeld,
             ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, hT', vr.inv.2.1.2.2.2.2⟩,
             vr.inv.2.2.1, vr.inv.2.2.2⟩ }

theorem vrCoalesceWithHead_pendingTokens {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type} [DecidableEq Locus]
    (vr : VerifiedRun cg W Locus) (t : Token nM nCV Locus) (ts : List (Token nM nCV Locus))
    (h : vr.run.pendingTokens = t :: ts) :
    (vrCoalesceWithHead cg vr t ts h).run.pendingTokens =
      (coalesceHeadTokens cg t ts).1 :: (coalesceHeadTokens cg t ts).2 := rfl

/-- First change in the active set after the current start, in remaining-time coordinates.
    Include the head itself, since even a lone FLOW can end before the tick does. -/
def findNextLifRemDt {nM nCV : Nat} {Locus : Type}
    (v : Fin nCV) (m : Fin nM) (curRemDt : Rat) (ts : List (Token nM nCV Locus)) : Option Rat :=
  ts.foldl (fun acc x =>
    let boundary := if x.isContinuous && decide (x.remDt = curRemDt) then
        clampNonneg (x.remDt - x.effSpan)
      else x.remDt
    if decide (x.targetNode = v ∧ x.measureId = m ∧ (0 : Rat) < boundary ∧ boundary < curRemDt) then
      some (fmax (acc.getD 0) boundary)
    else acc) (none : Option Rat)

def Token.complementaryWindow {nM nCV : Nat} {L : Type} (t x : Token nM nCV L) : Bool :=
  t.isContinuous && x.isContinuous && x.targetNode == t.targetNode && x.measureId == t.measureId &&
    x.remDt == t.remDt && x.effSpan == t.effSpan && (x.cleanCredit != t.cleanCredit || x.zeroRejected.isEmpty != t.zeroRejected.isEmpty)

/-- A simultaneous LIF event costs one activation. After integrating the first
    group, accumulate the other group over the same interval before firing.
    The two calls update clean charge and visit histories independently. -/
def vrAccumulateLifWindow {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus)
    (decay : DecayModel) (head : Token nM nCV Locus) (vr : VerifiedRun cg W Locus) (gamma : Rat)
    (ht : ∃ t ts, vr.run.pendingTokens = t :: ts ∧ t.measureId = (cg.nodes t.targetNode).measure) :
    VerifiedRun cg W Locus :=
  let a := vrAccumulateHeadToNode adp decay vr gamma ht
  let b := vrPromoteByPred cg head.complementaryWindow a
  match h : b.run.pendingTokens with
  | [] => a
  | t :: ts =>
    if hv : head.complementaryWindow t = true ∧ t.measureId = (cg.nodes t.targetNode).measure then
      let c := vrCoalesceWithHead cg b t ts h
      have hm := coalesceHeadTokens_meta cg t ts
      vrAccumulateHeadToNode adp decay c gamma
        ⟨_, _, vrCoalesceWithHead_pendingTokens cg b t ts h, by rw [hm.1, hm.2]; exact hv.2⟩
    else a

/-- Resolve the first constant-rate interval. Aligned inputs share a crossing time.
    A crossing cuts the interval again and fires a discrete pulse at the crossing time. -/
def vrResolveLifExactStep {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vrC : VerifiedRun cg W Locus) (v : Fin nCV) (theta gamma tickDt : Rat)
    (tC : Token nM nCV Locus) (tsC : List (Token nM nCV Locus))
    (hC : vrC.run.pendingTokens = tC :: tsC)
    (hmC : tC.measureId = (cg.nodes tC.targetNode).measure)
    (fuel' : Nat) : VerifiedRun cg W Locus × Nat :=
  let a0 := vrC.run.nodeAcc v
  if decide (theta > 0) && decide (a0 ≥ theta) then
    let fireRes := vrFireWhileReady adp v theta tC.remDt vrC fuel'
    (fireRes.1, min fireRes.2 fuel')
  else
    let tStart := clampNonneg (tickDt - clampNonneg tC.remDt)
    let preDecay := clampNonneg (tStart - vrC.run.nodeDecayedDt v)
    let vrPre := vrDecaySingleLifNode adp cfg vrC v theta gamma preDecay tickDt
    have hpre : vrPre.run.pendingTokens = tC :: tsC :=
      (vrDecaySingleLifNode_pendingTokens adp cfg vrC v theta gamma preDecay tickDt).trans hC
    let aPre := vrPre.run.nodeAcc v
    let availDecay := clampNonneg (tickDt - vrPre.run.nodeDecayedDt v)
    if tC.isContinuous && decide (theta > 0) && decide (aPre < theta) &&
       decide (tC.remDt > 0) && decide (tC.amount > 0) then
      let nextRemOpt := findNextLifRemDt v tC.measureId tC.remDt (tC :: tsC)
      let rNext : Rat := nextRemOpt.getD 0
      let winDt : Rat := clampNonneg (tC.remDt - rNext)
      let winAmt : Rat := if nextRemOpt.isSome then tC.amount * (winDt / tC.effSpan) else tC.amount
      let effWinDecay := fmin winDt availDecay
      let aWin := if decide (effWinDecay > 0) && decide (gamma > 0)
                  then fclamp (cfg.decayModel.eval gamma effWinDecay).1 0 1 else 1
      let bWin := if decide (gamma > 0)
                  then fclamp (cfg.decayModel.eval gamma winDt).2 0 1 else 1
      let aEnd := aWin * aPre + bWin * winAmt
      if aEnd ≥ theta then
        let tau0 := bisectLifCrossing cfg.decayModel effWinDecay theta gamma aPre winAmt winDt
        let remAfter := clampNonneg (tC.remDt - tau0)
        let amt1 := tC.amount * (tau0 / tC.effSpan)
        let vrSp := vrSplitHeadToken vrPre amt1 tau0 remAfter ⟨tC, tsC, hpre⟩
        let vrDec := vrDecaySingleLifNode adp cfg vrSp v theta gamma tau0 tickDt
        have hdec : vrDec.run.pendingTokens =
            splitHeadTokenFirst tC amt1 tau0 :: splitHeadTokenTail tC tsC amt1 remAfter :=
          (vrDecaySingleLifNode_pendingTokens adp cfg vrSp v theta gamma tau0 tickDt).trans
            (vrSplitHeadToken_pendingTokens vrPre amt1 tau0 remAfter tC tsC hpre)
        have hm1 : (splitHeadTokenFirst tC amt1 tau0).measureId =
            (cg.nodes (splitHeadTokenFirst tC amt1 tau0).targetNode).measure := hmC
        let vrAcc := vrAccumulateHeadToNode adp cfg.decayModel vrDec gamma ⟨_, _, hdec, hm1⟩
        let fireRes := vrFireWhileReady adp v theta remAfter vrAcc fuel'
        (fireRes.1, min fireRes.2 fuel')
      else if nextRemOpt.isSome then
        let vrSp := vrSplitHeadToken vrPre winAmt winDt rNext ⟨tC, tsC, hpre⟩
        let vrDec := vrDecaySingleLifNode adp cfg vrSp v theta gamma winDt tickDt
        have hdec : vrDec.run.pendingTokens =
            splitHeadTokenFirst tC winAmt winDt :: splitHeadTokenTail tC tsC winAmt rNext :=
          (vrDecaySingleLifNode_pendingTokens adp cfg vrSp v theta gamma winDt tickDt).trans
            (vrSplitHeadToken_pendingTokens vrPre winAmt winDt rNext tC tsC hpre)
        have hm1 : (splitHeadTokenFirst tC winAmt winDt).measureId =
            (cg.nodes (splitHeadTokenFirst tC winAmt winDt).targetNode).measure := hmC
        let vrAcc := vrAccumulateLifWindow adp cfg.decayModel tC vrDec gamma ⟨_, _, hdec, hm1⟩
        let fireRes := vrFireWhileReady adp v theta rNext vrAcc fuel'
        (fireRes.1, min fireRes.2 fuel')
      else
        let vrDec := vrDecaySingleLifNode adp cfg vrPre v theta gamma tC.remDt tickDt
        have hdec : vrDec.run.pendingTokens = tC :: tsC :=
          (vrDecaySingleLifNode_pendingTokens adp cfg vrPre v theta gamma tC.remDt tickDt).trans hpre
        let vrAcc := vrAccumulateLifWindow adp cfg.decayModel tC vrDec gamma ⟨tC, tsC, hdec, hmC⟩
        let fireRes := vrFireWhileReady adp v theta (clampNonneg (tC.remDt - tC.effSpan)) vrAcc fuel'
        (fireRes.1, min fireRes.2 fuel')
    else
      let vr1 := vrAccumulateHeadToNode adp cfg.decayModel vrPre gamma ⟨tC, tsC, hpre, hmC⟩
      let fireRes := vrFireWhileReady adp v theta tC.remDt vr1 fuel'
      (fireRes.1, min fireRes.2 fuel')

def isCascadeTokenDeferred {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (cfg : RunConfig) (deferStepped? : Option (List Nat))
    (dt : Rat) (r : RunState nM nC nCV Locus) (t : Token nM nCV Locus) : Bool :=
  match cfg.stepMode, deferStepped? with
  | .exactSubstep, some stepped => isDeferredExactLifToken cg r stepped dt t
  | _, _ => false

/-- True when `pendingTokens` contains a token strictly upstream of `.lif` node `tok.targetNode`
    in the condensation DAG (`coreReach other.targetNode v ∧ ¬ coreReach v other.targetNode`),
    so upstream LIFs resolve and fill connecting pipes before downstream LIFs in `EXACT_SUBSTEP`. -/
def hasStrictUpstreamPendingTok {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (tok : Token nM nCV Locus) : Bool :=
  if tok.measureId ≠ (cg.nodes tok.targetNode).measure then false
  else match cg.nodes tok.targetNode with
    | .lif _ _ _ =>
      r.pendingTokens.any (fun other =>
        coreReach cg other.targetNode tok.targetNode &&
        !(coreReach cg tok.targetNode other.targetNode))
    | _ => false

/-- The earliest local event, ordered by remaining time. Impulses are events even
    below threshold. A passive boundary exposes another interval for the next solve. -/
def lifNextEventOpt {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (cfg : RunConfig) (r : RunState nM nC nCV Locus)
    (tickDt : Rat) (tok : Token nM nCV Locus) : Option (Rat × Bool) :=
  let v := tok.targetNode
  match cg.nodes v with
  | .lif m0 theta gamma =>
    if tok.measureId ≠ m0 || !(decide (theta > 0)) then none
    else
      let maxRem := r.pendingTokens.foldl (fun acc x =>
        if decide (x.targetNode = v ∧ x.measureId = m0) then fmax acc x.remDt else acc) tok.remDt
      if decide (r.nodeAcc v ≥ theta) then some (maxRem, true)
      else
        let hasDisc := r.pendingTokens.any (fun x =>
          decide (x.targetNode = v ∧ x.measureId = m0 ∧ x.remDt = maxRem) && !x.isContinuous)
        let tStart := clampNonneg (tickDt - clampNonneg maxRem)
        let preDecay := clampNonneg (tStart - r.nodeDecayedDt v)
        let stepPre := fmin preDecay (clampNonneg (tickDt - r.nodeDecayedDt v))
        let aPre :=
          if decide (gamma > 0) && decide (r.nodeAcc v > 0) && decide (r.nodeAcc v < theta) && decide (stepPre > 0) then
            fclamp (cfg.decayModel.eval gamma stepPre).1 0 1 * r.nodeAcc v
          else r.nodeAcc v
        if hasDisc then some (maxRem, true)
        else
          let nextRemOpt := findNextLifRemDt v m0 maxRem r.pendingTokens
          let rNext := nextRemOpt.getD 0
          let winDt := clampNonneg (maxRem - rNext)
          let winAmt := r.pendingTokens.foldl (fun acc x =>
            if decide (x.targetNode = v ∧ x.measureId = m0 ∧ x.remDt = maxRem) && x.isContinuous
            then acc + x.amount * (winDt / x.effSpan) else acc) 0
          let boundary := if rNext > 0 then some (rNext, false) else none
          if decide (aPre < theta) && decide (maxRem > 0) && decide (winAmt > 0) then
            let availDecay := clampNonneg (tickDt - (r.nodeDecayedDt v + stepPre))
            let effWinDecay := fmin winDt availDecay
            let aWin := if decide (effWinDecay > 0) && decide (gamma > 0)
                        then fclamp (cfg.decayModel.eval gamma effWinDecay).1 0 1 else 1
            let bWin := if decide (gamma > 0)
                        then fclamp (cfg.decayModel.eval gamma winDt).2 0 1 else 1
            let aEnd := aWin * aPre + bWin * winAmt
            if decide (aEnd ≥ theta) then
              let tau0 := bisectLifCrossing cfg.decayModel effWinDecay theta gamma aPre winAmt winDt
              some (clampNonneg (maxRem - tau0), true)
            else boundary
          else boundary
  | _ => none

/-- Compare remaining time first, then upstream independence, then directness.
    Equal keys preserve the pending order. -/
def bestLifEvent (best next : Option (Rat × Bool × Bool)) : Option (Rat × Bool × Bool) :=
  match best, next with
  | none, _ => next
  | _, none => best
  | some (r, u, d), some (r', u', d') =>
    if decide (r' > r) || (decide (r' = r) && ((u' && !u) || (u' == u && d' && !d)))
    then next else best

def lifEventKey {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (cfg : RunConfig) (deferStepped? : Option (List Nat))
    (r : RunState nM nC nCV Locus) (tickDt : Rat) (x : Token nM nCV Locus) :
    Option (Rat × Bool × Bool) :=
  if isCascadeTokenDeferred cg cfg deferStepped? tickDt r x then none
  else (lifNextEventOpt cg cfg r tickDt x).map fun p =>
    (p.1, !hasStrictUpstreamPendingTok cg r x, p.2)

/-- Promote the earliest non-deferred LIF event across all pending nodes. -/
def vrPromoteEarliestLifEvent {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
    (cfg : RunConfig) (deferStepped? : Option (List Nat)) (tickDt : Rat)
    (vr : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  match cfg.stepMode, vr.run.pendingTokens with
  | .exactSubstep, t :: ts =>
    if isCascadeTokenDeferred cg cfg deferStepped? tickDt vr.run t then vr
    else
      match cg.nodes t.targetNode with
      | .lif m0 _ _ =>
        if t.measureId ≠ m0 then vr
        else
          let key := lifEventKey cg cfg deferStepped? vr.run tickDt
          match ((t :: ts).map key).foldl bestLifEvent none with
          | none => vr
          | some best => vrPromoteByPred cg (fun x => decide (key x = some best)) vr
      | _ => vr
  | _, _ => vr

/-- In `EXACT_SUBSTEP`, when the head ready token targets a `.lif` node `(v, m)`, promote the
    earliest-starting sibling token for `(v, m)` (largest `remDt`, discrete impulse before
    continuous stream on ties) so piecewise-constant inflow windows advance in strict chronological
    order. -/
def vrPromoteEarliestLifWindow {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
    (cfg : RunConfig) (deferStepped? : Option (List Nat)) (tickDt : Rat) (vr : VerifiedRun cg W Locus) :
    VerifiedRun cg W Locus :=
  match cfg.stepMode, vr.run.pendingTokens with
  | .exactSubstep, t :: ts =>
    if isCascadeTokenDeferred cg cfg deferStepped? tickDt vr.run t then vr
    else
      let v := t.targetNode
      match cg.nodes v with
      | .lif _ _ _ =>
        if t.measureId ≠ (cg.nodes v).measure then vr
        else
          let maxRem := ts.foldl (fun acc x =>
            if decide (x.targetNode = v ∧ x.measureId = t.measureId) then fmax acc x.remDt else acc) t.remDt
          let hasDisc := (t :: ts).any (fun x =>
            decide (x.targetNode = v ∧ x.measureId = t.measureId ∧ x.remDt = maxRem) && !x.isContinuous)
          vrPromoteByPred cg (fun x =>
            decide (x.targetNode = v ∧ x.measureId = t.measureId ∧ x.remDt = maxRem) &&
            (if hasDisc then !x.isContinuous else true)) vr
      | _ => vr
  | _, _ => vr

/-- Scale the amount and its provenance by the same dimensionless fraction. -/
def Token.portion {nM nCV : Nat} {Locus : Type} (t : Token nM nCV Locus)
    (frac rem span : Rat) : Token nM nCV Locus :=
  { t with amount := frac * t.amount, refScale := frac * t.refScale
         , lociWeights := t.lociWeights.map (fun p => (p.1, frac * p.2)), remDt := rem, spanDt := span }

/-- Two streams that start together can end at different times. Cut each longer
    stream at the common boundary so only equal intervals enter the same solve. -/
def alignLifToken {nM nCV : Nat} {Locus : Type}
    (head : Token nM nCV Locus) (width : Rat) (x : Token nM nCV Locus) : List (Token nM nCV Locus) :=
  if x.isContinuous && decide (x.targetNode = head.targetNode ∧ x.measureId = head.measureId ∧
      x.remDt = head.remDt ∧ 0 < width ∧ width < x.effSpan) then
    let f := fclamp (width / x.effSpan) 0 1
    [x.portion f x.remDt width,
     x.portion (1 - f) (clampNonneg (x.remDt - width)) (clampNonneg (x.effSpan - width))]
  else [x]

private theorem alignLifToken_law {nM nCV : Nat} {Locus : Type}
    (head : Token nM nCV Locus) (width : Rat) (x : Token nM nCV Locus) (hx : 0 ≤ x.amount) :
    (∀ m, sumTokens (alignLifToken head width x) m = sumTokens [x] m) ∧
    (∀ y ∈ alignLifToken head width x, 0 ≤ y.amount) := by
  unfold alignLifToken
  split
  · let f := fclamp (width / x.effSpan) 0 1
    have hf : 0 ≤ f ∧ f ≤ 1 := r_fclamp_bounds (by decide +kernel)
    constructor
    · intro m
      have heq : f * x.amount + (1 - f) * x.amount = x.amount := by
        rw [← Rat.add_mul, Rat.add_comm f, r_sub_add_cancel, Rat.one_mul]
      simp only [sumTokens_cons, Token.portion, show sumTokens ([] : List (Token nM nCV Locus)) m = 0 from rfl,
                 Rat.add_zero]
      split
      · exact heq
      · exact Rat.zero_add _
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Rat.mul_nonneg hf.1 hx
      · exact Rat.mul_nonneg (r_sub_nonneg hf.2) hx
  · exact ⟨fun _ => rfl, fun y hy => by rw [List.mem_singleton.mp hy]; exact hx⟩

/-- Fresh and returning streams must retain separate histories. Use their
    combined rate to cut both streams at the same exact event before accumulation. -/
def mixedLifEvent {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (cfg : RunConfig) (r : RunState nM nC nCV Locus)
    (tickDt : Rat) : Option Rat :=
  match cfg.stepMode, r.pendingTokens with
  | .exactSubstep, t :: ts =>
    if t.isContinuous && ts.any (fun x => x.isContinuous && x.targetNode == t.targetNode &&
        x.measureId == t.measureId && x.remDt == t.remDt &&
        (x.cleanCredit != t.cleanCredit || x.zeroRejected.isEmpty != t.zeroRejected.isEmpty)) then
      (lifNextEventOpt cg cfg r tickDt t).map Prod.fst
    else none
  | _, _ => none

def alignLifInputs {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (mode : StepMode) (xs : List (Token nM nCV Locus))
    (eventRem : Option Rat := none) :
    List (Token nM nCV Locus) :=
  match mode, xs with
  | .exactSubstep, t :: ts =>
    match cg.nodes t.targetNode with
    | .lif m _ _ =>
      if t.isContinuous && decide (t.measureId = m) then
        let width := ts.foldl (fun w x =>
          if x.isContinuous && decide (x.targetNode = t.targetNode ∧ x.measureId = m ∧ x.remDt = t.remDt)
          then fmin w x.effSpan else w) t.effSpan
        let span := match eventRem with
          | some rem => fmin width (clampNonneg (t.remDt - rem))
          | none => width
        (t :: ts).flatMap (alignLifToken t span)
      else xs
    | _ => xs
  | _, _ => xs

def vrAlignLifInputs {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (mode : StepMode) (vr : VerifiedRun cg W Locus) (eventRem : Option Rat := none) : VerifiedRun cg W Locus :=
  let r' := { vr.run with pendingTokens := alignLifInputs cg mode vr.run.pendingTokens eventRem }
  { world := vr.world, run := r', inv := by
      have hperm : (∀ m, sumTokens r'.pendingTokens m = sumTokens vr.run.pendingTokens m) ∧
          (∀ y ∈ r'.pendingTokens, 0 ≤ y.amount) := by
        have hnn := vr.inv.2.1.2.2.2.1
        have hflat (t : Token nM nCV Locus) (width : Rat) (xs : List (Token nM nCV Locus))
            (hn : ∀ x ∈ xs, 0 ≤ x.amount) :
            (∀ m, sumTokens (xs.flatMap (alignLifToken t width)) m = sumTokens xs m) ∧
            (∀ y ∈ xs.flatMap (alignLifToken t width), 0 ≤ y.amount) := by
          induction xs with
          | nil => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
          | cons x xs ih =>
            have hx := alignLifToken_law t width x (hn x (.head _))
            have ht := ih (fun z hz => hn z (.tail _ hz))
            rw [List.flatMap_cons]
            constructor
            · intro m
              rw [sumTokens_append, hx.1, ht.1, ← sumTokens_append]
              rfl
            · intro y hy
              exact (List.mem_append.mp hy).elim (hx.2 y) (ht.2 y)
        dsimp only [r', alignLifInputs]
        split
        · rename_i t ts _ heq
          rw [heq] at hnn ⊢
          split
          · split
            · exact hflat _ _ _ hnn
            · exact ⟨fun _ => rfl, hnn⟩
          · exact ⟨fun _ => rfl, hnn⟩
        · exact ⟨fun _ => rfl, hnn⟩
      exact ⟨ledgerPureMove_balanced vr.run.ledger _ _ vr.inv.1
                (fun m => by unfold physicalHeld; rw [hperm.1 m]),
             ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, hperm.2, vr.inv.2.1.2.2.2.2⟩,
             vr.inv.2.2.1, vr.inv.2.2.2⟩ }

def vrPromoteCascadeReady {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
    (cfg : RunConfig) (deferStepped? : Option (List Nat)) (tickDt : Rat)
    (vr : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  let vrP0 := vrPromotePassThrough cg vr
  let vrP1 := match cfg.stepMode, deferStepped? with
    | .exactSubstep, some stepped =>
      vrPromoteByPred cg (fun tok => !isDeferredExactLifToken cg vrP0.run stepped tickDt tok) vrP0
    | _, _ => vrP0
  let vrP2 := match cfg.stepMode with
    | .exactSubstep =>
      vrPromoteByPred cg (fun tok =>
        !isCascadeTokenDeferred cg cfg deferStepped? tickDt vrP1.run tok &&
        !hasStrictUpstreamPendingTok cg vrP1.run tok) vrP1
    | .fixed => vrP1
  let vrP3 := vrPromoteEarliestLifEvent cg cfg deferStepped? tickDt vrP2
  let vrP4 := vrPromoteEarliestLifWindow cg cfg deferStepped? tickDt vrP3
  vrAlignLifInputs cfg.stepMode vrP4 (mixedLifEvent cg cfg vrP4.run tickDt)

/-- Single non-recursive step of the zero-latency cascade. Returns `.inl vrDone` when quiescent,
    or `.inr (vrNext, nextFuel)` when progress occurred.
    When `deferStepped? = some steppedEdges` and `cfg.stepMode = .exactSubstep`, tokens targeting
    `.lif` nodes with a reachable upstream world action or ready Stage-2 buffer wait until Stage 2 drains
    that upstream feed so simultaneous direct and piped inflows share one crossing time. -/
def vrResolvePendingStep {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (deferStepped? : Option (List Nat) := none) :
    Sum (VerifiedRun cg W Locus) (VerifiedRun cg W Locus × Nat) :=
  let vrP := vrPromoteCascadeReady cg cfg deferStepped? tickDt vr
  match h : vrP.run.pendingTokens with
  | [] => .inl vrP
  | t :: ts =>
    if isCascadeTokenDeferred cg cfg deferStepped? tickDt vrP.run t then .inl vrP
    else
      let v := t.targetNode
      let nd := cg.nodes v
      if hne : t.measureId ≠ nd.measure then
        match clex.routes t.measureId nd.measure with
        | some route => .inr (vrConvertHeadAlong adp vrP route.edges (fmin t.remDt tickDt), fuel')
        | none => .inr (vrDropHeadUnhandled adp vrP t ts h (t.terminalDt (fmin t.remDt tickDt)) none, fuel')
      else
        have hmeq : t.measureId = (cg.nodes v).measure := Classical.byContradiction hne
        let qEps := clampNonneg cfg.quantumEpsilon
        match cg.nodes v with
        | .router _ =>
          .inr (vrRouteHeadInternal adp vrP (fmin t.remDt tickDt) qEps ⟨t, ts, h⟩, fuel')
        | .lif _ theta gamma =>
          let vrC := vrCoalesceWithHead cg vrP t ts h
          let tC := (coalesceHeadTokens cg t ts).1
          let tsC := (coalesceHeadTokens cg t ts).2
          have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens cg vrP t ts h
          have hmeta := coalesceHeadTokens_meta cg t ts
          have hmC : tC.measureId = (cg.nodes tC.targetNode).measure := by
            rw [hmeta.1, hmeta.2]; exact hmeq
          match cfg.stepMode with
          | .fixed =>
            let vr1 := vrAccumulateHeadToNode adp cfg.decayModel vrC gamma ⟨tC, tsC, hC, hmC⟩
            let fireRes := vrFireWhileReady adp v theta tC.remDt vr1 fuel'
            .inr (fireRes.1, min fireRes.2 fuel')
          | .exactSubstep =>
            .inr (vrResolveLifExactStep adp cfg vrC v theta gamma tickDt tC tsC hC hmC fuel')
        | .worldOut _ conceptId params topoB =>
          let vrC := vrCoalesceWithHead cg vrP t ts h
          let tC := (coalesceHeadTokens cg t ts).1
          let tsC := (coalesceHeadTokens cg t ts).2
          have hC : vrC.run.pendingTokens = tC :: tsC := vrCoalesceWithHead_pendingTokens cg vrP t ts h
          if tC.blockedAt v then
            .inr (vrDropBlockedOutHead adp vrC tC tsC hC tickDt, fuel')
          else if decide (tC.zeroHops ≥ nCV) && decide (qEps > 0) && decide (tC.amount < qEps * tC.refScale) then
            let pKey := if tC.isContinuous then some (.routerSpill v.val tC.streamKey) else none
            .inr (vrDropHeadUnhandled adp vrC tC tsC hC (tC.terminalDt (fmin tC.remDt tickDt)) pKey, fuel')
          else
            .inr (vrFeedHeadToOutCh adp vrC ⟨tC, tsC, hC⟩ conceptId params topoB tickDt, fuel')

def firstReadyLif {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) : Option (Fin nCV) :=
  (List.finRange nCV).find? (fun v =>
    match cg.nodes v with
    | .lif _ theta _ => decide (theta > 0 ∧ r.nodeAcc v ≥ theta)
    | _ => false)

/-- Spend the current activation on the first ready node, even if a previous tick
    exhausted its fuel between reaching threshold and firing. Carried readiness is
    instantaneous at the new tick's start. -/
def vrResolveCascadeStep {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat) (fuel' : Nat)
    (deferStepped? : Option (List Nat) := none) :
    Sum (VerifiedRun cg W Locus) (VerifiedRun cg W Locus × Nat) :=
  match firstReadyLif cg vr.run with
  | none => vrResolvePendingStep clex adp cfg vr tickDt fuel' deferStepped?
  | some v =>
    match cg.nodes v with
    | .lif _ theta _ =>
      if hfire : theta > 0 ∧ vr.run.nodeAcc v ≥ theta then
        let fireLoc := (vr.run.nodeLocus v).getD vr.run.initLocus
        let vr1 := vrFireFromNode adp vr v theta tickDt fireLoc (coreOutEdges cg v)
          ⟨Rat.le_of_lt hfire.1, hfire.2⟩
        .inr (vr1, fuel')
      else .inl vr
    | _ => .inl vr

/-- Two-phase zero-latency cascade resolution. -/
def vrResolveCascade {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat)
    (fuel : Nat) (deferStepped? : Option (List Nat) := none) :
    VerifiedRun cg W Locus × Nat :=
  match fuel with
  | 0 => (vr, 0)
  | fuel' + 1 =>
    match vrResolveCascadeStep clex adp cfg vr tickDt fuel' deferStepped? with
    | .inl vrDone => (vrDone, fuel' + 1)
    | .inr (vrNext, nextFuel) =>
      vrResolveCascade clex adp cfg vrNext tickDt (min nextFuel fuel') deferStepped?
termination_by fuel
decreasing_by exact Nat.lt_succ_of_le (Nat.min_le_right _ _)

/-! ### Condensation-DAG Topological Stage-2 Causal Wave -/

inductive Stage2Choice where
  | intBuf (edgeId : Nat)
  | outCh  (channelId : Nat)
  deriving DecidableEq, Repr

def stage2KeyLt (k1 k2 : Nat × Nat) : Bool :=
  decide (k1.1 < k2.1 ∨ (k1.1 = k2.1 ∧ k1.2 < k2.2))

/-- Ready Stage-2 candidate list ordered by `(condensationRank, priority)` key:
    selects unstepped positive `IntBuf`s (only when `dt > 0`) and open unstepped positive
    `OUT(concept)` channels (at any `dt ≥ 0`). -/
def stage2Candidates {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (steppedEdges : List Nat) (dt : Rat) :
    List ((Nat × Nat) × Stage2Choice) :=
  let ibCands : List ((Nat × Nat) × Stage2Choice) :=
    r.intBufs.filterMap (fun b =>
      if decide (dt > 0) && !(steppedEdges.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0) then
        let rk := match cg.edges.find? (fun ce => decide (ce.edgeId = b.edgeId)) with
          | some ce => coreEdgeStage2Rank cg ce
          | none => 0
        some ((rk, 1), .intBuf b.edgeId)
      else none)
  let outCands : List ((Nat × Nat) × Stage2Choice) :=
    r.outChannels.filterMap (fun c =>
      if outChReadyForStage2 c then
        some ((coreNodeStage2Rank cg c.nodeId, 0), .outCh c.channelId)
      else none)
  ibCands ++ outCands

def pickNextStage2Item {nM nC nCV : Nat} {Locus : Type}
    (cg : CoreGraph nM nC nCV) (r : RunState nM nC nCV Locus) (steppedEdges : List Nat) (dt : Rat) :
    Option Stage2Choice :=
  match stage2Candidates cg r steppedEdges dt with
  | [] => none
  | first :: rest =>
    some (rest.foldl (fun best cur => if stage2KeyLt cur.1 best.1 then cur else best) first).2

def vrRunStage2Wave {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (clex : CompiledLexicon nM nC) (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (tickDt : Rat)
    (steppedEdges : List Nat) (fuel : Nat) :
    Nat → VerifiedRun cg W Locus × Nat × List Nat
  | 0 => (vr, fuel, steppedEdges)
  | waveFuel + 1 =>
    if fuel = 0 then (vr, 0, steppedEdges)
    else
      match pickNextStage2Item cg vr.run steppedEdges tickDt with
      | none => (vr, fuel, steppedEdges)
      | some (.intBuf eid) =>
        -- Never spend a previous tick's pipe allowance, even on an arbitrary input state.
        if tickDt ≤ 0 then (vr, fuel, steppedEdges)
        else
          let vr1 := vrStepOneIntBuf adp vr eid
          let stepped' := eid :: steppedEdges
          let (vr2, fuel') := vrResolveCascade clex adp cfg vr1 tickDt fuel (some stepped')
          vrRunStage2Wave clex adp cfg vr2 tickDt stepped' fuel' waveFuel
      | some (.outCh cid) =>
        let avail := match vr.run.outChannels.find? (fun c => decide (c.channelId = cid) && !c.closed) with
          | some ch => ch.availDt
          | none => 0
        let vr1 := vrSettleOutChAt adp vr cid avail
        let (vr2, fuel') := vrResolveCascade clex adp cfg vr1 tickDt (fuel - 1) (some steppedEdges)
        vrRunStage2Wave clex adp cfg vr2 tickDt steppedEdges fuel' waveFuel

/-- Step function for flushing one persistent continuous `OUT(NONE)` stream at end of Stage 2. -/
def flushUnhandledStep {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (acc : W × List (UnhandledChState nM Locus)) (u : UnhandledChState nM Locus) :
    W × List (UnhandledChState nM Locus) :=
  if !u.closed && decide (u.pendingAmt > (0 : Rat)) then
    let (w1, _) := adp.outChannelStream acc.1
      { channelId := u.channelId, measureId := u.measureId, conceptId := none
      , params := [], dTau := u.pendingDt, budget := u.pendingAmt
      , inLocus := u.inLocus, outLocus := u.inLocus, sourceTag := sourceTag }
    (w1, acc.2 ++ [{ u with pendingAmt := 0, pendingDt := 0 }])
  else (acc.1, acc.2 ++ [u])

/-- Flush all per-tick buffered persistent `OUT(NONE)` streams in at most one `outChannelStream` per stream. -/
def vrFlushPersistentUnhandled {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  let stepFn := flushUnhandledStep adp vr.run.sourceTag
  let res := vr.run.unhandledChs.foldl stepFn (vr.world, [])
  let r' : RunState nM nC nCV Locus := { vr.run with unhandledChs := res.2 }
  { world := res.1
  , run := r'
  , inv := ⟨vr.inv.1,
            ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, vr.inv.2.1.2.2.1, vr.inv.2.1.2.2.2.1, vr.inv.2.1.2.2.2.2.1,
             foldl_snoc_forall
               (fun (u : UnhandledChState nM Locus) => (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt)
               (fun (u : UnhandledChState nM Locus) => (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt) stepFn
               (fun acc u hu => by
                 dsimp only [stepFn, flushUnhandledStep]; split
                 · exact ⟨_, { u with pendingAmt := 0, pendingDt := 0 }, rfl, ⟨Rat.le_refl, Rat.le_refl⟩⟩
                 · exact ⟨_, u, rfl, hu⟩)
               vr.run.unhandledChs vr.world [] (fun _ h => by cases h) vr.inv.2.1.2.2.2.2.2⟩,
            vr.inv.2.2.1,
            channelIdInv_of_same_ids vr.run r' rfl rfl rfl
              (by simpa [r', res] using foldl_snoc_map_id UnhandledChState.channelId stepFn
                    (fun acc u => by dsimp only [stepFn, flushUnhandledStep]; split; exact ⟨{ u with pendingAmt := 0, pendingDt := 0 }, rfl, rfl⟩; exact ⟨u, rfl, rfl⟩)
                    vr.run.unhandledChs vr.world [])
              vr.inv.2.2.2⟩ }

/-- Step function for closing one drained `OUT(concept)` channel at Stage 3. -/
def closeDrainedOutStep {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (canFeedMore timeElapsed truncatedUpstream : Bool)
    (acc : W × List (OutChState nM nC nCV Locus)) (c : OutChState nM nC nCV Locus) :
    W × List (OutChState nM nC nCV Locus) :=
  if !c.closed && decide (c.q = 0) &&
     (c.streamKey.isNone || (timeElapsed && (!canFeedMore || (!c.fedThisTick && !truncatedUpstream)))) then
    let w1 := adp.outChannelClose acc.1
      { channelId := c.channelId, measureId := c.measureId
      , conceptId := c.conceptId, reason := .depleted, params := c.params
      , inLocus := c.inLocus, outLocus := c.effOutLocus, sourceTag := sourceTag }
    (w1, acc.2 ++ [{ c with closed := true }])
  else (acc.1, acc.2 ++ [c])

/-- Step function for internally retiring one drained continuous `OUT(NONE)` stream at Stage 3
    (invokes ZERO callbacks, since `OUT(NONE)` never calls `outChannelOpen` or `outChannelClose`). -/
def closeUnhandledStep {nM : Nat} {W Locus : Type}
    (anyActiveSource timeElapsed truncated : Bool)
    (acc : W × List (UnhandledChState nM Locus)) (u : UnhandledChState nM Locus) :
    W × List (UnhandledChState nM Locus) :=
  if !u.closed && decide (u.pendingAmt = 0) &&
     (!anyActiveSource || (timeElapsed && !u.fedThisTick && !truncated)) then
    (acc.1, acc.2 ++ [{ u with closed := true }])
  else (acc.1, acc.2 ++ [u])

/-- Close genuinely drained channels:
    - Discrete `OUT(concept)` (`streamKey == none`) with `!closed && q == 0` close with `outChannelClose(.depleted)`;
    - Continuous `OUT(concept)` (`streamKey.isSome`) close ONLY when `dt > 0` (`timeElapsed`),
      preserving continuous channels across `step(0)`;
    - Continuous `OUT(NONE)` streams retire internally (zero callbacks) when no active source remains
      or when `dt > 0` and not fed this tick. -/
def vrCloseDrainedChannels {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) (dt : Rat) (hitLimit : Bool := false) : VerifiedRun cg W Locus :=
  let hasOpenIn := vr.run.inChannels.any (fun c => !c.closed)
  let hasIntBuf := vr.run.intBufs.any (fun b => b.q > 0)
  let hasActiveOutQ := vr.run.outChannels.any (fun c => !c.closed && decide (c.q > 0))
  let hasPending := !vr.run.pendingTokens.isEmpty
  let hasReadyLif := hasReadyLifNode cg vr.run
  let truncatedUpstream := hitLimit || hasPending || hasReadyLif
  let canFeedMore := hasOpenIn || hasIntBuf || hasActiveOutQ || truncatedUpstream
  let timeElapsed := decide (dt > 0)
  let outStep := closeDrainedOutStep adp vr.run.sourceTag canFeedMore timeElapsed truncatedUpstream
  let resOut := vr.run.outChannels.foldl outStep (vr.world, [])
  let hasOpenOut1 := resOut.2.any (fun c => !c.closed)
  let hasLeaking1 := (List.finRange nCV).any (fun v =>
    match cg.nodes v with
    | .lif _ _ gamma => decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
    | _ => false)
  let anyActiveSource := hasOpenIn || hasOpenOut1 || hasIntBuf || truncatedUpstream || hasLeaking1
  let closeStep := closeUnhandledStep (nM := nM) (W := W) (Locus := Locus) anyActiveSource timeElapsed truncatedUpstream
  let resUnh := vr.run.unhandledChs.foldl closeStep (resOut.1, [])
  let r' : RunState nM nC nCV Locus :=
    { vr.run with outChannels := resOut.2, unhandledChs := resUnh.2 }
  { world := resUnh.1
  , run := r'
  , inv := by
      have hHeld : ∀ m : Fin nM, physicalHeld cg r' m = physicalHeld cg vr.run m := by
        intro m
        simp only [r', physicalHeld, resOut]; unfold sumOutBufs
        rw [foldl_snoc_sumByMeasure OutChState.measureId OutChState.q outStep
              (fun acc c => by dsimp only [outStep, closeDrainedOutStep]; split; exact ⟨_, { c with closed := true }, rfl, rfl, rfl⟩; exact ⟨_, c, rfl, rfl, rfl⟩)
              vr.run.outChannels vr.world [] m]
        simp only [List.foldl_nil, Rat.zero_add]
      have hO' : ∀ c ∈ r'.outChannels, (0 : Rat) ≤ c.q :=
        foldl_snoc_forall (fun (c : OutChState nM nC nCV Locus) => (0 : Rat) ≤ c.q)
          (fun (c : OutChState nM nC nCV Locus) => (0 : Rat) ≤ c.q) outStep
          (fun acc c hc => by dsimp only [outStep, closeDrainedOutStep]; split; exact ⟨_, { c with closed := true }, rfl, hc⟩; exact ⟨_, c, rfl, hc⟩)
          vr.run.outChannels vr.world [] (fun _ h => by cases h) vr.inv.2.1.2.2.1
      have hU' : UnhandledNonneg r' :=
        foldl_snoc_forall
          (fun (u : UnhandledChState nM Locus) => (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt)
          (fun (u : UnhandledChState nM Locus) => (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt) closeStep
          (fun acc u hu => by
            dsimp only [closeStep, closeUnhandledStep]; split
            · exact ⟨_, { u with closed := true }, rfl, hu⟩
            · exact ⟨_, u, rfl, hu⟩)
          vr.run.unhandledChs resOut.1 [] (fun _ h => by cases h) vr.inv.2.1.2.2.2.2.2
      have hCl' : ClosedOutZeroQ r' :=
        foldl_snoc_forall
          (fun (c : OutChState nM nC nCV Locus) => c.closed = true → c.q = 0)
          (fun (c : OutChState nM nC nCV Locus) => c.closed = true → c.q = 0) outStep
          (fun acc c hc => by
            dsimp only [outStep, closeDrainedOutStep]
            by_cases hcond : ((!c.closed && decide (c.q = 0)) &&
              (c.streamKey.isNone || (timeElapsed && (!canFeedMore || (!c.fedThisTick && !truncatedUpstream))))) = true
            · simp only [hcond, ↓reduceIte]
              refine ⟨_, { c with closed := true }, rfl, fun _ => ?_⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact hcond.1.2
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, c, rfl, hc⟩)
          vr.run.outChannels vr.world [] (fun _ h => by cases h) vr.inv.2.2.1
      refine ⟨ledgerPureMove_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 hHeld,
              ⟨vr.inv.2.1.1, vr.inv.2.1.2.1, hO', vr.inv.2.1.2.2.2.1, vr.inv.2.1.2.2.2.2.1, hU'⟩,
              hCl', ?_⟩
      refine channelIdInv_of_same_ids vr.run r' rfl rfl ?_ ?_ vr.inv.2.2.2
      · simpa [r', resOut] using foldl_snoc_map_id OutChState.channelId outStep
          (fun acc c => by dsimp only [outStep, closeDrainedOutStep]; split; exact ⟨{ c with closed := true }, rfl, rfl⟩; exact ⟨c, rfl, rfl⟩)
          vr.run.outChannels vr.world []
      · simpa [r', resUnh] using foldl_snoc_map_id UnhandledChState.channelId closeStep
          (fun acc u => by dsimp only [closeStep, closeUnhandledStep]; split; exact ⟨{ u with closed := true }, rfl, rfl⟩; exact ⟨u, rfl, rfl⟩)
          vr.run.unhandledChs resOut.1 [] }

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
        refine ⟨vrFlushed.inv.1, vrFlushed.inv.2.1, ?_, vrFlushed.inv.2.2.2⟩
        intro c hc hcl
        dsimp only [vrFlushed] at hc
        rw [hp] at hc
        exact vr.inv.2.2.1 c hc hcl }

def clampTokenToTick {nM nCV : Nat} {Locus : Type}
    (dt : Rat) (t : Token nM nCV Locus) : Token nM nCV Locus :=
  let rem := fmin t.remDt dt
  { t with remDt := rem, spanDt := fmin t.spanDt rem }

def vrResetTickFlags {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (vr : VerifiedRun cg W Locus) (dt : Rat) : VerifiedRun cg W Locus :=
  let r' : RunState nM nC nCV Locus :=
    { vr.run with
        nodeDecayedDt := fun _ => 0
      , pendingTokens := vr.run.pendingTokens.map (clampTokenToTick dt)
      , intBufs := vr.run.intBufs.map (fun b => { b with arrivals := [], availDt := if decide (b.q > 0) then dt else 0 })
      , outChannels := vr.run.outChannels.map (fun c =>
          { c with fedThisTick := false, steppedThisTick := false, dischargedThisTick := 0
                 , activeSpan := 0, arrivals := []
                 , availDt := if !c.closed && decide (c.q > 0) then dt else 0 })
      , unhandledChs := vr.run.unhandledChs.map (fun c => { c with fedThisTick := false, pendingAmt := 0, pendingDt := 0 }) }
  { world := vr.world
  , run := r'
  , inv := by
      have hHeld : ∀ m : Fin nM, physicalHeld cg r' m = physicalHeld cg vr.run m := by
        intro m
        dsimp only [r', physicalHeld]; unfold sumIntBufs sumOutBufs sumTokens
        rw [sumByMeasure_map IntBuf.measureId IntBuf.q,
            sumByMeasure_map OutChState.measureId OutChState.q,
            sumByMeasure_map Token.measureId Token.amount]
        all_goals exact fun _ => ⟨rfl, rfl⟩
      have htoks : ∀ t ∈ r'.pendingTokens, (0 : Rat) ≤ t.amount := by
        intro t ht
        rcases List.mem_map.mp ht with ⟨t0, h0, rfl⟩
        exact vr.inv.2.1.2.2.2.1 t0 h0
      have hI' : ∀ b ∈ r'.intBufs, (0 : Rat) ≤ b.q := by
        intro b hb; rw [List.mem_map] at hb
        rcases hb with ⟨b0, hb0, rfl⟩
        exact vr.inv.2.1.2.1 b0 hb0
      have hO' : ∀ c ∈ r'.outChannels, (0 : Rat) ≤ c.q := by
        intro c hc; rw [List.mem_map] at hc
        rcases hc with ⟨c0, hc0, rfl⟩
        exact vr.inv.2.1.2.2.1 c0 hc0
      have hU' : UnhandledNonneg r' := by
        intro u hu; dsimp only [r'] at hu
        rw [List.mem_map] at hu; rcases hu with ⟨_, _, rfl⟩
        exact ⟨Rat.le_refl, Rat.le_refl⟩
      refine ⟨ledgerPureMove_balanced vr.run.ledger (physicalHeld cg vr.run) (physicalHeld cg r') vr.inv.1 hHeld,
              ⟨vr.inv.2.1.1, hI', hO', htoks, vr.inv.2.1.2.2.2.2.1, hU'⟩, ?_, ?_⟩
      · intro c hc hcl
        rw [List.mem_map] at hc
        rcases hc with ⟨c0, hc0, rfl⟩
        exact vr.inv.2.2.1 c0 hc0 hcl
      · exact channelIdInv_of_same_ids vr.run r' rfl rfl
          (by dsimp only [r']; rw [List.map_map]; rfl)
          (by dsimp only [r']; rw [List.map_map]; rfl) vr.inv.2.2.2 }

def hasUnfinishedWork {nM nC nCV : Nat} {Locus : Type} (cg : CoreGraph nM nC nCV)
    (r : RunState nM nC nCV Locus) (steppedEdges : List Nat) (dt : Rat) : Bool :=
    (!r.pendingTokens.isEmpty) ||
    hasReadyLifNode cg r ||
    (r.intBufs.any (fun b => decide (dt > 0) && !(steppedEdges.contains b.edgeId) && decide (b.q > 0) && decide (b.availDt > 0))) ||
    (r.outChannels.any outChReadyForStage2)

def vrEmitMaxActDiag {nM nC nCV : Nat} {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (cfg : RunConfig) (steppedEdges : List Nat) (dt : Rat) (fuelFinal : Nat)
    (vr6raw : VerifiedRun cg W Locus) : VerifiedRun cg W Locus × Bool :=
  if fuelFinal = 0 && hasUnfinishedWork cg vr6raw.run steppedEdges dt then
    let lim : Rat := cfg.maxActivationsPerStep
    let diag : Diagnostic := { code := .activationLimitHit, channelId := ChannelId.none, reported := lim, clamped := lim, sourceTag := vr6raw.run.sourceTag }
    ({ vr6raw with world := adp.onDiagnostic vr6raw.world diag }, true)
  else (vr6raw, false)

def stepRunStage0 {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dt : Rat) : VerifiedRun cg W Locus × Nat :=
  let vr0a := vrEnsureInEntriesOpened adp vr
  let vr0 := vrResetTickFlags vr0a dt
  vrResolveCascade clex adp cfg vr0 dt cfg.maxActivationsPerStep
    (if cfg.stepMode == .exactSubstep then some [] else none)

def stepRunStage1 {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (p0 : VerifiedRun cg W Locus × Nat) (dt : Rat) : VerifiedRun cg W Locus × Nat :=
  let vr1 := vrStepInChannels adp p0.1 dt
  match cfg.stepMode with
  | .fixed =>
    let vr2 := vrDecayAllNodes adp cfg vr1 dt false
    vrResolveCascade clex adp cfg vr2 dt p0.2
  | .exactSubstep =>
    vrResolveCascade clex adp cfg vr1 dt p0.2 (some [])

def stepRunStage2 {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) {cg : CoreGraph nM nC nCV}
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (p1 : VerifiedRun cg W Locus × Nat) (dt : Rat) : VerifiedRun cg W Locus × Bool :=
  let waveBound := p1.1.run.intBufs.length + cg.edges.length + p1.2 + 16
  match vrRunStage2Wave clex adp cfg p1.1 dt [] p1.2 waveBound with
  | (vr5, fuel3, steppedEdges) =>
    match vrResolveCascade clex adp cfg vr5 dt fuel3 with
    | (vr6a, fuelFinal) =>
      let vr6dec :=
        match cfg.stepMode with
        | .fixed => vr6a
        | .exactSubstep => vrDecayAllNodes adp cfg vr6a dt true
      let vr6flushed := vrFlushPersistentUnhandled adp vr6dec
      vrEmitMaxActDiag adp cfg steppedEdges dt fuelFinal vr6flushed

/-- Each tick advances an active Execution through a four-stage pipeline over non-negative
duration $\Delta\tau \ge 0$:

- Stage 0 (Initialization and Preparation): If automatic `IN` entries have not yet been opened,
  opens them in canonical topological order via `inChannelOpen` (receiving optional effective
  bandwidth $B_{\text{eff}} \in [0, +\infty]$, optional initial `outLocus`, or immediate closure);
  once initialized, subsequent ticks skip automatic entry opening. Resets per-tick channel stepping
  flags, per-tick discharge counters ($D \leftarrow 0$), node decay clocks, and available channel
  windows $t_{\text{avail}} \in [0, \Delta\tau]$ (setting $t_{\text{avail}} = \Delta\tau$ for open
  positive-buffer `OUT(concept)` channels and positive-backlog internal pipes, and $0$ otherwise),
  clears pending `OUT(NONE)` accumulators, and caps any carried token's remaining time at
  $\Delta\tau$ (and its active span at that remaining time). Resolves the initial zero-latency
  cascade for carried work, firing already-charged LIF accumulators before pending tokens consume
  activation fuel.
- Stage 1 (External Inflows and Input Cascade): Steps every open `IN` channel via `inChannelStep`
  for any $\Delta\tau \ge 0$ (including $\Delta\tau = 0$, where `budget` is $0$). Clamps reported
  `supply` to $[0, \text{budget}]$ (or $[0, +\infty)$ when unbounded), injects positive external
  measure as a `CONTINUOUS` token into the entry node, and keeps upstream `inLocus` isolated from
  world-owned `outLocus`. Applies whole-tick LIF decay in `FIXED` mode when $\Delta\tau > 0$, then
  resolves the zero-latency input cascade.
- Stage 2 (Causal Wave, Bandwidth-Sliced Settlement, and Sink Flush): Advances ready
  finite-bandwidth internal pipes (only when $\Delta\tau > 0$) and open `OUT(concept)` channels
  with positive buffer in condensation-DAG causal rank order, resolving zero-latency cascades after
  each dispatch. Internal pipes accumulate weighted loci during refill and invoke `mergeLoci` once
  on positive discharge only when at least two entries have positive weight. Each `OUT(concept)`
  channel settles atomically by slicing $\Delta q$ from its buffer $Q$ using its effective
  bandwidth $B_{\text{eff}}$, available window $t_{\text{avail}} \in [0, \Delta\tau]$, and earlier
  current-tick discharge $D$ (per the World-Adapter boundary law), pre-splitting `FLOW`, and delivering
  the post-`FLOW` `budget` to `outChannelPulse` (instantaneous `PULSE` with $B_{\text{eff}} = +\infty$,
  no duration parameter, closing `DEPLETED`) or `outChannelStream` (continuous streams and
  finite-bandwidth carriers) while keeping `inLocus` and `outLocus` isolated. Held channels
  (remaining open with positive buffer after settlement) step at most once per tick, whereas
  drained channels remain eligible for contractive revisits within the same tick while unbounded
  ($B_{\text{eff}} = +\infty$) or while remaining available-window capacity
  $B_{\text{eff}} \cdot t_{\text{avail}} - D$ is positive, bounded by activation fuel and
  `quantumEpsilon`. A finite-bandwidth channel whose current available-window capacity is
  exhausted ($D > 0$ and $D \ge B_{\text{eff}} \cdot t_{\text{avail}}$) is skipped with zero
  additional debit while that window remains exhausted (keeping excess buffered), whereas a
  subsequent arrival with larger remaining time can extend $t_{\text{avail}}$ on a drained
  channel (preserving the separate single-step rule for channels held after settlement). Zero-time refusals and non-consuming `MATCH` deliveries record
  visited action nodes and loci to prevent zero-time livelocks. After the wave, resolves any
  remaining cascade, applies exact-substep tail LIF decay in `EXACT_SUBSTEP` mode when
  $\Delta\tau > 0$, performs one logical coalesced `outChannelStream` flush per stream origin per
  tick for every open persistent continuous `OUT(NONE)` sink with positive pending measure, and
  reports `ACTIVATION_LIMIT_HIT` via `diagnostic` if activation fuel reached zero while unfinished
  work remains.
- Stage 3 (Drained Closure and Termination): Closes drained discrete `OUT(concept)` channels with
  `outChannelClose(DEPLETED)` once empty. A drained continuous `OUT(concept)` channel closes via
  `outChannelClose(DEPLETED)` if and only if $\Delta\tau > 0$ and either no further feed is
  possible (no open `IN` channel, positive-backlog internal pipe, positive-buffer open
  `OUT(concept)` channel, or upstream truncation/pending work) or the channel was not fed during
  the current tick without upstream truncation (activation-limit hit, pending tokens, or ready LIF
  nodes); zero-duration steps ($\Delta\tau = 0$) therefore protect open continuous `OUT(concept)`
  channels from ordinary depletion closure. Empty persistent `OUT(NONE)` sinks retire internally
  without callbacks when no active source remains (including leaking charged LIF accumulators), or
  when $\Delta\tau > 0$ and unfed without upstream truncation. Finally, after drained closure and
  empty sink retirement, evaluates keep-alive liveness; when no live work remains, flushes any
  remaining non-leaking dead-state accumulator residue to terminal `OUT(NONE)` via
  `outChannelPulse` and transitions the Execution to `FINISHED`.

In `EXACT_SUBSTEP` mode, continuous tokens carry an active sub-interval within the tick, whereas
pulses have zero span. Substeps run chronologically across subthreshold pulses, LIF threshold
crossings, and input start/end boundaries. Ties favor nodes with no pending tokens at proper
upstream nodes, and then direct events over passive boundaries. Across positive decay intervals,
a leaky subthreshold LIF decays normally while upstream supply remains live, or flushes when
upstream is dead and the decayed remainder falls below the relative dust cutoff. -/
@[ogmr_def runtimeLifecycle 15 lifecycle_tick "Four-Stage Tick Execution Pipeline"]
def stepRunCore {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat) :
    VerifiedRun cg W Locus :=
  if vr.run.status ≠ .active then vr
  else
    let dt := clampNonneg dTau
    letIn (stepRunStage2 clex adp cfg (stepRunStage1 clex adp cfg (stepRunStage0 clex adp cfg vr dt) dt) dt) fun st2 =>
    vrCheckTerminationAndFlush adp (vrCloseDrainedChannels adp st2.1 dt st2.2)

def stepRunChecked {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (dTau : Rat) :
    Except ApiStatus (VerifiedRun cg W Locus) :=
  if dTau < 0 then
    .error .invalidArgument
  else if vr.run.status ≠ .active then
    .error .invalidState
  else
    .ok (stepRunCore clex cg adp cfg vr dTau)

/-- Step helpers for `cancelRunCore` closing each open `IN` and `OUT(concept)` channel, and
    internally retiring `OUT(NONE)` streams with zero callbacks. -/
def cancelInStep {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (acc : W × List (InChState nM nCV Locus)) (c : InChState nM nCV Locus) :
    W × List (InChState nM nCV Locus) :=
  if !c.closed then
    let w' := adp.inChannelClose acc.1
      { channelId := c.channelId, measureId := c.measureId
      , reason := .cancelled, inLocus := c.inLocus, outLocus := c.effOutLocus, sourceTag := sourceTag }
    (w', acc.2 ++ [{ c with closed := true }])
  else (acc.1, acc.2 ++ [c])

def cancelOutStep {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (acc : W × List (OutChState nM nC nCV Locus)) (c : OutChState nM nC nCV Locus) :
    W × List (OutChState nM nC nCV Locus) :=
  if !c.closed then
    let w' := adp.outChannelClose acc.1
      { channelId := c.channelId, measureId := c.measureId
      , conceptId := c.conceptId, reason := .cancelled, params := c.params
      , inLocus := c.inLocus, outLocus := c.effOutLocus, sourceTag := sourceTag }
    (w', acc.2 ++ [{ c with closed := true }])
  else (acc.1, acc.2 ++ [c])

def cancelUnhandledStep {nM : Nat} {W Locus : Type}
    (acc : W × List (UnhandledChState nM Locus)) (u : UnhandledChState nM Locus) :
    W × List (UnhandledChState nM Locus) :=
  if !u.closed then (acc.1, acc.2 ++ [{ u with closed := true }])
  else (acc.1, acc.2 ++ [u])

/-- Drain one positive physical residual item into the `cancelled` ledger column and invoke
    `adp.cancelResidual` with its exact topology-agnostic payload. Zero-amount items are no-ops. -/
def cancelDrainItem {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (m : Fin nM) (amt : Rat) (loc : Locus)
    (acc : W × (Fin nM → MeasureLedger Rat)) :
    W × (Fin nM → MeasureLedger Rat) :=
  if amt > 0 then
    let w' := adp.cancelResidual acc.1
      { measureId := m, amount := amt, locus := loc, sourceTag := sourceTag }
    (w', ledgerCancel acc.2 m amt)
  else acc

/-- Pass A (`outChannels`): drain positive buffered measure in channel creation order. -/
def cancelDrainOutStep {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (acc : W × (Fin nM → MeasureLedger Rat)) (c : OutChState nM nC nCV Locus) :
    W × (Fin nM → MeasureLedger Rat) :=
  cancelDrainItem adp sourceTag c.measureId c.q c.effOutLocus acc

/-- Pass B (`nodeAcc`): drain positive node accumulators in `0 .. nCV - 1` order. -/
def cancelDrainNodeStep {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat) (initLocus : Locus)
    (nodeAcc : Fin nCV → Rat) (nodeLocus : Fin nCV → Option Locus)
    (acc : W × (Fin nM → MeasureLedger Rat)) (v : Fin nCV) :
    W × (Fin nM → MeasureLedger Rat) :=
  cancelDrainItem adp sourceTag (cg.nodes v).measure (nodeAcc v) ((nodeLocus v).getD initLocus) acc

/-- Pass C (`intBufs`): drain positive internal pipe buffers in first-arrival creation order. -/
def cancelDrainIntBufStep {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (acc : W × (Fin nM → MeasureLedger Rat)) (b : IntBuf nM nCV Locus) :
    W × (Fin nM → MeasureLedger Rat) :=
  cancelDrainItem adp sourceTag b.measureId b.q b.locus acc

/-- Pass D (`pendingTokens`): drain positive in-flight tokens in head-to-tail order. -/
def cancelDrainTokStep {nM nC nCV : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (acc : W × (Fin nM → MeasureLedger Rat)) (t : Token nM nCV Locus) :
    W × (Fin nM → MeasureLedger Rat) :=
  cancelDrainItem adp sourceTag t.measureId t.amount t.locus acc

theorem cancelDrainItem_ledger {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (m0 : Fin nM) (amt : Rat) (loc : Locus)
    (hamt : (0 : Rat) ≤ amt)
    (w : W) (L : Fin nM → MeasureLedger Rat) (m : Fin nM) :
    (cancelDrainItem adp sourceTag m0 amt loc (w, L)).2 m =
      { L m with cancelled := (L m).cancelled + (if m0 = m then amt else 0) } := by
  unfold cancelDrainItem
  by_cases hgt : amt > 0
  · simp only [hgt, ↓reduceIte, ledgerCancel]
    by_cases hm : m = m0
    · subst hm; simp only [↓reduceIte]; rfl
    · have hne : m0 ≠ m := fun he => hm he.symm
      simp only [hm, hne, ↓reduceIte, Rat.add_zero]
  · have hzero : amt = 0 := Rat.le_antisymm (Rat.not_lt.mp hgt) hamt
    simp only [hgt, ↓reduceIte]
    rw [hzero]
    split <;> simp [Rat.add_zero]

theorem cancelDrainFold_ledger {α : Type} {nM nC : Nat} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (sourceTag : Nat)
    (meas : α → Fin nM) (qty : α → Rat) (loc : α → Locus)
    (xs : List α) (hxs : ∀ x ∈ xs, (0 : Rat) ≤ qty x) :
    ∀ (w : W) (L : Fin nM → MeasureLedger Rat) (m : Fin nM),
      (xs.foldl (fun acc x => cancelDrainItem adp sourceTag (meas x) (qty x) (loc x) acc) (w, L)).2 m =
        { L m with cancelled := (L m).cancelled + sumByMeasure meas qty xs m } := by
  induction xs with
  | nil =>
    intro w L m
    simp [sumByMeasure, Rat.add_zero]
  | cons x rest ih =>
    intro w L m
    rw [sumByMeasure_cons]
    simp only [List.foldl_cons]
    have hx0 : (0 : Rat) ≤ qty x := hxs x (List.Mem.head _)
    have hrest : ∀ y ∈ rest, (0 : Rat) ≤ qty y := fun y hy => hxs y (List.Mem.tail _ hy)
    let p1 := cancelDrainItem adp sourceTag (meas x) (qty x) (loc x) (w, L)
    have hp1 : p1.2 m = { L m with cancelled := (L m).cancelled + (if meas x = m then qty x else 0) } :=
      cancelDrainItem_ledger adp sourceTag (meas x) (qty x) (loc x) hx0 w L m
    have hih := ih hrest p1.1 p1.2 m
    change (rest.foldl (fun acc y => cancelDrainItem adp sourceTag (meas y) (qty y) (loc y) acc) (p1.1, p1.2)).2 m = _
    rw [hih, hp1]
    simp only [Rat.add_assoc]

/-- Clean Execution cancellation: closes all open `IN` (`inChannelClose`) and `OUT(concept)`
    (`outChannelClose`) channels with `CloseReason.cancelled` and their live `(inLocus, outLocus)`
    fibers, retires continuous `OUT(NONE)` streams internally, drains all positive held residual
    measure in deterministic 4-pass order (`outChannels`, `nodeAcc`, `intBufs`, `pendingTokens`)
    into the `cancelled` ledger column while invoking `cancelResidual` per positive item, zeros
    every physical store, and invokes zero step callbacks. -/
def cancelRunCore {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) : VerifiedRun cg W Locus :=
  if vr.run.status ≠ .active then vr
  else
    let inStep := cancelInStep adp vr.run.sourceTag
    let outStep := cancelOutStep adp vr.run.sourceTag
    let unhStep := cancelUnhandledStep (nM := nM) (W := W) (Locus := Locus)
    let res1 := vr.run.inChannels.foldl inStep (vr.world, [])
    let res2 := vr.run.outChannels.foldl outStep (res1.1, [])
    let res3 := vr.run.unhandledChs.foldl unhStep (res2.1, [])
    let wlA := vr.run.outChannels.foldl (cancelDrainOutStep adp vr.run.sourceTag) (res3.1, vr.run.ledger)
    let wlB := (List.finRange nCV).foldl
      (cancelDrainNodeStep cg adp vr.run.sourceTag vr.run.initLocus vr.run.nodeAcc vr.run.nodeLocus) wlA
    let wlC := vr.run.intBufs.foldl (cancelDrainIntBufStep adp vr.run.sourceTag) wlB
    let wlD := vr.run.pendingTokens.foldl (cancelDrainTokStep adp vr.run.sourceTag) wlC
    let r' : RunState nM nC nCV Locus :=
      { vr.run with
          status := .cancelled
        , nodeAcc := fun _ => 0
        , nodeCleanAcc := fun _ => 0
        , intBufs := vr.run.intBufs.map (fun b => { b with q := 0, arrivals := [] })
        , inChannels := res1.2
        , outChannels := res2.2.map (fun c => { c with q := 0 })
        , unhandledChs := res3.2
        , pendingTokens := []
        , ledger := wlD.2 }
    { world := wlD.1
    , run := r'
    , inv := by
        have hLedA : ∀ m : Fin nM, wlA.2 m =
            { vr.run.ledger m with cancelled := (vr.run.ledger m).cancelled + sumOutBufs vr.run.outChannels m } :=
          fun m => cancelDrainFold_ledger adp vr.run.sourceTag OutChState.measureId OutChState.q OutChState.effOutLocus
            vr.run.outChannels vr.inv.2.1.2.2.1 res3.1 vr.run.ledger m
        have hLedB : ∀ m : Fin nM, wlB.2 m =
            { wlA.2 m with cancelled := (wlA.2 m).cancelled + sumNodesAcc cg vr.run.nodeAcc m } :=
          fun m => cancelDrainFold_ledger adp vr.run.sourceTag
            (fun v => (cg.nodes v).measure) vr.run.nodeAcc (fun v => (vr.run.nodeLocus v).getD vr.run.initLocus)
            (List.finRange nCV) (fun v _ => (vr.inv.2.1.1 v).1) wlA.1 wlA.2 m
        have hLedC : ∀ m : Fin nM, wlC.2 m =
            { wlB.2 m with cancelled := (wlB.2 m).cancelled + sumIntBufs vr.run.intBufs m } :=
          fun m => cancelDrainFold_ledger adp vr.run.sourceTag IntBuf.measureId IntBuf.q IntBuf.locus
            vr.run.intBufs vr.inv.2.1.2.1 wlB.1 wlB.2 m
        have hLedD : ∀ m : Fin nM, wlD.2 m =
            { wlC.2 m with cancelled := (wlC.2 m).cancelled + sumTokens vr.run.pendingTokens m } :=
          fun m => cancelDrainFold_ledger adp vr.run.sourceTag Token.measureId Token.amount Token.locus
            vr.run.pendingTokens vr.inv.2.1.2.2.2.1 wlC.1 wlC.2 m
        have hLedFinal : ∀ m : Fin nM, r'.ledger m =
            { vr.run.ledger m with cancelled := (vr.run.ledger m).cancelled + physicalHeld cg vr.run m } := by
          intro m
          dsimp only [r']
          rw [hLedD m, hLedC m, hLedB m, hLedA m]
          dsimp only [physicalHeld]
          congr 1
          have hrearr : ∀ (c0 O N I T : Rat), (((c0 + O) + N) + I) + T = c0 + (((N + I) + O) + T) := by
            intro c0 O N I T
            calc (((c0 + O) + N) + I) + T
                = ((c0 + (O + N)) + I) + T := by rw [Rat.add_assoc c0 O N]
              _ = ((c0 + (N + O)) + I) + T := by rw [Rat.add_comm O N]
              _ = (c0 + ((N + O) + I)) + T := by rw [Rat.add_assoc c0 (N + O) I]
              _ = (c0 + (N + (O + I))) + T := by rw [Rat.add_assoc N O I]
              _ = (c0 + (N + (I + O))) + T := by rw [Rat.add_comm O I]
              _ = (c0 + ((N + I) + O)) + T := by rw [← Rat.add_assoc N I O]
              _ = c0 + (((N + I) + O) + T) := by rw [Rat.add_assoc c0 ((N + I) + O) T]
          exact hrearr _ _ _ _ _
        have hHeld0 : ∀ m : Fin nM, physicalHeld cg r' m = 0 := by
          intro m
          dsimp only [r', physicalHeld]
          have hN0 : sumNodesAcc cg (fun _ => 0) m = 0 :=
            sumByMeasure_zero (fun v => (cg.nodes v).measure) (fun _ => (0 : Rat)) (List.finRange nCV) m (fun _ _ => rfl)
          have hI0 : sumIntBufs (vr.run.intBufs.map (fun b => { b with q := 0, arrivals := [] })) m = 0 :=
            sumByMeasure_zero IntBuf.measureId IntBuf.q _ m (fun b hb => by
              rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; rfl)
          have hO0 : sumOutBufs (res2.2.map (fun c => { c with q := 0 })) m = 0 :=
            sumByMeasure_zero OutChState.measureId OutChState.q _ m (fun c hc => by
              rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; rfl)
          have hT0 : sumTokens ([] : List (Token nM nCV Locus)) m = 0 := rfl
          rw [hN0, hI0, hO0, hT0]
          decide +kernel
        have hBal : ∀ m : Fin nM, LedgerBalanced (r'.ledger m) (physicalHeld cg r' m) := by
          intro m
          rw [hHeld0 m, hLedFinal m]
          have hb := vr.inv.1 m
          unfold LedgerBalanced at hb ⊢
          change (vr.run.ledger m).inflow + (vr.run.ledger m).convIn =
                 ((((vr.run.ledger m).absorbed + physicalHeld cg vr.run m) + (vr.run.ledger m).unhandled) +
                  (vr.run.ledger m).cancelled) + (vr.run.ledger m).convOut at hb
          change (vr.run.ledger m).inflow + (vr.run.ledger m).convIn =
                 ((((vr.run.ledger m).absorbed + 0) + (vr.run.ledger m).unhandled) +
                  ((vr.run.ledger m).cancelled + physicalHeld cg vr.run m)) + (vr.run.ledger m).convOut
          rw [hb, Rat.add_zero]
          congr 1
          have hrearr : ∀ (A H U C : Rat), ((A + H) + U) + C = (A + U) + (C + H) := by
            intro A H U C
            rw [Rat.add_assoc A H U, Rat.add_comm H U, ← Rat.add_assoc A U H,
                Rat.add_assoc (A + U) H C, Rat.add_comm H C]
          exact hrearr _ _ _ _
        have hI' : ∀ b ∈ r'.intBufs, (0 : Rat) ≤ b.q := by
          intro b hb; rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; exact Rat.le_refl
        have hO' : ∀ c ∈ r'.outChannels, (0 : Rat) ≤ c.q := by
          intro c hc; rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; exact Rat.le_refl
        have hL' : ∀ m : Fin nM, LedgerNonneg (r'.ledger m) := by
          intro m
          rw [hLedFinal m]
          have hl := vr.inv.2.1.2.2.2.2.1 m
          exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1,
                 r_add_nonneg hl.2.2.2.2.2 (physicalHeld_nonneg cg vr.run vr.inv.2.1 m)⟩
        have hU' : UnhandledNonneg r' :=
          foldl_snoc_forall
            (fun (u : UnhandledChState nM Locus) => (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt)
            (fun (u : UnhandledChState nM Locus) => (0 : Rat) ≤ u.pendingAmt ∧ (0 : Rat) ≤ u.pendingDt) unhStep
            (fun acc u hu => by
              dsimp only [unhStep, cancelUnhandledStep]; split
              · exact ⟨_, { u with closed := true }, rfl, hu⟩
              · exact ⟨_, u, rfl, hu⟩)
            vr.run.unhandledChs res2.1 [] (fun _ h => by cases h) vr.inv.2.1.2.2.2.2.2
        have hCl' : ClosedOutZeroQ r' := by
          intro c hc _
          rcases List.mem_map.mp hc with ⟨_, _, rfl⟩
          rfl
        refine ⟨hBal,
                ⟨fun _ => ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl⟩, hI', hO', (fun _ h => by cases h), hL', hU'⟩,
                hCl', ?_⟩
        refine channelIdInv_of_same_ids vr.run r' rfl ?_ ?_ ?_ vr.inv.2.2.2
        · simpa [r', res1] using foldl_snoc_map_id InChState.channelId inStep
            (fun acc c => by dsimp only [inStep, cancelInStep]; split; exact ⟨{ c with closed := true }, rfl, rfl⟩; exact ⟨c, rfl, rfl⟩)
            vr.run.inChannels vr.world []
        · dsimp only [r']; rw [List.map_map]
          have hcomp : (OutChState.channelId ∘ fun c : OutChState nM nC nCV Locus => { c with q := 0 }) = OutChState.channelId := rfl
          rw [hcomp]
          simpa [res2] using foldl_snoc_map_id OutChState.channelId outStep
            (fun acc c => by dsimp only [outStep, cancelOutStep]; split; exact ⟨{ c with closed := true }, rfl, rfl⟩; exact ⟨c, rfl, rfl⟩)
            vr.run.outChannels res1.1 []
        · simpa [r', res3] using foldl_snoc_map_id UnhandledChState.channelId unhStep
            (fun acc u => by dsimp only [unhStep, cancelUnhandledStep]; split; exact ⟨{ u with closed := true }, rfl, rfl⟩; exact ⟨u, rfl, rfl⟩)
            vr.run.unhandledChs res2.1 [] }

theorem cancelRunCore_physicalHeld_zero {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) (hact : vr.run.status = .active) (m : Fin nM) :
    physicalHeld cg (cancelRunCore cg adp vr).run m = 0 := by
  have hne : ¬ (vr.run.status ≠ .active) := fun h => h hact
  unfold cancelRunCore; simp only [hne, ↓reduceIte, physicalHeld]
  have hN0 : sumNodesAcc cg (fun _ => 0) m = 0 :=
    sumByMeasure_zero (fun v => (cg.nodes v).measure) (fun _ => (0 : Rat)) (List.finRange nCV) m (fun _ _ => rfl)
  have hI0 : sumIntBufs (vr.run.intBufs.map (fun b => { b with q := 0, arrivals := [] })) m = 0 :=
    sumByMeasure_zero IntBuf.measureId IntBuf.q _ m (fun b hb => by
      rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; rfl)
  have hO0 : sumOutBufs ((vr.run.outChannels.foldl (cancelOutStep adp vr.run.sourceTag)
      ((vr.run.inChannels.foldl (cancelInStep adp vr.run.sourceTag) (vr.world, [])).1, [])).2.map
      (fun c => { c with q := 0 })) m = 0 :=
    sumByMeasure_zero OutChState.measureId OutChState.q _ m (fun c hc => by
      rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; rfl)
  have hT0 : sumTokens ([] : List (Token nM nCV Locus)) m = 0 := rfl
  rw [hN0, hI0, hO0, hT0]
  decide +kernel

theorem cancelRunCore_ledger_eq {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) (hact : vr.run.status = .active) (m : Fin nM) :
    (cancelRunCore cg adp vr).run.ledger m =
      { vr.run.ledger m with cancelled := (vr.run.ledger m).cancelled + physicalHeld cg vr.run m } := by
  have hne : ¬ (vr.run.status ≠ .active) := fun h => h hact
  unfold cancelRunCore; simp only [hne, ↓reduceIte]
  let res1 := vr.run.inChannels.foldl (cancelInStep adp vr.run.sourceTag) (vr.world, [])
  let res2 := vr.run.outChannels.foldl (cancelOutStep adp vr.run.sourceTag) (res1.1, [])
  let res3 := vr.run.unhandledChs.foldl (cancelUnhandledStep (nM := nM) (W := W) (Locus := Locus)) (res2.1, [])
  let wlA := vr.run.outChannels.foldl (cancelDrainOutStep adp vr.run.sourceTag) (res3.1, vr.run.ledger)
  let wlB := (List.finRange nCV).foldl
    (cancelDrainNodeStep cg adp vr.run.sourceTag vr.run.initLocus vr.run.nodeAcc vr.run.nodeLocus) wlA
  let wlC := vr.run.intBufs.foldl (cancelDrainIntBufStep adp vr.run.sourceTag) wlB
  let wlD := vr.run.pendingTokens.foldl (cancelDrainTokStep adp vr.run.sourceTag) wlC
  have hLedA : wlA.2 m =
      { vr.run.ledger m with cancelled := (vr.run.ledger m).cancelled + sumOutBufs vr.run.outChannels m } :=
    cancelDrainFold_ledger adp vr.run.sourceTag OutChState.measureId OutChState.q OutChState.effOutLocus
      vr.run.outChannels vr.inv.2.1.2.2.1 res3.1 vr.run.ledger m
  have hLedB : wlB.2 m =
      { wlA.2 m with cancelled := (wlA.2 m).cancelled + sumNodesAcc cg vr.run.nodeAcc m } :=
    cancelDrainFold_ledger adp vr.run.sourceTag
      (fun v => (cg.nodes v).measure) vr.run.nodeAcc (fun v => (vr.run.nodeLocus v).getD vr.run.initLocus)
      (List.finRange nCV) (fun v _ => (vr.inv.2.1.1 v).1) wlA.1 wlA.2 m
  have hLedC : wlC.2 m =
      { wlB.2 m with cancelled := (wlB.2 m).cancelled + sumIntBufs vr.run.intBufs m } :=
    cancelDrainFold_ledger adp vr.run.sourceTag IntBuf.measureId IntBuf.q IntBuf.locus
      vr.run.intBufs vr.inv.2.1.2.1 wlB.1 wlB.2 m
  have hLedD : wlD.2 m =
      { wlC.2 m with cancelled := (wlC.2 m).cancelled + sumTokens vr.run.pendingTokens m } :=
    cancelDrainFold_ledger adp vr.run.sourceTag Token.measureId Token.amount Token.locus
      vr.run.pendingTokens vr.inv.2.1.2.2.2.1 wlC.1 wlC.2 m
  change wlD.2 m = _
  rw [hLedD, hLedC, hLedB, hLedA]
  dsimp only [physicalHeld]
  congr 1
  have hrearr : ∀ (c0 O N I T : Rat), (((c0 + O) + N) + I) + T = c0 + (((N + I) + O) + T) := by
    intro c0 O N I T
    calc (((c0 + O) + N) + I) + T
        = ((c0 + (O + N)) + I) + T := by rw [Rat.add_assoc c0 O N]
      _ = ((c0 + (N + O)) + I) + T := by rw [Rat.add_comm O N]
      _ = (c0 + ((N + O) + I)) + T := by rw [Rat.add_assoc c0 (N + O) I]
      _ = (c0 + (N + (O + I))) + T := by rw [Rat.add_assoc N O I]
      _ = (c0 + (N + (I + O))) + T := by rw [Rat.add_comm O I]
      _ = (c0 + ((N + I) + O)) + T := by rw [← Rat.add_assoc N I O]
      _ = c0 + (((N + I) + O) + T) := by rw [Rat.add_assoc c0 ((N + I) + O) T]
  exact hrearr _ _ _ _ _

def runStepsCore {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun cg W Locus) (schedule : List ((W → W) × Rat)) :
    VerifiedRun cg W Locus :=
  schedule.foldl (fun cur (mutW, dt) =>
    let curW : VerifiedRun cg W Locus := { cur with world := mutW cur.world }
    stepRunCore clex cg adp cfg curW dt) vr

def cancelRunChecked {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus) :
    Except ApiStatus (VerifiedRun cg W Locus) :=
  if vr.run.status ≠ .active then
    .error .invalidState
  else
    .ok (cancelRunCore cg adp vr)

/-! ## Surface Wrappers (`FlowGraph` → Lowered `CoreGraph`) -/

def createRun {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (w0 : W) (initLocus : Locus) (sourceTag : Nat := 0) (runId : Nat := 1) :
    VerifiedRun (lowerGraph clex g) W Locus :=
  createRunCore (lowerGraph clex g) w0 initLocus sourceTag runId

def stepRun {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) (dTau : Rat) :
    VerifiedRun (lowerGraph clex g) W Locus :=
  stepRunCore clex (lowerGraph clex g) adp cfg vr dTau

def cancelRun {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) : VerifiedRun (lowerGraph clex g) W Locus :=
  cancelRunCore (lowerGraph clex g) adp vr

def stepRunApi {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) (dTau : Rat) :
    Except ApiStatus (VerifiedRun (lowerGraph clex g) W Locus) :=
  stepRunChecked clex (lowerGraph clex g) adp cfg vr dTau

def cancelRunApi {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) :
    Except ApiStatus (VerifiedRun (lowerGraph clex g) W Locus) :=
  cancelRunChecked (lowerGraph clex g) adp vr

def runSteps {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (vr : VerifiedRun (lowerGraph clex g) W Locus) (schedule : List ((W → W) × Rat)) :
    VerifiedRun (lowerGraph clex g) W Locus :=
  runStepsCore clex (lowerGraph clex g) adp cfg vr schedule

end OGMR
