import OGMR.Spec.Attr
import OGMR.Runtime.Adapter
import OGMR.Runtime.Graph
import OGMR.Interface.Authoring

/-!
  # OGMR.Interface.AdapterSpecialization — Adapter Specialization, Strict Coverage & Locus Dispatch

  Formalizes the additive Adapter Specialization model:
  1. Configurable 5-bit `AdapterStrictFlags` (`strictIn`, `strictOutConcept`,
     `strictOutConceptExact`, `strictOutNone`, `strictLocusTotal`), presets (`strictNone = 0`,
     `strictDefault = 3`, `strictAll = 31`), and exact mask validation on `[0, 31]`;
  2. Total-order handler resolution over `(LocusTag, MeasureId, ConceptId)` with zero diamond
     ambiguity (`(L != 0, 0, 0)` forbidden for `OUT(NONE)`), monotone fallback narrowing under
     stronger strict flags, and `strictOutConceptExact` implying `strictOutConcept`;
  3. Complete static pre-flight graph coverage (`AdapterValidForGraph`, connected directly to
     binary64-projected Core IR via `snapFlowGraphExitWeights`), capturing all 5 exact runtime
     `OUT(NONE)` emission sources (incomplete projected routing splits, LIF threshold/leak,
     lossy conversion hops including intermediate hop source measures, zero-latency cycle cutoff
     on non-LIF reachability AND blocked concept re-entry on positive-weight infinite-bandwidth
     cycles including LIF-mediated cycles, and `OUT_NONE` policy bypass), plus kernel-checked
     `0.1 + 0.9` binary64 projection regression parity across `NONE`, `MATCH`, and `REST` exits;
  4. Runtime `UNHANDLED_LOCUS` settlement across all three roles (`OUT(concept)` under `.rest`
     with `FlowKind` preservation and `.outNone`, `IN` zero-supply closure, and `OUT(NONE)` direct
     `dissipated` ledger credit) with exact conservation and non-negativity;
  5. Stateful channel handler-pinning machine proving that open-time classification of initial
     `inLocus` pins the resolved handler across arbitrary subsequent continuous `inLocus` refills
     and `outLocus` updates, preserving 1:1 `open`-to-`close` pairing on normal close and cancel,
     zero teardown callbacks on release, and zero `open`/`close` callbacks on unhandled opens;
  6. Unclassified invariance under arbitrary non-zero (`L != 0`) handler modifications for any
     `strictFlags`, exact v1.0 callback-bundle identity under `ofGlobalAdapter`, and deterministic
     per-locus `mergeLoci` dispatch with explicit rejection fallback directly to `maxWeightLocus`.
-/

namespace OGMR.AdapterSpec

open OGMR

/-- Named bitmask constants for strict adapter-coverage flags (mirrors the Tier 3 bitmask enum). -/
inductive AdapterStrictFlagValue where
  | none
  | in_
  | outConcept
  | outConceptExact
  | outNone
  | locusTotal
  | default_
  | all
  deriving DecidableEq, Repr, Inhabited

/-- Five-bit configuration controlling which fallback handlers are permitted during both static
    graph coverage validation and runtime handler resolution. -/
structure AdapterStrictFlags where
  strictIn              : Bool := false
  strictOutConcept      : Bool := false
  strictOutConceptExact : Bool := false
  strictOutNone         : Bool := false
  strictLocusTotal      : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Encodes `AdapterStrictFlags` into its 5-bit unsigned mask in `[0, 31]`. -/
def AdapterStrictFlags.toMask (f : AdapterStrictFlags) : Nat :=
  (if f.strictIn then 1 else 0) +
  (if f.strictOutConcept then 2 else 0) +
  (if f.strictOutConceptExact then 4 else 0) +
  (if f.strictOutNone then 8 else 0) +
  (if f.strictLocusTotal then 16 else 0)

/-- Decodes a raw bitmask into `AdapterStrictFlags`, returning `none` if any bit above bit 4
    (`mask > 31`) is set. -/
def AdapterStrictFlags.fromMask (mask : Nat) : Option AdapterStrictFlags :=
  if mask > 31 then none
  else some {
    strictIn              := (mask % 2 == 1)
    strictOutConcept      := ((mask / 2) % 2 == 1)
    strictOutConceptExact := ((mask / 4) % 2 == 1)
    strictOutNone         := ((mask / 8) % 2 == 1)
    strictLocusTotal      := ((mask / 16) % 2 == 1)
  }

/-- All strict flags disabled (mask `0`, v1.0-compatible default). -/
def AdapterStrictFlags.strictNone : AdapterStrictFlags := {}

/-- Recommended strict preset enabling `strictIn | strictOutConcept` (mask `3`). -/
def AdapterStrictFlags.strictDefault : AdapterStrictFlags :=
  { strictIn := true, strictOutConcept := true }

/-- All five strict flags enabled (`0x1F` = `31`). -/
def AdapterStrictFlags.strictAll : AdapterStrictFlags :=
  { strictIn := true, strictOutConcept := true, strictOutConceptExact := true,
    strictOutNone := true, strictLocusTotal := true }

/-- Bitwise strength ordering on strict flags: `a ≤ b` means every restriction enabled in `a`
    is also enabled in `b`. -/
def AdapterStrictFlags.le (a b : AdapterStrictFlags) : Prop :=
  (a.strictIn = true → b.strictIn = true) ∧
  (a.strictOutConcept = true → b.strictOutConcept = true) ∧
  (a.strictOutConceptExact = true → b.strictOutConceptExact = true) ∧
  (a.strictOutNone = true → b.strictOutNone = true) ∧
  (a.strictLocusTotal = true → b.strictLocusTotal = true)

/-- Runtime policy controlling how arriving `OUT(concept)` measure is routed when no registered
    handler matches the classified `(LocusTag, MeasureId, ConceptId)` at channel open. -/
inductive UnhandledLocusPolicy where
  | rest
  | outNone
  deriving DecidableEq, Repr, Inhabited

/-- Dimensionless host-assigned locus classification tag (`0` denotes wildcard / unclassified;
    non-zero tags identify locus-specific handler specializations). -/
abbrev LocusTag := Nat

/-- Unified handler bundle for specialized `IN` entries (optional `open`/`close`, required `step`). -/
structure InHandler (nM : Nat) (W Locus : Type) where
  openFn  : W → InChannelOpenInfo nM Locus → W × OpenReply Locus := fun w _ => (w, {})
  stepFn  : W → InChannelStepInfo nM Locus → W × InStepReply Locus
  closeFn : W → InChannelCloseInfo nM Locus → W := fun w _ => w

/-- Unified handler bundle for specialized `OUT(concept)` channels (all 4 callbacks required). -/
structure OutConceptHandler (nM nC : Nat) (W Locus : Type) where
  openFn   : W → OutChannelOpenInfo nM nC Locus → W × OpenReply Locus
  pulseFn  : W → OutChannelPulseInfo nM nC Locus → W × OutStepReply Locus
  streamFn : W → OutChannelStreamInfo nM nC Locus → W × OutStepReply Locus
  closeFn  : W → OutChannelCloseInfo nM nC Locus → W

/-- Unified handler bundle for specialized `OUT(NONE)` dissipation sinks (`pulse` and `stream`
    required; `open` and `close` are never invoked for `OUT(NONE)`). -/
structure OutNoneHandler (nM nC : Nat) (W Locus : Type) where
  pulseFn  : W → OutChannelPulseInfo nM nC Locus → W × OutStepReply Locus
  streamFn : W → OutChannelStreamInfo nM nC Locus → W × OutStepReply Locus

/-- Outcome of a `mergeLoci` or `mergeLociForLocus` callback: either `.accepted merged` (callback
    wrote to `LocusSink` and returned `true`) or `.rejected` (callback returned `false` or did not
    write to `LocusSink`, triggering deterministic first-maximum-weight fallback). -/
inductive MergeCallbackResult (Locus : Type) where
  | accepted (merged : Locus)
  | rejected
  deriving DecidableEq, Repr

/-- A `SpecializedAdapter` extends the stateless `Adapter` dispatch table with optional
`(LocusTag, MeasureId, ConceptId)` handler specializations, an optional stateless locus classifier
`classifyLocus`, configurable 5-bit `AdapterStrictFlags`, an `UnhandledLocusPolicy`, and optional
per-locus `mergeLoci` overrides.

- **Strict total-order precedence** (zero diamond ambiguity):
  - `OUT(concept)` for `(L, m, c)`: `(L, m, c)` (when `L != 0`) > `(L, 0, c)` (when `L != 0` and
    not `OUT_CONCEPT_EXACT`) > `(0, m, c)` > `(0, 0, c)` (when not `OUT_CONCEPT_EXACT`) > global
    `(0, 0, 0)` (when neither `OUT_CONCEPT` nor `OUT_CONCEPT_EXACT`).
  - `IN` for `(L, m)`: `(L, m)` (when `L != 0`) > `(0, m)` > global `(0, 0)` (when not `IN`).
  - `OUT(NONE)` for `(L, m)`: `(L, m, 0)` (when `L != 0`) > `(0, m, 0)` > default `OUT(NONE)`
    handler `(0, 0, 0)` > global `outChannelPulse`/`outChannelStream` (when not `OUT_NONE`).
    Registering `(L != 0, 0, 0)` for `OUT(NONE)` is forbidden, eliminating diamond ambiguity.
  - `mergeLoci`: when `entryCount < 2`, Core returns the deterministic `maxWeightLocus` result
    directly without invoking any merge callback; when `entryCount >= 2` and `classifyLocus` is
    present and all incoming entries classify to the same non-zero tag `L` with a registered
    `mergeLociForLocus(L)`, Core invokes that callback (falling back directly to
    first-maximum-weight if it returns `false` or omits `LocusSink.Write`); otherwise Core checks
    global `mergeLoci` and then first-maximum-weight.
- **Static pre-flight coverage on projected Core IR**: `Adapter.ValidateGraph` and
  `Execution.Create` evaluate coverage on the downward-projected graph (`snapFlowGraphExitWeights`)
  and verify `entryCount >= 1`, coverage of every automatic `IN` entry and `OUT(concept)` node,
  and coverage of all five static `OUT(NONE)` emission sources: (1) incomplete projected routing
  splits (`< 1` on conceptless `NONE` or concept `MATCH`/`REST`, including tolerated binary64
  sums such as `0.1 + 0.9` that snap below `1`), (2) LIF threshold storage or positive leakage
  (`threshold > 0` or `leak > 0`), (3) lossy measure conversion hops along positive-weight edges'
  canonical routes (including intermediate hop source measures attributed to the edge's source
  node), (4a) non-LIF nodes reachable along zero-latency positive-weight edges from any directed
  non-LIF zero-latency cycle (quantum cutoff) and (4b) concept nodes lying on any positive-weight
  infinite-bandwidth directed cycle including LIF-mediated cycles (blocked re-entry), and (5)
  concept nodes with uncovered `(0, m, c)` dispatch when `unhandledLocusPolicy = OUT_NONE`.
  Non-zero locus handlers (`L != 0`) never count toward static coverage when `classifyLocus` is
  absent or `LOCUS_TOTAL` is enabled.
- **Open-time channel handler pinning**: each channel classifies its initial `inLocus` once at
  channel open time (tag `0` when `classifyLocus` is absent) and pins the resolved handler for
  its entire `open -> step -> close` lifecycle; subsequent continuous refills (which may update
  `inLocus`) and `SetOutLocus` updates never reclassify or switch the pinned handler. If no
  handler matches at open time, Core emits `UNHANDLED_LOCUS` and applies `UnhandledLocusPolicy`
  without invoking `open` or `close`. -/
@[ogmr_def interfaceModel 20 iface_adapter_spec "Adapter Specialization, Strict Coverage, and Locus Dispatch"]
structure SpecializedAdapter (nM nC : Nat) (W Locus : Type) where
  strictFlags          : AdapterStrictFlags := {}
  unhandledLocusPolicy : UnhandledLocusPolicy := .rest
  classifyLocus        : Option (W → Locus → LocusTag) := none
  globalIn             : Option (InHandler nM W Locus) := none
  inHandlers           : LocusTag → Fin nM → Option (InHandler nM W Locus) := fun _ _ => none
  globalOut            : Option (OutConceptHandler nM nC W Locus) := none
  outExactHandlers     : LocusTag → Fin nM → Fin nC → Option (OutConceptHandler nM nC W Locus) := fun _ _ _ => none
  outWildcardHandlers  : LocusTag → Fin nC → Option (OutConceptHandler nM nC W Locus) := fun _ _ => none
  outNoneDefault       : Option (OutNoneHandler nM nC W Locus) := none
  outNoneHandlers      : LocusTag → Fin nM → Option (OutNoneHandler nM nC W Locus) := fun _ _ => none
  mergeLociGlobal      : Option (W → List (Locus × Rat) → W × MergeCallbackResult Locus) := none
  mergeLociForLocus    : LocusTag → Option (W → List (Locus × Rat) → W × MergeCallbackResult Locus) := fun _ => none
  onDiagnostic         : W → Diagnostic → W := fun w _ => w
  cancelResidual       : W → CancelResidualInfo nM Locus → W := fun w _ => w

/-- Returns the first `some` option from left to right. -/
def firstSome {α : Type} : Option α → Option α → Option α
  | some x, _ => some x
  | none, y   => y

private theorem firstSome_isSome_of_right {α : Type} (a b : Option α) (hb : b.isSome = true) :
    (firstSome a b).isSome = true := by
  cases a with
  | some _ => rfl
  | none   => exact hb

/-- Classifies a locus into its runtime `LocusTag` (`0` whenever `classifyLocus = none`). -/
def effectiveLocusTag {nM nC : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (w : W) (loc : Locus) : LocusTag :=
  match sa.classifyLocus with
  | none => 0
  | some f => f w loc

/-- Strict total-order `IN` handler resolution: `(L, m)` [when `L != 0`] > `(0, m)` > global `(0, 0)`
    [when `!strictIn`]. -/
def resolveIn {nM nC : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (L : LocusTag) (m : Fin nM) :
    Option (InHandler nM W Locus) :=
  let p1 := if L != 0 then sa.inHandlers L m else none
  let p2 := sa.inHandlers 0 m
  let p3 := if !sa.strictFlags.strictIn then sa.globalIn else none
  firstSome p1 (firstSome p2 p3)

/-- Strict total-order `OUT(concept)` handler resolution:
    `(L, m, c)` > `(L, 0, c)` [if `!strictOutConceptExact`] > `(0, m, c)` >
    `(0, 0, c)` [if `!strictOutConceptExact`] > global `(0, 0, 0)`
    [if `!strictOutConcept && !strictOutConceptExact`].
    First two entries are checked only when `L != 0`. -/
def resolveOutConcept {nM nC : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (L : LocusTag) (m : Fin nM) (c : Fin nC) :
    Option (OutConceptHandler nM nC W Locus) :=
  let allowWild := !sa.strictFlags.strictOutConceptExact
  let allowGlobal := !sa.strictFlags.strictOutConcept && !sa.strictFlags.strictOutConceptExact
  let p1 := if L != 0 then sa.outExactHandlers L m c else none
  let p2 := if L != 0 && allowWild then sa.outWildcardHandlers L c else none
  let p3 := sa.outExactHandlers 0 m c
  let p4 := if allowWild then sa.outWildcardHandlers 0 c else none
  let p5 := if allowGlobal then sa.globalOut else none
  firstSome p1 (firstSome p2 (firstSome p3 (firstSome p4 p5)))

/-- Strict total-order `OUT(NONE)` handler resolution:
    `(L, m, 0)` [when `L != 0`] > `(0, m, 0)` > default `(0, 0, 0)` > global `outPulse`/`outStream`
    [the latter two only when `!strictOutNone`]. -/
def resolveOutNone {nM nC : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (L : LocusTag) (m : Fin nM) :
    Option (OutNoneHandler nM nC W Locus) :=
  let p1 := if L != 0 then sa.outNoneHandlers L m else none
  let p2 := sa.outNoneHandlers 0 m
  let p3 :=
    if !sa.strictFlags.strictOutNone then
      firstSome sa.outNoneDefault (sa.globalOut.map fun g =>
        { pulseFn := g.pulseFn, streamFn := g.streamFn })
    else none
  firstSome p1 (firstSome p2 p3)

/-- Returns `some L` iff `tags` is non-empty, `L != 0`, and every element equals `L`. -/
def uniformNonZeroTag : List LocusTag → Option LocusTag
  | [] => none
  | t :: rest =>
    if t != 0 && rest.all (fun x => x == t) then some t else none

/-- Executes one `mergeLoci` callback, falling back directly to `maxWeightLocus` if `.rejected`. -/
def applyMergeCallback {W Locus : Type}
    (fn : W → List (Locus × Rat) → W × MergeCallbackResult Locus)
    (w : W) (fallback : Locus) (entries : List (Locus × Rat)) : W × Locus :=
  match fn w entries with
  | (w', .accepted loc) => (w', loc)
  | (w', .rejected)     => (w', maxWeightLocus fallback entries)

/-- Deterministic `mergeLoci` dispatch aligned with Tier 1 and native Core:
    - When `entries.length < 2`: returns `(w, maxWeightLocus fallback entries)` immediately with
      zero merge callback invocations;
    - When `entries.length >= 2`, `classifyLocus` is present, and all entries classify to the
      same non-zero tag `L` with a registered `mergeLociForLocus L`: invokes that callback
      (falling back directly to `maxWeightLocus` on `.rejected` without calling `mergeLociGlobal`);
    - Otherwise invokes `mergeLociGlobal` (or `maxWeightLocus` if absent/rejected). -/
def resolveMergeLoci {nM nC : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (w : W) (fallback : Locus)
    (entries : List (Locus × Rat)) : W × Locus :=
  if entries.length < 2 then
    (w, maxWeightLocus fallback entries)
  else
    let locusOverride :=
      match sa.classifyLocus with
      | none => none
      | some f =>
        match uniformNonZeroTag (entries.map fun p => f w p.1) with
        | some L => sa.mergeLociForLocus L
        | none   => none
    match firstSome locusOverride sa.mergeLociGlobal with
    | some fn => applyMergeCallback fn w fallback entries
    | none    => (w, maxWeightLocus fallback entries)

/-! ## Complete Static Coverage on Projected Core IR (`Adapter.ValidateGraph` / `Execution.Create`) -/

/-- A vertex `v` is an automatic `IN` entry iff it has no concept and zero incoming edges. -/
def isAutoInEntry {nM nC nV : Nat} (g : FlowGraph nM nC nV) (v : Fin nV) : Prop :=
  (g.nodes v).conceptId = none ∧ ∀ e ∈ g.edges, e.toNode ≠ v

/-- Sum of outgoing edge weights on `(v, ex)` in a (projected) flow graph. -/
def exitWeightSum {nM nC nV : Nat} (g : FlowGraph nM nC nV) (v : Fin nV) (ex : Option ExitKind) : Rat :=
  ((g.edges.filter fun e => decide (e.fromNode = v ∧ e.exit = ex)).map (·.weight)).foldl (· + ·) 0

/-- Source 1: Incomplete projected routing residual (`< 1` after binary64 1-ULP downward projection):
    conceptless node with `NONE` weight sum `< 1`, or concept node with `MATCH` or `REST` sum `< 1`. -/
def nodeHasIncompleteProjectedRouting {nM nC nV : Nat} (gProj : FlowGraph nM nC nV) (v : Fin nV) : Prop :=
  match (gProj.nodes v).conceptId with
  | none   => exitWeightSum gProj v none < 1
  | some _ => exitWeightSum gProj v (some .match_) < 1 ∨ exitWeightSum gProj v (some .rest) < 1

/-- Source 2: LIF threshold storage, terminal subthreshold drain, or positive leakage. -/
def nodeHasLifOrLeak {nM nC nV : Nat} (gProj : FlowGraph nM nC nV) (v : Fin nV) : Prop :=
  (0 : Rat) < (gProj.nodes v).threshold ∨ (0 : Rat) < (gProj.nodes v).leak

/-- Source 3: Lossy measure conversion hop along a positive-weight edge's canonical conversion route
    (including intermediate hop source measures `hop.u` with `hop.loss > 0`, attributed to `e.fromNode`). -/
def edgeHasLossyConversionHop {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (gProj : FlowGraph nM nC nV) (e : EdgeDef nV) (m : Fin nM) : Prop :=
  e ∈ gProj.edges ∧ (0 : Rat) < e.weight ∧
  ∃ route : ConvRoute nM,
    clex.routes (gProj.nodes e.fromNode).measure (gProj.nodes e.toNode).measure = some route ∧
    ∃ hop ∈ route.edges, hop.u = m ∧ (0 : Rat) < hop.loss

/-- Single zero-latency positive-weight step between two non-LIF vertices in `gProj`. -/
def ZlStep {nM nC nV : Nat} (gProj : FlowGraph nM nC nV) (u w : Fin nV) : Prop :=
  ∃ e ∈ gProj.edges,
    e.fromNode = u ∧ e.toNode = w ∧
    e.bandwidth = .infinite ∧ (0 : Rat) < e.weight ∧
    (gProj.nodes u).threshold = 0 ∧ (gProj.nodes w).threshold = 0

/-- Reflexive-transitive reachability along zero-latency positive-weight non-LIF edges. -/
inductive ZlReach {nM nC nV : Nat} (gProj : FlowGraph nM nC nV) : Fin nV → Fin nV → Prop where
  | refl (u : Fin nV) : ZlReach gProj u u
  | step {u w z : Fin nV} : ZlStep gProj u w → ZlReach gProj w z → ZlReach gProj u z

/-- Vertex `u` lies on a non-empty directed zero-latency positive-weight non-LIF cycle. -/
def inZeroLatencyCycle {nM nC nV : Nat} (gProj : FlowGraph nM nC nV) (u : Fin nV) : Prop :=
  ∃ w : Fin nV, ZlStep gProj u w ∧ ZlReach gProj w u

/-- Source 4a: Zero-latency cycle quantum cutoff: any non-LIF node reachable along zero-latency
    positive-weight non-LIF edges from any directed non-LIF zero-latency cycle (`zeroHops` resets
    across LIF boundaries, so downstream non-LIF routers behind a LIF boundary are excluded). -/
def nodeReachableFromZeroLatencyCycle {nM nC nV : Nat} (gProj : FlowGraph nM nC nV) (v : Fin nV) : Prop :=
  (gProj.nodes v).threshold = 0 ∧ ∃ u : Fin nV, inZeroLatencyCycle gProj u ∧ ZlReach gProj u v

/-- Single positive-weight infinite-bandwidth step in `gProj` (including LIF endpoints), tracking
    `zeroRejected` history which survives LIF firing when `nodeCleanAcc == 0`. -/
def ZlRejStep {nM nC nV : Nat} (gProj : FlowGraph nM nC nV) (u w : Fin nV) : Prop :=
  ∃ e ∈ gProj.edges,
    e.fromNode = u ∧ e.toNode = w ∧
    e.bandwidth = .infinite ∧ (0 : Rat) < e.weight

/-- Non-empty (`1+` step) transitive reachability along positive-weight infinite-bandwidth edges
    (including LIF-mediated paths). -/
inductive ZlRejReach {nM nC nV : Nat} (gProj : FlowGraph nM nC nV) : Fin nV → Fin nV → Prop where
  | single {u w : Fin nV} : ZlRejStep gProj u w → ZlRejReach gProj u w
  | step {u w z : Fin nV} : ZlRejStep gProj u w → ZlRejReach gProj w z → ZlRejReach gProj u z

/-- Source 4b: Blocked concept re-entry (`zeroRejected` survives LIF firing when `nodeCleanAcc == 0`):
    any concept node `v` lying on a directed positive-weight infinite-bandwidth cycle, including
    LIF-mediated cycles such as `C(A) -> LIF(B) -> C(A)`. -/
def conceptOnZeroLatencyRejectionCycle {nM nC nV : Nat} (gProj : FlowGraph nM nC nV) (v : Fin nV) : Prop :=
  (gProj.nodes v).conceptId.isSome = true ∧ ZlRejReach gProj v v

/-- Source 5: Policy-driven `OUT_NONE` bypass: a concept node whose locus-wildcard `(0, m, c)`
    dispatch is uncovered when `unhandledLocusPolicy = .outNone`. -/
def nodePolicyCanBypassToOutNone {nM nC nV : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (gProj : FlowGraph nM nC nV) (v : Fin nV) : Prop :=
  sa.unhandledLocusPolicy = .outNone ∧
  ∃ c : Fin nC, (gProj.nodes v).conceptId = some c ∧
    (resolveOutConcept sa 0 (gProj.nodes v).measure c).isNone = true

/-- Complete static `OUT(NONE)` emission requirement on a projected graph `(clex, gProj)`:
    captures all 5 runtime `OUT(NONE)` emission sources (splitting Source 4 into 4a non-LIF
    zero-latency cycle reachability for quantum cutoff and 4b concept nodes on positive-weight
    infinite-bandwidth cycles including LIF-mediated cycles for blocked re-entry), attributing
    each requirement `(v, m)` to its offending node `v` and emitted measure `m`. -/
def graphRequiresOutNone {nM nC nV : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (clex : CompiledLexicon nM nC)
    (gProj : FlowGraph nM nC nV) (v : Fin nV) (m : Fin nM) : Prop :=
  (m = (gProj.nodes v).measure ∧
    (nodeHasIncompleteProjectedRouting gProj v ∨
     nodeHasLifOrLeak gProj v ∨
     nodeReachableFromZeroLatencyCycle gProj v ∨
     conceptOnZeroLatencyRejectionCycle gProj v ∨
     nodePolicyCanBypassToOutNone sa gProj v)) ∨
  (∃ e : EdgeDef nV, e.fromNode = v ∧ edgeHasLossyConversionHop clex gProj e m)

/-- Static coverage for an `IN` measure `m`: when `classifyLocus = none` or `strictLocusTotal = true`,
    only locus-wildcard (`L = 0`) resolution satisfies static coverage; otherwise any `L : LocusTag`
    with a matching handler suffices. -/
def staticCoversIn {nM nC : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (m : Fin nM) : Prop :=
  if sa.classifyLocus.isNone || sa.strictFlags.strictLocusTotal then
    (resolveIn sa 0 m).isSome = true
  else
    ∃ L : LocusTag, (resolveIn sa L m).isSome = true

/-- Static coverage for an `OUT(concept)` pair `(m, c)`. -/
def staticCoversOutConcept {nM nC : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (m : Fin nM) (c : Fin nC) : Prop :=
  if sa.classifyLocus.isNone || sa.strictFlags.strictLocusTotal then
    (resolveOutConcept sa 0 m c).isSome = true
  else
    ∃ L : LocusTag, (resolveOutConcept sa L m c).isSome = true

/-- Static coverage for an `OUT(NONE)` measure `m`. -/
def staticCoversOutNone {nM nC : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (m : Fin nM) : Prop :=
  if sa.classifyLocus.isNone || sa.strictFlags.strictLocusTotal then
    (resolveOutNone sa 0 m).isSome = true
  else
    ∃ L : LocusTag, (resolveOutNone sa L m).isSome = true

/-- Pre-flight static validation contract shared by `Adapter.ValidateGraph` and `Execution.Create`:
    projects authored edge weights via `snapFlowGraphExitWeights`, requires `entryCount >= 1`,
    and verifies coverage of every automatic `IN` entry, `OUT(concept)` node, and all 5 static
    `OUT(NONE)` emission sources (`graphRequiresOutNone`). -/
def AdapterValidForGraph {nM nC nV : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) : Prop :=
  ∃ gProj : FlowGraph nM nC nV,
    snapFlowGraphExitWeights g = .ok gProj ∧
    (∃ v : Fin nV, isAutoInEntry gProj v) ∧
    (∀ v : Fin nV, isAutoInEntry gProj v → staticCoversIn sa (gProj.nodes v).measure) ∧
    (∀ (v : Fin nV) (c : Fin nC), (gProj.nodes v).conceptId = some c →
      staticCoversOutConcept sa (gProj.nodes v).measure c) ∧
    (∀ (v : Fin nV) (m : Fin nM), graphRequiresOutNone sa clex gProj v m →
      staticCoversOutNone sa m)

/-! ## Binary64 `0.1 + 0.9` Projection Regression Fixtures -/

/-- Exact IEEE-754 binary64 rational value of `0.1` (`3602879701896397 / 2^55`). -/
def bin64_0_1 : Rat := (3602879701896397 : Rat) / ((2 ^ 55 : Nat) : Rat)

/-- Exact IEEE-754 binary64 rational value of `0.9` (`8106479329266893 / 2^53`). -/
def bin64_0_9 : Rat := (8106479329266893 : Rat) / ((2 ^ 53 : Nat) : Rat)

/-- Two-node graph with conceptless source node (`0`) splitting `NONE` exit across `[0.1, 0.9]`. -/
def bin64DustNoneGraph : FlowGraph 1 1 2 :=
  { nodes := fun _ => { measure := ⟨0, by decide⟩, conceptId := none }
  , edges := [ { fromNode := ⟨0, by decide⟩, toNode := ⟨1, by decide⟩, exit := none, weight := bin64_0_1 }
             , { fromNode := ⟨0, by decide⟩, toNode := ⟨1, by decide⟩, exit := none, weight := bin64_0_9 } ] }

/-- Two-node graph with concept node (`0`) splitting `MATCH` exit across `[0.1, 0.9]` and exact `1` on `REST`. -/
def bin64DustMatchGraph : FlowGraph 1 1 2 :=
  { nodes := fun i =>
      if i.val == 0 then { measure := ⟨0, by decide⟩, conceptId := some ⟨0, by decide⟩ }
      else { measure := ⟨0, by decide⟩, conceptId := none }
  , edges := [ { fromNode := ⟨0, by decide⟩, toNode := ⟨1, by decide⟩, exit := some .match_, weight := bin64_0_1 }
             , { fromNode := ⟨0, by decide⟩, toNode := ⟨1, by decide⟩, exit := some .match_, weight := bin64_0_9 }
             , { fromNode := ⟨0, by decide⟩, toNode := ⟨1, by decide⟩, exit := some .rest, weight := 1 } ] }

/-- Two-node graph with concept node (`0`) splitting `REST` exit across `[0.1, 0.9]` and exact `1` on `MATCH`. -/
def bin64DustRestGraph : FlowGraph 1 1 2 :=
  { nodes := fun i =>
      if i.val == 0 then { measure := ⟨0, by decide⟩, conceptId := some ⟨0, by decide⟩ }
      else { measure := ⟨0, by decide⟩, conceptId := none }
  , edges := [ { fromNode := ⟨0, by decide⟩, toNode := ⟨1, by decide⟩, exit := some .match_, weight := 1 }
             , { fromNode := ⟨0, by decide⟩, toNode := ⟨1, by decide⟩, exit := some .rest, weight := bin64_0_1 }
             , { fromNode := ⟨0, by decide⟩, toNode := ⟨1, by decide⟩, exit := some .rest, weight := bin64_0_9 } ] }

/-! ## Runtime `UNHANDLED_LOCUS` Settlement (All Three Roles) -/

/-- Outcome of settling an arriving `OUT(concept)` measure `Q` with `flowKind` when no handler
    matches the classified `LocusTag` at channel open. -/
structure UnhandledOutConceptSettlement where
  emittedDiag  : DiagnosticCode
  invokedOpen  : Bool
  invokedClose : Bool
  restRoutes   : List (FlowKind × Rat)
  dissipated   : Rat
  consumed     : Rat
  held         : Rat

/-- Settles an unhandled `OUT(concept)` arrival under `UnhandledLocusPolicy`, emitting
    `UNHANDLED_LOCUS` without invoking `open`/`close`, preserving `flowKind` on every routed
    `REST` share under `.rest`, or dissipating full `Q` directly to `OUT(NONE)` under `.outNone`. -/
def settleUnhandledOutConcept (policy : UnhandledLocusPolicy) (flowKind : FlowKind)
    (Q : Rat) (restWeights : List Rat) : UnhandledOutConceptSettlement :=
  match policy with
  | .rest =>
    let wRest := restWeights.foldl (· + ·) 0
    { emittedDiag  := .unhandledLocus
    , invokedOpen  := false
    , invokedClose := false
    , restRoutes   := restWeights.map (fun w => (flowKind, w * Q))
    , dissipated   := (1 - wRest) * Q
    , consumed     := 0
    , held         := 0 }
  | .outNone =>
    { emittedDiag  := .unhandledLocus
    , invokedOpen  := false
    , invokedClose := false
    , restRoutes   := []
    , dissipated   := Q
    , consumed     := 0
    , held         := 0 }

/-- Outcome of an unhandled automatic `IN` entry: emits `UNHANDLED_LOCUS`, invokes zero callbacks,
    injects zero supply, and closes the `IN` entry. -/
structure UnhandledInSettlement where
  emittedDiag  : DiagnosticCode
  invokedOpen  : Bool
  invokedStep  : Bool
  invokedClose : Bool
  supplied     : Rat
  closed       : Bool

def settleUnhandledIn : UnhandledInSettlement :=
  { emittedDiag  := .unhandledLocus
  , invokedOpen  := false
  , invokedStep  := false
  , invokedClose := false
  , supplied     := 0
  , closed       := true }

/-- Outcome of an unhandled `OUT(NONE)` delivery: emits `UNHANDLED_LOCUS` with `channelId = 0`,
    invokes zero callbacks, and records full arriving `Q` directly into `dissipated`. -/
structure UnhandledOutNoneSettlement where
  emittedDiag          : DiagnosticCode
  diagChannelId        : Nat
  invokedPulseOrStream : Bool
  dissipated           : Rat

def settleUnhandledOutNone (Q : Rat) : UnhandledOutNoneSettlement :=
  { emittedDiag          := .unhandledLocus
  , diagChannelId        := 0
  , invokedPulseOrStream := false
  , dissipated           := Q }

/-! ## Stateful Channel Handler-Pinning Transition Machine -/

/-- Events recorded across a channel's observable handler lifecycle. -/
inductive ChannelTraceEvent (H : Type) where
  | opened        (handler : H)
  | stepped       (handler : H)
  | closed        (handler : H)
  | unhandledDiag (tag : LocusTag)
  deriving DecidableEq, Repr

def ChannelTraceEvent.isOpened {H : Type} : ChannelTraceEvent H → Bool
  | .opened _ => true
  | _         => false

def ChannelTraceEvent.isClosed {H : Type} : ChannelTraceEvent H → Bool
  | .closed _ => true
  | _         => false

def ChannelTraceEvent.usesHandler {H : Type} (h : H) : ChannelTraceEvent H → Prop
  | .opened h'       => h' = h
  | .stepped h'      => h' = h
  | .closed h'       => h' = h
  | .unhandledDiag _ => False

/-- Lifecycle phase of a channel under open-time handler pinning. -/
inductive PinnedChannelPhase (H : Type) where
  | open_         (handler : H)
  | closedNormal
  | closedCancelled
  | released
  | unhandledOpen (tag : LocusTag)
  deriving DecidableEq, Repr

/-- Stateful channel record tracking pinned phase, evolving `inLocus`/`outLocus`, open/close
    counts, and complete callback trace. -/
structure PinnedChannelState (H Locus : Type) where
  phase      : PinnedChannelPhase H
  inLocus    : Locus
  outLocus   : Locus
  openCount  : Nat := 0
  closeCount : Nat := 0
  trace      : List (ChannelTraceEvent H) := []
  deriving DecidableEq, Repr

/-- Operations acting on a channel after open time: continuous `inLocus` refills, `outLocus`
    step updates, normal close, explicit cancel, and zero-callback release. -/
inductive PinnedChannelOp (Locus : Type) where
  | refillInLocus      (newIn : Locus)
  | stepUpdateOutLocus (newOut : Locus)
  | closeNormal
  | cancel
  | releaseNoCallback
  deriving DecidableEq, Repr

/-- True iff `op` is a non-terminal active channel operation (continuous refill or step update). -/
def PinnedChannelOp.isActive {Locus : Type} : PinnedChannelOp Locus → Bool
  | .refillInLocus _      => true
  | .stepUpdateOutLocus _ => true
  | .closeNormal          => false
  | .cancel               => false
  | .releaseNoCallback    => false

/-- Opens a channel by classifying `initialIn` once via `classify` and resolving via `resolve`:
    pins the resolved handler on `some h`, or records `unhandledOpen` with `unhandledDiag` and
    zero `open`/`close` calls on `none`. -/
def openPinnedChannel {H Locus : Type}
    (classify : Locus → LocusTag) (resolve : LocusTag → Option H) (initialIn : Locus) :
    PinnedChannelState H Locus :=
  let tag0 := classify initialIn
  match resolve tag0 with
  | none =>
    { phase := .unhandledOpen tag0
    , inLocus := initialIn
    , outLocus := initialIn
    , openCount := 0
    , closeCount := 0
    , trace := [.unhandledDiag tag0] }
  | some h =>
    { phase := .open_ h
    , inLocus := initialIn
    , outLocus := initialIn
    , openCount := 1
    , closeCount := 0
    , trace := [.opened h] }

/-- Advances a pinned channel by one operation. Neither `refillInLocus` (updating `inLocus` on
    continuous arrivals) nor `stepUpdateOutLocus` reclassifies or switches the pinned handler. -/
def stepPinnedChannel {H Locus : Type}
    (st : PinnedChannelState H Locus) (op : PinnedChannelOp Locus) :
    PinnedChannelState H Locus :=
  match st.phase with
  | .open_ h =>
    match op with
    | .refillInLocus newIn =>
      { st with inLocus := newIn }
    | .stepUpdateOutLocus newOut =>
      { st with outLocus := newOut, trace := st.trace ++ [.stepped h] }
    | .closeNormal =>
      { st with phase := .closedNormal, closeCount := st.closeCount + 1, trace := st.trace ++ [.closed h] }
    | .cancel =>
      { st with phase := .closedCancelled, closeCount := st.closeCount + 1, trace := st.trace ++ [.closed h] }
    | .releaseNoCallback =>
      { st with phase := .released }
  | _ => st

/-- Executes a finite sequence of channel operations starting from `st`. -/
def runPinnedChannelOps {H Locus : Type}
    (st : PinnedChannelState H Locus) (ops : List (PinnedChannelOp Locus)) :
    PinnedChannelState H Locus :=
  ops.foldl stepPinnedChannel st

/-- Constructs a v1.0-compatible `SpecializedAdapter` wrapping a global `Adapter` with
    `strictFlags = strictNone` and `classifyLocus = none`. -/
def ofGlobalAdapter {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus) :
    SpecializedAdapter nM nC W Locus :=
  { strictFlags := .strictNone
  , unhandledLocusPolicy := .rest
  , classifyLocus := none
  , globalIn := some { openFn := adp.inChannelOpen, stepFn := adp.inChannelStep, closeFn := adp.inChannelClose }
  , globalOut := some { openFn := adp.outChannelOpen, pulseFn := adp.outChannelPulse,
                        streamFn := adp.outChannelStream, closeFn := adp.outChannelClose }
  , mergeLociGlobal := some (fun w es =>
      let res := adp.mergeLoci w es
      (res.1, .accepted res.2))
  , onDiagnostic := adp.onDiagnostic
  , cancelResidual := adp.cancelResidual }

/-! ## Normative Theorems (`@[ogmr_prop iface_adapter_spec ...]`) -/

private theorem bool_not_mono {a b : Bool} (h : a = true → b = true) :
    (!b) = true → (!a) = true := by
  cases a <;> cases b <;> simp_all

/-- The 5-bit `AdapterStrictFlags` encoding is a bijection on `[0, 31]` (`strictNone = 0`,
`strictDefault = 3`, `strictAll = 31`), rejecting any bit outside `[0, 31]`. Strengthening strict
flags monotonically narrows the permitted fallback set for `IN`, `OUT(concept)`, and `OUT(NONE)`
resolution, and enabling `OUT_CONCEPT_EXACT` disables both `(L, 0, c)` concept-wildcard matching
and global `(0, 0, 0)` fallback regardless of the `OUT_CONCEPT` bit. -/
@[ogmr_prop iface_adapter_spec 10 "Strict-Flag Mask Round-Trip and Precedence Monotonicity"]
theorem adapterSpec_strictFlags_and_precedence_monotone :
    (∀ f : AdapterStrictFlags, AdapterStrictFlags.fromMask f.toMask = some f) ∧
    (∀ mask : Nat, mask > 31 → AdapterStrictFlags.fromMask mask = none) ∧
    (AdapterStrictFlags.strictNone.toMask = 0 ∧
     AdapterStrictFlags.strictDefault.toMask = 3 ∧
     AdapterStrictFlags.strictAll.toMask = 31) ∧
    (∀ {nM nC : Nat} {W Locus : Type} (sa : SpecializedAdapter nM nC W Locus)
       (f1 f2 : AdapterStrictFlags), f1.le f2 →
      (∀ (L : LocusTag) (m : Fin nM) (h : InHandler nM W Locus),
        resolveIn { sa with strictFlags := f2 } L m = some h →
        ∃ h', resolveIn { sa with strictFlags := f1 } L m = some h') ∧
      (∀ (L : LocusTag) (m : Fin nM) (c : Fin nC) (h : OutConceptHandler nM nC W Locus),
        resolveOutConcept { sa with strictFlags := f2 } L m c = some h →
        ∃ h', resolveOutConcept { sa with strictFlags := f1 } L m c = some h') ∧
      (∀ (L : LocusTag) (m : Fin nM) (h : OutNoneHandler nM nC W Locus),
        resolveOutNone { sa with strictFlags := f2 } L m = some h →
        ∃ h', resolveOutNone { sa with strictFlags := f1 } L m = some h')) ∧
    (∀ {nM nC : Nat} {W Locus : Type} (sa : SpecializedAdapter nM nC W Locus)
       (L : LocusTag) (m : Fin nM) (c : Fin nC),
      sa.strictFlags.strictOutConceptExact = true →
      resolveOutConcept sa L m c =
        firstSome (if L != 0 then sa.outExactHandlers L m c else none) (sa.outExactHandlers 0 m c)) := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro f
    cases f with
    | mk b0 b1 b2 b3 b4 =>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  · intro mask hgt
    simp [AdapterStrictFlags.fromMask, hgt]
  · intro nM nC W Locus sa f1 f2 hle
    rcases hle with ⟨hIn, hOC, hOCE, hON, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro L m h hres
      unfold resolveIn at hres ⊢
      dsimp only at hres ⊢
      cases hp1 : (if L != 0 then sa.inHandlers L m else none) with
      | some v => exact ⟨v, by simp [firstSome]⟩
      | none =>
        simp only [hp1, firstSome] at hres ⊢
        cases hp2 : sa.inHandlers 0 m with
        | some v => exact ⟨v, by simp⟩
        | none =>
          simp only [hp2] at hres ⊢
          by_cases hn2 : (!f2.strictIn) = true
          · have hn1 := bool_not_mono hIn hn2
            simp only [hn2, ↓reduceIte] at hres
            exact ⟨h, by simp [hn1, hres]⟩
          · simp [hn2] at hres
    · intro L m c h hres
      unfold resolveOutConcept at hres ⊢
      dsimp only at hres ⊢
      have hw : (!f2.strictOutConceptExact) = true → (!f1.strictOutConceptExact) = true :=
        bool_not_mono hOCE
      have hg : (!f2.strictOutConcept && !f2.strictOutConceptExact) = true →
                (!f1.strictOutConcept && !f1.strictOutConceptExact) = true := by
        intro h2
        rw [Bool.and_eq_true] at h2 ⊢
        exact ⟨bool_not_mono hOC h2.1, hw h2.2⟩
      cases hp1 : (if L != 0 then sa.outExactHandlers L m c else none) with
      | some v => exact ⟨v, by simp [firstSome]⟩
      | none =>
        simp only [firstSome, hp1] at hres ⊢
        cases hp2 : (if L != 0 && !f1.strictOutConceptExact then sa.outWildcardHandlers L c else none) with
        | some v => exact ⟨v, by simp⟩
        | none =>
          have hp2' : (if L != 0 && !f2.strictOutConceptExact then sa.outWildcardHandlers L c else none) = none := by
            by_cases hcond : (L != 0 && !f2.strictOutConceptExact) = true
            · rw [Bool.and_eq_true] at hcond
              have hcond1 : (L != 0 && !f1.strictOutConceptExact) = true := by
                rw [Bool.and_eq_true]; exact ⟨hcond.1, hw hcond.2⟩
              simp [hcond1] at hp2
              simp [hcond, hp2]
            · simp [hcond]
          simp only [hp2'] at hres
          cases hp3 : sa.outExactHandlers 0 m c with
          | some v => exact ⟨v, by simp⟩
          | none =>
            simp only [hp3] at hres ⊢
            cases hp4 : (if !f1.strictOutConceptExact then sa.outWildcardHandlers 0 c else none) with
            | some v => exact ⟨v, by simp⟩
            | none =>
              have hp4' : (if !f2.strictOutConceptExact then sa.outWildcardHandlers 0 c else none) = none := by
                by_cases hcond : (!f2.strictOutConceptExact) = true
                · have hcond1 := hw hcond
                  simp [hcond1] at hp4
                  simp [hcond, hp4]
                · simp [hcond]
              simp only [hp4'] at hres
              by_cases hg2 : (!f2.strictOutConcept && !f2.strictOutConceptExact) = true
              · have hg1 := hg hg2
                simp only [hg2, ↓reduceIte] at hres
                exact ⟨h, by simp [hg1, hres]⟩
              · simp [hg2] at hres
    · intro L m h hres
      unfold resolveOutNone at hres ⊢
      dsimp only at hres ⊢
      cases hp1 : (if L != 0 then sa.outNoneHandlers L m else none) with
      | some v => exact ⟨v, by simp [firstSome]⟩
      | none =>
        simp only [firstSome, hp1] at hres ⊢
        cases hp2 : sa.outNoneHandlers 0 m with
        | some v => exact ⟨v, by simp⟩
        | none =>
          simp only [hp2] at hres ⊢
          by_cases hn2 : (!f2.strictOutNone) = true
          · have hn1 := bool_not_mono hON hn2
            simp only [hn2, ↓reduceIte] at hres
            exact ⟨h, by simp [hn1, hres]⟩
          · simp [hn2] at hres
  · intro nM nC W Locus sa L m c hex
    unfold resolveOutConcept
    simp only [hex, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases (if L != 0 then sa.outExactHandlers L m c else none) with
    | some v => rfl
    | none =>
      cases sa.outExactHandlers 0 m c <;> rfl

/-- When `LOCUS_TOTAL` is enabled (or `classifyLocus` is absent), static pre-flight validation
(`AdapterValidForGraph`) on the downward-projected graph (`snapFlowGraphExitWeights`) guarantees
total runtime resolution for every runtime locus tag `L`: every automatic `IN` entry, every
`OUT(concept)` node, and every `OUT(NONE)` requirement across all five static emission sources
(`graphRequiresOutNone`: incomplete projected routing splits, LIF threshold/leak, lossy conversion
hops including intermediate hop measures, non-LIF zero-latency cycle reachability and concept
nodes on positive-weight infinite-bandwidth cycles including LIF-mediated cycles, and `OUT_NONE`
policy bypass) resolves to a concrete handler, so runtime dispatch can never trigger
`UNHANDLED_LOCUS`. -/
@[ogmr_prop iface_adapter_spec 20 "Static Coverage Totality under LOCUS_TOTAL"]
theorem adapterSpec_strictLocusTotal_guarantees_runtime_total {nM nC nV : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV)
    (htot : sa.classifyLocus.isNone = true ∨ sa.strictFlags.strictLocusTotal = true)
    (hvalid : AdapterValidForGraph sa clex g) :
    ∃ gProj : FlowGraph nM nC nV,
      snapFlowGraphExitWeights g = .ok gProj ∧
      (∀ (v : Fin nV) (L : LocusTag), isAutoInEntry gProj v →
        (resolveIn sa L (gProj.nodes v).measure).isSome = true) ∧
      (∀ (v : Fin nV) (c : Fin nC) (L : LocusTag), (gProj.nodes v).conceptId = some c →
        (resolveOutConcept sa L (gProj.nodes v).measure c).isSome = true) ∧
      (∀ (v : Fin nV) (m : Fin nM) (L : LocusTag), graphRequiresOutNone sa clex gProj v m →
        (resolveOutNone sa L m).isSome = true) := by
  have hcond : (sa.classifyLocus.isNone || sa.strictFlags.strictLocusTotal) = true := by
    rcases htot with h | h <;> simp [h]
  rcases hvalid with ⟨gProj, hsnap, _, hIn, hOC, hON⟩
  refine ⟨gProj, hsnap, ?_, ?_, ?_⟩
  · intro v L hin
    have h0 := hIn v hin
    simp only [staticCoversIn, hcond, ↓reduceIte] at h0
    unfold resolveIn at h0 ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, firstSome] at h0
    exact firstSome_isSome_of_right _ _ h0
  · intro v c L hc
    have h0 := hOC v c hc
    simp only [staticCoversOutConcept, hcond, ↓reduceIte] at h0
    unfold resolveOutConcept at h0 ⊢
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, firstSome] at h0
    exact firstSome_isSome_of_right _ _ (firstSome_isSome_of_right _ _ h0)
  · intro v m L hon
    have h0 := hON v m hon
    simp only [staticCoversOutNone, hcond, ↓reduceIte] at h0
    unfold resolveOutNone at h0 ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, firstSome] at h0
    exact firstSome_isSome_of_right _ _ h0

/-- Exact IEEE-754 binary64 `0.1 + 0.9` (`36028797018963969 / 36028797018963968 > 1`) is accepted
by `snapFlowGraphExitWeights` and projected downward to `36028797018963965 / 36028797018963968 < 1`,
triggering `nodeHasIncompleteProjectedRouting` (and therefore `OUT(NONE)` coverage requirements)
across all three routing exit kinds (`NONE`, `MATCH`, and `REST`). -/
@[ogmr_prop iface_adapter_spec 25 "Binary64 1-ULP Projection Parity for OUT(NONE) Coverage"]
theorem adapterSpec_bin64_projection_requires_outNone :
    (1 : Rat) < bin64_0_1 + bin64_0_9 ∧
    (∃ gNone, snapFlowGraphExitWeights bin64DustNoneGraph = .ok gNone ∧
      exitWeightSum gNone ⟨0, by decide⟩ none = (36028797018963965 : Rat) / (36028797018963968 : Rat) ∧
      nodeHasIncompleteProjectedRouting gNone ⟨0, by decide⟩) ∧
    (∃ gMatch, snapFlowGraphExitWeights bin64DustMatchGraph = .ok gMatch ∧
      exitWeightSum gMatch ⟨0, by decide⟩ (some .match_) = (36028797018963965 : Rat) / (36028797018963968 : Rat) ∧
      nodeHasIncompleteProjectedRouting gMatch ⟨0, by decide⟩) ∧
    (∃ gRest, snapFlowGraphExitWeights bin64DustRestGraph = .ok gRest ∧
      exitWeightSum gRest ⟨0, by decide⟩ (some .rest) = (36028797018963965 : Rat) / (36028797018963968 : Rat) ∧
      nodeHasIncompleteProjectedRouting gRest ⟨0, by decide⟩) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · cases h : snapFlowGraphExitWeights bin64DustNoneGraph with
    | error err =>
      have hok : (snapFlowGraphExitWeights bin64DustNoneGraph).isOk = true := by decide +kernel
      rw [h] at hok; cases hok
    | ok gNone =>
      have hnode : (gNone.nodes ⟨0, by decide⟩).conceptId = none := by
        unfold snapFlowGraphExitWeights at h
        split at h
        · cases h
        · cases hsg : snapGroups (groupPreds bin64DustNoneGraph) bin64DustNoneGraph.edges with
          | error e => rw [hsg] at h; cases h
          | ok es' =>
            rw [hsg] at h
            injection h with hEq
            rw [← hEq]; rfl
      refine ⟨gNone, rfl, ?_, ?_⟩
      · have heq :
          (match snapFlowGraphExitWeights bin64DustNoneGraph with
           | .ok g => exitWeightSum g ⟨0, by decide⟩ none
           | .error _ => 0) = (36028797018963965 : Rat) / (36028797018963968 : Rat) := by decide +kernel
        rw [h] at heq; exact heq
      · have hlt :
          (match snapFlowGraphExitWeights bin64DustNoneGraph with
           | .ok g => decide (exitWeightSum g ⟨0, by decide⟩ none < 1)
           | .error _ => false) = true := by decide +kernel
        rw [h] at hlt
        unfold nodeHasIncompleteProjectedRouting
        rw [hnode]
        exact of_decide_eq_true hlt
  · cases h : snapFlowGraphExitWeights bin64DustMatchGraph with
    | error err =>
      have hok : (snapFlowGraphExitWeights bin64DustMatchGraph).isOk = true := by decide +kernel
      rw [h] at hok; cases hok
    | ok gMatch =>
      have hnode : (gMatch.nodes ⟨0, by decide⟩).conceptId = some ⟨0, by decide⟩ := by
        unfold snapFlowGraphExitWeights at h
        split at h
        · cases h
        · cases hsg : snapGroups (groupPreds bin64DustMatchGraph) bin64DustMatchGraph.edges with
          | error e => rw [hsg] at h; cases h
          | ok es' =>
            rw [hsg] at h
            injection h with hEq
            rw [← hEq]; rfl
      refine ⟨gMatch, rfl, ?_, ?_⟩
      · have heq :
          (match snapFlowGraphExitWeights bin64DustMatchGraph with
           | .ok g => exitWeightSum g ⟨0, by decide⟩ (some .match_)
           | .error _ => 0) = (36028797018963965 : Rat) / (36028797018963968 : Rat) := by decide +kernel
        rw [h] at heq; exact heq
      · have hlt :
          (match snapFlowGraphExitWeights bin64DustMatchGraph with
           | .ok g => decide (exitWeightSum g ⟨0, by decide⟩ (some .match_) < 1)
           | .error _ => false) = true := by decide +kernel
        rw [h] at hlt
        unfold nodeHasIncompleteProjectedRouting
        rw [hnode]
        exact Or.inl (of_decide_eq_true hlt)
  · cases h : snapFlowGraphExitWeights bin64DustRestGraph with
    | error err =>
      have hok : (snapFlowGraphExitWeights bin64DustRestGraph).isOk = true := by decide +kernel
      rw [h] at hok; cases hok
    | ok gRest =>
      have hnode : (gRest.nodes ⟨0, by decide⟩).conceptId = some ⟨0, by decide⟩ := by
        unfold snapFlowGraphExitWeights at h
        split at h
        · cases h
        · cases hsg : snapGroups (groupPreds bin64DustRestGraph) bin64DustRestGraph.edges with
          | error e => rw [hsg] at h; cases h
          | ok es' =>
            rw [hsg] at h
            injection h with hEq
            rw [← hEq]; rfl
      refine ⟨gRest, rfl, ?_, ?_⟩
      · have heq :
          (match snapFlowGraphExitWeights bin64DustRestGraph with
           | .ok g => exitWeightSum g ⟨0, by decide⟩ (some .rest)
           | .error _ => 0) = (36028797018963965 : Rat) / (36028797018963968 : Rat) := by decide +kernel
        rw [h] at heq; exact heq
      · have hlt :
          (match snapFlowGraphExitWeights bin64DustRestGraph with
           | .ok g => decide (exitWeightSum g ⟨0, by decide⟩ (some .rest) < 1)
           | .error _ => false) = true := by decide +kernel
        rw [h] at hlt
        unfold nodeHasIncompleteProjectedRouting
        rw [hnode]
        exact Or.inr (of_decide_eq_true hlt)

private theorem list_foldl_add_map_mul (ws : List Rat) (Q init : Rat) :
    (ws.map (· * Q)).foldl (· + ·) (init * Q) = (ws.foldl (· + ·) init) * Q := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← Rat.add_mul]
    exact ih (init + w)

private theorem list_foldl_add_eq_zero_mul (ws : List Rat) (Q : Rat) :
    (ws.map (· * Q)).foldl (· + ·) 0 = (ws.foldl (· + ·) 0) * Q := by
  have h := list_foldl_add_map_mul ws Q 0
  simpa using h

/-- Across all three unhandled-locus roles:
1. Under both `UnhandledLocusPolicy.rest` and `UnhandledLocusPolicy.outNone`, an unhandled
   `OUT(concept)` arrival emits `UNHANDLED_LOCUS`, invokes neither `open` nor `close`, consumes `0`,
   retains `0` held measure, preserves `flowKind` and non-negativity on every routed `REST` share,
   keeps `dissipated >= 0`, and conserves total arriving measure `Q`
   (`sum(restRoutes) + dissipated + consumed + held = Q`); under `.outNone`, `restRoutes = []`
   and `dissipated = Q`.
2. An unhandled `IN` entry emits `UNHANDLED_LOCUS`, invokes zero callbacks (`open`/`step`/`close`),
   injects `supplied = 0`, and closes the entry.
3. An unhandled `OUT(NONE)` delivery emits `UNHANDLED_LOCUS` with `channelId = 0`, invokes zero
   output callbacks, and credits full arriving `Q` directly into `dissipated`. -/
@[ogmr_prop iface_adapter_spec 30 "Runtime Conservation across All Three Unhandled-Locus Roles"]
theorem adapterSpec_unhandledLocus_conservation
    (policy : UnhandledLocusPolicy) (flowKind : FlowKind) (Q : Rat) (restWeights : List Rat)
    (hQ : (0 : Rat) ≤ Q)
    (hwNonneg : ∀ w ∈ restWeights, (0 : Rat) ≤ w)
    (hwSumLe : restWeights.foldl (· + ·) 0 ≤ 1) :
    (let out := settleUnhandledOutConcept policy flowKind Q restWeights
     out.emittedDiag = .unhandledLocus ∧
     out.invokedOpen = false ∧
     out.invokedClose = false ∧
     out.consumed = 0 ∧
     out.held = 0 ∧
     (∀ p ∈ out.restRoutes, p.1 = flowKind ∧ (0 : Rat) ≤ p.2) ∧
     (0 : Rat) ≤ out.dissipated ∧
     (out.restRoutes.map Prod.snd).foldl (· + ·) 0 + out.dissipated + out.consumed + out.held = Q ∧
     (policy = .outNone → out.restRoutes = [] ∧ out.dissipated = Q)) ∧
    (let inRes := settleUnhandledIn
     inRes.emittedDiag = .unhandledLocus ∧
     inRes.invokedOpen = false ∧ inRes.invokedStep = false ∧ inRes.invokedClose = false ∧
     inRes.supplied = 0 ∧ inRes.closed = true) ∧
    (let noneRes := settleUnhandledOutNone Q
     noneRes.emittedDiag = .unhandledLocus ∧
     noneRes.diagChannelId = 0 ∧
     noneRes.invokedPulseOrStream = false ∧
     (0 : Rat) ≤ noneRes.dissipated ∧ noneRes.dissipated = Q) := by
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, hQ, rfl⟩⟩
  cases policy with
  | rest =>
    dsimp only [settleUnhandledOutConcept]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, (fun h => nomatch h)⟩
    · intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨w, hw, rfl⟩
      exact ⟨rfl, Rat.mul_nonneg (hwNonneg w hw) hQ⟩
    · have h1m : (0 : Rat) ≤ 1 - restWeights.foldl (· + ·) 0 := by
        have h := (Rat.add_le_add_left (c := -(restWeights.foldl (· + ·) 0))).mpr hwSumLe
        rw [Rat.add_comm (-(restWeights.foldl (· + ·) 0)) _, Rat.add_neg_cancel] at h
        rw [Rat.sub_eq_add_neg, Rat.add_comm]
        exact h
      exact Rat.mul_nonneg h1m hQ
    · have hmap : (restWeights.map (fun w => (flowKind, w * Q))).map Prod.snd =
          restWeights.map (· * Q) := by
        rw [List.map_map]; rfl
      rw [hmap, list_foldl_add_eq_zero_mul, Rat.add_zero, Rat.add_zero, ← Rat.add_mul]
      have hsum : restWeights.foldl (· + ·) 0 + (1 - restWeights.foldl (· + ·) 0) = 1 := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm 1, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [hsum, Rat.one_mul]
  | outNone =>
    dsimp only [settleUnhandledOutConcept]
    refine ⟨rfl, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), hQ, ?_, (fun _ => ⟨rfl, rfl⟩)⟩
    simp only [List.map_nil, List.foldl_nil]
    rw [Rat.zero_add, Rat.add_zero, Rat.add_zero]

private theorem runPinnedChannelOps_active_inv {H Locus : Type} (h : H)
    (ops : List (PinnedChannelOp Locus)) (hact : ∀ op ∈ ops, op.isActive = true) :
    ∀ st : PinnedChannelState H Locus,
      st.phase = .open_ h →
      st.openCount = 1 →
      st.closeCount = 0 →
      (∀ ev ∈ st.trace, ev.usesHandler h) →
      let st' := runPinnedChannelOps st ops
      st'.phase = .open_ h ∧
      st'.openCount = 1 ∧
      st'.closeCount = 0 ∧
      (∀ ev ∈ st'.trace, ev.usesHandler h) := by
  induction ops with
  | nil =>
    intro st hph ho hc htr
    exact ⟨hph, ho, hc, htr⟩
  | cons op rest ih =>
    intro st hph ho hc htr
    have hop : op.isActive = true := hact op (List.Mem.head _)
    have hrest : ∀ o ∈ rest, o.isActive = true := fun o ho' => hact o (List.Mem.tail _ ho')
    have hstep :
        let st1 := stepPinnedChannel st op
        st1.phase = .open_ h ∧ st1.openCount = 1 ∧ st1.closeCount = 0 ∧
        (∀ ev ∈ st1.trace, ev.usesHandler h) := by
      cases op with
      | refillInLocus newIn =>
        simp only [stepPinnedChannel, hph]
        exact ⟨trivial, ho, hc, htr⟩
      | stepUpdateOutLocus newOut =>
        simp only [stepPinnedChannel, hph]
        refine ⟨trivial, ho, hc, ?_⟩
        intro ev hev
        rw [List.mem_append, List.mem_singleton] at hev
        rcases hev with hev | rfl
        · exact htr ev hev
        · rfl
      | closeNormal => cases hop
      | cancel => cases hop
      | releaseNoCallback => cases hop
    exact ih hrest (stepPinnedChannel st op) hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2

private theorem runPinnedChannelOps_unhandled_inv {H Locus : Type} (tag : LocusTag)
    (ops : List (PinnedChannelOp Locus)) :
    ∀ st : PinnedChannelState H Locus,
      st.phase = .unhandledOpen tag →
      runPinnedChannelOps st ops = st := by
  induction ops with
  | nil => intro st _; rfl
  | cons op rest ih =>
    intro st hph
    have hstep : stepPinnedChannel st op = st := by
      unfold stepPinnedChannel; rw [hph]
    simp only [runPinnedChannelOps, List.foldl_cons, hstep]
    exact ih st hph

/-- Stateful channel transition verification of open-time handler pinning and lifecycle pairing:
1. When `resolve (classify initialIn) = some h`, across any finite sequence `ops` of active
   continuous `inLocus` refills (`refillInLocus`) and `outLocus` step updates (`stepUpdateOutLocus`),
   the pinned handler `h` remains invariant regardless of what `classify` would return on updated
   loci, with `openCount = 1`, `closeCount = 0`, and every trace event attributed to `h`.
2. Terminating via `closeNormal` or `cancel` produces exact 1:1 pairing (`openCount = 1`,
   `closeCount = 1`) with every event (including `closed h`) dispatched to the same pinned `h`.
3. Terminating via `releaseNoCallback` invokes zero teardown callbacks (`closeCount = 0`, trace
   unchanged).
4. When `resolve (classify initialIn) = none`, across any operation sequence the channel stays in
   `unhandledOpen` with `openCount = 0`, `closeCount = 0`, and trace `[unhandledDiag (classify initialIn)]`. -/
@[ogmr_prop iface_adapter_spec 40 "Stateful Channel Handler Pinning and 1:1 Open-Close Pairing"]
theorem adapterSpec_handler_pinning_open_close_pairing {H Locus : Type}
    (classify : Locus → LocusTag) (resolve : LocusTag → Option H) (initialIn : Locus)
    (activeOps : List (PinnedChannelOp Locus))
    (hact : ∀ op ∈ activeOps, op.isActive = true) :
    (∀ h : H, resolve (classify initialIn) = some h →
      let st0 := openPinnedChannel classify resolve initialIn
      let stMid := runPinnedChannelOps st0 activeOps
      let stClose := stepPinnedChannel stMid .closeNormal
      let stCancel := stepPinnedChannel stMid .cancel
      let stRel := stepPinnedChannel stMid .releaseNoCallback
      stMid.phase = .open_ h ∧ stMid.openCount = 1 ∧ stMid.closeCount = 0 ∧
      (∀ ev ∈ stMid.trace, ev.usesHandler h) ∧
      stClose.phase = .closedNormal ∧ stClose.openCount = 1 ∧ stClose.closeCount = 1 ∧
      (∀ ev ∈ stClose.trace, ev.usesHandler h) ∧
      stCancel.phase = .closedCancelled ∧ stCancel.openCount = 1 ∧ stCancel.closeCount = 1 ∧
      (∀ ev ∈ stCancel.trace, ev.usesHandler h) ∧
      stRel.phase = .released ∧ stRel.openCount = 1 ∧ stRel.closeCount = 0 ∧
      stRel.trace = stMid.trace) ∧
    (∀ anyOps : List (PinnedChannelOp Locus), resolve (classify initialIn) = none →
      let st := runPinnedChannelOps (openPinnedChannel classify resolve initialIn) anyOps
      st.phase = .unhandledOpen (classify initialIn) ∧
      st.openCount = 0 ∧ st.closeCount = 0 ∧
      st.trace = [.unhandledDiag (classify initialIn)]) := by
  refine ⟨?_, ?_⟩
  · intro h hres
    dsimp only
    have hst0 : openPinnedChannel classify resolve initialIn =
        { phase := .open_ h, inLocus := initialIn, outLocus := initialIn,
          openCount := 1, closeCount := 0, trace := [.opened h] } := by
      unfold openPinnedChannel; simp [hres]
    have hmid := runPinnedChannelOps_active_inv h activeOps hact
      (openPinnedChannel classify resolve initialIn)
      (by rw [hst0]) (by rw [hst0]) (by rw [hst0])
      (by rw [hst0]; intro ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl)
    refine ⟨hmid.1, hmid.2.1, hmid.2.2.1, hmid.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [stepPinnedChannel, hmid.1]
    · simp [stepPinnedChannel, hmid.1, hmid.2.1]
    · simp [stepPinnedChannel, hmid.1, hmid.2.2.1]
    · intro ev hev
      simp only [stepPinnedChannel, hmid.1, List.mem_append, List.mem_singleton] at hev
      rcases hev with hev | rfl
      · exact hmid.2.2.2 ev hev
      · rfl
    · simp [stepPinnedChannel, hmid.1]
    · simp [stepPinnedChannel, hmid.1, hmid.2.1]
    · simp [stepPinnedChannel, hmid.1, hmid.2.2.1]
    · intro ev hev
      simp only [stepPinnedChannel, hmid.1, List.mem_append, List.mem_singleton] at hev
      rcases hev with hev | rfl
      · exact hmid.2.2.2 ev hev
      · rfl
    · simp [stepPinnedChannel, hmid.1]
    · simp [stepPinnedChannel, hmid.1, hmid.2.1]
    · simp [stepPinnedChannel, hmid.1, hmid.2.2.1]
    · simp [stepPinnedChannel, hmid.1]
  · intro anyOps hnone
    dsimp only
    have hst0 : openPinnedChannel classify resolve initialIn =
        { phase := .unhandledOpen (classify initialIn), inLocus := initialIn, outLocus := initialIn,
          openCount := 0, closeCount := 0, trace := [.unhandledDiag (classify initialIn)] } := by
      unfold openPinnedChannel; simp [hnone]
    have hinv := runPinnedChannelOps_unhandled_inv (classify initialIn) anyOps
      (openPinnedChannel classify resolve initialIn) (by rw [hst0])
    rw [hinv, hst0]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- When `classifyLocus` is absent (non-vacuous even for zero-concept lexicons `nC = 0` or `nM = 0`):
1. For any `strictFlags`, modifying any non-zero (`L != 0`) entries of `inHandlers`,
   `outExactHandlers`, `outWildcardHandlers`, `outNoneHandlers`, and `mergeLociForLocus` leaves
   every runtime resolution (`effectiveLocusTag`, `resolveIn`, `resolveOutConcept`,
   `resolveOutNone`, `resolveMergeLoci`) and every static coverage predicate (`staticCoversIn`,
   `staticCoversOutConcept`, `staticCoversOutNone`) strictly identical.
2. An unspecialized v1.0 global `Adapter` wrapped via `ofGlobalAdapter` resolves every channel
   to the exact underlying v1.0 callback bundle, returns `(w, maxWeightLocus fallback entries)`
   with zero callback calls when `entries.length < 2`, and equals `adp.mergeLoci w entries`
   whenever `entries.length >= 2`. -/
@[ogmr_prop iface_adapter_spec 50 "Unclassified Invariance and v1.0 Callback Identity"]
theorem adapterSpec_unclassified_ignores_nonzero_locus_handlers {nM nC : Nat} {W Locus : Type} :
    (∀ (sa1 sa2 : SpecializedAdapter nM nC W Locus) (w : W) (loc fallback : Locus)
       (entries : List (Locus × Rat)),
      sa1.classifyLocus = none → sa2.classifyLocus = none →
      sa1.strictFlags = sa2.strictFlags →
      sa1.globalIn = sa2.globalIn →
      sa1.globalOut = sa2.globalOut →
      sa1.outNoneDefault = sa2.outNoneDefault →
      sa1.mergeLociGlobal = sa2.mergeLociGlobal →
      sa1.inHandlers 0 = sa2.inHandlers 0 →
      sa1.outExactHandlers 0 = sa2.outExactHandlers 0 →
      sa1.outWildcardHandlers 0 = sa2.outWildcardHandlers 0 →
      sa1.outNoneHandlers 0 = sa2.outNoneHandlers 0 →
      effectiveLocusTag sa1 w loc = 0 ∧ effectiveLocusTag sa2 w loc = 0 ∧
      resolveMergeLoci sa1 w fallback entries = resolveMergeLoci sa2 w fallback entries ∧
      (∀ m : Fin nM,
        resolveIn sa1 (effectiveLocusTag sa1 w loc) m = resolveIn sa2 (effectiveLocusTag sa2 w loc) m ∧
        resolveOutNone sa1 (effectiveLocusTag sa1 w loc) m = resolveOutNone sa2 (effectiveLocusTag sa2 w loc) m ∧
        (staticCoversIn sa1 m ↔ staticCoversIn sa2 m) ∧
        (staticCoversOutNone sa1 m ↔ staticCoversOutNone sa2 m) ∧
        (∀ c : Fin nC,
          resolveOutConcept sa1 (effectiveLocusTag sa1 w loc) m c = resolveOutConcept sa2 (effectiveLocusTag sa2 w loc) m c ∧
          (staticCoversOutConcept sa1 m c ↔ staticCoversOutConcept sa2 m c)))) ∧
    (∀ (adp : Adapter nM nC W Locus) (w : W) (loc fallback : Locus)
       (entries : List (Locus × Rat)),
      let sa := ofGlobalAdapter adp
      effectiveLocusTag sa w loc = 0 ∧
      (entries.length < 2 → resolveMergeLoci sa w fallback entries = (w, maxWeightLocus fallback entries)) ∧
      (entries.length ≥ 2 → resolveMergeLoci sa w fallback entries = adp.mergeLoci w entries) ∧
      (∀ m : Fin nM,
        resolveIn sa 0 m = some { openFn := adp.inChannelOpen, stepFn := adp.inChannelStep, closeFn := adp.inChannelClose } ∧
        resolveOutNone sa 0 m = some { pulseFn := adp.outChannelPulse, streamFn := adp.outChannelStream } ∧
        (∀ c : Fin nC,
          resolveOutConcept sa 0 m c = some { openFn := adp.outChannelOpen, pulseFn := adp.outChannelPulse,
                                              streamFn := adp.outChannelStream, closeFn := adp.outChannelClose }))) := by
  refine ⟨?_, ?_⟩
  · intro sa1 sa2 w loc fallback entries hc1 hc2 hsf hgi hgo hond hmg hi0 hoe0 how0 hon0
    have ht1 : effectiveLocusTag sa1 w loc = 0 := by simp [effectiveLocusTag, hc1]
    have ht2 : effectiveLocusTag sa2 w loc = 0 := by simp [effectiveLocusTag, hc2]
    refine ⟨ht1, ht2, ?_, ?_⟩
    · by_cases hlt : entries.length < 2
      · simp [resolveMergeLoci, hlt]
      · simp [resolveMergeLoci, hlt, hc1, hc2, hmg, firstSome]
    · intro m
      have hInEq : resolveIn sa1 0 m = resolveIn sa2 0 m := by
        simp [resolveIn, hsf, hgi, hi0]
      have hONEq : resolveOutNone sa1 0 m = resolveOutNone sa2 0 m := by
        simp [resolveOutNone, hsf, hgo, hond, hon0]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ht1, ht2]; exact hInEq
      · rw [ht1, ht2]; exact hONEq
      · simp [staticCoversIn, hc1, hc2, hInEq]
      · simp [staticCoversOutNone, hc1, hc2, hONEq]
      · intro c
        have hOCEq : resolveOutConcept sa1 0 m c = resolveOutConcept sa2 0 m c := by
          simp [resolveOutConcept, hsf, hgo, hoe0, how0]
        refine ⟨?_, ?_⟩
        · rw [ht1, ht2]; exact hOCEq
        · simp [staticCoversOutConcept, hc1, hc2, hOCEq]
  · intro adp w loc fallback entries
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro hlt
      simp [resolveMergeLoci, hlt]
    · intro hge
      have hnotlt : ¬ (entries.length < 2) := Nat.not_lt.mpr hge
      simp [ofGlobalAdapter, resolveMergeLoci, hnotlt, applyMergeCallback, firstSome]
    · intro m
      exact ⟨rfl, rfl, fun _ => rfl⟩

/-- Exhaustive deterministic `mergeLoci` dispatch aligned with Tier 1 and native Core:
1. When `entries.length < 2`: returns `(w, maxWeightLocus fallback entries)` immediately with
   zero merge callback invocations (neither `mergeLociForLocus` nor `mergeLociGlobal` is called).
2. When `entries.length >= 2`, `classifyLocus = some f`, all entries classify to the same non-zero
   tag `L`, and `mergeLociForLocus L = some fn`: invokes `fn` — `.accepted loc` returns
   `(w', loc)`, whereas `.rejected` falls back directly to `(w', maxWeightLocus fallback entries)`
   without calling `mergeLociGlobal`.
3. When `entries.length >= 2` and tags are mixed or zero (`uniformNonZeroTag = none`),
   `mergeLociForLocus L = none`, or `classifyLocus = none`: ignores `mergeLociForLocus` and uses
   `mergeLociGlobal` (falling back to `maxWeightLocus` on `.rejected` or `none`). -/
@[ogmr_prop iface_adapter_spec 60 "Exhaustive Locus-Specialized Merge Dispatch and Rejection Fallback"]
theorem adapterSpec_mergeLoci_locus_dispatch {nM nC : Nat} {W Locus : Type}
    (sa : SpecializedAdapter nM nC W Locus) (w : W) (fallback : Locus)
    (entries : List (Locus × Rat)) :
    (entries.length < 2 →
      resolveMergeLoci sa w fallback entries = (w, maxWeightLocus fallback entries)) ∧
    (∀ (f : W → Locus → LocusTag) (L : LocusTag)
       (fn : W → List (Locus × Rat) → W × MergeCallbackResult Locus),
      entries.length ≥ 2 →
      sa.classifyLocus = some f →
      uniformNonZeroTag (entries.map fun p => f w p.1) = some L →
      sa.mergeLociForLocus L = some fn →
      (∀ w' loc, fn w entries = (w', .accepted loc) →
        resolveMergeLoci sa w fallback entries = (w', loc)) ∧
      (∀ w', fn w entries = (w', .rejected) →
        resolveMergeLoci sa w fallback entries = (w', maxWeightLocus fallback entries))) ∧
    (entries.length ≥ 2 →
      (sa.classifyLocus = none ∨
       (∃ f, sa.classifyLocus = some f ∧ uniformNonZeroTag (entries.map fun p => f w p.1) = none) ∨
       (∃ f L, sa.classifyLocus = some f ∧ uniformNonZeroTag (entries.map fun p => f w p.1) = some L ∧
         sa.mergeLociForLocus L = none)) →
      resolveMergeLoci sa w fallback entries =
        match sa.mergeLociGlobal with
        | some fn => applyMergeCallback fn w fallback entries
        | none    => (w, maxWeightLocus fallback entries)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    simp [resolveMergeLoci, hlt]
  · intro f L fn hlen hf huni hreg
    have hnotlt : ¬ (entries.length < 2) := Nat.not_lt.mpr hlen
    refine ⟨?_, ?_⟩
    · intro w' loc hacc
      simp [resolveMergeLoci, hnotlt, hf, huni, hreg, firstSome, applyMergeCallback, hacc]
    · intro w' hrej
      simp [resolveMergeLoci, hnotlt, hf, huni, hreg, firstSome, applyMergeCallback, hrej]
  · intro hlen hfall
    have hnotlt : ¬ (entries.length < 2) := Nat.not_lt.mpr hlen
    rcases hfall with hnone | ⟨f, hf, huni⟩ | ⟨f, L, hf, huni, hreg⟩
    · simp [resolveMergeLoci, hnotlt, hnone, firstSome]
    · simp [resolveMergeLoci, hnotlt, hf, huni, firstSome]
    · simp [resolveMergeLoci, hnotlt, hf, huni, hreg, firstSome]

end OGMR.AdapterSpec
