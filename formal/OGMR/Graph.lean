import OGMR.Channel
import OGMR.Lexicon

/-!
  # OGMR.Graph — Pure `G = (V, E)` Authoring Graph, Auto-Boundaries, B-Pure T2 `topoB` & Algebraic `CoreGraph` IR (v0.9.0)

  Cleanest possible mathematical form:
  - **Surface `FlowGraph` = Pure `G = (V, E)`**: ZERO `WORLD` endpoints, ZERO `AddEntry`, ZERO `AddWorldOut`, ZERO `Port`!
    - `NodeDef(measure, Θ, γ, conceptId?, params[])` (`Θ = 0, γ > 0` permitted for generators;
      strict 3A param arity: `conceptId = none → params = []`, `conceptId = some c → params.length = c.params.length`)
    - `EdgeDef(fromNode, toNode, exit?, weight, B > 0)` (strictly internal `Node → Node`!)
  - **Automatic Boundary Deduction**:
    - **Auto `IN`**: `node.conceptId = none ∧ inDegree(node) = 0` → opens an untyped `IN` channel (`measure`, `nodeId = v.val + 1`)
    - **Auto `OUT`**: `node.conceptId = some c` → world-out action node (`conceptId = c`, `params`, `nodeId = v.val + 1`)
  - **B-Pure + Dimensionally Consistent T2 `topologyBandwidth`**:
    - Zero boundary `B` in the Graph; Core deterministically computes read-only `topoB ∈ (0, ∞]`:
      - Auto `IN`: `min_{e ∈ E^+(v), w_e > 0} (B_e / w_e)`
      - Auto `OUT`: `min(∑_{e ∈ E^-(v), w_e > 0} B_e · R*(m_u → m_v), min_{e ∈ E^+_flow(v), w_e > 0} (B_e / w_e))`
        (with empty active `E^-(v)` → `∞`; for split `Θ > 0 ∧ conceptId = some c` nodes, reports steady-state inflow cap)
    - Adapter authoritatively decides and returns `B_eff ∈ [0, ∞]` at `openChannel`!
  - **Sound Perron–Frobenius Rule 4**: covers ALL `B = ∞, w > 0` edges from pure internal nodes (both `.router` and `.lif`)
    and `FLOW` edges from world-action nodes (preventing lossless `B = ∞` `.lif` infinite loops!).
  - **Static Validator (`validateGraph`)** + formal preservation theorem **`lowerGraph_preserves_valid`**.
-/

namespace OGMR

inductive ExitKind where
  | flow
  | match_
  | rest
  deriving DecidableEq, Repr

/-! ## 1. Pure `G = (V, E)` Surface Graph (`FlowGraph`) -/

/-- 1-based surface node identifier matching C11 `OgmrNodeId` (`0 = OGMR_NODE_ID_NONE`). -/
def surfaceNodeId {nV : Nat} (v : Fin nV) : Nat := v.val + 1

structure NodeDef (nM nC : Nat) where
  measure   : Fin nM
  threshold : Rat := 0
  leak      : Rat := 0
  conceptId : Option (Fin nC) := none
  params    : List Rat := []
  deriving DecidableEq, Repr

/-- Pure internal directed channel `fromNode → toNode` (strictly `B > 0` or `∞`). -/
structure EdgeDef (nV : Nat) where
  fromNode  : Fin nV
  toNode    : Fin nV
  exit      : Option ExitKind := none
  weight    : Rat := 1
  bandwidth : Bandwidth Rat := .infinite
  deriving DecidableEq, Repr

structure FlowGraph (nM nC nV : Nat) where
  nodes   : Fin nV → NodeDef nM nC
  edges   : List (EdgeDef nV)
  origins : Fin nV → Nat × Nat := fun v => (0, surfaceNodeId v)

def isWorldActionNode {nM nC nV : Nat} (g : FlowGraph nM nC nV) (v : Fin nV) : Bool :=
  (g.nodes v).conceptId.isSome

def inEdges {nM nC nV : Nat} (g : FlowGraph nM nC nV) (v : Fin nV) : List (EdgeDef nV) :=
  g.edges.filter (fun e => decide (e.toNode = v))

def outEdges {nM nC nV : Nat} (g : FlowGraph nM nC nV) (v : Fin nV) : List (EdgeDef nV) :=
  g.edges.filter (fun e => decide (e.fromNode = v))

def exitOutEdges {nM nC nV : Nat} (g : FlowGraph nM nC nV) (v : Fin nV) (ex : ExitKind) : List (EdgeDef nV) :=
  g.edges.filter (fun e => decide (e.fromNode = v ∧ e.exit = some ex))

/-- Auto-`IN` nodes: pure internal nodes (`conceptId = none`) with internal in-degree `= 0`. -/
def autoInNodes {nM nC nV : Nat} (g : FlowGraph nM nC nV) : List (Fin nV) :=
  (List.finRange nV).filter (fun v => (g.nodes v).conceptId.isNone && (inEdges g v).isEmpty)

def sumEdgeWeights {nV : Nat} (es : List (EdgeDef nV)) : Rat :=
  es.foldl (fun acc e => acc + e.weight) 0

/-- Internal `Node → Node` pipes require strictly positive `B > 0` (or `∞`) to prevent zombie deadlocks! -/
def validInternalBandwidth (B : Bandwidth Rat) : Bool :=
  match B with
  | .infinite => true
  | .finite b => decide (0 < b)

/-- Clamp node parameters to Lexicon concept `[lo, hi]` bounds (Core does ONLY range clamping!). -/
def clampParams (ranges : List ParamRange) (vals : List Rat) : List Rat :=
  match ranges, vals with
  | [], _ => []
  | r :: rs, v :: vs =>
    let clamped := if v < r.lo then r.lo else if v > r.hi then r.hi else v
    clamped :: clampParams rs vs
  | r :: rs, [] => r.lo :: clampParams rs []

/-! ## 2. B-Pure T2 Topological Bottleneck Bandwidth (`topoInBandwidth` / `topoOutBandwidth`) -/

def bwMin (a b : Bandwidth Rat) : Bandwidth Rat :=
  match a, b with
  | .infinite, x => x
  | x, .infinite => x
  | .finite x, .finite y => .finite (if x ≤ y then x else y)

def bwAdd (a b : Bandwidth Rat) : Bandwidth Rat :=
  match a, b with
  | .infinite, _ => .infinite
  | _, .infinite => .infinite
  | .finite x, .finite y => .finite (x + y)

def edgeDrainCap {nV : Nat} (e : EdgeDef nV) : Bandwidth Rat :=
  if e.weight > 0 then
    match e.bandwidth with
    | .infinite => .infinite
    | .finite b => .finite (b / e.weight)
  else .infinite

/-- Incoming edge capacity converted into `measure(e.toNode)` units via APSP `rateProd`. -/
def edgeConvertedInCap {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) (e : EdgeDef nV) : Bandwidth Rat :=
  match e.bandwidth with
  | .infinite => .infinite
  | .finite b =>
    match clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure with
    | some rt => .finite (b * rt.rateProd)
    | none => .infinite

/-- T2 read-only topological bottleneck for an auto `IN` node: `min_{e ∈ E^+(v), w_e > 0} (B_e / w_e)`. -/
def topoInBandwidth {nM nC nV : Nat} (g : FlowGraph nM nC nV) (v : Fin nV) : Bandwidth Rat :=
  (outEdges g v).foldl (fun acc e => bwMin acc (edgeDrainCap e)) .infinite

/-- T2 read-only topological bottleneck for an auto `OUT` node (in `measure(v) / time` units):
    `min(∑_{e ∈ E^-(v), w_e > 0} B_e · R*(m_u → m_v), min_{e ∈ E^+_flow(v), w_e > 0} (B_e / w_e))`
    (with empty active `E^-(v)` → `∞`). -/
def topoOutBandwidth {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) (v : Fin nV) : Bandwidth Rat :=
  let activeIn := (inEdges g v).filter (fun e => decide (e.weight > 0))
  let inCap : Bandwidth Rat :=
    if activeIn.isEmpty then .infinite
    else activeIn.foldl (fun acc e => bwAdd acc (edgeConvertedInCap clex g e)) (.finite 0)
  let flowCap : Bandwidth Rat :=
    (exitOutEdges g v .flow).foldl (fun acc e => bwMin acc (edgeDrainCap e)) .infinite
  bwMin inCap flowCap

/-! ## 3. Static Validator (Rules + Sound `O(n³)` Perron–Frobenius Rule 4 Covering `.lif` & `.worldOut` `FLOW` Cycles!) -/

def rule4ZeroEdges {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) : List (Fin nV × Fin nV × Rat) :=
  let valArr := bfMemoVec clex.lexicon.converts nM
  let val (m : Fin nM) : Rat := valArr.1[m.val]'(by rw [valArr.2]; exact m.isLt)
  g.edges.filterMap (fun e =>
    match e.bandwidth with
    | .infinite =>
      let u := e.fromNode
      let v := e.toNode
      let srcIncluded : Bool :=
        if isWorldActionNode g u then decide (e.exit = some .flow) else true
      if srcIncluded && decide (0 < e.weight) then
        match clex.routes (g.nodes u).measure (g.nodes v).measure with
        | some rt =>
          let vu := val (g.nodes u).measure
          let vv := val (g.nodes v).measure
          if vu > 0 then some (u, v, e.weight * (rt.rateProd * vv / vu)) else none
        | none => none
      else none
    | .finite _ => none)

def rule4Reach {nV : Nat} (zeroEdges : List (Fin nV × Fin nV × Rat)) : Fin nV → Fin nV → Bool :=
  let idx (i j : Nat) : Nat := i * nV + j
  let initReach : Array Bool :=
    Array.ofFn (n := nV * nV) (fun p =>
      let i := p.val / nV
      let j := p.val % nV
      zeroEdges.any (fun q => decide (q.1.val = i ∧ q.2.1.val = j)))
  let reachArr : Array Bool :=
    (List.finRange nV).foldl (fun r k =>
      Array.ofFn (n := nV * nV) (fun p =>
        let i := p.val / nV
        let j := p.val % nV
        (r[idx i j]?.getD false) ||
        ((r[idx i k.val]?.getD false) && (r[idx k.val j]?.getD false)))) initReach
  fun i j => reachArr[idx i.val j.val]?.getD false

def rule4SccSum {nV : Nat} (zeroEdges : List (Fin nV × Fin nV × Rat))
    (reach : Fin nV → Fin nV → Bool) (u x : Fin nV) : Rat :=
  zeroEdges.foldl (fun acc q =>
    if decide (q.1 = x) && reach u q.2.1 && reach q.2.1 u then acc + q.2.2 else acc) 0

def validateRule4ZeroLatencyCycles {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) : Bool :=
  let zeroEdges := rule4ZeroEdges clex g
  let reach := rule4Reach zeroEdges
  (List.finRange nV).all (fun u =>
    if !reach u u then true
    else
      let sccSums : List Rat := (List.finRange nV).filterMap (fun x =>
        if !(reach u x && reach x u) then none
        else some (rule4SccSum zeroEdges reach u x))
      sccSums.all (fun s => decide (s ≤ 1)) && sccSums.any (fun s => decide (s < 1)))

/-- Static pattern validator for reusable `FlowGraph` / `Pattern` modules:
    validates all node/concept/param/weight/edge/conversion invariants and Perron–Frobenius Rule 4,
    WITHOUT requiring an auto-`IN` entry (`hasEntry` is checked only when building a runnable `FlowGraph`). -/
def validatePattern {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) : Bool :=
  let nodesOk := (List.finRange nV).all (fun v =>
    let nd := g.nodes v
    let basic := decide (0 ≤ nd.threshold) && decide (0 ≤ nd.leak)
    let conceptAndParamsOk :=
      match nd.conceptId with
      | some c =>
        let cdef := clex.lexicon.concepts c
        let mOk := match cdef.measure with
          | some cm => decide (nd.measure = cm)
          | none => true
        let pOk := decide (nd.params.length = cdef.params.length)
        mOk && pOk
      | none =>
        decide nd.params.isEmpty
    let weightsOk :=
      if isWorldActionNode g v then
        decide (sumEdgeWeights (exitOutEdges g v .flow) ≤ 1) &&
        decide (sumEdgeWeights (exitOutEdges g v .match_) ≤ 1) &&
        decide (sumEdgeWeights (exitOutEdges g v .rest) ≤ 1)
      else
        decide (sumEdgeWeights (outEdges g v) ≤ 1)
    basic && conceptAndParamsOk && weightsOk)
  let edgesOk := g.edges.all (fun e =>
    let wOk := decide (0 ≤ e.weight)
    let exitOk :=
      if isWorldActionNode g e.fromNode then e.exit.isSome else e.exit.isNone
    let routeOk := (clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure).isSome
    validInternalBandwidth e.bandwidth && wOk && exitOk && routeOk)
  nodesOk && edgesOk && validateRule4ZeroLatencyCycles clex g

/-- Static graph validator for runnable `FlowGraph` (requires `≥ 1` auto-`IN` entry node + `validatePattern`). -/
def validateGraph {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) : Bool :=
  let hasEntry := !(autoInNodes g).isEmpty
  let nodesOk := (List.finRange nV).all (fun v =>
    let nd := g.nodes v
    let basic := decide (0 ≤ nd.threshold) && decide (0 ≤ nd.leak)
    let conceptAndParamsOk :=
      match nd.conceptId with
      | some c =>
        let cdef := clex.lexicon.concepts c
        let mOk := match cdef.measure with
          | some cm => decide (nd.measure = cm)
          | none => true
        let pOk := decide (nd.params.length = cdef.params.length)
        mOk && pOk
      | none =>
        decide nd.params.isEmpty
    let weightsOk :=
      if isWorldActionNode g v then
        decide (sumEdgeWeights (exitOutEdges g v .flow) ≤ 1) &&
        decide (sumEdgeWeights (exitOutEdges g v .match_) ≤ 1) &&
        decide (sumEdgeWeights (exitOutEdges g v .rest) ≤ 1)
      else
        decide (sumEdgeWeights (outEdges g v) ≤ 1)
    basic && conceptAndParamsOk && weightsOk)
  let edgesOk := g.edges.all (fun e =>
    let wOk := decide (0 ≤ e.weight)
    let exitOk :=
      if isWorldActionNode g e.fromNode then e.exit.isSome else e.exit.isNone
    let routeOk := (clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure).isSome
    validInternalBandwidth e.bandwidth && wOk && exitOk && routeOk)
  hasEntry && nodesOk && edgesOk && validateRule4ZeroLatencyCycles clex g

theorem validateGraph_eq_validatePattern_and_hasEntry {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    validateGraph clex g = (!(autoInNodes g).isEmpty && validatePattern clex g) := by
  unfold validateGraph validatePattern
  simp only [Bool.and_assoc]

/-! ## 4. Algebraically Pure Core IR (`CoreGraph`) & Deterministic Lowering (`lowerGraph`) -/

inductive CoreNode (nM nC : Nat) where
  | router   (measure : Fin nM)
  | lif      (measure : Fin nM) (threshold : Rat) (leak : Rat)
  | worldOut (measure : Fin nM) (conceptId : Fin nC) (params : List Rat)
             (topoB : Bandwidth Rat) (instanceId : Nat := 0) (originNodeId : Nat := 0)
  deriving DecidableEq, Repr

def CoreNode.measure {nM nC : Nat} : CoreNode nM nC → Fin nM
  | .router m => m
  | .lif m _ _ => m
  | .worldOut m _ _ _ _ _ => m

structure InEntryDef (nM nCV : Nat) where
  targetNode   : Fin nCV
  measure      : Fin nM
  topoB        : Bandwidth Rat
  instanceId   : Nat := 0
  originNodeId : Nat := 0
  deriving DecidableEq, Repr

structure CoreEdge (nCV : Nat) where
  edgeId    : Nat
  fromNode  : Fin nCV
  toNode    : Fin nCV
  exit      : Option ExitKind := none
  weight    : Rat := 1
  bandwidth : Bandwidth Rat := .infinite
  deriving DecidableEq, Repr

structure CoreGraph (nM nC nCV : Nat) where
  nodes     : Fin nCV → CoreNode nM nC
  inEntries : List (InEntryDef nM nCV)
  edges     : List (CoreEdge nCV)

def coreOutEdges {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (v : Fin nCV) : List (CoreEdge nCV) :=
  cg.edges.filter (fun e => decide (e.fromNode = v))

def coreExitEdges {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (v : Fin nCV) (ex : ExitKind) :
    List (CoreEdge nCV) :=
  cg.edges.filter (fun e => decide (e.fromNode = v ∧ e.exit = some ex))

private def clampConceptParams {nM nC : Nat} (clex : CompiledLexicon nM nC)
    (c : Fin nC) (vals : List Rat) : List Rat :=
  clampParams (clex.lexicon.concepts c).params vals

def lowerGraph {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    CoreGraph nM nC (2 * nV) :=
  let isSplit (v : Fin nV) : Bool := isWorldActionNode g v && decide ((g.nodes v).threshold > 0)
  let entrySlot (v : Fin nV) : Fin (2 * nV) := ⟨v.val, by omega⟩
  let outSlot (v : Fin nV) : Fin (2 * nV) :=
    if isSplit v then ⟨nV + v.val, by omega⟩ else ⟨v.val, by omega⟩
  let coreNodes : Fin (2 * nV) → CoreNode nM nC := fun idx =>
    if hlo : idx.val < nV then
      let v : Fin nV := ⟨idx.val, hlo⟩
      let nd := g.nodes v
      match nd.conceptId with
      | some c =>
        if nd.threshold > 0 then .lif nd.measure nd.threshold nd.leak
        else .worldOut nd.measure c (clampConceptParams clex c nd.params) (topoOutBandwidth clex g v)
                       (g.origins v).1 (g.origins v).2
      | none =>
        if nd.threshold > 0 then .lif nd.measure nd.threshold nd.leak
        else .router nd.measure
    else
      let v : Fin nV := ⟨idx.val - nV, by omega⟩
      let nd := g.nodes v
      match nd.conceptId with
      | some c =>
        if nd.threshold > 0 then
          .worldOut nd.measure c (clampConceptParams clex c nd.params) (topoOutBandwidth clex g v)
                    (g.origins v).1 (g.origins v).2
        else .router nd.measure
      | none => .router nd.measure
  let inEntries : List (InEntryDef nM (2 * nV)) :=
    (autoInNodes g).map (fun v =>
      { targetNode := entrySlot v
      , measure := (g.nodes v).measure
      , topoB := topoInBandwidth g v
      , instanceId := (g.origins v).1
      , originNodeId := (g.origins v).2 })
  let (intEdges, nextEid) :=
    g.edges.foldl (fun (acc : List (CoreEdge (2 * nV)) × Nat) e =>
      let ce : CoreEdge (2 * nV) :=
        { edgeId := acc.2
        , fromNode := outSlot e.fromNode
        , toNode := entrySlot e.toNode
        , exit := e.exit
        , weight := e.weight
        , bandwidth := e.bandwidth }
      (acc.1 ++ [ce], acc.2 + 1)) ([], 0)
  let (allEdges, _) :=
    (List.finRange nV).foldl (fun (acc : List (CoreEdge (2 * nV)) × Nat) v =>
      if isSplit v then
        let bridge : CoreEdge (2 * nV) :=
          { edgeId := acc.2
          , fromNode := entrySlot v
          , toNode := outSlot v
          , exit := none
          , weight := 1
          , bandwidth := .infinite }
        (acc.1 ++ [bridge], acc.2 + 1)
      else acc) (intEdges, nextEid)
  { nodes := coreNodes, inEntries := inEntries, edges := allEdges }

/-! ## 5. Formal Lowering Structural Preservation Theorem (`lowerGraph_preserves_valid`) -/

def CoreGraphValid {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) : Prop :=
  (∀ v : Fin nCV, match cg.nodes v with
    | .router _ => True
    | .lif _ theta gamma => (0 : Rat) < theta ∧ (0 : Rat) ≤ gamma
    | .worldOut _ _ _ topoB _ _ => validInternalBandwidth topoB = true) ∧
  cg.inEntries.isEmpty = false ∧
  (∀ p ∈ cg.inEntries, validInternalBandwidth p.topoB = true) ∧
  (∀ e ∈ cg.edges, (0 : Rat) ≤ e.weight ∧ validInternalBandwidth e.bandwidth = true)

private theorem bwMin_valid {a b : Bandwidth Rat}
    (ha : validInternalBandwidth a = true) (hb : validInternalBandwidth b = true) :
    validInternalBandwidth (bwMin a b) = true := by
  cases a with
  | infinite => exact hb
  | finite x =>
    cases b with
    | infinite => exact ha
    | finite y =>
      simp only [bwMin, validInternalBandwidth, decide_eq_true_eq] at ha hb ⊢
      split <;> assumption

private theorem rat_lt_of_le_ne {a b : Rat} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := Rat.not_lt.mp hlt
    exact False.elim (hne (Rat.le_antisymm hle hge))

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) h2
  apply rat_lt_of_le_ne hle
  intro heq
  subst heq
  exact Rat.ne_of_lt h1 (Rat.le_antisymm (Rat.le_of_lt h1) h2)

private theorem bwAdd_pos {a b : Bandwidth Rat}
    (ha : match a with | .infinite => True | .finite x => (0 : Rat) ≤ x)
    (hb : validInternalBandwidth b = true) :
    validInternalBandwidth (bwAdd a b) = true := by
  cases a with
  | infinite => rfl
  | finite x =>
    cases b with
    | infinite => rfl
    | finite y =>
      simp only [bwAdd, validInternalBandwidth, decide_eq_true_eq] at hb ⊢
      have h1 : (0 : Rat) + y ≤ x + y := by
        rw [Rat.add_comm 0 y, Rat.add_comm x y]
        exact (Rat.add_le_add_left (c := y)).mpr ha
      have h2 : (0 : Rat) < 0 + y := by simpa [Rat.zero_add] using hb
      exact rat_lt_of_lt_of_le h2 h1

private theorem edgeDrainCap_valid {nV : Nat} (e : EdgeDef nV)
    (hb : validInternalBandwidth e.bandwidth = true) :
    validInternalBandwidth (edgeDrainCap e) = true := by
  unfold edgeDrainCap
  by_cases hw : e.weight > 0
  · simp only [hw, ↓reduceIte]
    cases hB : e.bandwidth with
    | infinite => rfl
    | finite b =>
      simp only [hB, validInternalBandwidth, decide_eq_true_eq] at hb ⊢
      have hdiv := OGMR.div_pos (α := Rat) ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩ ⟨Rat.le_of_lt hw, Rat.ne_of_lt hw⟩
      exact rat_lt_of_le_ne hdiv.1 hdiv.2
  · simp only [hw, ↓reduceIte]; rfl

private theorem edgeConvertedInCap_valid {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) (e : EdgeDef nV)
    (hb : validInternalBandwidth e.bandwidth = true) :
    validInternalBandwidth (edgeConvertedInCap clex g e) = true := by
  unfold edgeConvertedInCap
  cases hB : e.bandwidth with
  | infinite => rfl
  | finite b =>
    simp only [hB, validInternalBandwidth, decide_eq_true_eq] at hb
    cases hrt : clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure with
    | none => rfl
    | some rt =>
      simp only [validInternalBandwidth, decide_eq_true_eq]
      have hrp : (0 : Rat) < rt.rateProd := clex.route_rateProd_pos _ _ rt hrt
      have hmul := OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩ ⟨Rat.le_of_lt hrp, Rat.ne_of_lt hrp⟩
      exact rat_lt_of_le_ne hmul.1 hmul.2

private theorem foldl_bwMin_valid {nV : Nat} (es : List (EdgeDef nV))
    (hes : ∀ e ∈ es, validInternalBandwidth e.bandwidth = true)
    (init : Bandwidth Rat) (hinit : validInternalBandwidth init = true) :
    validInternalBandwidth (es.foldl (fun acc e => bwMin acc (edgeDrainCap e)) init) = true := by
  induction es generalizing init with
  | nil => exact hinit
  | cons e es ih =>
    simp only [List.foldl_cons]
    exact ih (fun x hx => hes x (List.Mem.tail _ hx)) _ (bwMin_valid hinit (edgeDrainCap_valid e (hes e (List.Mem.head _))))

private theorem foldl_bwAdd_converted_pos {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (e0 : EdgeDef nV) (es : List (EdgeDef nV))
    (h0 : validInternalBandwidth e0.bandwidth = true)
    (hes : ∀ e ∈ es, validInternalBandwidth e.bandwidth = true) :
    validInternalBandwidth ((e0 :: es).foldl (fun acc e => bwAdd acc (edgeConvertedInCap clex g e)) (.finite 0)) = true := by
  have hfirst : validInternalBandwidth (bwAdd (.finite 0) (edgeConvertedInCap clex g e0)) = true :=
    bwAdd_pos (Rat.le_refl) (edgeConvertedInCap_valid clex g e0 h0)
  have hstep : ∀ (xs : List (EdgeDef nV)) (acc : Bandwidth Rat),
      validInternalBandwidth acc = true →
      (∀ e ∈ xs, validInternalBandwidth e.bandwidth = true) →
      validInternalBandwidth (xs.foldl (fun a e => bwAdd a (edgeConvertedInCap clex g e)) acc) = true := by
    intro xs
    induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hxs
      simp only [List.foldl_cons]
      apply ih
      · apply bwAdd_pos _ (edgeConvertedInCap_valid clex g x (hxs x (List.Mem.head _)))
        cases acc with
        | infinite => trivial
        | finite v =>
          simp only [validInternalBandwidth, decide_eq_true_eq] at hacc
          exact Rat.le_of_lt hacc
      · intro y hy; exact hxs y (List.Mem.tail _ hy)
  simp only [List.foldl_cons]
  exact hstep es _ hfirst hes

theorem lowerGraph_preserves_valid {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateGraph clex g = true) :
    CoreGraphValid (lowerGraph clex g) := by
  unfold validateGraph at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨hHasEntry, hNodes⟩, hEdges⟩, _⟩
  have hNodeOk : ∀ v : Fin nV, (0 : Rat) ≤ (g.nodes v).threshold ∧ (0 : Rat) ≤ (g.nodes v).leak := by
    intro v
    have h := List.all_eq_true.mp hNodes v (List.mem_finRange v)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  have hEdgeOk : ∀ e ∈ g.edges, validInternalBandwidth e.bandwidth = true ∧ (0 : Rat) ≤ e.weight := by
    intro e he
    have h := List.all_eq_true.mp hEdges e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  have hTopoIn : ∀ v : Fin nV, validInternalBandwidth (topoInBandwidth g v) = true := by
    intro v
    unfold topoInBandwidth
    apply foldl_bwMin_valid
    · intro e he
      unfold outEdges at he
      exact (hEdgeOk e (List.mem_filter.mp he).1).1
    · rfl
  have hTopoOut : ∀ v : Fin nV, validInternalBandwidth (topoOutBandwidth clex g v) = true := by
    intro v
    unfold topoOutBandwidth
    apply bwMin_valid
    · cases hin : (inEdges g v).filter (fun e => decide (e.weight > 0)) with
      | nil => rfl
      | cons e0 es =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hmem : ∀ e ∈ e0 :: es, validInternalBandwidth e.bandwidth = true := by
          intro e he
          have h1 : e ∈ (inEdges g v).filter (fun e => decide (e.weight > 0)) := by rw [hin]; exact he
          have h2 : e ∈ inEdges g v := (List.mem_filter.mp h1).1
          unfold inEdges at h2
          exact (hEdgeOk e (List.mem_filter.mp h2).1).1
        exact foldl_bwAdd_converted_pos clex g e0 es (hmem e0 (List.Mem.head _)) (fun e he => hmem e (List.Mem.tail _ he))
    · apply foldl_bwMin_valid
      · intro e he
        unfold exitOutEdges at he
        exact (hEdgeOk e (List.mem_filter.mp he).1).1
      · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Core nodes validity
    intro idx
    unfold lowerGraph
    dsimp only
    by_cases hlo : idx.val < nV
    · simp only [hlo, ↓reduceDIte]
      cases hc : (g.nodes ⟨idx.val, hlo⟩).conceptId with
      | some c =>
        by_cases hth : (g.nodes ⟨idx.val, hlo⟩).threshold > 0
        · simp only [hth, ↓reduceIte]; exact ⟨trivial, (hNodeOk ⟨idx.val, hlo⟩).2⟩
        · simp only [hth, ↓reduceIte]; exact hTopoOut ⟨idx.val, hlo⟩
      | none =>
        by_cases hth : (g.nodes ⟨idx.val, hlo⟩).threshold > 0
        · simp only [hth, ↓reduceIte]; exact ⟨trivial, (hNodeOk ⟨idx.val, hlo⟩).2⟩
        · simp only [hth, ↓reduceIte]
    · simp only [hlo, ↓reduceDIte]
      have hsub : idx.val - nV < nV := by omega
      cases hc : (g.nodes ⟨idx.val - nV, hsub⟩).conceptId with
      | some c =>
        by_cases hth : (g.nodes ⟨idx.val - nV, hsub⟩).threshold > 0
        · simp only [hth, ↓reduceIte]; exact hTopoOut ⟨idx.val - nV, hsub⟩
        · simp only [hth, ↓reduceIte]
      | none => trivial
  · -- At least 1 auto-IN entry exists
    unfold lowerGraph
    dsimp only
    rw [List.isEmpty_map]
    cases h : (autoInNodes g).isEmpty
    · rfl
    · simp [h] at hHasEntry
  · -- All InEntryDef topoB valid (> 0 or ∞)
    unfold lowerGraph
    dsimp only
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨v, _, rfl⟩
    exact hTopoIn v
  · -- CoreEdge validity (nonneg weight + strictly positive internal bandwidth!)
    unfold lowerGraph
    dsimp only
    let isSplit (v : Fin nV) : Bool := isWorldActionNode g v && decide ((g.nodes v).threshold > 0)
    let entrySlot (v : Fin nV) : Fin (2 * nV) := ⟨v.val, by omega⟩
    let outSlot (v : Fin nV) : Fin (2 * nV) :=
      if isSplit v then ⟨nV + v.val, by omega⟩ else ⟨v.val, by omega⟩
    have hfold1 : ∀ (es : List (EdgeDef nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
        (∀ e ∈ es, e ∈ g.edges) →
        (∀ c ∈ acc.1, (0 : Rat) ≤ c.weight ∧ validInternalBandwidth c.bandwidth = true) →
        ∀ c ∈ (es.foldl (fun (acc : List (CoreEdge (2 * nV)) × Nat) e =>
          let ce : CoreEdge (2 * nV) :=
            { edgeId := acc.2, fromNode := outSlot e.fromNode, toNode := entrySlot e.toNode
            , exit := e.exit, weight := e.weight, bandwidth := e.bandwidth }
          (acc.1 ++ [ce], acc.2 + 1)) acc).1, (0 : Rat) ≤ c.weight ∧ validInternalBandwidth c.bandwidth = true := by
      intro es
      induction es with
      | nil => intro acc _ hacc; exact hacc
      | cons e es ih =>
        intro acc hes hacc
        simp only [List.foldl_cons]
        apply ih
        · intro x hx; exact hes x (List.Mem.tail _ hx)
        · have he0 := hEdgeOk e (hes e (List.Mem.head _))
          intro c hc
          rw [List.mem_append] at hc
          cases hc with
          | inl h1 => exact hacc c h1
          | inr h2 =>
            simp only [List.mem_singleton] at h2
            rw [h2]; exact ⟨he0.2, he0.1⟩
    have hfold2 : ∀ (vs : List (Fin nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
        (∀ c ∈ acc.1, (0 : Rat) ≤ c.weight ∧ validInternalBandwidth c.bandwidth = true) →
        ∀ c ∈ (vs.foldl (fun (acc : List (CoreEdge (2 * nV)) × Nat) v =>
          if isSplit v then
            let bridge : CoreEdge (2 * nV) :=
              { edgeId := acc.2, fromNode := entrySlot v, toNode := outSlot v
              , exit := none, weight := 1, bandwidth := .infinite }
            (acc.1 ++ [bridge], acc.2 + 1)
          else acc) acc).1, (0 : Rat) ≤ c.weight ∧ validInternalBandwidth c.bandwidth = true := by
      intro vs
      induction vs with
      | nil => intro acc hacc; exact hacc
      | cons v vs ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        split
        · intro c hc
          rw [List.mem_append] at hc
          cases hc with
          | inl h1 => exact hacc c h1
          | inr h2 =>
            simp only [List.mem_singleton] at h2
            rw [h2]; exact ⟨show (0 : Rat) ≤ 1 by decide +kernel, rfl⟩
        · exact hacc
    apply hfold2
    apply hfold1 g.edges ([], 0) (fun _ h => h)
    intro c hc; cases hc

/-! ## 6. Strengthened `CoreGraphWellTyped` Preservation (`edgeId` Uniqueness, Clamped Params, Exit Typing & Sub-Markovian Weights) -/

def sumCoreEdgeWeights {nCV : Nat} (es : List (CoreEdge nCV)) : Rat :=
  es.foldl (fun acc e => acc + e.weight) 0

def CoreNode.isWorldOut {nM nC : Nat} : CoreNode nM nC → Bool
  | .worldOut .. => true
  | _ => false

def CoreGraphWellTyped {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV) : Prop :=
  CoreGraphValid cg ∧
  (cg.edges.map CoreEdge.edgeId).Nodup ∧
  (∀ v : Fin nCV, match cg.nodes v with
    | .worldOut m c params _ _ _ =>
      (match (clex.lexicon.concepts c).measure with | some cm => m = cm | none => True) ∧
      params.length = (clex.lexicon.concepts c).params.length ∧
      ∀ pr ∈ params.zip (clex.lexicon.concepts c).params, pr.2.lo ≤ pr.1 ∧ pr.1 ≤ pr.2.hi
    | _ => True) ∧
  (∀ ce ∈ cg.edges,
    (clex.routes (cg.nodes ce.fromNode).measure (cg.nodes ce.toNode).measure).isSome = true ∧
    ce.exit.isSome = (cg.nodes ce.fromNode).isWorldOut) ∧
  (∀ v : Fin nCV,
    if (cg.nodes v).isWorldOut then
      sumCoreEdgeWeights (coreExitEdges cg v .flow) ≤ 1 ∧
      sumCoreEdgeWeights (coreExitEdges cg v .match_) ≤ 1 ∧
      sumCoreEdgeWeights (coreExitEdges cg v .rest) ≤ 1
    else
      sumCoreEdgeWeights (coreOutEdges cg v) ≤ 1)

theorem clampParams_spec (ranges : List ParamRange) (vals : List Rat)
    (hvalid : ∀ r ∈ ranges, r.lo ≤ r.hi)
    (hlen : vals.length = ranges.length) :
    (clampParams ranges vals).length = ranges.length ∧
    ∀ pr ∈ (clampParams ranges vals).zip ranges, pr.2.lo ≤ pr.1 ∧ pr.1 ≤ pr.2.hi := by
  induction ranges generalizing vals with
  | nil =>
    cases vals with
    | nil => exact ⟨rfl, fun _ h => (by cases h)⟩
    | cons _ _ => cases hlen
  | cons r rs ih =>
    cases vals with
    | nil => cases hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hr : r.lo ≤ r.hi := hvalid r (List.Mem.head _)
      have hrs : ∀ r' ∈ rs, r'.lo ≤ r'.hi := fun r' hm => hvalid r' (List.Mem.tail _ hm)
      have hih := ih vs hrs hlen
      simp only [clampParams, List.length_cons, hih.1, true_and, List.zip_cons_cons, List.mem_cons]
      intro pr hpr
      cases hpr with
      | inl heq =>
        rw [heq]; dsimp only
        by_cases h1 : v < r.lo
        · simp only [h1, ↓reduceIte]; exact ⟨Rat.le_refl, hr⟩
        · simp only [h1, ↓reduceIte]
          have hge : r.lo ≤ v := Rat.not_lt.mp h1
          by_cases h2 : v > r.hi
          · simp only [h2, ↓reduceIte]; exact ⟨hr, Rat.le_refl⟩
          · simp only [h2, ↓reduceIte]; exact ⟨hge, Rat.not_lt.mp h2⟩
      | inr htail => exact hih.2 pr htail

private theorem nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnot : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    exact List.nodup_cons.mpr ⟨(fun h => by cases h), List.Pairwise.nil⟩
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
    refine ⟨?_, ih hnd.2 (fun hm => hnot (List.Mem.tail _ hm))⟩
    intro hm
    cases hm with
    | inl h1 => exact hnd.1 h1
    | inr h2 => subst h2; exact hnot (List.Mem.head _)

private theorem foldl_add_shift {α : Type} (f : α → Rat) (xs : List α) (init : Rat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + f x), ih (f x), Rat.add_assoc]

private theorem sumCore_append {nCV : Nat} (a b : List (CoreEdge nCV)) :
    sumCoreEdgeWeights (a ++ b) = sumCoreEdgeWeights a + sumCoreEdgeWeights b := by
  unfold sumCoreEdgeWeights
  rw [List.foldl_append, foldl_add_shift CoreEdge.weight b]

theorem lowerGraph_wellTyped {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateGraph clex g = true) :
    CoreGraphWellTyped clex (lowerGraph clex g) := by
  have hcgValid := lowerGraph_preserves_valid clex g hv
  have hvl := clex.valid
  unfold validateLexicon at hvl
  simp only [Bool.and_eq_true] at hvl
  have hconv : validateConversions clex.lexicon.converts = true := hvl.1.2
  have hparams : ∀ (c : Fin nC) (r : ParamRange), r ∈ (clex.lexicon.concepts c).params → r.lo ≤ r.hi := by
    intro c r hr
    have hc := List.all_eq_true.mp hvl.2 c (List.mem_finRange c)
    exact of_decide_eq_true (List.all_eq_true.mp hc r hr)
  unfold validateGraph at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨_, hNodes⟩, hEdges⟩, _⟩
  let cg := lowerGraph clex g
  let isSplit (v : Fin nV) : Bool := isWorldActionNode g v && decide ((g.nodes v).threshold > 0)
  let entrySlot (v : Fin nV) : Fin (2 * nV) := ⟨v.val, by omega⟩
  let outSlot (v : Fin nV) : Fin (2 * nV) :=
    if isSplit v then ⟨nV + v.val, by omega⟩ else ⟨v.val, by omega⟩
  have hout_meas : ∀ u : Fin nV, (cg.nodes (outSlot u)).measure = (g.nodes u).measure := by
    intro u
    dsimp only [cg, lowerGraph, outSlot]
    by_cases hs : isSplit u = true
    · simp only [hs, ↓reduceIte]
      have hnotlt : ¬ (nV + u.val < nV) := by omega
      simp only [hnotlt, ↓reduceDIte]
      have hsub : nV + u.val - nV = u.val := by omega
      have hfin : (⟨nV + u.val - nV, by omega⟩ : Fin nV) = u := Fin.ext hsub
      rw [hfin]
      dsimp only [isSplit, isWorldActionNode] at hs
      simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨c, hc⟩, hth⟩
      simp [hc, hth, CoreNode.measure]
    · have hsf : isSplit u = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, u.isLt, ↓reduceDIte, Fin.eta]
      cases hc : (g.nodes u).conceptId <;> by_cases hth : (g.nodes u).threshold > 0 <;>
        simp [hth, CoreNode.measure]
  have hentry_meas : ∀ u : Fin nV, (cg.nodes (entrySlot u)).measure = (g.nodes u).measure := by
    intro u
    dsimp only [cg, lowerGraph, entrySlot]
    simp only [u.isLt, ↓reduceDIte, Fin.eta]
    cases hc : (g.nodes u).conceptId <;> by_cases hth : (g.nodes u).threshold > 0 <;>
      simp [hth, CoreNode.measure]
  have hout_kind : ∀ u : Fin nV, (cg.nodes (outSlot u)).isWorldOut = isWorldActionNode g u := by
    intro u
    dsimp only [cg, lowerGraph, outSlot, isWorldActionNode]
    by_cases hs : isSplit u = true
    · simp only [hs, ↓reduceIte]
      have hnotlt : ¬ (nV + u.val < nV) := by omega
      simp only [hnotlt, ↓reduceDIte]
      have hsub : nV + u.val - nV = u.val := by omega
      have hfin : (⟨nV + u.val - nV, by omega⟩ : Fin nV) = u := Fin.ext hsub
      rw [hfin]
      dsimp only [isSplit, isWorldActionNode] at hs
      simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨c, hc⟩, hth⟩
      simp [hc, hth, CoreNode.isWorldOut]
    · have hsf : isSplit u = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, u.isLt, ↓reduceDIte, Fin.eta]
      cases hc : (g.nodes u).conceptId with
      | none =>
        by_cases hth : (g.nodes u).threshold > 0 <;> simp [hth, CoreNode.isWorldOut]
      | some c =>
        have hnotth : ¬ ((g.nodes u).threshold > 0) := by
          intro hth
          have : isSplit u = true := by simp [isSplit, isWorldActionNode, hc, hth]
          rw [this] at hsf; cases hsf
        simp [hnotth, CoreNode.isWorldOut]
  have hentry_split_lif : ∀ u : Fin nV, isSplit u = true →
      (cg.nodes (entrySlot u)).isWorldOut = false := by
    intro u hs
    dsimp only [cg, lowerGraph, entrySlot]
    simp only [u.isLt, ↓reduceDIte, Fin.eta]
    dsimp only [isSplit, isWorldActionNode] at hs
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨c, hc⟩, hth⟩
    simp [hc, hth, CoreNode.isWorldOut]
  -- Decompose cg.edges into mapped surface edges ++ split bridges
  let mkIntEdges : List (EdgeDef nV) → List (CoreEdge (2 * nV)) × Nat → List (CoreEdge (2 * nV)) × Nat :=
    fun es init => es.foldl (fun acc e =>
      let ce : CoreEdge (2 * nV) :=
        { edgeId := acc.2, fromNode := outSlot e.fromNode, toNode := entrySlot e.toNode
        , exit := e.exit, weight := e.weight, bandwidth := e.bandwidth }
      (acc.1 ++ [ce], acc.2 + 1)) init
  let mkBridges : List (Fin nV) → List (CoreEdge (2 * nV)) × Nat → List (CoreEdge (2 * nV)) × Nat :=
    fun vs init => vs.foldl (fun acc v =>
      if isSplit v then
        let bridge : CoreEdge (2 * nV) :=
          { edgeId := acc.2, fromNode := entrySlot v, toNode := outSlot v
          , exit := none, weight := 1, bandwidth := .infinite }
        (acc.1 ++ [bridge], acc.2 + 1)
      else acc) init
  have hIntNodup : ∀ (es : List (EdgeDef nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
      (acc.1.map CoreEdge.edgeId).Nodup →
      (∀ c ∈ acc.1, c.edgeId < acc.2) →
      ((mkIntEdges es acc).1.map CoreEdge.edgeId).Nodup ∧
      (∀ c ∈ (mkIntEdges es acc).1, c.edgeId < (mkIntEdges es acc).2) := by
    intro es; induction es with
    | nil => intro acc h1 h2; exact ⟨h1, h2⟩
    | cons e es ih =>
      intro acc hnd hlt
      simp only [mkIntEdges, List.foldl_cons]
      apply ih
      · rw [List.map_append, List.map_singleton]
        apply nodup_append_singleton hnd
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨c, hc, heq⟩
        have hltc := hlt c hc
        rw [heq] at hltc
        exact Nat.lt_irrefl _ hltc
      · intro c hc
        rw [List.mem_append, List.mem_singleton] at hc
        cases hc with
        | inl h1 => exact Nat.lt_succ_of_lt (hlt c h1)
        | inr h2 => rw [h2]; exact Nat.lt_succ_self acc.2
  have hBridgeNodup : ∀ (vs : List (Fin nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
      (acc.1.map CoreEdge.edgeId).Nodup →
      (∀ c ∈ acc.1, c.edgeId < acc.2) →
      ((mkBridges vs acc).1.map CoreEdge.edgeId).Nodup ∧
      (∀ c ∈ (mkBridges vs acc).1, c.edgeId < (mkBridges vs acc).2) := by
    intro vs; induction vs with
    | nil => intro acc h1 h2; exact ⟨h1, h2⟩
    | cons v vs ih =>
      intro acc hnd hlt
      simp only [mkBridges, List.foldl_cons]
      split
      · apply ih
        · rw [List.map_append, List.map_singleton]
          apply nodup_append_singleton hnd
          intro hm
          rw [List.mem_map] at hm
          rcases hm with ⟨c, hc, heq⟩
          have hltc := hlt c hc
          rw [heq] at hltc
          exact Nat.lt_irrefl _ hltc
        · intro c hc
          rw [List.mem_append, List.mem_singleton] at hc
          cases hc with
          | inl h1 => exact Nat.lt_succ_of_lt (hlt c h1)
          | inr h2 => rw [h2]; exact Nat.lt_succ_self acc.2
      · exact ih acc hnd hlt
  have h1 := hIntNodup g.edges ([], 0) List.Pairwise.nil (fun _ h => by cases h)
  have h2 := hBridgeNodup (List.finRange nV) (mkIntEdges g.edges ([], 0)) h1.1 h1.2
  refine ⟨hcgValid, h2.1, ?_, ?_, ?_⟩
  · -- Concept measure inheritance + clamped [lo, hi] parameter arity & bounds on all .worldOut nodes
    intro idx
    dsimp only [cg, lowerGraph]
    by_cases hlo : idx.val < nV
    · simp only [hlo, ↓reduceDIte]
      have hnd := List.all_eq_true.mp hNodes ⟨idx.val, hlo⟩ (List.mem_finRange ⟨idx.val, hlo⟩)
      simp only [Bool.and_eq_true] at hnd
      cases hc : (g.nodes ⟨idx.val, hlo⟩).conceptId with
      | none =>
        by_cases hth : (g.nodes ⟨idx.val, hlo⟩).threshold > 0 <;> simp [hth]
      | some c =>
        by_cases hth : (g.nodes ⟨idx.val, hlo⟩).threshold > 0
        · simp [hth]
        · simp only [hth, ↓reduceIte]
          have hcp := hnd.1.2
          simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hcp
          have hspec := clampParams_spec ((clex.lexicon.concepts c).params) (g.nodes ⟨idx.val, hlo⟩).params
            (fun r hr => hparams c r hr) hcp.2
          refine ⟨?_, hspec.1, hspec.2⟩
          cases hcm : (clex.lexicon.concepts c).measure with
          | none => trivial
          | some cm =>
            simp only [hcm, decide_eq_true_eq] at hcp
            exact hcp.1
    · simp only [hlo, ↓reduceDIte]
      have hsub : idx.val - nV < nV := by omega
      have hnd := List.all_eq_true.mp hNodes ⟨idx.val - nV, hsub⟩ (List.mem_finRange ⟨idx.val - nV, hsub⟩)
      simp only [Bool.and_eq_true] at hnd
      cases hc : (g.nodes ⟨idx.val - nV, hsub⟩).conceptId with
      | none => trivial
      | some c =>
        by_cases hth : (g.nodes ⟨idx.val - nV, hsub⟩).threshold > 0
        · simp only [hth, ↓reduceIte]
          have hcp := hnd.1.2
          simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hcp
          have hspec := clampParams_spec ((clex.lexicon.concepts c).params) (g.nodes ⟨idx.val - nV, hsub⟩).params
            (fun r hr => hparams c r hr) hcp.2
          refine ⟨?_, hspec.1, hspec.2⟩
          cases hcm : (clex.lexicon.concepts c).measure with
          | none => trivial
          | some cm =>
            simp only [hcm, decide_eq_true_eq] at hcp
            exact hcp.1
        · simp [hth]
  · -- CoreEdge APSP route existence & strict ExitKind typing
    have hIntTyped : ∀ (es : List (EdgeDef nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
        (∀ e ∈ es, e ∈ g.edges) →
        (∀ ce ∈ acc.1,
          (clex.routes (cg.nodes ce.fromNode).measure (cg.nodes ce.toNode).measure).isSome = true ∧
          ce.exit.isSome = (cg.nodes ce.fromNode).isWorldOut) →
        ∀ ce ∈ (mkIntEdges es acc).1,
          (clex.routes (cg.nodes ce.fromNode).measure (cg.nodes ce.toNode).measure).isSome = true ∧
          ce.exit.isSome = (cg.nodes ce.fromNode).isWorldOut := by
      intro es; induction es with
      | nil => intro _ _ h; exact h
      | cons e es ih =>
        intro acc hes hacc
        simp only [mkIntEdges, List.foldl_cons]
        apply ih _ (fun x hx => hes x (List.Mem.tail _ hx))
        have he := List.all_eq_true.mp hEdges e (hes e (List.Mem.head _))
        simp only [Bool.and_eq_true] at he
        intro ce hce
        rw [List.mem_append, List.mem_singleton] at hce
        cases hce with
        | inl h1 => exact hacc ce h1
        | inr h2 =>
          rw [h2]; dsimp only
          rw [hout_meas e.fromNode, hentry_meas e.toNode, hout_kind e.fromNode]
          refine ⟨he.2, ?_⟩
          have hex := he.1.2
          cases hwa : isWorldActionNode g e.fromNode with
          | true => simp [hwa] at hex; exact hex
          | false =>
            simp [hwa] at hex
            cases hexit : e.exit with
            | none => rfl
            | some _ => simp [hexit] at hex
    have hBridgeTyped : ∀ (vs : List (Fin nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
        (∀ ce ∈ acc.1,
          (clex.routes (cg.nodes ce.fromNode).measure (cg.nodes ce.toNode).measure).isSome = true ∧
          ce.exit.isSome = (cg.nodes ce.fromNode).isWorldOut) →
        ∀ ce ∈ (mkBridges vs acc).1,
          (clex.routes (cg.nodes ce.fromNode).measure (cg.nodes ce.toNode).measure).isSome = true ∧
          ce.exit.isSome = (cg.nodes ce.fromNode).isWorldOut := by
      intro vs; induction vs with
      | nil => intro _ h; exact h
      | cons u vs ih =>
        intro acc hacc
        simp only [mkBridges, List.foldl_cons]
        by_cases hs : isSplit u = true
        · simp only [hs, ↓reduceIte]
          apply ih
          intro ce hce
          rw [List.mem_append, List.mem_singleton] at hce
          cases hce with
          | inl h1 => exact hacc ce h1
          | inr h2 =>
            rw [h2]; dsimp only
            rw [hentry_meas u, hout_meas u, hentry_split_lif u hs]
            refine ⟨?_, rfl⟩
            rw [clex.routes_eq, compileApsp_self_identity clex.lexicon.converts hconv (g.nodes u).measure]; rfl
        · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]
          exact ih acc hacc
    exact hBridgeTyped (List.finRange nV) _ (hIntTyped g.edges ([], 0) (fun _ h => h) (fun _ h => by cases h))
  · -- Sub-Markovian weight sums ≤ 1 on all CoreGraph nodes
    have houtSlot_inj : ∀ a b : Fin nV, outSlot a = outSlot b → a = b := by
      intro a b hab
      dsimp only [outSlot] at hab
      by_cases ha : isSplit a = true <;> by_cases hb : isSplit b = true <;>
        simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] at hab
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext hab
    have hentrySlot_inj : ∀ a b : Fin nV, entrySlot a = entrySlot b → a = b := by
      intro a b hab
      dsimp only [entrySlot] at hab
      rw [Fin.ext_iff] at hab
      exact Fin.ext hab
    have hentry_ne_out : ∀ a b : Fin nV, isSplit a = true → entrySlot a ≠ outSlot b := by
      intro a b ha heq
      dsimp only [entrySlot, outSlot] at heq
      by_cases hb : isSplit b = true
      · simp only [hb, ↓reduceIte, Fin.ext_iff] at heq; omega
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] at heq
        have hab : a = b := Fin.ext heq
        subst hab; exact hb ha
    have hIntSum : ∀ (p : Fin (2 * nV) → Option ExitKind → Bool)
        (es : List (EdgeDef nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
        sumCoreEdgeWeights ((mkIntEdges es acc).1.filter (fun ce => p ce.fromNode ce.exit)) =
        sumCoreEdgeWeights (acc.1.filter (fun ce => p ce.fromNode ce.exit)) +
        sumEdgeWeights (es.filter (fun e => p (outSlot e.fromNode) e.exit)) := by
      intro p es; induction es with
      | nil =>
        intro acc
        simp [mkIntEdges, sumEdgeWeights, Rat.add_zero]
      | cons e es ih =>
        intro acc
        simp only [mkIntEdges, List.foldl_cons]
        rw [ih]
        rw [List.filter_append, sumCore_append]
        by_cases hp : p (outSlot e.fromNode) e.exit = true
        · simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil, sumCoreEdgeWeights,
                     sumEdgeWeights, List.foldl_cons, List.foldl_nil, Rat.zero_add]
          rw [foldl_add_shift EdgeDef.weight (es.filter _) e.weight, Rat.add_assoc]
        · have hpf : p (outSlot e.fromNode) e.exit = false := Bool.eq_false_iff.mpr hp
          simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
                     sumCoreEdgeWeights, List.foldl_nil, Rat.add_zero]
    have hBridgeZero : ∀ (p : Fin (2 * nV) → Option ExitKind → Bool)
        (vs : List (Fin nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
        (∀ u ∈ vs, isSplit u = true → p (entrySlot u) none = false) →
        sumCoreEdgeWeights ((mkBridges vs acc).1.filter (fun ce => p ce.fromNode ce.exit)) =
        sumCoreEdgeWeights (acc.1.filter (fun ce => p ce.fromNode ce.exit)) := by
      intro p vs; induction vs with
      | nil => intro acc _; rfl
      | cons u vs ih =>
        intro acc hnone
        simp only [mkBridges, List.foldl_cons]
        by_cases hs : isSplit u = true
        · simp only [hs, ↓reduceIte]
          rw [ih _ (fun x hx => hnone x (List.Mem.tail _ hx))]
          rw [List.filter_append, sumCore_append]
          have hpf := hnone u (List.Mem.head _) hs
          simp [hpf, sumCoreEdgeWeights, Rat.add_zero]
        · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]
          exact ih acc (fun x hx => hnone x (List.Mem.tail _ hx))
    have hBridgeAtMostOne : ∀ (v : Fin (2 * nV))
        (vs : List (Fin nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
        vs.Nodup →
        sumCoreEdgeWeights ((mkBridges vs acc).1.filter (fun ce => decide (ce.fromNode = v))) ≤
        sumCoreEdgeWeights (acc.1.filter (fun ce => decide (ce.fromNode = v))) + 1 := by
      intro v vs; induction vs with
      | nil =>
        intro acc _
        simp only [mkBridges, List.foldl_nil]
        have h01 : (0 : Rat) ≤ 1 := by decide +kernel
        have := (Rat.add_le_add_left (c := sumCoreEdgeWeights (acc.1.filter (fun ce => decide (ce.fromNode = v))))).mpr h01
        simpa [Rat.add_zero] using this
      | cons u vs ih =>
        intro acc hnd
        rw [List.nodup_cons] at hnd
        simp only [mkBridges, List.foldl_cons]
        by_cases hs : isSplit u = true
        · simp only [hs, ↓reduceIte]
          by_cases heq : entrySlot u = v
          · rw [hBridgeZero (fun fn _ => decide (fn = v)) vs _]
            · rw [List.filter_append, sumCore_append]
              simp [heq, sumCoreEdgeWeights, Rat.zero_add]
            · intro w hw _
              rw [decide_eq_false_iff_not]
              intro hwv
              apply hnd.1
              have : u = w := hentrySlot_inj u w (heq.trans hwv.symm)
              subst this; exact hw
          · have hstep := ih (acc.1 ++ [{ edgeId := acc.2, fromNode := entrySlot u, toNode := outSlot u, exit := none, weight := 1, bandwidth := .infinite }], acc.2 + 1) hnd.2
            rw [List.filter_append, sumCore_append] at hstep
            have hpf : decide (entrySlot u = v) = false := decide_eq_false heq
            simpa [hpf, sumCoreEdgeWeights, Rat.add_zero] using hstep
        · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]
          exact ih acc hnd.2
    intro v
    change if (cg.nodes v).isWorldOut then
        sumCoreEdgeWeights (coreExitEdges cg v .flow) ≤ 1 ∧
        sumCoreEdgeWeights (coreExitEdges cg v .match_) ≤ 1 ∧
        sumCoreEdgeWeights (coreExitEdges cg v .rest) ≤ 1
      else sumCoreEdgeWeights (coreOutEdges cg v) ≤ 1
    by_cases hwo : (cg.nodes v).isWorldOut = true
    · simp only [hwo, ↓reduceIte]
      have hnoBridge : ∀ (ex : ExitKind), ∀ u ∈ List.finRange nV, isSplit u = true →
          decide (entrySlot u = v ∧ (none : Option ExitKind) = some ex) = false := by
        intro ex u _ _; simp
      have hexBound : ∀ (ex : ExitKind), sumCoreEdgeWeights (coreExitEdges cg v ex) ≤ 1 := by
        intro ex
        change sumCoreEdgeWeights ((mkBridges (List.finRange nV) (mkIntEdges g.edges ([], 0))).1.filter
          (fun ce => decide (ce.fromNode = v ∧ ce.exit = some ex))) ≤ 1
        rw [hBridgeZero (fun fn eopt => decide (fn = v ∧ eopt = some ex)) _ _ (hnoBridge ex)]
        rw [hIntSum (fun fn eopt => decide (fn = v ∧ eopt = some ex)) g.edges ([], 0)]
        simp only [List.filter_nil, sumCoreEdgeWeights, List.foldl_nil, Rat.zero_add]
        by_cases hexU : ∃ u : Fin nV, outSlot u = v
        · rcases hexU with ⟨u, rfl⟩
          have hfilt : g.edges.filter (fun e => decide (outSlot e.fromNode = outSlot u ∧ e.exit = some ex)) =
              exitOutEdges g u ex := by
            unfold exitOutEdges
            congr 1; funext e
            by_cases h1 : e.fromNode = u
            · subst h1; simp
            · have h2 : outSlot e.fromNode ≠ outSlot u := fun h => h1 (houtSlot_inj _ _ h)
              simp [h1, h2]
          rw [hfilt]
          have hwa : isWorldActionNode g u = true := by rw [← hout_kind u]; exact hwo
          have hnd := List.all_eq_true.mp hNodes u (List.mem_finRange u)
          simp only [Bool.and_eq_true, hwa, ↓reduceIte, decide_eq_true_eq] at hnd
          cases ex with
          | flow => exact hnd.2.1.1
          | match_ => exact hnd.2.1.2
          | rest => exact hnd.2.2
        · have hfilt : g.edges.filter (fun e => decide (outSlot e.fromNode = v ∧ e.exit = some ex)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro e _; simp only [decide_eq_true_eq, not_and]
            intro hfn; exact False.elim (hexU ⟨e.fromNode, hfn⟩)
          rw [hfilt]; simp [sumEdgeWeights]; decide +kernel
      exact ⟨hexBound .flow, hexBound .match_, hexBound .rest⟩
    · have hwof : (cg.nodes v).isWorldOut = false := Bool.eq_false_iff.mpr hwo
      simp only [hwof, Bool.false_eq_true, ↓reduceIte]
      change sumCoreEdgeWeights ((mkBridges (List.finRange nV) (mkIntEdges g.edges ([], 0))).1.filter
        (fun ce => decide (ce.fromNode = v))) ≤ 1
      by_cases hsp : ∃ u : Fin nV, isSplit u = true ∧ entrySlot u = v
      · rcases hsp with ⟨u, hsu, rfl⟩
        have hstep := hBridgeAtMostOne (entrySlot u) (List.finRange nV) (mkIntEdges g.edges ([], 0))
          (List.nodup_finRange nV)
        have hint0 : sumCoreEdgeWeights ((mkIntEdges g.edges ([], 0)).1.filter (fun ce => decide (ce.fromNode = entrySlot u))) = 0 := by
          rw [hIntSum (fun fn _ => decide (fn = entrySlot u)) g.edges ([], 0)]
          simp only [List.filter_nil, sumCoreEdgeWeights, List.foldl_nil, Rat.zero_add]
          have hfilt : g.edges.filter (fun e => decide (outSlot e.fromNode = entrySlot u)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro e _; simp only [decide_eq_true_eq]
            exact fun h => hentry_ne_out u e.fromNode hsu h.symm
          rw [hfilt]; rfl
        rw [hint0, Rat.zero_add] at hstep
        exact hstep
      · rw [hBridgeZero (fun fn _ => decide (fn = v)) (List.finRange nV) _]
        · rw [hIntSum (fun fn _ => decide (fn = v)) g.edges ([], 0)]
          simp only [List.filter_nil, sumCoreEdgeWeights, List.foldl_nil, Rat.zero_add]
          by_cases hexU : ∃ u : Fin nV, outSlot u = v
          · rcases hexU with ⟨u, rfl⟩
            have hfilt : g.edges.filter (fun e => decide (outSlot e.fromNode = outSlot u)) = outEdges g u := by
              unfold outEdges
              congr 1; funext e
              by_cases h1 : e.fromNode = u
              · subst h1; simp
              · have h2 : outSlot e.fromNode ≠ outSlot u := fun h => h1 (houtSlot_inj _ _ h)
                simp [h1, h2]
            rw [hfilt]
            have hwa : isWorldActionNode g u = false := by rw [← hout_kind u]; exact hwof
            have hnd := List.all_eq_true.mp hNodes u (List.mem_finRange u)
            simp only [Bool.and_eq_true, hwa, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hnd
            exact hnd.2
          · have hfilt : g.edges.filter (fun e => decide (outSlot e.fromNode = v)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro e _; simp only [decide_eq_true_eq]
              exact fun hfn => hexU ⟨e.fromNode, hfn⟩
            rw [hfilt]; simp [sumEdgeWeights]; decide +kernel
        · intro u _ hsu
          rw [decide_eq_false_iff_not]
          exact fun heq => hsp ⟨u, hsu, heq⟩

/-! ## 7. Formal Soundness of Perron–Frobenius Rule 4 (`validateRule4ZeroLatencyCycles_sound`) -/

def isZeroLatencyEdge {nM nC nV : Nat} (g : FlowGraph nM nC nV) (e : EdgeDef nV) : Bool :=
  match e.bandwidth with
  | .infinite =>
    let srcIncluded : Bool :=
      if isWorldActionNode g e.fromNode then decide (e.exit = some .flow) else true
    srcIncluded && decide (0 < e.weight)
  | .finite _ => false

/-- Directed zero-latency walks in `G₀` (`B = ∞, w > 0`, pure internal nodes + `.worldOut` `FLOW` edges). -/
inductive ZeroWalk {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    Fin nV → Fin nV → Type where
  | nil (u : Fin nV) : ZeroWalk clex g u u
  | cons {u m v : Fin nV} (e : EdgeDef nV) (he : e ∈ g.edges)
      (hzl : isZeroLatencyEdge g e = true) (hu : e.fromNode = u) (hv : e.toNode = m)
      (rt : ConvRoute nM) (hrt : clex.routes (g.nodes u).measure (g.nodes m).measure = some rt)
      (rest : ZeroWalk clex g m v) : ZeroWalk clex g u v

def zeroWalkLen {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    {u v : Fin nV} : ZeroWalk clex g u v → Nat
  | .nil _ => 0
  | .cons _ _ _ _ _ _ _ rest => zeroWalkLen rest + 1

/-- Physical cycle/walk gain `∏ (w_e · R*(m_u → m_v))` in `G₀`. -/
def zeroWalkGain {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    {u v : Fin nV} : ZeroWalk clex g u v → Rat
  | .nil _ => 1
  | .cons e _ _ _ _ rt _ rest => (e.weight * rt.rateProd) * zeroWalkGain rest

def zeroWalkAppend {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    {u m v : Fin nV} : ZeroWalk clex g u m → ZeroWalk clex g m v → ZeroWalk clex g u v
  | .nil _, w2 => w2
  | .cons e he hzl hu hv rt hrt r1, w2 =>
    .cons e he hzl hu hv rt hrt (zeroWalkAppend r1 w2)

def zeroWalkInterVerts {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    {u v : Fin nV} : ZeroWalk clex g u v → List (Fin nV)
  | .nil _ => []
  | .cons _ _ _ _ _ _ _ (.nil _) => []
  | .cons (m := m) _ _ _ _ _ _ _ (.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2) =>
    m :: zeroWalkInterVerts (.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2)

def zeroWalkVerts {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    {u v : Fin nV} : ZeroWalk clex g u v → List (Fin nV)
  | .nil u => [u]
  | .cons (u := u) _ _ _ _ _ _ _ rest => u :: zeroWalkVerts rest

theorem zeroWalkLen_append {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    {u m v : Fin nV} (w1 : ZeroWalk clex g u m) (w2 : ZeroWalk clex g m v) :
    zeroWalkLen (zeroWalkAppend w1 w2) = zeroWalkLen w1 + zeroWalkLen w2 := by
  induction w1 with
  | nil _ => simp [zeroWalkAppend, zeroWalkLen]
  | cons _ _ _ _ _ _ _ _ ih => simp [zeroWalkAppend, zeroWalkLen, ih]; omega

private def splitFirstZeroInter {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    {s t : Fin nV} (w : ZeroWalk clex g s t) (k : Fin nV) (hk : k ∈ zeroWalkInterVerts w) :
    Σ' (w1 : ZeroWalk clex g s k) (w2 : ZeroWalk clex g k t),
      1 ≤ zeroWalkLen w1 ∧ 1 ≤ zeroWalkLen w2 ∧
      zeroWalkLen w2 < zeroWalkLen w ∧
      k ∉ zeroWalkInterVerts w1 ∧
      (∀ m ∈ zeroWalkInterVerts w1, m ∈ zeroWalkInterVerts w) ∧
      (∀ m ∈ zeroWalkInterVerts w2, m ∈ zeroWalkInterVerts w) :=
  match w with
  | .nil _ => False.elim (by simp [zeroWalkInterVerts] at hk)
  | .cons _ _ _ _ _ _ _ (.nil _) => False.elim (by simp [zeroWalkInterVerts] at hk)
  | .cons (m := m) e he hzl hu hv rt hrt (.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2) =>
    if hmk : m = k then
      hmk ▸ (⟨.cons e he hzl hu hv rt hrt (.nil m),
             .cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2,
             by simp [zeroWalkLen], by simp [zeroWalkLen], by simp [zeroWalkLen],
             fun h => by simp [zeroWalkInterVerts] at h,
             fun _ hx => by simp [zeroWalkInterVerts] at hx,
             fun _ hx => List.Mem.tail _ hx⟩ :
        Σ' (w1 : ZeroWalk clex g s m) (w2 : ZeroWalk clex g m t),
          1 ≤ zeroWalkLen w1 ∧ 1 ≤ zeroWalkLen w2 ∧
          zeroWalkLen w2 < zeroWalkLen (.cons e he hzl hu hv rt hrt (.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2)) ∧
          m ∉ zeroWalkInterVerts w1 ∧
          (∀ m' ∈ zeroWalkInterVerts w1, m' ∈ zeroWalkInterVerts (.cons e he hzl hu hv rt hrt (.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2))) ∧
          (∀ m' ∈ zeroWalkInterVerts w2, m' ∈ zeroWalkInterVerts (.cons e he hzl hu hv rt hrt (.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2))))
    else
      have hmem_rest : k ∈ zeroWalkInterVerts (.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2) := by
        simp only [zeroWalkInterVerts, List.mem_cons] at hk
        exact hk.resolve_left (fun h => hmk h.symm)
      match splitFirstZeroInter (.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2) k hmem_rest with
      | ⟨w1, w2, hl1, hl2, hlt2, hnot1, hsub1, hsub2⟩ =>
        ⟨.cons e he hzl hu hv rt hrt w1, w2,
         by simp [zeroWalkLen], hl2,
         by simp [zeroWalkLen] at hlt2 ⊢; omega,
         by
           intro hmem
           cases hw1 : w1 with
           | nil _ => rw [hw1] at hl1; simp [zeroWalkLen] at hl1
           | cons _ _ _ _ _ _ _ _ =>
             rw [hw1] at hmem
             simp only [zeroWalkInterVerts, List.mem_cons] at hmem
             cases hmem with
             | inl h1 => exact hmk h1.symm
             | inr h2 => exact hnot1 (by rw [hw1]; exact h2),
         by
           intro x hx
           cases hw1 : w1 with
           | nil _ => rw [hw1] at hx; simp [zeroWalkInterVerts] at hx
           | cons _ _ _ _ _ _ _ _ =>
             rw [hw1] at hx
             simp only [zeroWalkInterVerts] at hx ⊢
             rw [List.mem_cons] at hx ⊢
             cases hx with
             | inl h1 => exact Or.inl h1
             | inr h2 => exact Or.inr (hsub1 x (by rw [hw1]; exact h2)),
         fun x hx => List.Mem.tail _ (hsub2 x hx)⟩

private def eraseZeroStartCycles : ∀ (fuel : Nat) {nM nC nV : Nat} {clex : CompiledLexicon nM nC}
    {g : FlowGraph nM nC nV} {k t : Fin nV}
    (w : ZeroWalk clex g k t), zeroWalkLen w ≤ fuel → 1 ≤ zeroWalkLen w →
    Σ' (tail : ZeroWalk clex g k t),
      1 ≤ zeroWalkLen tail ∧
      k ∉ zeroWalkInterVerts tail ∧
      (∀ m ∈ zeroWalkInterVerts tail, m ∈ zeroWalkInterVerts w)
  | 0, _, _, _, _, _, _, _, _, hle, h1 => False.elim (by omega)
  | fuel + 1, _, _, _, _, _, k, _, w, hle, h1 =>
    if hk : k ∈ zeroWalkInterVerts w then
      match splitFirstZeroInter w k hk with
      | ⟨_, w2, _, hlw2, hlt2, _, _, hsub2⟩ =>
        match eraseZeroStartCycles fuel w2 (by omega) hlw2 with
        | ⟨tail, hltail, hnot, hsub_t⟩ =>
          ⟨tail, hltail, hnot, fun m hm => hsub2 m (hsub_t m hm)⟩
    else
      ⟨w, h1, hk, fun _ hm => hm⟩

private theorem rat_mul_pos' {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) : (0 : Rat) < a * b := by
  have hp := OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt ha, Rat.ne_of_lt ha⟩ ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩
  exact rat_lt_of_le_ne hp.1 hp.2

private theorem rat_div_pos' {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) : (0 : Rat) < a / b := by
  have hp := OGMR.div_pos (α := Rat) ⟨Rat.le_of_lt ha, Rat.ne_of_lt ha⟩ ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩
  exact rat_lt_of_le_ne hp.1 hp.2

private theorem foldl_wt_nonneg {nV : Nat} (P : Fin nV × Fin nV × Rat → Bool)
    (L : List (Fin nV × Fin nV × Rat)) (hpos : ∀ q ∈ L, (0 : Rat) ≤ q.2.2) :
    (0 : Rat) ≤ L.foldl (fun acc q => if P q then acc + q.2.2 else acc) 0 := by
  have hgen : ∀ (xs : List (Fin nV × Fin nV × Rat)) (init : Rat),
      (∀ q ∈ xs, (0 : Rat) ≤ q.2.2) → (0 : Rat) ≤ init →
      (0 : Rat) ≤ xs.foldl (fun acc q => if P q then acc + q.2.2 else acc) init := by
    intro xs; induction xs with
    | nil => intro init _ hi; exact hi
    | cons x xs ih =>
      intro init hxs hi
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hxs q (List.Mem.tail _ hq))
      split
      · have hsum : (0 : Rat) + 0 ≤ init + x.2.2 := add_le_add (α := Rat) hi (hxs x (List.Mem.head _))
        rwa [Rat.zero_add] at hsum
      · exact hi
  exact hgen L 0 hpos Rat.le_refl

private theorem foldl_wt_shift {nV : Nat} (P : Fin nV × Fin nV × Rat → Bool)
    (L : List (Fin nV × Fin nV × Rat)) (init : Rat) :
    L.foldl (fun acc q => if P q then acc + q.2.2 else acc) init =
    init + L.foldl (fun acc q => if P q then acc + q.2.2 else acc) 0 := by
  induction L generalizing init with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih (init + x.2.2), ih (0 + x.2.2), Rat.zero_add, Rat.add_assoc]
    · exact ih init

private theorem foldl_wt_ge_single {nV : Nat} (P : Fin nV × Fin nV × Rat → Bool)
    (L : List (Fin nV × Fin nV × Rat)) (hpos : ∀ q ∈ L, (0 : Rat) ≤ q.2.2)
    (a : Fin nV × Fin nV × Rat) (ha : a ∈ L) (hpa : P a = true) :
    a.2.2 ≤ L.foldl (fun acc q => if P q then acc + q.2.2 else acc) 0 := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases ha with
    | head =>
      simp only [hpa, ↓reduceIte, Rat.zero_add]
      rw [foldl_wt_shift P xs a.2.2]
      have hnn := foldl_wt_nonneg P xs (fun q hq => hpos q (List.Mem.tail _ hq))
      have := (Rat.add_le_add_left (c := a.2.2)).mpr hnn
      simpa [Rat.add_zero] using this
    | tail _ htail =>
      have hsub := ih (fun q hq => hpos q (List.Mem.tail _ hq)) htail
      by_cases hpx : P x = true
      · simp only [hpx, ↓reduceIte, Rat.zero_add]
        rw [foldl_wt_shift P xs x.2.2]
        have hx0 : (0 : Rat) ≤ x.2.2 := hpos x (List.Mem.head _)
        have h1 : 0 + a.2.2 ≤ x.2.2 + a.2.2 := by
          rw [Rat.add_comm 0, Rat.add_comm x.2.2]
          exact (Rat.add_le_add_left (c := a.2.2)).mpr hx0
        have h2 : x.2.2 + a.2.2 ≤ x.2.2 + xs.foldl (fun acc q => if P q then acc + q.2.2 else acc) 0 :=
          (Rat.add_le_add_left (c := x.2.2)).mpr hsub
        rw [Rat.zero_add] at h1
        exact Rat.le_trans h1 h2
      · simp only [Bool.eq_false_iff.mpr hpx, Bool.false_eq_true, ↓reduceIte]
        exact hsub

private theorem foldl_wt_ge_pair {nV : Nat} (P : Fin nV × Fin nV × Rat → Bool)
    (L : List (Fin nV × Fin nV × Rat)) (hpos : ∀ q ∈ L, (0 : Rat) ≤ q.2.2)
    (a b : Fin nV × Fin nV × Rat) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b)
    (hpa : P a = true) (hpb : P b = true) :
    a.2.2 + b.2.2 ≤ L.foldl (fun acc q => if P q then acc + q.2.2 else acc) 0 := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hxa : x = a
    · subst hxa
      have hbx : b ∈ xs := by
        cases hb with
        | head => exact False.elim (hab rfl)
        | tail _ hm => exact hm
      simp only [hpa, ↓reduceIte, Rat.zero_add]
      rw [foldl_wt_shift P xs x.2.2]
      exact (Rat.add_le_add_left (c := x.2.2)).mpr
        (foldl_wt_ge_single P xs (fun q hq => hpos q (List.Mem.tail _ hq)) b hbx hpb)
    · by_cases hxb : x = b
      · subst hxb
        have hax : a ∈ xs := by
          cases ha with
          | head => exact False.elim (hxa rfl)
          | tail _ hm => exact hm
        simp only [hpb, ↓reduceIte, Rat.zero_add]
        rw [foldl_wt_shift P xs x.2.2, Rat.add_comm a.2.2 x.2.2]
        exact (Rat.add_le_add_left (c := x.2.2)).mpr
          (foldl_wt_ge_single P xs (fun q hq => hpos q (List.Mem.tail _ hq)) a hax hpa)
      · have hax : a ∈ xs := by
          cases ha with
          | head => exact False.elim (hxa rfl)
          | tail _ hm => exact hm
        have hbx : b ∈ xs := by
          cases hb with
          | head => exact False.elim (hxb rfl)
          | tail _ hm => exact hm
        have hsub := ih (fun q hq => hpos q (List.Mem.tail _ hq)) hax hbx
        by_cases hpx : P x = true
        · simp only [hpx, ↓reduceIte, Rat.zero_add]
          rw [foldl_wt_shift P xs x.2.2]
          have hx0 : (0 : Rat) ≤ x.2.2 := hpos x (List.Mem.head _)
          have h1 : a.2.2 + b.2.2 ≤ x.2.2 + (a.2.2 + b.2.2) := by
            have := (Rat.add_le_add_left (c := a.2.2 + b.2.2)).mpr hx0
            rw [Rat.add_zero] at this
            rw [Rat.add_comm x.2.2]
            exact this
          exact Rat.le_trans h1 ((Rat.add_le_add_left (c := x.2.2)).mpr hsub)
        · simp only [Bool.eq_false_iff.mpr hpx, Bool.false_eq_true, ↓reduceIte]
          exact hsub

private theorem bool_ofFn_getD {nV : Nat} (f : Nat → Nat → Bool) (i j : Fin nV) :
    (Array.ofFn (n := nV * nV) (fun p => f (p.val / nV) (p.val % nV)))[i.val * nV + j.val]?.getD false =
    f i.val j.val := by
  have hnpos : 0 < nV := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hbound : i.val * nV + j.val < nV * nV := by
    have h1 : (i.val + 1) * nV ≤ nV * nV := Nat.mul_le_mul_right nV (Nat.succ_le_of_lt i.isLt)
    have h2 : i.val * nV + j.val < i.val * nV + nV := Nat.add_lt_add_left j.isLt (i.val * nV)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le h2 h1
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hbound), Array.getElem_ofFn]
  simp only [Option.getD_some]
  have hdiv : (i.val * nV + j.val) / nV = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i.val * nV + j.val) % nV = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  rw [hdiv, hmod]

private def zeroWalkScaledGain {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    (val : Fin nM → Rat) {a b : Fin nV} : ZeroWalk clex g a b → Rat
  | .nil _ => 1
  | .cons e _ _ _ _ rt _ rest =>
    (e.weight * (rt.rateProd * val (g.nodes e.toNode).measure / val (g.nodes e.fromNode).measure)) *
      zeroWalkScaledGain val rest

private def zeroWalkStepPairs {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    {a b : Fin nV} : ZeroWalk clex g a b → List (Fin nV × Fin nV)
  | .nil _ => []
  | .cons (u := x) (m := y) _ _ _ _ _ _ _ rest => (x, y) :: zeroWalkStepPairs rest

/-- **Perron–Frobenius Rule 4 Soundness Theorem**:
    Whenever `validatePattern clex g = true` (and hence whenever `validateGraph clex g = true`),
    **every non-empty zero-latency cycle `c` in `G₀` (`1 ≤ zeroWalkLen c`) is strictly contractive**:
    `zeroWalkGain c < 1`! -/
theorem validateRule4ZeroLatencyCycles_sound {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hpat : validatePattern clex g = true)
    {u : Fin nV} (c : ZeroWalk clex g u u) (hc_pos : 1 ≤ zeroWalkLen c) :
    zeroWalkGain c < 1 := by
  unfold validatePattern at hpat
  simp only [Bool.and_eq_true] at hpat
  rcases hpat with ⟨⟨_, hEdges⟩, hRule4⟩
  have hvl := clex.valid
  unfold validateLexicon at hvl
  simp only [Bool.and_eq_true] at hvl
  have hconv : validateConversions clex.lexicon.converts = true := hvl.1.2
  let valArr := bfMemoVec clex.lexicon.converts nM
  let val (m : Fin nM) : Rat := valArr.1[m.val]'(by rw [valArr.2]; exact m.isLt)
  have hval_pos : ∀ m : Fin nM, (0 : Rat) < val m := by
    intro m
    have heq : val m = bf clex.lexicon.converts nM m := bfFast_eq_bf clex.lexicon.converts nM m
    rw [heq]
    have hp := (validateConversions_sound clex.lexicon.converts hconv).2.1 m
    exact rat_lt_of_le_ne hp.1 hp.2
  let edgeMap (e : EdgeDef nV) : Option (Fin nV × Fin nV × Rat) :=
    match e.bandwidth with
    | .infinite =>
      let u0 := e.fromNode
      let v0 := e.toNode
      let srcIncluded : Bool :=
        if isWorldActionNode g u0 then decide (e.exit = some .flow) else true
      if srcIncluded && decide (0 < e.weight) then
        match clex.routes (g.nodes u0).measure (g.nodes v0).measure with
        | some rt =>
          let vu := val (g.nodes u0).measure
          let vv := val (g.nodes v0).measure
          if vu > 0 then some (u0, v0, e.weight * (rt.rateProd * vv / vu)) else none
        | none => none
      else none
    | .finite _ => none
  let zeroEdges : List (Fin nV × Fin nV × Rat) := rule4ZeroEdges clex g
  have hzeroEdges_eq : zeroEdges = g.edges.filterMap edgeMap := rfl
  have hzl_to_edgeMap : ∀ (e : EdgeDef nV) (rt : ConvRoute nM),
      isZeroLatencyEdge g e = true →
      clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure = some rt →
      edgeMap e = some (e.fromNode, e.toNode,
        e.weight * (rt.rateProd * val (g.nodes e.toNode).measure / val (g.nodes e.fromNode).measure)) ∧
      (0 : Rat) < e.weight * (rt.rateProd * val (g.nodes e.toNode).measure / val (g.nodes e.fromNode).measure) := by
    intro e rt hzl hrt
    dsimp only [edgeMap]
    unfold isZeroLatencyEdge at hzl
    cases hB : e.bandwidth with
    | finite _ => simp [hB] at hzl
    | infinite =>
      simp only [hB] at hzl ⊢
      have hvu : val (g.nodes e.fromNode).measure > 0 := hval_pos _
      simp only [hzl, ↓reduceIte, hrt, hvu]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzl
      have hrp : (0 : Rat) < rt.rateProd := clex.route_rateProd_pos _ _ rt hrt
      have hvv : (0 : Rat) < val (g.nodes e.toNode).measure := hval_pos _
      exact ⟨trivial, rat_mul_pos' hzl.2 (rat_div_pos' (rat_mul_pos' hrp hvv) hvu)⟩
  have hzeroEdges_sound : ∀ q ∈ zeroEdges,
      (0 : Rat) < q.2.2 ∧
      ∃ (e : EdgeDef nV) (rt : ConvRoute nM),
        e ∈ g.edges ∧ isZeroLatencyEdge g e = true ∧
        e.fromNode = q.1 ∧ e.toNode = q.2.1 ∧
        clex.routes (g.nodes q.1).measure (g.nodes q.2.1).measure = some rt := by
    intro q hq
    rw [hzeroEdges_eq, List.mem_filterMap] at hq
    rcases hq with ⟨e, he, hmap⟩
    dsimp only [edgeMap] at hmap
    cases hB : e.bandwidth with
    | finite _ => simp [hB] at hmap
    | infinite =>
      simp only [hB] at hmap
      by_cases hcond : ((if isWorldActionNode g e.fromNode then decide (e.exit = some .flow) else true) && decide (0 < e.weight)) = true
      · simp only [hcond, ↓reduceIte] at hmap
        cases hrt : clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure with
        | none => simp [hrt] at hmap
        | some rt =>
          have hvu : val (g.nodes e.fromNode).measure > 0 := hval_pos _
          simp only [hrt, hvu, ↓reduceIte, Option.some.injEq] at hmap
          subst hmap
          have hzl : isZeroLatencyEdge g e = true := by
            unfold isZeroLatencyEdge; rw [hB]; exact hcond
          have hpos := (hzl_to_edgeMap e rt hzl hrt).2
          exact ⟨hpos, e, rt, he, hzl, rfl, rfl, hrt⟩
      · have hcf : ((if isWorldActionNode g e.fromNode then decide (e.exit = some .flow) else true) && decide (0 < e.weight)) = false :=
          Bool.eq_false_iff.mpr hcond
        rw [hcf] at hmap; cases hmap
  -- Boolean Floyd-Warshall exact reachability equivalence: `reach i j = true ↔ Nonempty (ZeroWalk clex g i j)`
  let idx (i j : Nat) : Nat := i * nV + j
  let initReach : Array Bool :=
    Array.ofFn (n := nV * nV) (fun p =>
      let i := p.val / nV
      let j := p.val % nV
      zeroEdges.any (fun q => decide (q.1.val = i ∧ q.2.1.val = j)))
  let fwStep (r : Array Bool) (k : Fin nV) : Array Bool :=
    Array.ofFn (n := nV * nV) (fun p =>
      let i := p.val / nV
      let j := p.val % nV
      (r[idx i j]?.getD false) ||
      ((r[idx i k.val]?.getD false) && (r[idx k.val j]?.getD false)))
  let reachArr : Array Bool := (List.finRange nV).foldl fwStep initReach
  let reach : Fin nV → Fin nV → Bool := rule4Reach zeroEdges
  have hReach_eq : ∀ i j : Fin nV, reach i j = reachArr[idx i.val j.val]?.getD false := fun _ _ => rfl
  let reachInv (allowed : List (Fin nV)) (arr : Array Bool) : Prop :=
    (∀ i j : Fin nV, arr[idx i.val j.val]?.getD false = true →
      ∃ w : ZeroWalk clex g i j, 1 ≤ zeroWalkLen w) ∧
    (∀ (i j : Fin nV) (w : ZeroWalk clex g i j),
      1 ≤ zeroWalkLen w →
      (∀ m ∈ zeroWalkInterVerts w, m ∈ allowed) →
      arr[idx i.val j.val]?.getD false = true)
  have hReachInit : reachInv [] initReach := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp only [initReach, idx] at hij
      rw [bool_ofFn_getD (fun ii jj => zeroEdges.any (fun q => decide (q.1.val = ii ∧ q.2.1.val = jj))) i j] at hij
      rw [List.any_eq_true] at hij
      rcases hij with ⟨⟨u0, v0, wt⟩, hmem, huv⟩
      simp only [decide_eq_true_eq] at huv
      have hu0 : u0 = i := Fin.ext huv.1
      have hv0 : v0 = j := Fin.ext huv.2
      subst hu0; subst hv0
      rcases (hzeroEdges_sound (u0, v0, wt) hmem).2 with ⟨e, rt, he, hzl, hfn, htn, hrt⟩
      exact ⟨.cons e he hzl hfn htn rt hrt (.nil v0), by simp [zeroWalkLen]⟩
    · intro i j w hpos hw0
      dsimp only [initReach, idx]
      rw [bool_ofFn_getD (fun ii jj => zeroEdges.any (fun q => decide (q.1.val = ii ∧ q.2.1.val = jj))) i j]
      cases w with
      | nil _ => simp [zeroWalkLen] at hpos
      | cons e he hzl hfn htn rt hrt rest =>
        cases rest with
        | nil _ =>
          rw [List.any_eq_true]
          have hmap := (hzl_to_edgeMap e rt hzl (by rw [hfn, htn]; exact hrt)).1
          refine ⟨(e.fromNode, e.toNode,
            e.weight * (rt.rateProd * val (g.nodes e.toNode).measure / val (g.nodes e.fromNode).measure)), ?_, ?_⟩
          · rw [hzeroEdges_eq]; exact List.mem_filterMap.mpr ⟨e, he, hmap⟩
          · simp [hfn, htn]
        | cons _ _ _ _ _ _ _ _ =>
          have hbad := hw0 _ (List.Mem.head _)
          cases hbad
  have hReachStep : ∀ (k : Fin nV) (allowed : List (Fin nV)) (arr : Array Bool),
      reachInv allowed arr → reachInv (k :: allowed) (fwStep arr k) := by
    intro k allowed arr hinv
    refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp only [fwStep, idx] at hij
      rw [bool_ofFn_getD (fun ii jj =>
        (arr[ii * nV + jj]?.getD false) ||
        ((arr[ii * nV + k.val]?.getD false) && (arr[k.val * nV + jj]?.getD false))) i j] at hij
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hij
      cases hij with
      | inl h1 => exact hinv.1 i j h1
      | inr h2 =>
        rcases hinv.1 i k h2.1 with ⟨w1, hl1⟩
        rcases hinv.1 k j h2.2 with ⟨w2, hl2⟩
        exact ⟨zeroWalkAppend w1 w2, by rw [zeroWalkLen_append]; omega⟩
    · intro i j w hpos hw
      dsimp only [fwStep, idx]
      rw [bool_ofFn_getD (fun ii jj =>
        (arr[ii * nV + jj]?.getD false) ||
        ((arr[ii * nV + k.val]?.getD false) && (arr[k.val * nV + jj]?.getD false))) i j]
      by_cases hk : k ∈ zeroWalkInterVerts w
      · rcases splitFirstZeroInter w k hk with ⟨w1, w2, hl1, hl2, _, hnot1, hsub1, hsub2⟩
        rcases eraseZeroStartCycles (zeroWalkLen w2) w2 (Nat.le_refl _) hl2 with ⟨tail, hltail, hnot2, hsub_t⟩
        apply Bool.or_eq_true_iff.mpr; right
        apply Bool.and_eq_true_iff.mpr
        refine ⟨hinv.2 i k w1 hl1 ?_, hinv.2 k j tail hltail ?_⟩
        · intro m hm
          have hmk : m ≠ k := fun heq => hnot1 (heq ▸ hm)
          exact (List.mem_cons.mp (hw m (hsub1 m hm))).resolve_left hmk
        · intro m hm
          have hmk : m ≠ k := fun heq => hnot2 (heq ▸ hm)
          exact (List.mem_cons.mp (hw m (hsub2 m (hsub_t m hm)))).resolve_left hmk
      · apply Bool.or_eq_true_iff.mpr; left
        apply hinv.2 i j w hpos
        intro m hm
        have hmk : m ≠ k := fun heq => hk (heq ▸ hm)
        exact (List.mem_cons.mp (hw m hm)).resolve_left hmk
  have hReachFold : ∀ (ks : List (Fin nV)) (allowed : List (Fin nV)) (arr : Array Bool),
      reachInv allowed arr → reachInv (ks.reverse ++ allowed) (ks.foldl fwStep arr) := by
    intro ks; induction ks with
    | nil => intro allowed arr h; simpa using h
    | cons k ks ih =>
      intro allowed arr h
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (k :: allowed) (fwStep arr k) (hReachStep k allowed arr h)
  have hReachFinal : reachInv (List.finRange nV).reverse reachArr := by
    simpa [reachArr] using hReachFold (List.finRange nV) [] initReach hReachInit
  have hReachIff : ∀ i j : Fin nV,
      reach i j = true ↔ ∃ w : ZeroWalk clex g i j, 1 ≤ zeroWalkLen w := by
    intro i j
    rw [hReach_eq i j]
    constructor
    · exact hReachFinal.1 i j
    · rintro ⟨w, hpos⟩
      exact hReachFinal.2 i j w hpos (fun m _ => List.mem_reverse.mpr (List.mem_finRange m))
  -- Telescoping valuation scaling on ZeroWalk
  let scaledWt (e : EdgeDef nV) (rt : ConvRoute nM) : Rat :=
    e.weight * (rt.rateProd * val (g.nodes e.toNode).measure / val (g.nodes e.fromNode).measure)
  have hTelescope : ∀ {a b : Fin nV} (w : ZeroWalk clex g a b),
      zeroWalkScaledGain val w * val (g.nodes a).measure = zeroWalkGain w * val (g.nodes b).measure := by
    intro a b w
    induction w with
    | nil x => rfl
    | @cons x y z e he hzl hu hv rt hrt rest ih =>
      simp only [zeroWalkScaledGain, zeroWalkGain]
      rw [hu, hv]
      have hvu_ne : val (g.nodes x).measure ≠ 0 := Rat.ne_of_gt (hval_pos _)
      have hdiv_cancel : (rt.rateProd * val (g.nodes y).measure / val (g.nodes x).measure) * val (g.nodes x).measure =
          rt.rateProd * val (g.nodes y).measure :=
        OGMR.div_mul_cancel (α := Rat) (rt.rateProd * val (g.nodes y).measure) (val (g.nodes x).measure) hvu_ne
      calc
        (e.weight * (rt.rateProd * val (g.nodes y).measure / val (g.nodes x).measure) * zeroWalkScaledGain val rest) * val (g.nodes x).measure
          = e.weight * ((rt.rateProd * val (g.nodes y).measure / val (g.nodes x).measure) * val (g.nodes x).measure) * zeroWalkScaledGain val rest := by
            rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_comm (zeroWalkScaledGain val rest) (val (g.nodes x).measure),
                ← Rat.mul_assoc (rt.rateProd * val (g.nodes y).measure / val (g.nodes x).measure), ← Rat.mul_assoc]
        _ = (e.weight * rt.rateProd) * (zeroWalkScaledGain val rest * val (g.nodes y).measure) := by
            rw [hdiv_cancel, ← Rat.mul_assoc e.weight rt.rateProd, Rat.mul_assoc (e.weight * rt.rateProd),
                Rat.mul_comm (val (g.nodes y).measure) (zeroWalkScaledGain val rest)]
        _ = (e.weight * rt.rateProd) * (zeroWalkGain rest * val (g.nodes z).measure) := by rw [ih]
        _ = ((e.weight * rt.rateProd) * zeroWalkGain rest) * val (g.nodes z).measure := by rw [← Rat.mul_assoc]
  have hCycleGainEq : zeroWalkScaledGain val c = zeroWalkGain c := by
    have ht := hTelescope c
    have hvu_ne : val (g.nodes u).measure ≠ 0 := Rat.ne_of_gt (hval_pos _)
    have h1 : (zeroWalkScaledGain val c * val (g.nodes u).measure) * (val (g.nodes u).measure)⁻¹ =
              (zeroWalkGain c * val (g.nodes u).measure) * (val (g.nodes u).measure)⁻¹ :=
      congrArg (fun q => q * (val (g.nodes u).measure)⁻¹) ht
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hvu_ne, Rat.mul_one,
        Rat.mul_assoc, Rat.mul_inv_cancel _ hvu_ne, Rat.mul_one] at h1
    exact h1
  -- Extract SCC sub-stochastic bounds at vertex `u` from `hRule4`
  have hu_reach : reach u u = true := (hReachIff u u).mpr ⟨c, hc_pos⟩
  unfold validateRule4ZeroLatencyCycles at hRule4
  have hu_rule := List.all_eq_true.mp hRule4 u (List.mem_finRange u)
  dsimp only at hu_rule
  change (if !reach u u then true else _) = true at hu_rule
  simp only [hu_reach, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hu_rule
  let inScc (x : Fin nV) : Bool := reach u x && reach x u
  let sccSum (x : Fin nV) : Rat := rule4SccSum zeroEdges reach u x
  have hSccLe1 : ∀ x : Fin nV, inScc x = true → sccSum x ≤ 1 := by
    intro x hx
    have hmem : sccSum x ∈ (List.finRange nV).filterMap (fun y =>
        if !(reach u y && reach y u) then none else some (rule4SccSum zeroEdges reach u y)) := by
      rw [List.mem_filterMap]
      have hx' : (reach u x && reach x u) = true := hx
      exact ⟨x, List.mem_finRange x, by simp [hx', sccSum]⟩
    have hall := List.all_eq_true.mp hu_rule.1 (sccSum x) hmem
    exact of_decide_eq_true hall
  have hSccLt1 : ∃ z : Fin nV, inScc z = true ∧ sccSum z < 1 := by
    have hany := List.any_eq_true.mp hu_rule.2
    rcases hany with ⟨s, hs_mem, hs_lt⟩
    rw [List.mem_filterMap] at hs_mem
    rcases hs_mem with ⟨z, _, hz⟩
    cases hiz : inScc z with
    | false =>
      have hiz' : (rule4Reach (rule4ZeroEdges clex g) u z && rule4Reach (rule4ZeroEdges clex g) z u) = false := hiz
      rw [hiz'] at hz; cases hz
    | true =>
      have hiz' : (rule4Reach (rule4ZeroEdges clex g) u z && rule4Reach (rule4ZeroEdges clex g) z u) = true := hiz
      simp only [hiz', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      exact ⟨z, hiz, of_decide_eq_true hs_lt⟩
  have hZeroPos : ∀ q ∈ zeroEdges, (0 : Rat) ≤ q.2.2 :=
    fun q hq => Rat.le_of_lt (hzeroEdges_sound q hq).1
  have hReachTrans : ∀ a b d : Fin nV, reach a b = true → reach b d = true → reach a d = true := by
    intro a b d hab hbd
    rcases (hReachIff a b).mp hab with ⟨w1, hl1⟩
    rcases (hReachIff b d).mp hbd with ⟨w2, hl2⟩
    exact (hReachIff a d).mpr ⟨zeroWalkAppend w1 w2, by rw [zeroWalkLen_append]; omega⟩
  have hSuffixProp : ∀ {a b : Fin nV} (w : ZeroWalk clex g a b),
      b = u → reach u a = true →
      (0 : Rat) < zeroWalkScaledGain val w ∧
      zeroWalkScaledGain val w ≤ 1 ∧
      (zeroWalkScaledGain val w = 1 →
        ∀ p ∈ zeroWalkStepPairs w,
          sccSum p.1 = 1 ∧
          (p.2 = u ∨ p.2 ∈ (zeroWalkStepPairs w).map Prod.fst) ∧
          (∀ (e1 : EdgeDef nV), e1 ∈ g.edges → isZeroLatencyEdge g e1 = true →
            e1.fromNode = p.1 → inScc e1.toNode = true → e1.toNode = p.2)) := by
    intro a b w
    induction w with
    | nil _ =>
      intro _ _
      refine ⟨show (0 : Rat) < 1 by decide +kernel, Rat.le_refl, ?_⟩
      intro _ p hp; cases hp
    | @cons x y z0 e he hzl hu hv rt hrt rest ih =>
      intro hzu hux
      have hxy : reach x y = true :=
        (hReachIff x y).mpr ⟨.cons e he hzl hu hv rt hrt (.nil y), by simp [zeroWalkLen]⟩
      have huy : reach u y = true := hReachTrans u x y hux hxy
      have hyu : reach y u = true := by
        cases rest with
        | nil _ => subst hzu; exact hu_reach
        | cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2 =>
          subst hzu
          exact (hReachIff y z0).mpr ⟨.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2, by simp [zeroWalkLen]⟩
      have hxu : reach x u = true := hReachTrans x y u hxy hyu
      have hxScc : inScc x = true := Bool.and_eq_true_iff.mpr ⟨hux, hxu⟩
      have hsub := ih hzu huy
      let P_x : Fin nV × Fin nV × Rat → Bool :=
        fun q => decide (q.1 = x) && reach u q.2.1 && reach q.2.1 u
      have hmap : edgeMap e = some (x, y, scaledWt e rt) ∧ (0 : Rat) < scaledWt e rt := by
        have hm := hzl_to_edgeMap e rt hzl (by rw [hu, hv]; exact hrt)
        simpa [scaledWt, hu, hv] using hm
      have hmem0 : (x, y, scaledWt e rt) ∈ zeroEdges := by
        rw [hzeroEdges_eq]; exact List.mem_filterMap.mpr ⟨e, he, hmap.1⟩
      have hP0 : P_x (x, y, scaledWt e rt) = true := by
        simp [P_x, huy, hyu]
      have hwt_le_scc : scaledWt e rt ≤ sccSum x :=
        foldl_wt_ge_single P_x zeroEdges hZeroPos (x, y, scaledWt e rt) hmem0 hP0
      have hscc_le1 : sccSum x ≤ 1 := hSccLe1 x hxScc
      have hwt_le1 : scaledWt e rt ≤ 1 := Rat.le_trans hwt_le_scc hscc_le1
      have hsw_eq : zeroWalkScaledGain val (.cons e he hzl hu hv rt hrt rest) =
          scaledWt e rt * zeroWalkScaledGain val rest := rfl
      have hprod_pos : (0 : Rat) < zeroWalkScaledGain val (.cons e he hzl hu hv rt hrt rest) := by
        rw [hsw_eq]; exact rat_mul_pos' hmap.2 hsub.1
      have hprod_le1 : zeroWalkScaledGain val (.cons e he hzl hu hv rt hrt rest) ≤ 1 := by
        rw [hsw_eq]
        have h1 : scaledWt e rt * zeroWalkScaledGain val rest ≤ 1 * zeroWalkScaledGain val rest :=
          mul_le_mul_of_nonneg_right (α := Rat) hwt_le1 (Rat.le_of_lt hsub.1)
        rw [Rat.one_mul] at h1
        exact Rat.le_trans h1 hsub.2.1
      refine ⟨hprod_pos, hprod_le1, ?_⟩
      intro hprod_eq1
      rw [hsw_eq] at hprod_eq1
      have hwt_eq1 : scaledWt e rt = 1 := by
        apply Rat.le_antisymm hwt_le1
        by_cases hge : 1 ≤ scaledWt e rt
        · exact hge
        · have hlt : scaledWt e rt < 1 := Rat.not_le.mp hge
          have h1 : scaledWt e rt * zeroWalkScaledGain val rest ≤ scaledWt e rt * 1 :=
            mul_le_mul_of_nonneg_left (α := Rat) hsub.2.1 (Rat.le_of_lt hmap.2)
          rw [Rat.mul_one, hprod_eq1] at h1
          exact False.elim (Rat.not_le.mpr hlt h1)
      have hrest_eq1 : zeroWalkScaledGain val rest = 1 := by
        have h1 := hprod_eq1
        rw [hwt_eq1, Rat.one_mul] at h1
        exact h1
      have hscc_eq1 : sccSum x = 1 :=
        Rat.le_antisymm hscc_le1 (hwt_eq1 ▸ hwt_le_scc)
      intro p hp
      simp only [zeroWalkStepPairs, List.mem_cons] at hp
      cases hp with
      | inl hp_head =>
        rw [hp_head]; dsimp only
        refine ⟨hscc_eq1, ?_, ?_⟩
        · cases rest with
          | nil _ => exact Or.inl hzu
          | cons _ _ _ _ _ _ _ _ =>
            simp only [zeroWalkStepPairs, List.map_cons]
            exact Or.inr (List.Mem.tail _ (List.Mem.head _))
        · intro e1 he1 hzl1 hfn1 htnScc1
          by_cases hty : e1.toNode = y
          · exact hty
          · have he1_ok := List.all_eq_true.mp hEdges e1 he1
            simp only [Bool.and_eq_true] at he1_ok
            cases hrt1 : clex.routes (g.nodes e1.fromNode).measure (g.nodes e1.toNode).measure with
            | none => rw [hrt1] at he1_ok; simp at he1_ok
            | some rt1 =>
              have hm1 := hzl_to_edgeMap e1 rt1 hzl1 hrt1
              let wt1 := e1.weight * (rt1.rateProd * val (g.nodes e1.toNode).measure / val (g.nodes e1.fromNode).measure)
              have hmem1 : (x, e1.toNode, wt1) ∈ zeroEdges := by
                have hm1' : edgeMap e1 = some (x, e1.toNode, wt1) := by simpa [wt1, hfn1] using hm1.1
                rw [hzeroEdges_eq]; exact List.mem_filterMap.mpr ⟨e1, he1, hm1'⟩
              have hne_q : (x, y, scaledWt e rt) ≠ (x, e1.toNode, wt1) := by
                intro heq
                injection heq with _ h2
                injection h2 with hy_eq _
                exact hty hy_eq.symm
              have hP1 : P_x (x, e1.toNode, wt1) = true := by
                have htn' : (reach u e1.toNode && reach e1.toNode u) = true := htnScc1
                rcases Bool.and_eq_true_iff.mp htn' with ⟨h1, h2⟩
                simp [P_x, h1, h2]
              have hpair : scaledWt e rt + wt1 ≤ sccSum x :=
                foldl_wt_ge_pair P_x zeroEdges hZeroPos (x, y, scaledWt e rt) (x, e1.toNode, wt1)
                  hmem0 hmem1 hne_q hP0 hP1
              rw [hwt_eq1, hscc_eq1] at hpair
              have hwt1_pos : (0 : Rat) < wt1 := hm1.2
              have hgt : (1 : Rat) < 1 + wt1 := by
                have h := (Rat.add_lt_add_left (c := 1)).mpr hwt1_pos
                simpa [Rat.add_zero] using h
              exact False.elim (Rat.not_le.mpr hgt hpair)
      | inr hp_tail =>
        have htail_prop := hsub.2.2 hrest_eq1 p hp_tail
        refine ⟨htail_prop.1, ?_, htail_prop.2.2⟩
        cases htail_prop.2.1 with
        | inl h1 => exact Or.inl h1
        | inr h2 =>
          simp only [zeroWalkStepPairs, List.map_cons]
          exact Or.inr (List.Mem.tail _ h2)
  have hMain := hSuffixProp c rfl hu_reach
  rw [← hCycleGainEq]
  apply rat_lt_of_le_ne hMain.2.1
  intro heq1
  have hTrap := hMain.2.2 heq1
  let Vc : List (Fin nV) := (zeroWalkStepPairs c).map Prod.fst
  have hu_in_Vc : u ∈ Vc := by
    cases c with
    | nil _ => simp [zeroWalkLen] at hc_pos
    | cons _ _ _ _ _ _ _ _ =>
      simp only [Vc, zeroWalkStepPairs, List.map_cons]
      exact List.Mem.head _
  have hVc_sccSum1 : ∀ x ∈ Vc, sccSum x = 1 := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    exact (hTrap p hp).1
  have hVc_step : ∀ (x : Fin nV), x ∈ Vc →
      ∀ (e1 : EdgeDef nV), e1 ∈ g.edges → isZeroLatencyEdge g e1 = true →
        e1.fromNode = x → inScc e1.toNode = true → e1.toNode ∈ Vc := by
    intro x hx e1 he1 hzl1 hfn1 htnScc1
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have htp := hTrap p hp
    have hto_eq : e1.toNode = p.2 := htp.2.2 e1 he1 hzl1 hfn1 htnScc1
    rw [hto_eq]
    cases htp.2.1 with
    | inl h1 => rw [h1]; exact hu_in_Vc
    | inr h2 => exact h2
  rcases hSccLt1 with ⟨z, hzScc, hzLt1⟩
  have hWalkTrap2 : ∀ {a b : Fin nV} (w : ZeroWalk clex g a b),
      a ∈ Vc → reach u a = true → reach b u = true → b ∈ Vc := by
    intro a b w
    induction w with
    | nil _ => intro ha _ _; exact ha
    | @cons x y d e1 he1 hzl1 hfn1 htn1 rt1 hrt1 rest ih =>
      intro hxVc hux hdu
      have hxy : reach x y = true :=
        (hReachIff x y).mpr ⟨.cons e1 he1 hzl1 hfn1 htn1 rt1 hrt1 (.nil y), by simp [zeroWalkLen]⟩
      have huy : reach u y = true := hReachTrans u x y hux hxy
      have hyu : reach y u = true := by
        cases rest with
        | nil _ => exact hdu
        | cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2 =>
          have hyd : reach y d = true :=
            (hReachIff y d).mpr ⟨.cons e2 he2 hzl2 hu2 hv2 rt2 hrt2 r2, by simp [zeroWalkLen]⟩
          exact hReachTrans y d u hyd hdu
      have hyScc : inScc y = true := Bool.and_eq_true_iff.mpr ⟨huy, hyu⟩
      have hyVc : y ∈ Vc := by
        have hstep := hVc_step x hxVc e1 he1 hzl1 hfn1 (by rw [htn1]; exact hyScc)
        rwa [htn1] at hstep
      exact ih hyVc huy hdu
  simp only [inScc, Bool.and_eq_true] at hzScc
  rcases (hReachIff u z).mp hzScc.1 with ⟨w_uz, _⟩
  have hz_in_Vc : z ∈ Vc := hWalkTrap2 w_uz hu_in_Vc hu_reach hzScc.2
  have hz_eq1 : sccSum z = 1 := hVc_sccSum1 z hz_in_Vc
  rw [hz_eq1] at hzLt1
  exact Rat.ne_of_lt hzLt1 rfl

/-- Corollary: `validateGraph clex g = true` guarantees every non-empty zero-latency cycle in `G₀`
    is strictly contractive (`zeroWalkGain c < 1`)! -/
theorem validateGraph_zeroLatencyCycles_contractive {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateGraph clex g = true)
    {u : Fin nV} (c : ZeroWalk clex g u u) (hc_pos : 1 ≤ zeroWalkLen c) :
    zeroWalkGain c < 1 := by
  rw [validateGraph_eq_validatePattern_and_hasEntry, Bool.and_eq_true] at hv
  exact validateRule4ZeroLatencyCycles_sound clex g hv.2 c hc_pos

/-! ## 8. Two-Layer Modularity: `Pattern`, `Composition`, `flattenComposition` & `compileComposition` -/

/-- Reusable modular `Pattern` (`OgmrPattern` in C11 v0.9.0): pure `G = (V, E)` with ZERO explicit ports! -/
structure Pattern (nM nC nV : Nat) where
  nodes : Fin nV → NodeDef nM nC
  edges : List (EdgeDef nV)

def Pattern.toFlowGraph {nM nC nV : Nat} (p : Pattern nM nC nV) : FlowGraph nM nC nV :=
  { nodes := p.nodes, edges := p.edges }

def validateModularPattern {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (p : Pattern nM nC nV) : Bool :=
  validatePattern clex p.toFlowGraph

/-- Heterogeneous pattern instance inside a `Composition` (`ogmrCompositionBuilderAddInstance`). -/
structure PatternInstance (nM nC : Nat) where
  nV      : Nat
  pattern : Pattern nM nC nV

/-- Inter-instance wire (`OgmrWireDesc` in C11 v0.9.0, 1-based `(instanceId, nodeId)` endpoints). -/
structure WireDesc where
  fromInstanceId : Nat
  fromNodeId     : Nat
  exitKind       : Option ExitKind := none
  toInstanceId   : Nat
  toNodeId       : Nat
  weight         : Rat := 1
  bandwidth      : Bandwidth Rat := .infinite
  deriving DecidableEq, Repr

structure Composition (nM nC : Nat) where
  instances : List (PatternInstance nM nC)
  wires     : List WireDesc

def compTotalNodes {nM nC : Nat} : List (PatternInstance nM nC) → Nat
  | [] => 0
  | inst :: rest => inst.nV + compTotalNodes rest

def compLookupNode {nM nC : Nat} :
    (insts : List (PatternInstance nM nC)) → Fin (compTotalNodes insts) → NodeDef nM nC
  | [], idx => False.elim (Nat.not_lt_zero _ idx.isLt)
  | inst :: rest, idx =>
    if h : idx.val < inst.nV then
      inst.pattern.nodes ⟨idx.val, h⟩
    else
      compLookupNode rest ⟨idx.val - inst.nV, by have hlt := idx.isLt; simp only [compTotalNodes] at hlt; omega⟩

def compLookupOrigin {nM nC : Nat} (baseInstId : Nat) :
    (insts : List (PatternInstance nM nC)) → Fin (compTotalNodes insts) → Nat × Nat
  | [], idx => False.elim (Nat.not_lt_zero _ idx.isLt)
  | inst :: rest, idx =>
    if _ : idx.val < inst.nV then
      (baseInstId, idx.val + 1)
    else
      compLookupOrigin (baseInstId + 1) rest ⟨idx.val - inst.nV, by have hlt := idx.isLt; simp only [compTotalNodes] at hlt; omega⟩

def compResolveEndpoint {nM nC : Nat} :
    (insts : List (PatternInstance nM nC)) → (instId nodeId : Nat) → Option (Fin (compTotalNodes insts))
  | [], _, _ => none
  | _, 0, _ => none
  | _, _, 0 => none
  | inst :: rest, 1, k + 1 =>
    if h : k < inst.nV then
      some ⟨k, by simp only [compTotalNodes]; omega⟩
    else none
  | inst :: rest, i + 2, k + 1 =>
    match compResolveEndpoint rest (i + 1) (k + 1) with
    | some sub => some ⟨inst.nV + sub.val, by have hs := sub.isLt; simp only [compTotalNodes]; omega⟩
    | none => none

def compLiftInternalEdges {nM nC : Nat} :
    (insts : List (PatternInstance nM nC)) → List (EdgeDef (compTotalNodes insts))
  | [] => []
  | inst :: rest =>
    let localEdges := inst.pattern.edges.map (fun e =>
      { fromNode  := ⟨e.fromNode.val, by have hf := e.fromNode.isLt; simp only [compTotalNodes]; omega⟩
      , toNode    := ⟨e.toNode.val, by have ht := e.toNode.isLt; simp only [compTotalNodes]; omega⟩
      , exit      := e.exit
      , weight    := e.weight
      , bandwidth := e.bandwidth })
    let tailEdges := (compLiftInternalEdges rest).map (fun e =>
      { fromNode  := ⟨inst.nV + e.fromNode.val, by have hf := e.fromNode.isLt; simp only [compTotalNodes]; omega⟩
      , toNode    := ⟨inst.nV + e.toNode.val, by have ht := e.toNode.isLt; simp only [compTotalNodes]; omega⟩
      , exit      := e.exit
      , weight    := e.weight
      , bandwidth := e.bandwidth })
    localEdges ++ tailEdges

def compResolveWires {nM nC : Nat} (insts : List (PatternInstance nM nC)) :
    List WireDesc → Option (List (EdgeDef (compTotalNodes insts)))
  | [] => some []
  | w :: ws =>
    match compResolveEndpoint insts w.fromInstanceId w.fromNodeId,
          compResolveEndpoint insts w.toInstanceId w.toNodeId,
          compResolveWires insts ws with
    | some u, some v, some tail =>
      some ({ fromNode := u, toNode := v, exit := w.exitKind, weight := w.weight, bandwidth := w.bandwidth } :: tail)
    | _, _, _ => none

/-- Flattens a multi-instance `Composition` into a pure `FlowGraph` carrying exact 1-based `(instanceId, nodeId)` origins! -/
def flattenComposition {nM nC : Nat} (comp : Composition nM nC) :
    Option (FlowGraph nM nC (compTotalNodes comp.instances)) :=
  match compResolveWires comp.instances comp.wires with
  | some wireEdges =>
    some { nodes   := compLookupNode comp.instances
         , edges   := compLiftInternalEdges comp.instances ++ wireEdges
         , origins := compLookupOrigin 1 comp.instances }
  | none => none

/-- Full `ogmrCompositionBuilderBuildGraph` formal compiler: flattens, deduces auto-`IN`/`OUT` boundaries,
    validates all static rules (including cross-pattern Perron–Frobenius Rule 4!), and lowers to `CoreGraph`! -/
def compileComposition {nM nC : Nat} (clex : CompiledLexicon nM nC) (comp : Composition nM nC) :
    Option (CoreGraph nM nC (2 * compTotalNodes comp.instances)) :=
  match flattenComposition comp with
  | some fg =>
    if validateGraph clex fg then some (lowerGraph clex fg) else none
  | none => none

private theorem compResolveEndpoint_origin_gen {nM nC : Nat}
    (insts : List (PatternInstance nM nC)) (base instOffset nodeId : Nat)
    (v : Fin (compTotalNodes insts))
    (hres : compResolveEndpoint insts instOffset nodeId = some v) :
    1 ≤ instOffset ∧ 1 ≤ nodeId ∧
    compLookupOrigin base insts v = (base + instOffset - 1, nodeId) := by
  induction insts generalizing base instOffset with
  | nil => simp [compResolveEndpoint] at hres
  | cons inst rest ih =>
    cases instOffset with
    | zero => simp [compResolveEndpoint] at hres
    | succ i0 =>
      cases nodeId with
      | zero => simp [compResolveEndpoint] at hres
      | succ k =>
        cases i0 with
        | zero =>
          simp only [compResolveEndpoint] at hres
          by_cases hk : k < inst.nV
          · simp only [hk, ↓reduceDIte, Option.some.injEq] at hres
            subst hres
            simp only [compLookupOrigin, hk, ↓reduceDIte]
            exact ⟨by omega, by omega, rfl⟩
          · simp [hk] at hres
        | succ i1 =>
          simp only [compResolveEndpoint] at hres
          cases hsub : compResolveEndpoint rest (i1 + 1) (k + 1) with
          | none => simp [hsub] at hres
          | some sub =>
            simp only [hsub, Option.some.injEq] at hres
            subst hres
            have hih := ih (base + 1) (i1 + 1) sub hsub
            have hnotlt : ¬ (inst.nV + sub.val < inst.nV) := by omega
            simp only [compLookupOrigin, hnotlt, ↓reduceDIte]
            have hsub_eq : inst.nV + sub.val - inst.nV = sub.val := by omega
            have hfin : (⟨inst.nV + sub.val - inst.nV, by omega⟩ : Fin (compTotalNodes rest)) = sub :=
              Fin.ext hsub_eq
            rw [hfin, hih.2.2]
            exact ⟨by omega, by omega, by congr 1; omega⟩

/-- Theorem: `flattenComposition` preserves exact 1-based `(instanceId, localNodeId)` provenance on every resolved endpoint! -/
theorem flattenComposition_origins_exact {nM nC : Nat} (comp : Composition nM nC)
    (fg : FlowGraph nM nC (compTotalNodes comp.instances))
    (hflat : flattenComposition comp = some fg)
    (instId nodeId : Nat) (v : Fin (compTotalNodes comp.instances))
    (hres : compResolveEndpoint comp.instances instId nodeId = some v) :
    1 ≤ instId ∧ 1 ≤ nodeId ∧ fg.origins v = (instId, nodeId) := by
  unfold flattenComposition at hflat
  cases hw : compResolveWires comp.instances comp.wires with
  | none => simp [hw] at hflat
  | some wireEdges =>
    simp only [hw, Option.some.injEq] at hflat
    subst hflat
    have h := compResolveEndpoint_origin_gen comp.instances 1 instId nodeId v hres
    refine ⟨h.1, h.2.1, ?_⟩
    dsimp only
    rw [h.2.2]
    congr 1; omega

/-- Theorem: Any target node `(toInstanceId, toNodeId)` receiving an inter-pattern wire in `comp.wires`
    has positive in-degree in `flattenComposition comp` and is **automatically suppressed from auto-`IN`**! -/
theorem flattenComposition_wired_target_no_autoIn {nM nC : Nat} (comp : Composition nM nC)
    (fg : FlowGraph nM nC (compTotalNodes comp.instances))
    (hflat : flattenComposition comp = some fg)
    (w : WireDesc) (hw_mem : w ∈ comp.wires)
    (v : Fin (compTotalNodes comp.instances))
    (hv : compResolveEndpoint comp.instances w.toInstanceId w.toNodeId = some v) :
    v ∉ autoInNodes fg := by
  unfold flattenComposition at hflat
  cases hrw : compResolveWires comp.instances comp.wires with
  | none => simp [hrw] at hflat
  | some wireEdges =>
    simp only [hrw, Option.some.injEq] at hflat
    subst hflat
    have hwire_in : ∀ (ws : List WireDesc) (es : List (EdgeDef (compTotalNodes comp.instances))),
        compResolveWires comp.instances ws = some es → w ∈ ws →
        ∃ e ∈ es, e.toNode = v := by
      intro ws; induction ws with
      | nil => intro _ _ hm; cases hm
      | cons w0 ws ih =>
        intro es hes hm
        simp only [compResolveWires] at hes
        cases hu0 : compResolveEndpoint comp.instances w0.fromInstanceId w0.fromNodeId with
        | none => simp [hu0] at hes
        | some u0 =>
          cases hv0 : compResolveEndpoint comp.instances w0.toInstanceId w0.toNodeId with
          | none => simp [hu0, hv0] at hes
          | some v0 =>
            cases ht : compResolveWires comp.instances ws with
            | none => simp [hu0, hv0, ht] at hes
            | some tail =>
              simp only [hu0, hv0, ht, Option.some.injEq] at hes
              subst hes
              cases hm with
              | head =>
                rw [hv] at hv0
                injection hv0 with hv_eq
                exact ⟨_, List.Mem.head _, hv_eq.symm⟩
              | tail _ hrest =>
                rcases ih tail ht hrest with ⟨e, he, hto⟩
                exact ⟨e, List.Mem.tail _ he, hto⟩
    rcases hwire_in comp.wires wireEdges hrw hw_mem with ⟨e, he_wire, hto⟩
    intro hauto
    unfold autoInNodes at hauto
    rw [List.mem_filter] at hauto
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hauto
    have he_in : e ∈ inEdges { nodes := compLookupNode comp.instances
                             , edges := compLiftInternalEdges comp.instances ++ wireEdges
                             , origins := compLookupOrigin 1 comp.instances } v := by
      unfold inEdges
      rw [List.mem_filter]
      exact ⟨List.mem_append_right _ he_wire, decide_eq_true hto⟩
    rw [hauto.2.2] at he_in
    cases he_in

/-- Theorem: `compileComposition` produces a valid, well-typed `CoreGraph` whose cross-pattern
    zero-latency cycles are all strictly contractive! -/
theorem compileComposition_sound {nM nC : Nat}
    (clex : CompiledLexicon nM nC) (comp : Composition nM nC)
    (cg : CoreGraph nM nC (2 * compTotalNodes comp.instances))
    (hcomp : compileComposition clex comp = some cg) :
    CoreGraphValid cg ∧ CoreGraphWellTyped clex cg := by
  unfold compileComposition at hcomp
  cases hflat : flattenComposition comp with
  | none => simp [hflat] at hcomp
  | some fg =>
    simp only [hflat] at hcomp
    by_cases hv : validateGraph clex fg = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hcomp
      subst hcomp
      exact ⟨lowerGraph_preserves_valid clex fg hv, lowerGraph_wellTyped clex fg hv⟩
    · simp [hv] at hcomp

end OGMR
