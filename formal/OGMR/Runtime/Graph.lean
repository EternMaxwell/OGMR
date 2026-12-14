import OGMR.Theory.Boundary
import OGMR.Theory.Lexicon
import OGMR.Spec.Attr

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

/-- Surface flow graphs are pure directed multigraphs $G = (V, E)$ with zero explicit port
declarations, zero sentinel `WORLD` edges, and zero boundary bandwidth fields.

- Each node carries `(measure, threshold Θ, leak γ, conceptId?, params[])`.
- Each internal channel `(fromNode, toNode, exit?, weight, B)` connects two internal nodes
  strictly within $V$.
- **Exit Discipline**: nodes without a concept (`conceptId = none`) emit edges with `exit = none`;
  nodes with a concept (`conceptId = some c`) partition outgoing edges across three disjoint exits:
  `flow` (static pre-split), `match_` (contact/target coupling), and `rest` (residual complement). -/
@[ogmr_def runtimeCoreIR 10 core_surface_graph "Surface Flow Graph and Static Validation"]
structure FlowGraph (nM nC nV : Nat) where
  nodes : Fin nV → NodeDef nM nC
  edges : List (EdgeDef nV)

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
  | r :: rs, v :: vs => r.clamp v :: clampParams rs vs
  | r :: rs, [] => r.clamp 0 :: clampParams rs []

/-! ## 2. Order-B Topology-Canonical `IN` Open Ordering (`topoSig` & `canonicalAutoInNodes`) -/

def lexLeRat : List Rat → List Rat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if y < x then false
    else lexLeRat xs ys

theorem lexLeRat_refl (a : List Rat) : lexLeRat a a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hnot : ¬ (x < x) := Rat.lt_irrefl
    simp [lexLeRat, hnot, ih]

theorem lexLeRat_total (a b : List Rat) : lexLeRat a b = true ∨ lexLeRat b a = true := by
  induction a generalizing b with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr rfl
    | cons y ys =>
      unfold lexLeRat
      by_cases hxy : x < y
      · simp [hxy]
      · by_cases hyx : y < x
        · simp [hxy, hyx]
        · simp only [hxy, hyx, ↓reduceIte]
          exact ih ys

private theorem rat_lt_trans_local {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) (Rat.le_of_lt h2)
  exact Rat.lt_iff_le_and_ne.mpr ⟨hle, fun heq => by
    subst heq
    exact Rat.ne_of_lt h1 (Rat.le_antisymm (Rat.le_of_lt h1) (Rat.le_of_lt h2))⟩

theorem lexLeRat_antisymm (a b : List Rat)
    (hab : lexLeRat a b = true) (hba : lexLeRat b a = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => cases hba
  | cons x xs ih =>
    cases b with
    | nil => cases hab
    | cons y ys =>
      unfold lexLeRat at hab hba
      by_cases hxy : x < y
      · have hyx : ¬ (y < x) := fun h => Rat.lt_irrefl (rat_lt_trans_local hxy h)
        simp [hxy, hyx] at hba
      · by_cases hyx : y < x
        · simp [hxy, hyx] at hab
        · simp only [hxy, hyx, ↓reduceIte] at hab hba
          have heq : x = y := Rat.le_antisymm (Rat.not_lt.mp hyx) (Rat.not_lt.mp hxy)
          rw [heq, ih ys hab hba]

theorem lexLeRat_trans (a b c : List Rat)
    (hab : lexLeRat a b = true) (hbc : lexLeRat b c = true) : lexLeRat a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => cases hab
    | cons y ys =>
      cases c with
      | nil => cases hbc
      | cons z zs =>
        unfold lexLeRat at hab hbc ⊢
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hyz : y < z
          · have hxz : x < z := rat_lt_trans_local hxy hyz
            simp [hxz]
          · by_cases hzy : z < y
            · simp [hyz, hzy] at hbc
            · have hyzeq : y = z := Rat.le_antisymm (Rat.not_lt.mp hzy) (Rat.not_lt.mp hyz)
              subst hyzeq
              simp [hxy]
        · by_cases hyx : y < x
          · simp [hxy, hyx] at hab
          · simp only [hxy, hyx, ↓reduceIte] at hab
            have hxyeq : x = y := Rat.le_antisymm (Rat.not_lt.mp hyx) (Rat.not_lt.mp hxy)
            subst hxyeq
            by_cases hxz : x < z
            · simp [hxz]
            · by_cases hzx : z < x
              · simp [hxz, hzx] at hbc
              · simp only [hxz, hzx, ↓reduceIte] at hbc ⊢
                exact ih ys zs hab hbc

def insertLex (x : List Rat) : List (List Rat) → List (List Rat)
  | [] => [x]
  | y :: ys => if lexLeRat x y then x :: y :: ys else y :: insertLex x ys

def sortLex : List (List Rat) → List (List Rat)
  | [] => []
  | x :: xs => insertLex x (sortLex xs)

theorem insertLex_comm (x y : List Rat) (l : List (List Rat)) :
    insertLex x (insertLex y l) = insertLex y (insertLex x l) := by
  induction l with
  | nil =>
    simp only [insertLex]
    cases hxy : lexLeRat x y with
    | true =>
      cases hyx : lexLeRat y x with
      | true =>
        have heq := lexLeRat_antisymm x y hxy hyx
        subst heq; rfl
      | false => rfl
    | false =>
      have hyx : lexLeRat y x = true := by
        cases lexLeRat_total x y with
        | inl h => rw [h] at hxy; cases hxy
        | inr h => exact h
      simp [hyx]
  | cons z zs ih =>
    simp only [insertLex]
    cases hyz : lexLeRat y z with
    | true =>
      cases hxz : lexLeRat x z with
      | true =>
        simp only [↓reduceIte, insertLex]
        cases hxy : lexLeRat x y with
        | true =>
          cases hyx : lexLeRat y x with
          | true =>
            have heq := lexLeRat_antisymm x y hxy hyx
            subst heq; rfl
          | false => simp [hyz]
        | false =>
          have hyx : lexLeRat y x = true := by
            cases lexLeRat_total x y with
            | inl h => rw [h] at hxy; cases hxy
            | inr h => exact h
          simp [hyx, hxz]
      | false =>
        have hxy : lexLeRat x y = false := by
          cases h : lexLeRat x y
          · rfl
          · have := lexLeRat_trans x y z h hyz; rw [this] at hxz; cases hxz
        simp [insertLex, hxy, hyz, hxz]
    | false =>
      cases hxz : lexLeRat x z with
      | true =>
        have hyx : lexLeRat y x = false := by
          cases h : lexLeRat y x
          · rfl
          · have := lexLeRat_trans y x z h hxz; rw [this] at hyz; cases hyz
        simp [insertLex, hyx, hyz, hxz]
      | false =>
        simp [insertLex, hyz, hxz, ih]

theorem sortLex_perm_eq {l1 l2 : List (List Rat)} (hp : List.Perm l1 l2) :
    sortLex l1 = sortLex l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [sortLex, ih]
  | swap x y l => simp only [sortLex]; exact insertLex_comm y x (sortLex l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def encodeExitRat : Option ExitKind → Rat
  | none => 0
  | some .flow => 1
  | some .match_ => 2
  | some .rest => 3

private def encodeBwRat : Bandwidth Rat → List Rat
  | .infinite => [0]
  | .finite b => [1, b]

private def encodeNodeLocal {nM nC : Nat} (clex : CompiledLexicon nM nC) (nd : NodeDef nM nC) : List Rat :=
  let cCode : List Rat :=
    match nd.conceptId with
    | none => [0]
    | some c =>
      let ps := clampParams (clex.lexicon.concepts c).params nd.params
      (1 : Rat) :: (c.val : Rat) :: (ps.length : Rat) :: ps
  (nd.measure.val : Rat) :: nd.threshold :: nd.leak :: cCode

/-- `k`-round forward Weisfeiler–Lehman topological signature of node `v` (`Order-B`):
    depends strictly on node attributes and positive-weight directed topology, ZERO dependence on node indices! -/
def topoSig {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    Nat → Fin nV → List Rat
  | 0, v => encodeNodeLocal clex (g.nodes v)
  | k + 1, v =>
    let posOut := g.edges.filter (fun e => decide (e.fromNode = v ∧ 0 < e.weight))
    let rawChildCodes : List (List Rat) :=
      posOut.map (fun e =>
        let sub := topoSig clex g k e.toNode
        encodeExitRat e.exit :: e.weight :: (encodeBwRat e.bandwidth ++ ((sub.length : Rat) :: sub)))
    let sorted := sortLex rawChildCodes
    encodeNodeLocal clex (g.nodes v) ++ ((sorted.length : Rat) :: sorted.flatten)

def insertBySig {α : Type} (sig : α → List Rat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lexLeRat (sig x) (sig y) then x :: y :: ys else y :: insertBySig sig x ys

def sortBySig {α : Type} (sig : α → List Rat) : List α → List α
  | [] => []
  | x :: xs => insertBySig sig x (sortBySig sig xs)

/-- Order-B topology-canonical `IN` entry list: sorts `autoInNodes g` by `nV`-round `topoSig`! -/
def canonicalAutoInNodes {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    List (Fin nV) :=
  sortBySig (topoSig clex g nV) (autoInNodes g)

theorem sortBySig_isEmpty {α : Type} (sig : α → List Rat) (xs : List α) :
    (sortBySig sig xs).isEmpty = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp only [sortBySig, List.isEmpty_cons]
    cases sortBySig sig rest with
    | nil => rfl
    | cons y ys =>
      simp only [insertBySig]
      split <;> rfl

theorem mem_insertBySig {α : Type} (sig : α → List Rat) (x z : α) (xs : List α) :
    z ∈ insertBySig sig x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertBySig]
  | cons y ys ih =>
    simp only [insertBySig]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => match h with | Or.inl h1 => Or.inr (Or.inl h1) | Or.inr (Or.inl h2) => Or.inl h2 | Or.inr (Or.inr h3) => Or.inr (Or.inr h3),
             fun h => match h with | Or.inl h1 => Or.inr (Or.inl h1) | Or.inr (Or.inl h2) => Or.inl h2 | Or.inr (Or.inr h3) => Or.inr (Or.inr h3)⟩

theorem mem_sortBySig {α : Type} (sig : α → List Rat) (z : α) (xs : List α) :
    z ∈ sortBySig sig xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortBySig]
  | cons x xs ih =>
    simp only [sortBySig, mem_insertBySig, List.mem_cons, ih]

def mapEdgeIso {nV : Nat} (π : Fin nV → Fin nV) (e : EdgeDef nV) : EdgeDef nV :=
  { fromNode := π e.fromNode
  , toNode := π e.toNode
  , exit := e.exit
  , weight := e.weight
  , bandwidth := e.bandwidth }

/-- Directed `FlowGraph` isomorphism under vertex bijection `π` and arbitrary edge-list permutation! -/
def FlowGraphIso {nM nC nV : Nat} (g1 g2 : FlowGraph nM nC nV) (π : Fin nV → Fin nV) : Prop :=
  (Function.Injective π ∧ Function.Surjective π) ∧
  (∀ v : Fin nV, g2.nodes (π v) = g1.nodes v) ∧
  List.Perm (g2.edges.filter (fun e => decide (0 < e.weight)))
            ((g1.edges.filter (fun e => decide (0 < e.weight))).map (mapEdgeIso π)) ∧
  (∀ v : Fin nV, (inEdges g2 (π v)).isEmpty = (inEdges g1 v).isEmpty)

private theorem filter_perm_congr {α : Type} (p : α → Bool) {l1 l2 : List α}
    (hp : List.Perm l1 l2) : List.Perm (l1.filter p) (l2.filter p) :=
  List.Perm.filter p hp

/-- Meta-Theorem (Order-B Topological Signature Isomorphism Invariance):
    `topoSig` is 100% invariant under vertex relabeling `π` and edge-list permutations! -/
theorem topoSig_iso_eq {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g1 g2 : FlowGraph nM nC nV) (π : Fin nV → Fin nV)
    (hiso : FlowGraphIso g1 g2 π) :
    ∀ (k : Nat) (v : Fin nV), topoSig clex g2 k (π v) = topoSig clex g1 k v := by
  rcases hiso with ⟨⟨hInj, _⟩, hNodes, hEdgesPerm, _⟩
  intro k; induction k with
  | zero =>
    intro v; simp only [topoSig, hNodes v]
  | succ k ih =>
    intro v
    simp only [topoSig, hNodes v]
    have hfl1 : ∀ (es : List (EdgeDef nV)),
        es.filter (fun e => decide (e.fromNode = π v ∧ 0 < e.weight)) =
        (es.filter (fun e => decide (0 < e.weight))).filter (fun e => decide (e.fromNode = π v)) := by
      intro es; rw [List.filter_filter]
      apply List.filter_congr; intro e _
      by_cases h1 : e.fromNode = π v <;> by_cases h2 : (0 : Rat) < e.weight <;> simp [h1, h2]
    have hfl2 : ∀ (es : List (EdgeDef nV)),
        es.filter (fun e => decide (e.fromNode = v ∧ 0 < e.weight)) =
        (es.filter (fun e => decide (0 < e.weight))).filter (fun e => decide (e.fromNode = v)) := by
      intro es; rw [List.filter_filter]
      apply List.filter_congr; intro e _
      by_cases h1 : e.fromNode = v <;> by_cases h2 : (0 : Rat) < e.weight <;> simp [h1, h2]
    have hperm1 := filter_perm_congr (fun e => decide (e.fromNode = π v)) hEdgesPerm
    have hmap_filter : ∀ (es : List (EdgeDef nV)),
        (es.map (mapEdgeIso π)).filter (fun e => decide (e.fromNode = π v)) =
        (es.filter (fun e => decide (e.fromNode = v))).map (mapEdgeIso π) := by
      intro es; induction es with
      | nil => rfl
      | cons e es ihe =>
        simp only [List.map_cons, List.filter]
        have heq_fn : decide ((mapEdgeIso π e).fromNode = π v) = decide (e.fromNode = v) := by
          simp only [mapEdgeIso]
          by_cases h : e.fromNode = v
          · subst h; simp
          · have hne : π e.fromNode ≠ π v := fun hp => h (hInj hp)
            simp [h, hne]
        rw [heq_fn]
        cases decide (e.fromNode = v)
        · exact ihe
        · simp [ihe]
    rw [hmap_filter] at hperm1
    let codeOf (g : FlowGraph nM nC nV) (e : EdgeDef nV) : List Rat :=
      let sub := topoSig clex g k e.toNode
      encodeExitRat e.exit :: e.weight :: (encodeBwRat e.bandwidth ++ ((sub.length : Rat) :: sub))
    have hperm_codes : List.Perm
        (((g2.edges.filter (fun e => decide (0 < e.weight))).filter (fun e => decide (e.fromNode = π v))).map (codeOf g2))
        ((((g1.edges.filter (fun e => decide (0 < e.weight))).filter (fun e => decide (e.fromNode = v))).map (mapEdgeIso π)).map (codeOf g2)) :=
      List.Perm.map (codeOf g2) hperm1
    have hmap_eq : (((g1.edges.filter (fun e => decide (0 < e.weight))).filter (fun e => decide (e.fromNode = v))).map (mapEdgeIso π)).map (codeOf g2) =
        ((g1.edges.filter (fun e => decide (0 < e.weight))).filter (fun e => decide (e.fromNode = v))).map (codeOf g1) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e _
      simp only [Function.comp, codeOf, mapEdgeIso, ih e.toNode]
    rw [hmap_eq] at hperm_codes
    have hsorted_eq := sortLex_perm_eq hperm_codes
    rw [hfl1 g2.edges, hfl2 g1.edges]
    dsimp only [codeOf] at hsorted_eq
    rw [hsorted_eq]

theorem insertBySig_comm_of_ne {α : Type} (sig : α → List Rat) (x y : α) (l : List α)
    (hne : sig x ≠ sig y) :
    insertBySig sig x (insertBySig sig y l) = insertBySig sig y (insertBySig sig x l) := by
  induction l with
  | nil =>
    simp only [insertBySig]
    cases hxy : lexLeRat (sig x) (sig y) with
    | true =>
      cases hyx : lexLeRat (sig y) (sig x) with
      | true => exact False.elim (hne (lexLeRat_antisymm _ _ hxy hyx))
      | false => rfl
    | false =>
      have hyx : lexLeRat (sig y) (sig x) = true := by
        cases lexLeRat_total (sig x) (sig y) with
        | inl h => rw [h] at hxy; cases hxy
        | inr h => exact h
      simp [hyx]
  | cons z zs ih =>
    simp only [insertBySig]
    cases hyz : lexLeRat (sig y) (sig z) with
    | true =>
      cases hxz : lexLeRat (sig x) (sig z) with
      | true =>
        simp only [↓reduceIte, insertBySig]
        cases hxy : lexLeRat (sig x) (sig y) with
        | true =>
          cases hyx : lexLeRat (sig y) (sig x) with
          | true => exact False.elim (hne (lexLeRat_antisymm _ _ hxy hyx))
          | false => simp [hyz]
        | false =>
          have hyx : lexLeRat (sig y) (sig x) = true := by
            cases lexLeRat_total (sig x) (sig y) with
            | inl h => rw [h] at hxy; cases hxy
            | inr h => exact h
          simp [hyx, hxz]
      | false =>
        have hxy : lexLeRat (sig x) (sig y) = false := by
          cases h : lexLeRat (sig x) (sig y)
          · rfl
          · have := lexLeRat_trans _ _ _ h hyz; rw [this] at hxz; cases hxz
        simp [insertBySig, hxy, hyz, hxz]
    | false =>
      cases hxz : lexLeRat (sig x) (sig z) with
      | true =>
        have hyx : lexLeRat (sig y) (sig x) = false := by
          cases h : lexLeRat (sig y) (sig x)
          · rfl
          · have := lexLeRat_trans _ _ _ h hxz; rw [this] at hyz; cases hyz
        simp [insertBySig, hyx, hyz, hxz]
      | false =>
        simp [insertBySig, hyz, hxz, ih]

theorem sortBySig_perm_eq_of_nodup {α : Type} (sig : α → List Rat) {l1 l2 : List α}
    (hp : List.Perm l1 l2) (hnd : (l1.map sig).Nodup) :
    sortBySig sig l1 = sortBySig sig l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp [sortBySig, ih hnd.2]
  | swap x y l =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    have hne : sig y ≠ sig x := hnd.1.1
    simp only [sortBySig]
    exact insertBySig_comm_of_ne sig y x (sortBySig sig l) hne
  | trans hp1 _ ih1 ih2 =>
    have hnd2 := (List.Perm.nodup_iff (List.Perm.map sig hp1)).mp hnd
    exact (ih1 hnd).trans (ih2 hnd2)

theorem sortBySig_map_eq {α β : Type} (sigB : β → List Rat) (f : α → β) (xs : List α) :
    sortBySig sigB (xs.map f) = (sortBySig (fun a => sigB (f a)) xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sortBySig, ih]
    generalize sortBySig (fun a => sigB (f a)) xs = s
    induction s with
    | nil => rfl
    | cons y ys ihy =>
      simp only [List.map_cons, insertBySig]
      split
      · rfl
      · simp [ihy]

/-- Meta-Theorem (Order-B Canonical `IN` Equivariance):
    For ANY isomorphic graph pair `FlowGraphIso g1 g2 π` whose entries have distinct topological signatures,
    `canonicalAutoInNodes clex g2` opens `IN` channels in the **EXACT SAME topological order**
    `(canonicalAutoInNodes clex g1).map π`, completely independent of `AddNode` / `AddInstance` / `AddChannel` order! -/
theorem canonicalAutoInNodes_iso_equivariant {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g1 g2 : FlowGraph nM nC nV) (π : Fin nV → Fin nV)
    (hiso : FlowGraphIso g1 g2 π)
    (hdist : ((autoInNodes g1).map (topoSig clex g1 nV)).Nodup) :
    canonicalAutoInNodes clex g2 = (canonicalAutoInNodes clex g1).map π := by
  have hsig : ∀ v, topoSig clex g2 nV (π v) = topoSig clex g1 nV v := topoSig_iso_eq clex g1 g2 π hiso nV
  rcases hiso with ⟨⟨hInj, hSurj⟩, hNodes, _, hInEmpty⟩
  have hperm_fin : List.Perm (List.finRange nV) ((List.finRange nV).map π) := by
    have hnd1 : (List.finRange nV).Nodup := List.nodup_finRange nV
    have hnd_inj : ∀ (xs : List (Fin nV)), xs.Nodup → (xs.map π).Nodup := by
      intro xs; induction xs with
      | nil => intro _; exact List.Pairwise.nil
      | cons a as iha =>
        intro h; rw [List.nodup_cons] at h
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, iha h.2⟩
        intro ⟨b, hb, hab⟩
        exact h.1 (hInj hab ▸ hb)
    have hnd2 : ((List.finRange nV).map π).Nodup := hnd_inj _ hnd1
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
    intro w
    simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
    exact hSurj w
  let pred1 (v : Fin nV) : Bool := (g1.nodes v).conceptId.isNone && (inEdges g1 v).isEmpty
  let pred2 (w : Fin nV) : Bool := (g2.nodes w).conceptId.isNone && (inEdges g2 w).isEmpty
  have hpred : ∀ v, pred2 (π v) = pred1 v := by
    intro v; simp only [pred1, pred2, hNodes v, hInEmpty v]
  have hperm_in : List.Perm (autoInNodes g2) ((autoInNodes g1).map π) := by
    unfold autoInNodes
    have hp := filter_perm_congr pred2 hperm_fin
    have hmf : ∀ (vs : List (Fin nV)), (vs.map π).filter pred2 = (vs.filter pred1).map π := by
      intro vs; induction vs with
      | nil => rfl
      | cons u us ihu =>
        simp only [List.map_cons, List.filter, hpred u]
        cases pred1 u <;> simp [ihu]
    rw [hmf] at hp
    exact hp
  have hnd_map : (((autoInNodes g1).map π).map (topoSig clex g2 nV)).Nodup := by
    rw [List.map_map]
    have hfn : (topoSig clex g2 nV ∘ π) = topoSig clex g1 nV := by funext v; exact hsig v
    rw [hfn]; exact hdist
  have hnd2 : ((autoInNodes g2).map (topoSig clex g2 nV)).Nodup :=
    (List.Perm.nodup_iff (List.Perm.map (topoSig clex g2 nV) hperm_in.symm)).mp hnd_map
  unfold canonicalAutoInNodes
  rw [sortBySig_perm_eq_of_nodup (topoSig clex g2 nV) hperm_in hnd2,
      sortBySig_map_eq (topoSig clex g2 nV) π (autoInNodes g1)]
  have hfn : (fun a => topoSig clex g2 nV (π a)) = topoSig clex g1 nV := by funext v; exact hsig v
  rw [hfn]

/-! ## 2b. B-Pure T2 Transitive Topological Bottleneck Bandwidth (`bwMin` / `bwAdd` / `coreDrainCap` / `coreSupplyCap`) -/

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

def bwScalePos (r : Rat) (b : Bandwidth Rat) : Bandwidth Rat :=
  match b with
  | .infinite => .infinite
  | .finite x => .finite (r * x)

def bwDivPos (r : Rat) (b : Bandwidth Rat) : Bandwidth Rat :=
  match b with
  | .infinite => .infinite
  | .finite x => .finite (x / r)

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

@[inline] def reachRowGet (rows : List (List Bool)) (i j : Nat) : Bool :=
  (rows.getD i []).getD j false

private def reachRowStep {nV : Nat} (rows : List (List Bool)) (k : Fin nV) : List (List Bool) :=
  let rowK := rows.getD k.val []
  if !rowK.any id then rows
  else
    rows.map (fun rowI =>
      if rowI.getD k.val false then List.zipWith (· || ·) rowI rowK else rowI)

/-- Fast row-list Warshall transitive closure (`List (List Bool)` with empty-row skipping,
    100x faster in Lean's kernel than flat `Array.ofFn (n := nV * nV)`). -/
def rule4ReachArr {nV : Nat} (zeroEdges : List (Fin nV × Fin nV × Rat)) : List (List Bool) :=
  let initRows : List (List Bool) :=
    (List.finRange nV).map (fun i =>
      (List.finRange nV).map (fun j =>
        zeroEdges.any (fun q => decide (q.1 = i ∧ q.2.1 = j))))
  (List.finRange nV).foldl reachRowStep initRows

def rule4Reach {nV : Nat} (zeroEdges : List (Fin nV × Fin nV × Rat)) : Fin nV → Fin nV → Bool :=
  let rows := rule4ReachArr zeroEdges
  fun i j => reachRowGet rows i.val j.val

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

/-- Shared Tier 1 basic node domain validator (`threshold ≥ 0`, `leak ≥ 0`).
    Note: `threshold = 0` with `leak > 0` is explicitly permitted and lowers to `.router m`! -/
def validNodeBasic (threshold leak : Rat) : Bool :=
  decide (0 ≤ threshold) && decide (0 ≤ leak)

/-- Shared Tier 1 channel exit-kind compatibility validator:
    concept-bearing source nodes require `some exit`; non-concept nodes require `none`. -/
def validChannelExit (srcHasConcept : Bool) (exit : Option ExitKind) : Bool :=
  if srcHasConcept then exit.isSome else exit.isNone

/-- Shared Tier 1 individual channel weight domain validator (`weight ∈ [0, 1]`). -/
def validChannelWeight (weight : Rat) : Bool :=
  decide (0 ≤ weight) && decide (weight ≤ 1)

/-- Static pattern validator for reusable `FlowGraph` / `Pattern` modules:
    validates all node/concept/param/weight/edge/conversion invariants and Perron–Frobenius Rule 4,
    WITHOUT requiring an auto-`IN` entry (`hasEntry` is checked only when building a runnable `FlowGraph`). -/
def validatePattern {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) : Bool :=
  let nonEmpty := decide (0 < nV)
  let nodesOk := (List.finRange nV).all (fun v =>
    let nd := g.nodes v
    let basic := validNodeBasic nd.threshold nd.leak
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
    let wOk := validChannelWeight e.weight
    let exitOk := validChannelExit (isWorldActionNode g e.fromNode) e.exit
    let routeOk := (clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure).isSome
    validInternalBandwidth e.bandwidth && wOk && exitOk && routeOk)
  nonEmpty && nodesOk && edgesOk && validateRule4ZeroLatencyCycles clex g

/-- Static graph validator for runnable `FlowGraph` (requires `≥ 1` auto-`IN` entry node + `validatePattern`). -/
def validateGraph {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) : Bool :=
  !(autoInNodes g).isEmpty && validatePattern clex g

theorem validateGraph_eq_validatePattern_and_hasEntry {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    validateGraph clex g = (!(autoInNodes g).isEmpty && validatePattern clex g) := rfl

/-! ## 4. Algebraically Pure Core IR (`CoreGraph`) & Deterministic Lowering (`lowerGraph`) -/

/-- Compilation lowers every validated surface `FlowGraph` deterministically into an algebraically
pure 3-variant Core IR (`CoreGraph`), eliminating surface sugar before execution:

1. **`.router (measure)`**: stateless zero-threshold internal router (`Θ = 0`, no concept);
2. **`.lif (measure, threshold, leak)`**: stateful Leaky Integrate-and-Fire accumulator (`Θ > 0, γ ≥ 0`);
3. **`.worldOut (measure, conceptId, params, topoB)`**: zero-threshold external world action node
   carrying clamped parameters and derived topological bandwidth.

Any surface node combining both accumulation ($\Theta > 0$) and a world concept (`conceptId = some c`)
is lowered into two connected Core IR nodes: `.lif →(weight = 1, B = +∞) .worldOut`. -/
@[ogmr_def runtimeCoreIR 20 core_ir_lowering "Three-Variant Core IR and Deterministic Lowering"]
inductive CoreNode (nM nC : Nat) where
  | router   (measure : Fin nM)
  | lif      (measure : Fin nM) (threshold : Rat) (leak : Rat)
  | worldOut (measure : Fin nM) (conceptId : Fin nC) (params : List Rat)
             (topoB : Bandwidth Rat)
  deriving DecidableEq, Repr

def CoreNode.measure {nM nC : Nat} : CoreNode nM nC → Fin nM
  | .router m => m
  | .lif m _ _ => m
  | .worldOut m _ _ _ => m

structure InEntryDef (nM nCV : Nat) where
  targetNode : Fin nCV
  measure    : Fin nM
  topoB      : Bandwidth Rat
  deriving DecidableEq, Repr

structure CoreEdge (nCV : Nat) where
  edgeId    : Nat
  fromNode  : Fin nCV
  toNode    : Fin nCV
  exit      : Option ExitKind := none
  weight    : Rat := 1
  bandwidth : Bandwidth Rat := .infinite
  deriving DecidableEq, Repr

def corePositiveEdgesOf {nCV : Nat} (edges : List (CoreEdge nCV)) :
    List (Fin nCV × Fin nCV × Rat) :=
  edges.filterMap (fun ce =>
    if 0 < ce.weight then some (ce.fromNode, ce.toNode, 1) else none)

def computeCoreReachArr {nCV : Nat} (edges : List (CoreEdge nCV)) : List (List Bool) :=
  rule4ReachArr (corePositiveEdgesOf edges)

def computeCoreTopoRankArr (nCV : Nat) (reachArr : List (List Bool)) : Array Nat :=
  Array.ofFn (n := nCV) (fun v =>
    ((List.finRange nCV).filter (fun u =>
      let rUV := decide (u = v) || reachRowGet reachArr u.val v.val
      let rVU := decide (v = u) || reachRowGet reachArr v.val u.val
      rUV && !rVU)).length)

structure CoreGraph (nM nC nCV : Nat) where
  nodes          : Fin nCV → CoreNode nM nC
  inEntries      : List (InEntryDef nM nCV)
  edges          : List (CoreEdge nCV)
  reachArr       : List (List Bool)
  topoRankArr    : Array Nat
  reachArr_eq    : reachArr = computeCoreReachArr edges
  topoRankArr_eq : topoRankArr = computeCoreTopoRankArr nCV reachArr

def coreOutEdges {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (v : Fin nCV) : List (CoreEdge nCV) :=
  cg.edges.filter (fun e => decide (e.fromNode = v))

def coreExitEdges {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (v : Fin nCV) (ex : ExitKind) :
    List (CoreEdge nCV) :=
  cg.edges.filter (fun e => decide (e.fromNode = v ∧ e.exit = some ex))

private def clampConceptParams {nM nC : Nat} (clex : CompiledLexicon nM nC)
    (c : Fin nC) (vals : List Rat) : List Rat :=
  clampParams (clex.lexicon.concepts c).params vals

/-- `k`-step downstream drain bottleneck across stateless `.router` slots on lowered `CoreEdge`s (`M1-c` & `M1-e`). -/
def coreDrainCap {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) : Nat → Fin nCV → Bandwidth Rat
  | 0, _ => .infinite
  | k + 1, u =>
    let relOut := edges.filter (fun ce =>
      decide (ce.fromNode = u ∧ 0 < ce.weight) &&
      (if isWorldOutSlot u then decide (ce.exit = some .flow) else true))
    relOut.foldl (fun acc ce =>
      let downCap : Bandwidth Rat :=
        if isRouter ce.toNode then
          match clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
          | some rt => bwDivPos rt.rateProd (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k ce.toNode)
          | none => .infinite
        else .infinite
      bwMin acc (bwDivPos ce.weight (bwMin ce.bandwidth downCap))) .infinite

/-- `k`-step upstream supply bottleneck across non-entry stateless `.router` slots (`M1-c` & `M1-e`). -/
def coreSupplyCap {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) : Nat → Fin nCV → Bandwidth Rat
  | 0, _ => .infinite
  | k + 1, u =>
    if !isRouter u || isEntrySlot u then .infinite
    else
      let activeIn := edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))
      if activeIn.isEmpty then .infinite
      else activeIn.foldl (fun acc ce =>
        let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges k ce.fromNode))
        let converted :=
          match clex.routes (slotMeasure ce.fromNode) (slotMeasure u) with
          | some rt => bwScalePos rt.rateProd srcShare
          | none => .infinite
        bwAdd acc converted) (.finite 0)

/-- Lowered `.worldOut` topological bottleneck: combines transitive `.router` upstream supply
    with transitive `.router` outgoing `FLOW` drain capacity (so 1-node `Node(Θ>0, c)` and 2-node
    `Lif(Θ>0) ->(B=∞) WorldOut(c)` agree identically!). -/
def coreWorldOutTopoB {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) (w : Fin nCV) : Bandwidth Rat :=
  let sup := coreSupplyCap clex slotMeasure isRouter isEntrySlot edges nCV
  let activeIn := edges.filter (fun ce => decide (ce.toNode = w ∧ 0 < ce.weight))
  let inCap : Bandwidth Rat :=
    if activeIn.isEmpty then .infinite
    else activeIn.foldl (fun acc ce =>
      let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (sup ce.fromNode))
      let converted :=
        match clex.routes (slotMeasure ce.fromNode) (slotMeasure w) with
        | some rt => bwScalePos rt.rateProd srcShare
        | none => .infinite
      bwAdd acc converted) (.finite 0)
  let flowCap := coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges nCV w
  bwMin inCap flowCap

def lowerGraph {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    CoreGraph nM nC (2 * nV) :=
  let isSplit (v : Fin nV) : Bool := isWorldActionNode g v && decide ((g.nodes v).threshold > 0)
  let entrySlot (v : Fin nV) : Fin (2 * nV) := ⟨v.val, by omega⟩
  let outSlot (v : Fin nV) : Fin (2 * nV) :=
    if isSplit v then ⟨nV + v.val, by omega⟩ else ⟨v.val, by omega⟩
  let slotMeasure (idx : Fin (2 * nV)) : Fin nM :=
    if hlo : idx.val < nV then (g.nodes ⟨idx.val, hlo⟩).measure
    else (g.nodes ⟨idx.val - nV, by omega⟩).measure
  let isRouterSlot (idx : Fin (2 * nV)) : Bool :=
    if hlo : idx.val < nV then
      let nd := g.nodes ⟨idx.val, hlo⟩
      nd.conceptId.isNone && !decide (nd.threshold > 0)
    else
      let nd := g.nodes ⟨idx.val - nV, by omega⟩
      !(nd.conceptId.isSome && decide (nd.threshold > 0))
  let isWorldOutSlot (idx : Fin (2 * nV)) : Bool :=
    if hlo : idx.val < nV then
      let nd := g.nodes ⟨idx.val, hlo⟩
      nd.conceptId.isSome && !decide (nd.threshold > 0)
    else
      let nd := g.nodes ⟨idx.val - nV, by omega⟩
      nd.conceptId.isSome && decide (nd.threshold > 0)
  let canonIn := canonicalAutoInNodes clex g
  let isEntrySlot (idx : Fin (2 * nV)) : Bool :=
    if hlo : idx.val < nV then canonIn.contains ⟨idx.val, hlo⟩ else false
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
  let calcOutTopo (w : Fin (2 * nV)) : Bandwidth Rat :=
    coreWorldOutTopoB clex slotMeasure isRouterSlot isWorldOutSlot isEntrySlot allEdges w
  let calcInTopo (u : Fin (2 * nV)) : Bandwidth Rat :=
    coreDrainCap clex slotMeasure isRouterSlot isWorldOutSlot allEdges (2 * nV) u
  let coreNodes : Fin (2 * nV) → CoreNode nM nC := fun idx =>
    if hlo : idx.val < nV then
      let v : Fin nV := ⟨idx.val, hlo⟩
      let nd := g.nodes v
      match nd.conceptId with
      | some c =>
        if nd.threshold > 0 then .lif nd.measure nd.threshold nd.leak
        else .worldOut nd.measure c (clampConceptParams clex c nd.params) (calcOutTopo idx)
      | none =>
        if nd.threshold > 0 then .lif nd.measure nd.threshold nd.leak
        else .router nd.measure
    else
      let v : Fin nV := ⟨idx.val - nV, by omega⟩
      let nd := g.nodes v
      match nd.conceptId with
      | some c =>
        if nd.threshold > 0 then
          .worldOut nd.measure c (clampConceptParams clex c nd.params) (calcOutTopo idx)
        else .router nd.measure
      | none => .router nd.measure
  let inEntries : List (InEntryDef nM (2 * nV)) :=
    canonIn.map (fun v =>
      { targetNode := entrySlot v
      , measure := (g.nodes v).measure
      , topoB := calcInTopo (entrySlot v) })
  let reachArr := computeCoreReachArr allEdges
  let topoRankArr := computeCoreTopoRankArr (2 * nV) reachArr
  { nodes := coreNodes, inEntries := inEntries, edges := allEdges
  , reachArr := reachArr, topoRankArr := topoRankArr
  , reachArr_eq := rfl, topoRankArr_eq := rfl }

/-- Core derives a read-only, transitive, unit-consistent topological bottleneck bandwidth
`topologyBandwidth` $\in (0, +\infty]$ across stateless routers and presents it as a hint to
`openChannel` (the Adapter retains full authority to return any effective bandwidth
$B_{\text{eff}} \in [0, +\infty]$):

- **Entry `IN` node**: $\min$ over active outgoing edges of $B_e / w_e$ (recursively traversing
  stateless routers and scaling across measure conversions via the canonical APSP rate $R^*$).
- **Action `OUT` node**: $\min(\text{transitive supply cap}, \text{transitive FLOW drain cap})$,
  where supply sums incoming active edge capacities converted into the node's own measure units
  $\sum B_e \cdot R^*(m_u \to m_v)$ (with $+\infty$ when unthrottled). -/
@[ogmr_def runtimeCoreIR 30 core_topo_bw "Transitive Unit-Consistent Topological Bandwidth"]
def topoInBandwidth {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) (v : Fin nV) :
    Bandwidth Rat :=
  let cg := lowerGraph clex g
  match cg.inEntries.find? (fun p => decide (p.targetNode.val = v.val)) with
  | some p => p.topoB
  | none => .infinite

/-- Surface helper inspecting `lowerGraph`'s transitive `topoOutBandwidth` for action node `v`. -/
def topoOutBandwidth {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) (v : Fin nV) :
    Bandwidth Rat :=
  let cg := lowerGraph clex g
  let isSplit : Bool := isWorldActionNode g v && decide ((g.nodes v).threshold > 0)
  let outIdx : Fin (2 * nV) := if isSplit then ⟨nV + v.val, by omega⟩ else ⟨v.val, by omega⟩
  match cg.nodes outIdx with
  | .worldOut _ _ _ tb => tb
  | _ => .infinite

/-! ## 5. Formal Lowering Structural Preservation Theorem (`lowerGraph_preserves_valid`) -/

def CoreGraphValid {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) : Prop :=
  (∀ v : Fin nCV, match cg.nodes v with
    | .router _ => True
    | .lif _ theta gamma => (0 : Rat) < theta ∧ (0 : Rat) ≤ gamma
    | .worldOut _ _ _ topoB => validInternalBandwidth topoB = true) ∧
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

private theorem bwScalePos_valid {r : Rat} {b : Bandwidth Rat}
    (hr : (0 : Rat) < r) (hb : validInternalBandwidth b = true) :
    validInternalBandwidth (bwScalePos r b) = true := by
  cases b with
  | infinite => rfl
  | finite x =>
    simp only [bwScalePos, validInternalBandwidth, decide_eq_true_eq] at hb ⊢
    have hmul := OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt hr, Rat.ne_of_lt hr⟩ ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩
    exact rat_lt_of_le_ne hmul.1 hmul.2

private theorem bwDivPos_valid {r : Rat} {b : Bandwidth Rat}
    (hr : (0 : Rat) < r) (hb : validInternalBandwidth b = true) :
    validInternalBandwidth (bwDivPos r b) = true := by
  cases b with
  | infinite => rfl
  | finite x =>
    simp only [bwDivPos, validInternalBandwidth, decide_eq_true_eq] at hb ⊢
    have hdiv := OGMR.div_pos (α := Rat) ⟨Rat.le_of_lt hb, Rat.ne_of_lt hb⟩ ⟨Rat.le_of_lt hr, Rat.ne_of_lt hr⟩
    exact rat_lt_of_le_ne hdiv.1 hdiv.2

private theorem coreDrainCap_valid {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) :
    ∀ (k : Nat) (u : Fin nCV),
      validInternalBandwidth (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k u) = true := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro u; unfold coreDrainCap
    have hfold : ∀ (es : List (CoreEdge nCV)) (acc : Bandwidth Rat),
        (∀ ce ∈ es, ce ∈ edges ∧ (0 : Rat) < ce.weight) →
        validInternalBandwidth acc = true →
        validInternalBandwidth (es.foldl (fun a ce =>
          let downCap : Bandwidth Rat :=
            if isRouter ce.toNode then
              match clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
              | some rt => bwDivPos rt.rateProd (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k ce.toNode)
              | none => .infinite
            else .infinite
          bwMin a (bwDivPos ce.weight (bwMin ce.bandwidth downCap))) acc) = true := by
      intro es; induction es with
      | nil => intro acc _ hacc; exact hacc
      | cons ce es ihe =>
        intro acc hes hacc; simp only [List.foldl_cons]
        apply ihe _ (fun x hx => hes x (List.Mem.tail _ hx))
        have hce := hes ce (List.Mem.head _)
        apply bwMin_valid hacc
        apply bwDivPos_valid hce.2
        apply bwMin_valid (hEdges ce hce.1)
        split
        · cases hrt : clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
          | none => rfl
          | some rt => exact bwDivPos_valid (clex.route_rateProd_pos _ _ rt hrt) (ih ce.toNode)
        · rfl
    apply hfold _ .infinite _ rfl
    intro ce hmem
    rw [List.mem_filter] at hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact ⟨hmem.1, hmem.2.1.2⟩

private theorem foldl_bwAdd_core_pos {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (sup : Fin nCV → Bandwidth Rat) (hSup : ∀ x, validInternalBandwidth (sup x) = true)
    (w : Fin nCV) (e0 : CoreEdge nCV) (es : List (CoreEdge nCV))
    (h0 : validInternalBandwidth e0.bandwidth = true ∧ (0 : Rat) < e0.weight)
    (hes : ∀ ce ∈ es, validInternalBandwidth ce.bandwidth = true ∧ (0 : Rat) < ce.weight) :
    validInternalBandwidth ((e0 :: es).foldl (fun acc ce =>
      let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (sup ce.fromNode))
      let converted :=
        match clex.routes (slotMeasure ce.fromNode) (slotMeasure w) with
        | some rt => bwScalePos rt.rateProd srcShare
        | none => .infinite
      bwAdd acc converted) (.finite 0)) = true := by
  have hterm : ∀ (ce : CoreEdge nCV),
      validInternalBandwidth ce.bandwidth = true ∧ (0 : Rat) < ce.weight →
      validInternalBandwidth (
        match clex.routes (slotMeasure ce.fromNode) (slotMeasure w) with
        | some rt => bwScalePos rt.rateProd (bwMin ce.bandwidth (bwScalePos ce.weight (sup ce.fromNode)))
        | none => .infinite) = true := by
    intro ce hce
    have hsh : validInternalBandwidth (bwMin ce.bandwidth (bwScalePos ce.weight (sup ce.fromNode))) = true :=
      bwMin_valid hce.1 (bwScalePos_valid hce.2 (hSup ce.fromNode))
    cases hrt : clex.routes (slotMeasure ce.fromNode) (slotMeasure w) with
    | none => rfl
    | some rt => exact bwScalePos_valid (clex.route_rateProd_pos _ _ rt hrt) hsh
  have hfirst : validInternalBandwidth (bwAdd (.finite 0) _) = true :=
    bwAdd_pos (Rat.le_refl) (hterm e0 h0)
  have hstep : ∀ (xs : List (CoreEdge nCV)) (acc : Bandwidth Rat),
      validInternalBandwidth acc = true →
      (∀ ce ∈ xs, validInternalBandwidth ce.bandwidth = true ∧ (0 : Rat) < ce.weight) →
      validInternalBandwidth (xs.foldl (fun a ce =>
        let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (sup ce.fromNode))
        let converted :=
          match clex.routes (slotMeasure ce.fromNode) (slotMeasure w) with
          | some rt => bwScalePos rt.rateProd srcShare
          | none => .infinite
        bwAdd a converted) acc) = true := by
    intro xs; induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hxs; simp only [List.foldl_cons]
      apply ih
      · apply bwAdd_pos _ (hterm x (hxs x (List.Mem.head _)))
        cases acc with
        | infinite => trivial
        | finite v =>
          simp only [validInternalBandwidth, decide_eq_true_eq] at hacc
          exact Rat.le_of_lt hacc
      · intro y hy; exact hxs y (List.Mem.tail _ hy)
  simp only [List.foldl_cons]
  exact hstep es _ hfirst hes

private theorem coreSupplyCap_valid {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) :
    ∀ (k : Nat) (u : Fin nCV),
      validInternalBandwidth (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges k u) = true := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro u; unfold coreSupplyCap
    split
    · rfl
    · cases hin : edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight)) with
      | nil => rfl
      | cons e0 es =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hmem : ∀ ce ∈ e0 :: es, validInternalBandwidth ce.bandwidth = true ∧ (0 : Rat) < ce.weight := by
          intro ce hce
          have h1 : ce ∈ edges.filter (fun x => decide (x.toNode = u ∧ 0 < x.weight)) := by rw [hin]; exact hce
          rw [List.mem_filter] at h1
          simp only [decide_eq_true_eq] at h1
          exact ⟨hEdges ce h1.1, h1.2.2⟩
        exact foldl_bwAdd_core_pos clex slotMeasure _ ih u e0 es
          (hmem e0 (List.Mem.head _)) (fun ce hce => hmem ce (List.Mem.tail _ hce))

private theorem coreWorldOutTopoB_valid {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) (w : Fin nCV) :
    validInternalBandwidth (coreWorldOutTopoB clex slotMeasure isRouter isWorldOutSlot isEntrySlot edges w) = true := by
  unfold coreWorldOutTopoB
  apply bwMin_valid
  · cases hin : edges.filter (fun ce => decide (ce.toNode = w ∧ 0 < ce.weight)) with
    | nil => rfl
    | cons e0 es =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hmem : ∀ ce ∈ e0 :: es, validInternalBandwidth ce.bandwidth = true ∧ (0 : Rat) < ce.weight := by
        intro ce hce
        have h1 : ce ∈ edges.filter (fun x => decide (x.toNode = w ∧ 0 < x.weight)) := by rw [hin]; exact hce
        rw [List.mem_filter] at h1
        simp only [decide_eq_true_eq] at h1
        exact ⟨hEdges ce h1.1, h1.2.2⟩
      exact foldl_bwAdd_core_pos clex slotMeasure _
        (coreSupplyCap_valid clex slotMeasure isRouter isEntrySlot edges hEdges nCV) w e0 es
        (hmem e0 (List.Mem.head _)) (fun ce hce => hmem ce (List.Mem.tail _ hce))
  · exact coreDrainCap_valid clex slotMeasure isRouter isWorldOutSlot edges hEdges nCV w

theorem lowerGraph_preserves_valid {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateGraph clex g = true) :
    CoreGraphValid (lowerGraph clex g) := by
  unfold validateGraph validatePattern at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨hHasEntry, ⟨⟨⟨_, hNodes⟩, hEdges⟩, _⟩⟩
  have hNodeOk : ∀ v : Fin nV, (0 : Rat) ≤ (g.nodes v).threshold ∧ (0 : Rat) ≤ (g.nodes v).leak := by
    intro v
    have h := List.all_eq_true.mp hNodes v (List.mem_finRange v)
    simp only [validNodeBasic, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  have hEdgeOk : ∀ e ∈ g.edges, validInternalBandwidth e.bandwidth = true ∧ (0 : Rat) ≤ e.weight := by
    intro e he
    have h := List.all_eq_true.mp hEdges e he
    simp only [validChannelWeight, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2.1⟩
  have hAllEdgesOk : ∀ ce ∈ (lowerGraph clex g).edges,
      (0 : Rat) ≤ ce.weight ∧ validInternalBandwidth ce.bandwidth = true := by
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
  have hAllEdgesBw : ∀ ce ∈ (lowerGraph clex g).edges, validInternalBandwidth ce.bandwidth = true :=
    fun ce h => (hAllEdgesOk ce h).2
  refine ⟨?_, ?_, ?_, hAllEdgesOk⟩
  · -- Core nodes validity
    intro idx
    unfold lowerGraph at hAllEdgesBw ⊢
    dsimp only at hAllEdgesBw ⊢
    by_cases hlo : idx.val < nV
    · simp only [hlo, ↓reduceDIte]
      cases hc : (g.nodes ⟨idx.val, hlo⟩).conceptId with
      | some c =>
        by_cases hth : (g.nodes ⟨idx.val, hlo⟩).threshold > 0
        · simp only [hth, ↓reduceIte]; exact ⟨trivial, (hNodeOk ⟨idx.val, hlo⟩).2⟩
        · simp only [hth, ↓reduceIte]
          exact coreWorldOutTopoB_valid clex _ _ _ _ _ hAllEdgesBw idx
      | none =>
        by_cases hth : (g.nodes ⟨idx.val, hlo⟩).threshold > 0
        · simp only [hth, ↓reduceIte]; exact ⟨trivial, (hNodeOk ⟨idx.val, hlo⟩).2⟩
        · simp only [hth, ↓reduceIte]
    · simp only [hlo, ↓reduceDIte]
      have hsub : idx.val - nV < nV := by omega
      cases hc : (g.nodes ⟨idx.val - nV, hsub⟩).conceptId with
      | some c =>
        by_cases hth : (g.nodes ⟨idx.val - nV, hsub⟩).threshold > 0
        · simp only [hth, ↓reduceIte]
          exact coreWorldOutTopoB_valid clex _ _ _ _ _ hAllEdgesBw idx
        · simp only [hth, ↓reduceIte]
      | none => trivial
  · -- At least 1 auto-IN entry exists (preserved under Order-B canonical sort!)
    unfold lowerGraph
    dsimp only
    rw [List.isEmpty_map, canonicalAutoInNodes, sortBySig_isEmpty]
    cases h : (autoInNodes g).isEmpty
    · rfl
    · simp [h] at hHasEntry
  · -- All InEntryDef topoB valid (> 0 or ∞)
    unfold lowerGraph at hAllEdgesBw ⊢
    dsimp only at hAllEdgesBw ⊢
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨v, _, rfl⟩
    exact coreDrainCap_valid clex _ _ _ _ hAllEdgesBw (2 * nV) _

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
    | .worldOut m c params _ =>
      (match (clex.lexicon.concepts c).measure with | some cm => m = cm | none => True) ∧
      params.length = (clex.lexicon.concepts c).params.length ∧
      ∀ pr ∈ params.zip (clex.lexicon.concepts c).params, pr.2.contains pr.1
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
    (hvalid : ∀ r ∈ ranges, r.valid = true)
    (hlen : vals.length = ranges.length) :
    (clampParams ranges vals).length = ranges.length ∧
    ∀ pr ∈ (clampParams ranges vals).zip ranges, pr.2.contains pr.1 := by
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
      have hr : r.valid = true := hvalid r (List.Mem.head _)
      have hrs : ∀ r' ∈ rs, r'.valid = true := fun r' hm => hvalid r' (List.Mem.tail _ hm)
      have hih := ih vs hrs hlen
      simp only [clampParams, List.length_cons, hih.1, true_and, List.zip_cons_cons, List.mem_cons]
      intro pr hpr
      cases hpr with
      | inl heq =>
        rw [heq]; dsimp only
        exact ParamRange.clamp_contains r v hr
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

/-- Static graph validation guarantees that every lowered `CoreGraph` is well-typed and structurally
valid before any Run can be created:

1. Every internal edge has strictly positive bandwidth $B \in (0, +\infty]$, non-negative weight,
   and an APSP-reachable measure conversion route between its endpoint measures;
2. Every node's outgoing weight sum is sub-Markovian ($\le 1$, per exit kind on world-out nodes);
3. Every world-out node agrees with its concept's bound measure (if any) and carries exact-arity
   parameters clamped inside the Lexicon's `[lo, hi]` parameter ranges;
4. Every runnable graph has at least one automatic `IN` entry and strictly unique internal `edgeId`s. -/
@[ogmr_prop core_ir_lowering 10 "Well-Typed Lowering, Unique Edge IDs, and Sub-Markovian Weights"]
theorem lowerGraph_wellTyped {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateGraph clex g = true) :
    CoreGraphWellTyped clex (lowerGraph clex g) := by
  have hcgValid := lowerGraph_preserves_valid clex g hv
  have hvl := clex.valid
  unfold validateLexicon at hvl
  simp only [Bool.and_eq_true] at hvl
  have hconv : validateConversions clex.lexicon.converts = true := hvl.1.2
  have hparams : ∀ (c : Fin nC) (r : ParamRange), r ∈ (clex.lexicon.concepts c).params → r.valid = true := by
    intro c r hr
    have hc := List.all_eq_true.mp hvl.2 c (List.mem_finRange c)
    exact List.all_eq_true.mp hc r hr
  unfold validateGraph validatePattern at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨_, ⟨⟨⟨_, hNodes⟩, hEdges⟩, _⟩⟩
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
          | true => simp [validChannelExit, hwa] at hex; exact hex
          | false =>
            simp [validChannelExit, hwa] at hex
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

theorem zeroWalkLen_append {nM nC nV : Nat} {clex : CompiledLexicon nM nC} {g : FlowGraph nM nC nV}
    {u m v : Fin nV} (w1 : ZeroWalk clex g u m) (w2 : ZeroWalk clex g m v) :
    zeroWalkLen (zeroWalkAppend w1 w2) = zeroWalkLen w1 + zeroWalkLen w2 := by
  induction w1 with
  | nil _ => simp [zeroWalkAppend, zeroWalkLen]
  | cons _ _ _ _ _ _ _ _ ih => simp [zeroWalkAppend, zeroWalkLen, ih]; omega

/-! ### Generic Row-List Warshall Completeness (`DirWalk` & `rule4Reach_iff_walk`) -/

/-- Non-empty directed walk over an arbitrary edge list `es : List (Fin nV × Fin nV × Rat)`. -/
inductive DirWalk {nV : Nat} (es : List (Fin nV × Fin nV × Rat)) : Fin nV → Fin nV → Type where
  | single {u v : Fin nV} (w : Rat) (h : (u, v, w) ∈ es) : DirWalk es u v
  | cons   {u m v : Fin nV} (w : Rat) (h : (u, m, w) ∈ es) (rest : DirWalk es m v) : DirWalk es u v

def dirWalkLen {nV : Nat} {es : List (Fin nV × Fin nV × Rat)} : {u v : Fin nV} → DirWalk es u v → Nat
  | _, _, .single _ _ => 1
  | _, _, .cons _ _ rest => 1 + dirWalkLen rest

def dirWalkInter {nV : Nat} {es : List (Fin nV × Fin nV × Rat)} : {u v : Fin nV} → DirWalk es u v → List (Fin nV)
  | _, _, .single _ _ => []
  | _, _, .cons (m := m) _ _ rest => m :: dirWalkInter rest

def dirWalkAppend {nV : Nat} {es : List (Fin nV × Fin nV × Rat)} {u m v : Fin nV} :
    DirWalk es u m → DirWalk es m v → DirWalk es u v
  | .single wt h, w2 => .cons wt h w2
  | .cons wt h rest, w2 => .cons wt h (dirWalkAppend rest w2)

private theorem splitFirstDirInter {nV : Nat} {es : List (Fin nV × Fin nV × Rat)}
    {u v : Fin nV} (w : DirWalk es u v) (k : Fin nV) (hk : k ∈ dirWalkInter w) :
    ∃ (w1 : DirWalk es u k) (w2 : DirWalk es k v),
      k ∉ dirWalkInter w1 ∧
      (∀ x ∈ dirWalkInter w1, x ∈ dirWalkInter w) ∧
      (∀ x ∈ dirWalkInter w2, x ∈ dirWalkInter w) := by
  induction w with
  | single _ _ => cases hk
  | @cons a m b wt h rest ih =>
    simp only [dirWalkInter, List.mem_cons] at hk
    by_cases hmk : m = k
    · subst hmk
      exact ⟨.single wt h, rest, (fun h0 => by cases h0), (fun _ h0 => by cases h0),
             fun x hx => List.Mem.tail _ hx⟩
    · have hk' : k ∈ dirWalkInter rest := hk.resolve_left (fun h => hmk h.symm)
      rcases ih hk' with ⟨w1, w2, hnot1, hsub1, hsub2⟩
      refine ⟨.cons wt h w1, w2, ?_, ?_, ?_⟩
      · simp only [dirWalkInter, List.mem_cons, not_or]
        exact ⟨fun h => hmk h.symm, hnot1⟩
      · intro x hx
        simp only [dirWalkInter, List.mem_cons] at hx ⊢
        cases hx with
        | inl hxm => exact Or.inl hxm
        | inr hxr => exact Or.inr (hsub1 x hxr)
      · intro x hx
        exact List.Mem.tail _ (hsub2 x hx)

private theorem eraseDirStartCycles {nV : Nat} {es : List (Fin nV × Fin nV × Rat)}
    (bound : Nat) : ∀ {u v : Fin nV} (w : DirWalk es u v), dirWalkLen w ≤ bound →
      ∃ tail : DirWalk es u v,
        u ∉ dirWalkInter tail ∧ (∀ x ∈ dirWalkInter tail, x ∈ dirWalkInter w) := by
  induction bound with
  | zero =>
    intro u v w hle
    cases w <;> simp [dirWalkLen] at hle
  | succ b ih =>
    intro u v w hle
    by_cases hu : u ∈ dirWalkInter w
    · cases w with
      | single _ _ => cases hu
      | cons wt h rest =>
        rename_i m
        simp only [dirWalkInter, List.mem_cons] at hu
        by_cases hma : m = u
        · subst hma
          have hlen : dirWalkLen rest ≤ b := by simp [dirWalkLen] at hle; omega
          rcases ih rest hlen with ⟨tail, hnot, hsub⟩
          exact ⟨tail, hnot, fun x hx => List.Mem.tail _ (hsub x hx)⟩
        · have ha' : u ∈ dirWalkInter rest := hu.resolve_left (fun he => hma he.symm)
          have hlen_w2 : ∀ {p q : Fin nV} (ww : DirWalk es p q) (k : Fin nV) (hk : k ∈ dirWalkInter ww),
              ∃ w2' : DirWalk es k q, dirWalkLen w2' < dirWalkLen ww ∧
                ∀ x ∈ dirWalkInter w2', x ∈ dirWalkInter ww := by
            intro p q ww; induction ww with
            | single _ _ => intro _ hk; cases hk
            | @cons p0 m0 q0 wt0 h0 rest0 ih0 =>
              intro k hk; simp only [dirWalkInter, List.mem_cons] at hk
              by_cases hm0 : m0 = k
              · subst hm0; exact ⟨rest0, by simp [dirWalkLen], fun x hx => List.Mem.tail _ hx⟩
              · rcases ih0 k (hk.resolve_left (fun he => hm0 he.symm)) with ⟨w2', hlt', hsub'⟩
                exact ⟨w2', by simp only [dirWalkLen]; omega, fun x hx => List.Mem.tail _ (hsub' x hx)⟩
          rcases hlen_w2 rest u ha' with ⟨w2', hlt', hsub2'⟩
          have hle' : dirWalkLen w2' ≤ b := by simp [dirWalkLen] at hle; omega
          rcases ih w2' hle' with ⟨tail, hnot, hsubt⟩
          exact ⟨tail, hnot, fun x hx => List.Mem.tail _ (hsub2' x (hsubt x hx))⟩
    · exact ⟨w, hu, fun _ h => h⟩

private def RowsShape (nV : Nat) (rows : List (List Bool)) : Prop :=
  rows.length = nV ∧ ∀ r ∈ rows, r.length = nV

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) (d : α) :
    xs.getD i d = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem list_getD_map {α β : Type} (f : α → β) (xs : List α) (i : Nat)
    (h : i < xs.length) (d1 : α) (d2 : β) :
    (xs.map f).getD i d2 = f (xs.getD i d1) := by
  rw [list_getD_eq_getElem _ i (by rw [List.length_map]; exact h), List.getElem_map,
      list_getD_eq_getElem _ i h]

private theorem list_getD_zipWith {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β)
    (i : Nat) (hx : i < xs.length) (hy : i < ys.length) (da : α) (db : β) (dc : γ) :
    (List.zipWith f xs ys).getD i dc = f (xs.getD i da) (ys.getD i db) := by
  rw [list_getD_eq_getElem _ i (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
      list_getD_eq_getElem _ i hx, list_getD_eq_getElem _ i hy]

private theorem list_any_id_false_getD (row : List Bool) (h : (!row.any id) = true)
    (j : Nat) (hj : j < row.length) : row.getD j false = false := by
  have hf : row.any id = false := by cases h0 : row.any id <;> simp [h0] at h ⊢
  rw [list_getD_eq_getElem _ j hj]
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hf row[j] (List.getElem_mem hj))

private theorem reachRowStep_spec {nV : Nat} (rows : List (List Bool)) (k : Fin nV)
    (hsh : RowsShape nV rows) :
    RowsShape nV (reachRowStep rows k) ∧
    ∀ i j : Fin nV,
      reachRowGet (reachRowStep rows k) i.val j.val =
        (reachRowGet rows i.val j.val || (reachRowGet rows i.val k.val && reachRowGet rows k.val j.val)) := by
  have hk_lt : k.val < rows.length := hsh.1 ▸ k.isLt
  have hrowK_mem : rows.getD k.val [] ∈ rows := by
    rw [list_getD_eq_getElem _ k.val hk_lt]; exact List.getElem_mem hk_lt
  have hrowK_len : (rows.getD k.val []).length = nV := hsh.2 _ hrowK_mem
  unfold reachRowStep
  dsimp only
  by_cases hskip : (!(rows.getD k.val []).any id) = true
  · simp only [hskip, ↓reduceIte]
    refine ⟨hsh, fun i j => ?_⟩
    have hkj : reachRowGet rows k.val j.val = false := by
      unfold reachRowGet
      exact list_any_id_false_getD _ hskip j.val (by rw [hrowK_len]; exact j.isLt)
    simp [hkj]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨by rw [List.length_map, hsh.1], ?_⟩, fun i j => ?_⟩
    · intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨rowI, hmemI, rfl⟩
      have hlenI := hsh.2 rowI hmemI
      split
      · rw [List.length_zipWith, hlenI, hrowK_len]; omega
      · exact hlenI
    · have hi_lt : i.val < rows.length := hsh.1 ▸ i.isLt
      have hrowI_mem : rows.getD i.val [] ∈ rows := by
        rw [list_getD_eq_getElem _ i.val hi_lt]; exact List.getElem_mem hi_lt
      have hrowI_len : (rows.getD i.val []).length = nV := hsh.2 _ hrowI_mem
      unfold reachRowGet
      rw [list_getD_map _ rows i.val hi_lt [] []]
      cases hik : (rows.getD i.val []).getD k.val false with
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        exact list_getD_zipWith (· || ·) (rows.getD i.val []) (rows.getD k.val []) j.val
          (by rw [hrowI_len]; exact j.isLt) (by rw [hrowK_len]; exact j.isLt) false false false
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.or_false]

/-- Exact row-list Warshall reachability theorem on ANY edge list `es : List (Fin nV × Fin nV × Rat)`:
    `rule4Reach es u v = true ↔ Nonempty (DirWalk es u v)`. -/
theorem rule4Reach_iff_walk {nV : Nat} (es : List (Fin nV × Fin nV × Rat)) (u v : Fin nV) :
    rule4Reach es u v = true ↔ Nonempty (DirWalk es u v) := by
  let initRows : List (List Bool) :=
    (List.finRange nV).map (fun i =>
      (List.finRange nV).map (fun j =>
        es.any (fun q => decide (q.1 = i ∧ q.2.1 = j))))
  let reachInv (allowed : List (Fin nV)) (rows : List (List Bool)) : Prop :=
    RowsShape nV rows ∧
    (∀ i j : Fin nV, reachRowGet rows i.val j.val = true → Nonempty (DirWalk es i j)) ∧
    (∀ (i j : Fin nV) (w : DirWalk es i j),
      (∀ m ∈ dirWalkInter w, m ∈ allowed) → reachRowGet rows i.val j.val = true)
  have hInitGet : ∀ i j : Fin nV,
      reachRowGet initRows i.val j.val = es.any (fun q => decide (q.1 = i ∧ q.2.1 = j)) := by
    intro i j
    unfold reachRowGet initRows
    have hi : i.val < (List.finRange nV).length := by rw [List.length_finRange]; exact i.isLt
    have hj : j.val < (List.finRange nV).length := by rw [List.length_finRange]; exact j.isLt
    rw [list_getD_map _ (List.finRange nV) i.val hi i []]
    rw [list_getD_eq_getElem (List.finRange nV) i.val hi i, List.getElem_finRange]
    rw [list_getD_map _ (List.finRange nV) j.val hj j false]
    rw [list_getD_eq_getElem (List.finRange nV) j.val hj j, List.getElem_finRange]
    simp only [Fin.cast_mk, Fin.eta]
  have hInit : reachInv [] initRows := by
    refine ⟨⟨by simp [initRows], ?_⟩, ?_, ?_⟩
    · intro r hr
      simp only [initRows, List.mem_map] at hr
      rcases hr with ⟨_, _, rfl⟩
      simp
    · intro i j hij
      rw [hInitGet i j, List.any_eq_true] at hij
      rcases hij with ⟨⟨u0, v0, wt⟩, hmem, huv⟩
      simp only [decide_eq_true_eq] at huv
      rcases huv with ⟨rfl, rfl⟩
      exact ⟨.single wt hmem⟩
    · intro i j w hw0
      rw [hInitGet i j]
      cases w with
      | single wt hmem =>
        rw [List.any_eq_true]
        exact ⟨(i, j, wt), hmem, by simp⟩
      | cons _ _ _ =>
        exact False.elim (by cases hw0 _ (List.Mem.head _))
  have hStep : ∀ (k : Fin nV) (allowed : List (Fin nV)) (rows : List (List Bool)),
      reachInv allowed rows → reachInv (k :: allowed) (reachRowStep rows k) := by
    intro k allowed rows hinv
    have hsp := reachRowStep_spec rows k hinv.1
    refine ⟨hsp.1, ?_, ?_⟩
    · intro i j hij
      rw [hsp.2 i j, Bool.or_eq_true, Bool.and_eq_true] at hij
      cases hij with
      | inl h1 => exact hinv.2.1 i j h1
      | inr h2 =>
        rcases hinv.2.1 i k h2.1 with ⟨w1⟩
        rcases hinv.2.1 k j h2.2 with ⟨w2⟩
        exact ⟨dirWalkAppend w1 w2⟩
    · intro i j w hw
      rw [hsp.2 i j]
      by_cases hk : k ∈ dirWalkInter w
      · rcases splitFirstDirInter w k hk with ⟨w1, w2, hnot1, hsub1, hsub2⟩
        rcases eraseDirStartCycles (dirWalkLen w2) w2 (Nat.le_refl _) with ⟨tail, hnot2, hsubt⟩
        apply Bool.or_eq_true_iff.mpr; right
        apply Bool.and_eq_true_iff.mpr
        refine ⟨hinv.2.2 i k w1 ?_, hinv.2.2 k j tail ?_⟩
        · intro m hm
          have hmk : m ≠ k := fun heq => hnot1 (heq ▸ hm)
          exact (List.mem_cons.mp (hw m (hsub1 m hm))).resolve_left hmk
        · intro m hm
          have hmk : m ≠ k := fun heq => hnot2 (heq ▸ hm)
          exact (List.mem_cons.mp (hw m (hsub2 m (hsubt m hm)))).resolve_left hmk
      · apply Bool.or_eq_true_iff.mpr; left
        apply hinv.2.2 i j w
        intro m hm
        have hmk : m ≠ k := fun heq => hk (heq ▸ hm)
        exact (List.mem_cons.mp (hw m hm)).resolve_left hmk
  have hFold : ∀ (ks : List (Fin nV)) (allowed : List (Fin nV)) (rows : List (List Bool)),
      reachInv allowed rows → reachInv (ks.reverse ++ allowed) (ks.foldl reachRowStep rows) := by
    intro ks; induction ks with
    | nil => intro allowed rows h; simpa using h
    | cons k ks ih =>
      intro allowed rows h
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (k :: allowed) (reachRowStep rows k) (hStep k allowed rows h)
  have hFinal : reachInv (List.finRange nV).reverse (rule4ReachArr es) := by
    simpa [rule4ReachArr, initRows] using hFold (List.finRange nV) [] initRows hInit
  constructor
  · exact hFinal.2.1 u v
  · rintro ⟨w⟩
    exact hFinal.2.2 u v w (fun m _ => List.mem_reverse.mpr (List.mem_finRange m))

theorem rule4Reach_of_mem {nV : Nat} {es : List (Fin nV × Fin nV × Rat)} {u v : Fin nV} {w : Rat}
    (h : (u, v, w) ∈ es) : rule4Reach es u v = true :=
  (rule4Reach_iff_walk es u v).mpr ⟨.single w h⟩

theorem rule4Reach_trans {nV : Nat} {es : List (Fin nV × Fin nV × Rat)} {u k v : Fin nV}
    (h1 : rule4Reach es u k = true) (h2 : rule4Reach es k v = true) :
    rule4Reach es u v = true := by
  rcases (rule4Reach_iff_walk es u k).mp h1 with ⟨w1⟩
  rcases (rule4Reach_iff_walk es k v).mp h2 with ⟨w2⟩
  exact (rule4Reach_iff_walk es u v).mpr ⟨dirWalkAppend w1 w2⟩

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
      exact ⟨trivial, rat_mul_pos hzl.2 (rat_div_pos (rat_mul_pos hrp hvv) hvu)⟩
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
  -- Direct reuse of `rule4Reach_iff_walk`: `reach i j = true ↔ ∃ w : ZeroWalk clex g i j, 1 ≤ zeroWalkLen w`
  let reach : Fin nV → Fin nV → Bool := rule4Reach zeroEdges
  have hDirToZero : ∀ {i j : Fin nV}, DirWalk zeroEdges i j → ∃ w : ZeroWalk clex g i j, 1 ≤ zeroWalkLen w := by
    intro i j dw
    induction dw with
    | @single a b wt hmem =>
      rcases (hzeroEdges_sound (a, b, wt) hmem).2 with ⟨e, rt, he, hzl, hfn, htn, hrt⟩
      exact ⟨.cons e he hzl hfn htn rt hrt (.nil b), by simp [zeroWalkLen]⟩
    | @cons a m b wt hmem _ ih =>
      rcases (hzeroEdges_sound (a, m, wt) hmem).2 with ⟨e, rt, he, hzl, hfn, htn, hrt⟩
      rcases ih with ⟨w2, hl2⟩
      exact ⟨.cons e he hzl hfn htn rt hrt w2, by simp [zeroWalkLen]⟩
  have hZeroToDir : ∀ {i j : Fin nV} (w : ZeroWalk clex g i j), 1 ≤ zeroWalkLen w → Nonempty (DirWalk zeroEdges i j) := by
    intro i j w hpos
    induction w with
    | nil _ => simp [zeroWalkLen] at hpos
    | @cons a m b e he hzl hfn htn rt hrt rest ih =>
      have hmap := (hzl_to_edgeMap e rt hzl (by rw [hfn, htn]; exact hrt)).1
      have hmem : (a, m, e.weight * (rt.rateProd * val (g.nodes m).measure / val (g.nodes a).measure)) ∈ zeroEdges := by
        rw [hzeroEdges_eq, List.mem_filterMap]
        refine ⟨e, he, ?_⟩
        rw [hfn, htn] at hmap
        exact hmap
      cases rest with
      | nil _ => exact ⟨.single _ hmem⟩
      | cons _ _ _ _ _ _ _ _ =>
        rcases ih (by simp [zeroWalkLen]) with ⟨dw⟩
        exact ⟨.cons _ hmem dw⟩
  have hReachIff : ∀ i j : Fin nV,
      reach i j = true ↔ ∃ w : ZeroWalk clex g i j, 1 ≤ zeroWalkLen w := by
    intro i j
    rw [show reach i j = rule4Reach zeroEdges i j from rfl, rule4Reach_iff_walk]
    constructor
    · rintro ⟨dw⟩; exact hDirToZero dw
    · rintro ⟨w, hpos⟩; exact hZeroToDir w hpos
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
        rw [hsw_eq]; exact rat_mul_pos hmap.2 hsub.1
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

theorem validateGraph_zeroLatencyCycles_contractive_walk {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateGraph clex g = true)
    {u : Fin nV} (c : ZeroWalk clex g u u) (hc_pos : 1 ≤ zeroWalkLen c) :
    zeroWalkGain c < 1 := by
  rw [validateGraph_eq_validatePattern_and_hasEntry, Bool.and_eq_true] at hv
  exact validateRule4ZeroLatencyCycles_sound clex g hv.2 c hc_pos


/-! ## 9. Condensation-DAG Strict Topological Rank (`coreReach` & `coreTopoRank`) -/

def corePositiveEdges {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) :
    List (Fin nCV × Fin nCV × Rat) :=
  corePositiveEdgesOf cg.edges

/-- Reflexive-transitive reachability on `CoreGraph` positive-weight directed edges (cached row-list lookup). -/
@[inline] def coreReach {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (u v : Fin nCV) : Bool :=
  decide (u = v) || reachRowGet cg.reachArr u.val v.val

theorem coreReach_eq_rule4Reach {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (u v : Fin nCV) :
    coreReach cg u v = (decide (u = v) || rule4Reach (corePositiveEdges cg) u v) := by
  simp only [coreReach, cg.reachArr_eq, computeCoreReachArr, rule4Reach, corePositiveEdges]

/-- Condensation-DAG strict ancestor count (`|{ u | u ~> v /\ ¬(v ~> u) }|`, `O(1)` cached lookup):
    invariant under vertex relabeling AND strictly increases across every inter-SCC edge! -/
@[inline] def coreTopoRank {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (v : Fin nCV) : Nat :=
  cg.topoRankArr[v.val]?.getD 0

theorem coreTopoRank_eq_filter {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (v : Fin nCV) :
    coreTopoRank cg v =
      ((List.finRange nCV).filter (fun u => coreReach cg u v && !(coreReach cg v u))).length := by
  simp only [coreTopoRank, cg.topoRankArr_eq, computeCoreTopoRankArr]
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact v.isLt), Array.getElem_ofFn]
  rfl

/-- Stage-2 causal rank of a `.worldOut` node `v` (`2 * coreTopoRank cg v`). -/
def coreNodeStage2Rank {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (v : Fin nCV) : Nat :=
  2 * coreTopoRank cg v

/-- Stage-2 causal rank of an internal `CoreEdge` `ce` (`2 * coreTopoRank cg ce.fromNode + 1`):
    strictly after `OutCh(ce.fromNode)` (`2 * rank(u) < 2 * rank(u) + 1`) and strictly before
    `OutCh(ce.toNode)` (`2 * rank(u) + 1 < 2 * rank(v)`) and downstream `IntBuf`s (`2 * rank(u) + 1 < 2 * rank(v) + 1`)
    whenever `ce` crosses condensation-DAG levels (`rank(u) < rank(v)`)! -/
def coreEdgeStage2Rank {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (ce : CoreEdge nCV) : Nat :=
  2 * coreTopoRank cg ce.fromNode + 1

theorem coreReach_refl {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) (u : Fin nCV) :
    coreReach cg u u = true := by
  rw [coreReach_eq_rule4Reach]; simp

theorem coreReach_of_edge {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV)
    (e : CoreEdge nCV) (he : e ∈ cg.edges) (hw : (0 : Rat) < e.weight) :
    coreReach cg e.fromNode e.toNode = true := by
  rw [coreReach_eq_rule4Reach]
  have hmem : (e.fromNode, e.toNode, (1 : Rat)) ∈ corePositiveEdges cg := by
    unfold corePositiveEdges corePositiveEdgesOf
    exact List.mem_filterMap.mpr ⟨e, he, by simp [hw]⟩
  rw [rule4Reach_of_mem hmem]
  simp

theorem coreReach_trans {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) {a b c : Fin nCV}
    (h1 : coreReach cg a b = true) (h2 : coreReach cg b c = true) :
    coreReach cg a c = true := by
  rw [coreReach_eq_rule4Reach] at h1 h2 ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  cases h1 with
  | inl hab => subst hab; exact h2
  | inr hr1 =>
    cases h2 with
    | inl hbc => subst hbc; exact Or.inr hr1
    | inr hr2 => exact Or.inr (rule4Reach_trans hr1 hr2)

private theorem filter_length_lt_of_sub_witness {α : Type} (p q : α → Bool) (l : List α)
    (hsub : ∀ x ∈ l, p x = true → q x = true)
    (hwit : ∃ w ∈ l, p w = false ∧ q w = true) :
    (l.filter p).length < (l.filter q).length := by
  have hle : ∀ (xs : List α), (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length := by
    intro xs; induction xs with
    | nil => intro _; exact Nat.le_refl 0
    | cons a as ih =>
      intro hs
      have hrest := ih (fun x hx => hs x (List.Mem.tail _ hx))
      simp only [List.filter]
      cases hp : p a with
      | false =>
        cases hq : q a <;> simp only [List.length_cons] <;> omega
      | true =>
        have hq : q a = true := hs a (List.Mem.head _) hp
        simp only [hq, List.length_cons]; omega
  induction l with
  | nil => rcases hwit with ⟨_, hm, _⟩; cases hm
  | cons a as ih =>
    rcases hwit with ⟨w, hw, hpw, hqw⟩
    simp only [List.filter]
    cases hw with
    | head =>
      simp only [hpw, hqw, List.length_cons]
      have hrest := hle as (fun x hx => hsub x (List.Mem.tail _ hx))
      omega
    | tail _ hwas =>
      have hlt := ih (fun x hx => hsub x (List.Mem.tail _ hx)) ⟨w, hwas, hpw, hqw⟩
      cases hp : p a with
      | false =>
        cases hq : q a <;> simp only [List.length_cons] <;> omega
      | true =>
        have hq : q a = true := hsub a (List.Mem.head _) hp
        simp only [hq, List.length_cons]; omega

/-- **General Condensation-DAG Strict Monotonicity (`coreTopoRank_strict_lt_of_interScc_edge`)**:
    For **ANY** `CoreGraph` of **ANY** size `nCV`, across **EVERY** positive-weight inter-SCC edge
    `e ∈ cg.edges` (`0 < e.weight` and `coreReach cg e.toNode e.fromNode = false`),
    `coreTopoRank cg e.fromNode < coreTopoRank cg e.toNode` holds unconditionally! -/
theorem coreTopoRank_strict_lt_of_interScc_edge {nM nC nCV : Nat}
    (cg : CoreGraph nM nC nCV) (e : CoreEdge nCV)
    (he : e ∈ cg.edges) (hw : (0 : Rat) < e.weight)
    (hinter : coreReach cg e.toNode e.fromNode = false) :
    coreTopoRank cg e.fromNode < coreTopoRank cg e.toNode := by
  rw [coreTopoRank_eq_filter cg e.fromNode, coreTopoRank_eq_filter cg e.toNode]
  have huv : coreReach cg e.fromNode e.toNode = true := coreReach_of_edge cg e he hw
  apply filter_length_lt_of_sub_witness
  · intro x _ hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
    refine ⟨coreReach_trans cg hx.1 huv, ?_⟩
    cases hvx : coreReach cg e.toNode x with
    | false => rfl
    | true =>
      have hux : coreReach cg e.fromNode x = true := coreReach_trans cg huv hvx
      rw [hux] at hx; cases hx.2
  · refine ⟨e.fromNode, List.mem_finRange e.fromNode, ?_, ?_⟩
    · simp [coreReach_refl]
    · simp [huv, hinter]

/-! ### General Rule-4 DAG Acyclicity & Strict Walk-Length Bound (`zeroWalkLen < nV`) -/

private def dirWalkVerts {nV : Nat} {es : List (Fin nV × Fin nV × Rat)} :
    {u v : Fin nV} → DirWalk es u v → List (Fin nV)
  | u, v, .single _ _ => [u, v]
  | u, _, .cons _ _ rest => u :: dirWalkVerts rest

private theorem dirWalkVerts_len {nV : Nat} {es : List (Fin nV × Fin nV × Rat)}
    {u v : Fin nV} (w : DirWalk es u v) : (dirWalkVerts w).length = dirWalkLen w + 1 := by
  induction w with
  | single _ _ => rfl
  | cons _ _ rest ih => simp [dirWalkVerts, dirWalkLen, ih]; omega

private theorem dirWalk_of_dup_cycle {nV : Nat} {es : List (Fin nV × Fin nV × Rat)} :
    ∀ {u v : Fin nV} (w : DirWalk es u v), ¬ (dirWalkVerts w).Nodup →
      ∃ x : Fin nV, Nonempty (DirWalk es x x) := by
  have hpref : ∀ {a b : Fin nV} (w : DirWalk es a b) (x : Fin nV),
      x ∈ dirWalkVerts w → x = a ∨ Nonempty (DirWalk es a x) := by
    intro a b w; induction w with
    | @single a0 b0 wt h =>
      intro x hx; simp only [dirWalkVerts, List.mem_cons, List.not_mem_nil, or_false] at hx
      cases hx with
      | inl ha => exact Or.inl ha
      | inr hb => subst hb; exact Or.inr ⟨.single wt h⟩
    | @cons a0 m0 b0 wt h rest ih =>
      intro x hx; simp only [dirWalkVerts, List.mem_cons] at hx
      cases hx with
      | inl ha => exact Or.inl ha
      | inr hr =>
        cases ih x hr with
        | inl hm => subst hm; exact Or.inr ⟨.single wt h⟩
        | inr hw => rcases hw with ⟨w1⟩; exact Or.inr ⟨.cons wt h w1⟩
  intro u v w; induction w with
  | @single u0 v0 wt h =>
    intro hnd
    have heq : u0 = v0 := by
      by_cases hne : u0 = v0
      · exact hne
      · exfalso; apply hnd
        simp [dirWalkVerts, hne]
    subst heq
    exact ⟨u0, ⟨.single wt h⟩⟩
  | @cons u0 m0 v0 wt h rest ih =>
    intro hnd
    simp only [dirWalkVerts, List.nodup_cons] at hnd
    by_cases hmem : u0 ∈ dirWalkVerts rest
    · cases hpref rest u0 hmem with
      | inl hmu => subst hmu; exact ⟨u0, ⟨.single wt h⟩⟩
      | inr hw => rcases hw with ⟨w1⟩; exact ⟨u0, ⟨.cons wt h w1⟩⟩
    · exact ih (fun hr => hnd ⟨hmem, hr⟩)

private theorem nodup_fin_length_le {nV : Nat} (xs : List (Fin nV)) (hnd : xs.Nodup) :
    xs.length ≤ nV := by
  have hsub : xs ⊆ List.finRange nV := fun x _ => List.mem_finRange x
  -- Since `xs.Nodup`, every element of `xs` appears in `List.finRange nV`, so `xs.length ≤ (List.finRange nV).length = nV`
  have hgen : ∀ (a b : List (Fin nV)), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro a; induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs' ih =>
      intro b hnda hsub'
      rw [List.nodup_cons] at hnda
      have hxb : x ∈ b := hsub' x (List.Mem.head _)
      have hlen_er := List.length_erase_of_mem hxb
      have hsub_er : ∀ y ∈ xs', y ∈ b.erase x := by
        intro y hy
        have hne : y ≠ x := fun he => hnda.1 (he ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub' y (List.Mem.tail _ hy))
      have hih := ih (b.erase x) hnda.2 hsub_er
      have hb_pos : 0 < b.length := List.length_pos_of_mem hxb
      simp only [List.length_cons]; omega
  have h := hgen xs (List.finRange nV) hnd hsub
  rwa [List.length_finRange] at h

/-- **General Rule-4 DAG Theorem**: on **ANY** `FlowGraph` whose zero-latency edges form a DAG
    (`∀ u, rule4Reach (rule4ZeroEdges clex g) u u = false`):
    1. `validateRule4ZeroLatencyCycles clex g = true` unconditionally;
    2. Every directed walk on `rule4ZeroEdges clex g` has length `< nV` (strictly bounded, zero loops!). -/
theorem validateRule4_and_walk_bound_of_dag {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hdag : ∀ u : Fin nV, rule4Reach (rule4ZeroEdges clex g) u u = false) :
    validateRule4ZeroLatencyCycles clex g = true ∧
    ∀ (u v : Fin nV) (w : DirWalk (rule4ZeroEdges clex g) u v), dirWalkLen w < nV := by
  refine ⟨?_, ?_⟩
  · unfold validateRule4ZeroLatencyCycles
    rw [List.all_eq_true]
    intro u _
    simp [hdag u]
  · intro u v w
    by_cases hnd : (dirWalkVerts w).Nodup
    · have hle := nodup_fin_length_le (dirWalkVerts w) hnd
      rw [dirWalkVerts_len] at hle
      omega
    · rcases dirWalk_of_dup_cycle w hnd with ⟨x, hx⟩
      have hreach : rule4Reach (rule4ZeroEdges clex g) x x = true :=
        (rule4Reach_iff_walk (rule4ZeroEdges clex g) x x).mpr hx
      rw [hdag x] at hreach; cases hreach

/-- Consider the zero-latency subgraph $G_0$ consisting of all positive-weight edges with
$B = +\infty$ leaving internal nodes (or `FLOW` exits of world-action nodes). Static validation
enforces via strongly connected component reachability and slack checks that:

1. **Strict per-walk contraction**: whenever `validateGraph clex g = true`, **every** non-empty
   closed walk $c$ in $G_0$ satisfies $\text{zeroWalkGain}(c) < 1$ (cumulative edge-weight $\times$
   conversion-rate product strictly below $1$), rejecting lossless infinite-bandwidth loops at
   compile time;
2. **Acyclic completeness & walk-length bound**: whenever $G_0$ is a DAG
   ($\forall u,\, \text{reach}_{G_0}(u, u) = \text{false}$), Rule 4 unconditionally accepts the
   graph and every directed walk in $G_0$ has strictly bounded length $< |V|$. -/
@[ogmr_prop core_surface_graph 30 "Contractive Zero-Latency Subgraph Guarantee"]
theorem validateGraph_zeroLatencyCycles_contractive {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    (validateGraph clex g = true →
      ∀ {u : Fin nV} (c : ZeroWalk clex g u u), 1 ≤ zeroWalkLen c → zeroWalkGain c < 1) ∧
    ((∀ u : Fin nV, rule4Reach (rule4ZeroEdges clex g) u u = false) →
      validateRule4ZeroLatencyCycles clex g = true ∧
      ∀ (u v : Fin nV) (w : DirWalk (rule4ZeroEdges clex g) u v), dirWalkLen w < nV) :=
  ⟨fun hv _ c hc => validateGraph_zeroLatencyCycles_contractive_walk clex g hv c hc,
   fun hdag => validateRule4_and_walk_bound_of_dag clex g hdag⟩

/-! ### General Arbitrary-Graph Structural Bandwidth Invariance (`coreDrainCap` & `coreSupplyCap` & `lowerGraph`) -/

private theorem bwMin_assoc_rat (a b c : Bandwidth Rat) : bwMin (bwMin a b) c = bwMin a (bwMin b c) := by
  cases a with
  | infinite => rfl
  | finite x =>
    cases b with
    | infinite => rfl
    | finite y =>
      cases c with
      | infinite => rfl
      | finite z =>
        simp only [bwMin]
        by_cases hxy : x ≤ y
        · by_cases hyz : y ≤ z
          · have hxz : x ≤ z := Rat.le_trans hxy hyz
            simp [hxy, hyz, hxz]
          · by_cases hxz : x ≤ z
            · simp [hxy, hyz, hxz]
            · simp [hxy, hyz, hxz]
        · by_cases hyz : y ≤ z
          · simp [hxy, hyz]
          · have hzy : z ≤ y := Rat.le_of_lt (Rat.not_le.mp hyz)
            have hyx : y ≤ x := Rat.le_of_lt (Rat.not_le.mp hxy)
            have hnotxz : ¬ (x ≤ z) := fun hxz => hxy (Rat.le_trans hxz hzy)
            simp [hxy, hyz, hnotxz]

theorem bwDivPos_one_rat (x : Bandwidth Rat) : bwDivPos 1 x = x := by
  cases x with
  | infinite => rfl
  | finite v =>
    simp only [bwDivPos, Bandwidth.finite.injEq]
    change v / (1 : Rat) = v
    rw [Rat.div_def]
    have h1 : (1 : Rat)⁻¹ = 1 := by decide +kernel
    rw [h1, Rat.mul_one]

theorem bwScalePos_one_rat (x : Bandwidth Rat) : bwScalePos 1 x = x := by
  cases x with
  | infinite => rfl
  | finite v =>
    simp only [bwScalePos, Bandwidth.finite.injEq]; exact Rat.one_mul v

theorem bwAdd_zero_left_rat (x : Bandwidth Rat) : bwAdd (.finite 0) x = x := by
  cases x with
  | infinite => rfl
  | finite v =>
    simp only [bwAdd, Bandwidth.finite.injEq]; exact Rat.zero_add v

/-- **General Stateless Router Contraction for `coreDrainCap` & `coreSupplyCap` (Arbitrary Graph)**:
    Inside **ANY** arbitrary edge set `edges` on **ANY** `nCV` vertices, whenever `r : Fin nCV` is a
    stateless non-entry router (`isRouter r = true`, `isWorldOutSlot r = false`, `isEntrySlot r = false`)
    spliced between `(u --(w=1, b1)--> r)` and `(r --(w=1, b2)--> v)` of the same measure:
    1. `coreDrainCap` traversing `r` equals `bwMin b2 (downCap v)`, so `u`'s edge `e1` sees
       `bwMin b1 (bwMin b2 (downCap v)) = bwMin (bwMin b1 b2) (downCap v)` — identical to a direct
       `u --(w=1, min(b1, b2))--> v` edge!
    2. `coreSupplyCap` arriving at `r` equals `bwMin b1 (sup u)`, so `v`'s edge `e2` sees
       `bwMin b2 (bwMin b1 (sup u)) = bwMin (bwMin b1 b2) (sup u)` — identical to a direct
       `u --(w=1, min(b1, b2))--> v` edge! -/
theorem coreRouter_splice_cap_exact {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) (u r v : Fin nCV)
    (e1 e2 : CoreEdge nCV) (k : Nat)
    (hself : ∀ m : Fin nM, clex.routes m m = some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] })
    (hr_router : isRouter r = true)
    (hr_notEntry : isEntrySlot r = false)
    (hm_ur : slotMeasure u = slotMeasure r)
    (hm_rv : slotMeasure r = slotMeasure v)
    (he1_from : e1.fromNode = u) (he1_w : e1.weight = 1)
    (he2_to : e2.toNode = v) (he2_w : e2.weight = 1)
    (honlyOut : edges.filter (fun ce => decide (ce.fromNode = r ∧ 0 < ce.weight) &&
        (if isWorldOutSlot r then decide (ce.exit = some .flow) else true)) = [e2])
    (honlyIn : edges.filter (fun ce => decide (ce.toNode = r ∧ 0 < ce.weight)) = [e1]) :
    let downV := if isRouter v then coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k v else .infinite
    coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges (k + 1) r = bwMin e2.bandwidth downV ∧
    bwMin e1.bandwidth (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges (k + 1) r) =
      bwMin (bwMin e1.bandwidth e2.bandwidth) downV ∧
    coreSupplyCap clex slotMeasure isRouter isEntrySlot edges (k + 1) r =
      bwMin e1.bandwidth (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges k u) ∧
    bwMin e2.bandwidth (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges (k + 1) r) =
      bwMin (bwMin e1.bandwidth e2.bandwidth) (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges k u) := by
  have hdrain : coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges (k + 1) r =
      bwMin e2.bandwidth (if isRouter v then coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k v else .infinite) := by
    conv => lhs; unfold coreDrainCap
    rw [honlyOut]
    simp only [List.foldl_cons, List.foldl_nil, he2_to, he2_w, hm_rv, hself, bwDivPos_one_rat]
    cases isRouter v <;> rfl
  have hsup : coreSupplyCap clex slotMeasure isRouter isEntrySlot edges (k + 1) r =
      bwMin e1.bandwidth (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges k u) := by
    conv => lhs; unfold coreSupplyCap
    simp only [hr_router, hr_notEntry, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [honlyIn]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil,
               he1_from, he1_w, hm_ur, hself, bwScalePos_one_rat, bwAdd_zero_left_rat]
  refine ⟨hdrain, ?_, hsup, ?_⟩
  · rw [hdrain, ← bwMin_assoc_rat]
  · rw [hsup, ← bwMin_assoc_rat]
    have hcomm : bwMin e2.bandwidth e1.bandwidth = bwMin e1.bandwidth e2.bandwidth := by
      cases e1.bandwidth with
      | infinite => cases e2.bandwidth <;> rfl
      | finite x =>
        cases e2.bandwidth with
        | infinite => rfl
        | finite y =>
          simp only [bwMin]
          by_cases hxy : x ≤ y
          · by_cases hyx : y ≤ x
            · simp [Rat.le_antisymm hxy hyx]
            · simp [hxy, hyx]
          · have hyx : y ≤ x := Rat.le_of_lt (Rat.not_le.mp hxy)
            simp [hxy, hyx]
    rw [hcomm]

/-- **Arbitrary-Graph LIF+Concept Surface Sugar Lowering (`lowerGraph_lifWorldOut_inCap_infinite`)**:
    In ANY `FlowGraph` of ANY size `nV`, lowering a combined node `v` with both `threshold > 0`
    and `conceptId = some c` deterministically splits `v` into:
    1. `entrySlot v` (`.lif m Θ γ`) and `outSlot v` (`.worldOut m c clampedParams topoB`);
    2. The filtered incoming edge list of `outSlot v` in `cg.edges` is the **exact singleton**
       `[{ edgeId := eid, fromNode := entrySlot v, toNode := outSlot v, exit := none, weight := 1, bandwidth := .infinite }]`
       (both existence and uniqueness of the unit-weight infinite-bandwidth bridge edge inside ANY
       enclosing graph). -/
theorem lowerGraph_lifWorldOut_inCap_infinite {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) (v : Fin nV) (c : Fin nC)
    (hth : (g.nodes v).threshold > 0) (hc : (g.nodes v).conceptId = some c) :
    let cg := lowerGraph clex g
    let vLif : Fin (2 * nV) := ⟨v.val, by omega⟩
    let vOut : Fin (2 * nV) := ⟨nV + v.val, by omega⟩
    (cg.nodes vLif = .lif (g.nodes v).measure (g.nodes v).threshold (g.nodes v).leak) ∧
    (∃ tb, cg.nodes vOut = .worldOut (g.nodes v).measure c (clampParams (clex.lexicon.concepts c).params (g.nodes v).params) tb) ∧
    (∃ eid : Nat,
      cg.edges.filter (fun ce => decide (ce.toNode = vOut)) =
        [{ edgeId := eid, fromNode := vLif, toNode := vOut, exit := none, weight := 1, bandwidth := .infinite }]) := by
  dsimp only
  have hv_lt : v.val < nV := v.isLt
  have hnot_lt : ¬ (nV + v.val < nV) := by omega
  have hlif : (lowerGraph clex g).nodes ⟨v.val, by omega⟩ =
      .lif (g.nodes v).measure (g.nodes v).threshold (g.nodes v).leak := by
    unfold lowerGraph
    dsimp only
    simp only [hv_lt, ↓reduceDIte, hc, hth, ↓reduceIte]
  have hout : ∃ tb, (lowerGraph clex g).nodes ⟨nV + v.val, by omega⟩ =
      .worldOut (g.nodes v).measure c (clampParams (clex.lexicon.concepts c).params (g.nodes v).params) tb := by
    unfold lowerGraph
    dsimp only
    simp only [hnot_lt, ↓reduceDIte]
    have hfin : (⟨nV + v.val - nV, by omega⟩ : Fin nV) = v := Fin.ext (by dsimp only; omega)
    rw [hfin]
    simp only [hc, hth, ↓reduceIte, clampConceptParams]
    exact ⟨_, rfl⟩
  refine ⟨hlif, hout, ?_⟩
  unfold lowerGraph
  dsimp only
  let p : CoreEdge (2 * nV) → Bool := fun ce => decide (ce.toNode = ⟨nV + v.val, by omega⟩)
  change ∃ eid : Nat,
    ((List.finRange nV).foldl (fun (a : List (CoreEdge (2 * nV)) × Nat) (u : Fin nV) =>
      if isWorldActionNode g u && decide ((g.nodes u).threshold > 0) then
        let br : CoreEdge (2 * nV) :=
          { edgeId := a.2
          , fromNode := ⟨u.val, by omega⟩
          , toNode := if isWorldActionNode g u && decide ((g.nodes u).threshold > 0) then ⟨nV + u.val, by omega⟩ else ⟨u.val, by omega⟩
          , exit := none, weight := 1, bandwidth := .infinite }
        (a.1 ++ [br], a.2 + 1)
      else a)
      (g.edges.foldl (fun (a : List (CoreEdge (2 * nV)) × Nat) (ed : EdgeDef nV) =>
        let ce0 : CoreEdge (2 * nV) :=
          { edgeId := a.2
          , fromNode := if isWorldActionNode g ed.fromNode && decide ((g.nodes ed.fromNode).threshold > 0) then ⟨nV + ed.fromNode.val, by omega⟩ else ⟨ed.fromNode.val, by omega⟩
          , toNode := ⟨ed.toNode.val, by omega⟩
          , exit := ed.exit, weight := ed.weight, bandwidth := ed.bandwidth }
        (a.1 ++ [ce0], a.2 + 1)) ([], 0))).1.filter p =
      [{ edgeId := eid, fromNode := ⟨v.val, by omega⟩, toNode := ⟨nV + v.val, by omega⟩, exit := none, weight := 1, bandwidth := .infinite }]
  have hint_lt : ∀ (es : List (EdgeDef nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
      (∀ e ∈ acc.1, e.toNode.val < nV) →
      ∀ e ∈ (es.foldl (fun (a : List (CoreEdge (2 * nV)) × Nat) (ed : EdgeDef nV) =>
        let ce0 : CoreEdge (2 * nV) :=
          { edgeId := a.2
          , fromNode := if isWorldActionNode g ed.fromNode && decide ((g.nodes ed.fromNode).threshold > 0) then ⟨nV + ed.fromNode.val, by omega⟩ else ⟨ed.fromNode.val, by omega⟩
          , toNode := ⟨ed.toNode.val, by omega⟩
          , exit := ed.exit, weight := ed.weight, bandwidth := ed.bandwidth }
        (a.1 ++ [ce0], a.2 + 1)) acc).1, e.toNode.val < nV := by
    intro es; induction es with
    | nil => intro acc hacc; exact hacc
    | cons ed eds ih =>
      intro acc hacc; simp only [List.foldl_cons]
      apply ih
      intro e he
      rw [List.mem_append, List.mem_singleton] at he
      cases he with
      | inl h1 => exact hacc e h1
      | inr h2 => rw [h2]; exact ed.toNode.isLt
  have hfilter_nil_of_lt : ∀ (l : List (CoreEdge (2 * nV))), (∀ e ∈ l, e.toNode.val < nV) →
      l.filter p = [] := by
    intro l hl; induction l with
    | nil => rfl
    | cons e es ih =>
      have hlt := hl e (List.Mem.head _)
      have hne : e.toNode ≠ ⟨nV + v.val, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp only at this; omega
      simp only [List.filter_cons, p, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun e' hm => hl e' (List.Mem.tail _ hm))
  let brStep := fun (a : List (CoreEdge (2 * nV)) × Nat) (u : Fin nV) =>
    if isWorldActionNode g u && decide ((g.nodes u).threshold > 0) then
      let br : CoreEdge (2 * nV) :=
        { edgeId := a.2
        , fromNode := ⟨u.val, by omega⟩
        , toNode := if isWorldActionNode g u && decide ((g.nodes u).threshold > 0) then ⟨nV + u.val, by omega⟩ else ⟨u.val, by omega⟩
        , exit := none, weight := 1, bandwidth := .infinite }
      (a.1 ++ [br], a.2 + 1)
    else a
  have hbr_ne_p : ∀ (u : Fin nV) (eid0 : Nat), u ≠ v →
      (isWorldActionNode g u && decide ((g.nodes u).threshold > 0)) = true →
      p { edgeId := eid0, fromNode := ⟨u.val, by omega⟩
        , toNode := if isWorldActionNode g u && decide ((g.nodes u).threshold > 0) then ⟨nV + u.val, by omega⟩ else ⟨u.val, by omega⟩
        , exit := none, weight := 1, bandwidth := .infinite } = false := by
    intro u eid0 huv hsp
    simp only [p, hsp, ↓reduceIte]
    apply decide_eq_false
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact huv (Fin.ext (by omega))
  have hbridge_notMem : ∀ (vs : List (Fin nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
      v ∉ vs → (vs.foldl brStep acc).1.filter p = acc.1.filter p := by
    intro vs; induction vs with
    | nil => intro acc _; rfl
    | cons u us ih =>
      intro acc hnm
      have huv : u ≠ v := fun h => hnm (h ▸ List.Mem.head _)
      have hnm' : v ∉ us := fun h => hnm (List.Mem.tail _ h)
      simp only [List.foldl_cons, brStep]
      by_cases hsp : (isWorldActionNode g u && decide ((g.nodes u).threshold > 0)) = true
      · simp only [hsp, ↓reduceIte]
        rw [ih _ hnm', List.filter_append]
        have hpf := hbr_ne_p u acc.2 huv hsp
        simp only [hsp, ↓reduceIte] at hpf
        simp only [List.filter_cons, List.filter_nil, hpf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        exact ih acc hnm'
  have hspv : (isWorldActionNode g v && decide ((g.nodes v).threshold > 0)) = true := by
    simp [isWorldActionNode, hc, hth]
  have hbridge_mem : ∀ (vs : List (Fin nV)) (acc : List (CoreEdge (2 * nV)) × Nat),
      vs.Nodup → v ∈ vs → acc.1.filter p = [] →
      ∃ eid : Nat, (vs.foldl brStep acc).1.filter p =
        [{ edgeId := eid, fromNode := ⟨v.val, by omega⟩, toNode := ⟨nV + v.val, by omega⟩, exit := none, weight := 1, bandwidth := .infinite }] := by
    intro vs; induction vs with
    | nil => intro _ _ hmem _; cases hmem
    | cons u us ih =>
      intro acc hnd hmem hacc
      rw [List.nodup_cons] at hnd
      by_cases huv : u = v
      · subst huv
        simp only [List.foldl_cons, brStep, hspv, ↓reduceIte]
        rw [hbridge_notMem us _ hnd.1, List.filter_append, hacc, List.nil_append]
        refine ⟨acc.2, ?_⟩
        simp only [List.filter_cons, List.filter_nil, p, decide_true, ↓reduceIte]
      · have hmem' : v ∈ us := by
          cases hmem with
          | head => exact False.elim (huv rfl)
          | tail _ hm => exact hm
        simp only [List.foldl_cons, brStep]
        by_cases hsp : (isWorldActionNode g u && decide ((g.nodes u).threshold > 0)) = true
        · simp only [hsp, ↓reduceIte]
          apply ih _ hnd.2 hmem'
          rw [List.filter_append, hacc, List.nil_append]
          have hpf := hbr_ne_p u acc.2 huv hsp
          simp only [hsp, ↓reduceIte] at hpf
          simp only [List.filter_cons, List.filter_nil, hpf, Bool.false_eq_true, ↓reduceIte]
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
          exact ih acc hnd.2 hmem' hacc
  exact hbridge_mem (List.finRange nV) _ (List.nodup_finRange nV) (List.mem_finRange v)
    (hfilter_nil_of_lt _ (hint_lt g.edges ([], 0) (fun _ hm => by cases hm)))

/-! ## 7. Example-Independent Static Validation & Lowering Soundness Laws -/

/-- Any `FlowGraph` containing an internal edge with non-positive finite bandwidth ($b \le 0$)
is universally rejected by both `validatePattern` and `validateGraph`, preventing internal zombie deadlocks. -/
@[ogmr_prop core_surface_graph 10 "Rejection of Non-Positive Internal Bandwidth"]
theorem validatePattern_rejects_nonpos_bandwidth {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (e : EdgeDef nV) (he : e ∈ g.edges) (b : Rat) (hb : e.bandwidth = .finite b) (hle : b ≤ 0) :
    validatePattern clex g = false ∧ validateGraph clex g = false := by
  have hbad : validInternalBandwidth e.bandwidth = false := by
    rw [hb]; unfold validInternalBandwidth
    exact decide_eq_false (Rat.not_lt.mpr hle)
  have hall : (g.edges.all (fun ed =>
      validInternalBandwidth ed.bandwidth && validChannelWeight ed.weight &&
      validChannelExit (isWorldActionNode g ed.fromNode) ed.exit &&
      (clex.routes (g.nodes ed.fromNode).measure (g.nodes ed.toNode).measure).isSome)) = false := by
    cases h : g.edges.all (fun ed =>
        validInternalBandwidth ed.bandwidth && validChannelWeight ed.weight &&
        validChannelExit (isWorldActionNode g ed.fromNode) ed.exit &&
        (clex.routes (g.nodes ed.fromNode).measure (g.nodes ed.toNode).measure).isSome) with
    | false => rfl
    | true =>
      have hm := List.all_eq_true.mp h e he
      simp [hbad] at hm
  have hp : validatePattern clex g = false := by
    unfold validatePattern; simp [hall]
  exact ⟨hp, by unfold validateGraph; simp [hp]⟩

/-- Whenever `validatePattern clex g = true`, every node satisfies $\Theta \ge 0$, $\gamma \ge 0$,
empty `params` on concept-less nodes, exact parameter arity matching the Lexicon on concept-bearing nodes,
and exact measure agreement whenever the concept binds a specific measure. -/
@[ogmr_prop core_surface_graph 20 "Strict Parameter Arity and Bound-Concept Measure Agreement"]
theorem validatePattern_node_contracts_sound {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validatePattern clex g = true) (v : Fin nV) :
    (0 : Rat) ≤ (g.nodes v).threshold ∧
    (0 : Rat) ≤ (g.nodes v).leak ∧
    ((g.nodes v).conceptId = none → (g.nodes v).params = []) ∧
    (∀ c, (g.nodes v).conceptId = some c →
      (g.nodes v).params.length = (clex.lexicon.concepts c).params.length ∧
      (∀ cm, (clex.lexicon.concepts c).measure = some cm → (g.nodes v).measure = cm)) := by
  unfold validatePattern at hv
  simp only [Bool.and_eq_true] at hv
  have hnd := List.all_eq_true.mp hv.1.1.2 v (List.mem_finRange v)
  simp only [validNodeBasic, Bool.and_eq_true, decide_eq_true_eq] at hnd
  refine ⟨hnd.1.1.1, hnd.1.1.2, ?_, ?_⟩
  · intro hnone
    have hc := hnd.1.2
    rw [hnone] at hc
    exact List.isEmpty_iff.mp hc
  · intro c hsome
    have hc := hnd.1.2
    rw [hsome] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨hc.2, ?_⟩
    intro cm hcm
    have hm := hc.1
    rw [hcm] at hm
    exact decide_eq_true_eq.mp hm

/-- Any concept-less node with $\Theta = 0$ (whether $\gamma = 0$ or $\gamma > 0$) lowers
deterministically to `.router (g.nodes v).measure`. -/
@[ogmr_prop core_ir_lowering 20 "Zero-Threshold Lowering to Stateless Router"]
theorem lowerGraph_zero_threshold_is_router {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) (v : Fin nV)
    (hnone : (g.nodes v).conceptId = none) (hth : (g.nodes v).threshold = 0) :
    (lowerGraph clex g).nodes ⟨v.val, by omega⟩ = .router (g.nodes v).measure := by
  unfold lowerGraph
  dsimp only
  have hlt : v.val < nV := v.isLt
  have hnotpos : ¬ ((g.nodes v).threshold > 0) := by rw [hth]; exact Rat.lt_irrefl
  simp [hlt, hnone, hnotpos]

/-- Every validated `FlowGraph` lowers to a `CoreGraph` whose auto-`IN` entries and `.worldOut`
nodes all carry strictly positive `topologyBandwidth` ($> 0$ or $+\infty$), and whose `.worldOut`
parameters have exact arity and lie inside each concept's validated `ParamRange`. -/
@[ogmr_prop core_topo_bw 10 "Strict Positivity of Derived Topological Bandwidth and Clamped Parameters"]
theorem lowerGraph_topoBandwidth_and_clamped_params {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateGraph clex g = true) :
    let cg := lowerGraph clex g
    (∀ e ∈ cg.inEntries, validInternalBandwidth e.topoB = true) ∧
    (∀ v : Fin (2 * nV), match cg.nodes v with
      | .worldOut _ c ps tb =>
        validInternalBandwidth tb = true ∧
        ps.length = (clex.lexicon.concepts c).params.length ∧
        ∀ pr ∈ ps.zip (clex.lexicon.concepts c).params, pr.2.contains pr.1
      | _ => True) := by
  have hwt := lowerGraph_wellTyped clex g hv
  refine ⟨hwt.1.2.2.1, ?_⟩
  intro v
  have hval := hwt.1.1 v
  have hnd := hwt.2.2.1 v
  cases hnv : (lowerGraph clex g).nodes v with
  | router _ => trivial
  | lif _ _ _ => trivial
  | worldOut m c ps tb =>
    rw [hnv] at hval hnd
    exact ⟨hval, hnd.2.1, hnd.2.2⟩

end OGMR
