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
    - **Auto `IN`**: an untyped node with no incoming edges opens an `IN` channel for its measure.
    - **Auto `OUT`**: a typed node opens an `OUT` channel for its concept and parameters.
    - `Fin nV` indices (`v.val + 1` in one-based form) identify graph-internal slots.
      Callback-visible `ChannelOpenInfo` exposes no internal node ID.
  - **B-Pure + Dimensionally Consistent T2 `topologyBandwidth`**:
    - The Core derives read-only `topoB ∈ [0, +∞]` from transitive supply and drain caps.
      - Auto IN uses the transitive downstream drain cap across stateless routers, accounting for
        weights, bandwidths and conversion rates. Auto OUT takes the smaller of transitive supply
        and transitive FLOW drain. Unfed router cycles supply zero.
      - A thresholded action receives its pulses over an unbounded unit-weight bridge from the
        lowered LIF. Its incoming cap is infinite even when that LIF has a finite supply.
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
  let (conceptKey, ps) := match nd.conceptId with
    | none => (0, [])
    | some c => (c.val + 1, clampParams (clex.lexicon.concepts c).params nd.params)
  (nd.measure.val : Rat) :: (conceptKey : Rat) :: nd.threshold :: nd.leak :: ps

/-- Structural recursion keeps sorting reducible by the kernel in executable proofs. -/
private def mergeRuns {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeRuns le n xs (y :: ys)
    else y :: mergeRuns le n (x :: xs) ys

private theorem mergeRuns_eq {α : Type} (le : α → α → Bool) (fuel : Nat) (xs ys : List α)
    (h : xs.length + ys.length ≤ fuel) : mergeRuns le fuel xs ys = xs.merge ys le := by
  induction fuel generalizing xs ys with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs; simp [mergeRuns]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeRuns]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeRuns]
      | cons y ys =>
        simp only [List.length_cons] at h
        rw [mergeRuns, List.merge]
        split <;> congr 1 <;> apply ih <;> simp only [List.length_cons] <;> omega

private def sortRuns {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | n + 1, xs =>
    if xs.length ≤ 1 then xs
    else
      let m := xs.length / 2
      mergeRuns le xs.length (sortRuns le n (xs.take m)) (sortRuns le n (xs.drop m))

def kernelSort {α : Type} (xs : List α) (le : α → α → Bool) : List α :=
  sortRuns le xs.length xs

private theorem sortedCodes_spec (n : Nat) (xs : List (List Rat)) (h : xs.length ≤ n) :
    (sortRuns lexLeRat n xs).Perm xs ∧
    (sortRuns lexLeRat n xs).Pairwise (fun a b => lexLeRat a b = true) := by
  have small : ∀ l : List (List Rat), l.length ≤ 1 → l.Pairwise (fun a b => lexLeRat a b = true) := by
    intro l hl
    match l with
    | [] | [_] => simp
    | _ :: _ :: _ => simp at hl
  induction n generalizing xs with
  | zero => exact ⟨.refl _, small xs (by omega)⟩
  | succ n ih =>
    rw [sortRuns]
    split
    · exact ⟨.refl _, small xs (by assumption)⟩
    · dsimp only
      have a := ih (xs.take (xs.length / 2)) (by rw [List.length_take]; omega)
      have b := ih (xs.drop (xs.length / 2)) (by rw [List.length_drop]; omega)
      rw [mergeRuns_eq _ _ _ _ (by rw [a.1.length_eq, b.1.length_eq, List.length_take, List.length_drop]; omega)]
      refine ⟨(List.merge_perm_append _).trans ?_, List.pairwise_merge lexLeRat_trans
        (fun x y => Bool.or_eq_true_iff.mpr (lexLeRat_total x y)) _ _ a.2 b.2⟩
      simpa using a.1.append b.1

private theorem sortedCodes_perm {xs ys : List (List Rat)} (h : xs.Perm ys) :
    kernelSort xs lexLeRat = kernelSort ys lexLeRat := by
  have a := sortedCodes_spec xs.length xs (Nat.le_refl _)
  have b := sortedCodes_spec ys.length ys (Nat.le_refl _)
  exact List.Perm.eq_of_pairwise (fun x y _ _ => lexLeRat_antisymm x y)
    a.2 b.2 (a.1.trans (h.trans b.1.symm))

/-- Store a concrete vector at every round. A function-valued recursive result
    can cause the compiler to recompute the entire round on each lookup. -/
private def rankCodes {n : Nat} (key : Fin n → List Rat) : Vector (List Rat) n :=
  let keys := Vector.ofFn key
  let ranks := (kernelSort keys.toList lexLeRat).eraseReps.zipIdx.toArray
  Vector.ofFn fun v =>
    let hit := ranks.binSearch (keys[v.val], 0) (fun a b => !lexLeRat b.1 a.1)
    [((hit.map Prod.snd).getD 0 : Rat)]

private def refineColors {n : Nat} (out : Vector (List (EdgeDef n)) n) (base : Fin n → List Rat) :
    Nat → Vector (List Rat) n
  | 0 => rankCodes base
  | k + 1 =>
    let colors := refineColors out base k
    rankCodes fun v =>
      let codes := out[v.val].map fun e =>
        encodeExitRat e.exit :: e.weight :: (encodeBwRat e.bandwidth ++ colors[e.toNode.val])
      colors[v.val] ++ (kernelSort codes lexLeRat).flatten

private def colorTable {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (k : Nat) : Vector (List Rat) nV :=
  let out := Vector.ofFn fun v => g.edges.filter (fun e => decide (e.fromNode = v ∧ 0 < e.weight))
  refineColors out (fun v => encodeNodeLocal clex (g.nodes v)) k

/-- Forward Weisfeiler–Leman refinement. Each color is a singleton integer rank.
    The positive adjacency lists are built once. Each edge contributes a bounded-size
    code per round, including on cycles and parallel edges. -/
def topoSig {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    Nat → Fin nV → List Rat :=
  fun k v => (colorTable clex g k)[v.val]

def insertBySig {α : Type} (sig : α → List Rat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lexLeRat (sig x) (sig y) then x :: y :: ys else y :: insertBySig sig x ys

def sortBySig {α : Type} (sig : α → List Rat) : List α → List α
  | [] => []
  | x :: xs => insertBySig sig x (sortBySig sig xs)

/-- Order-B topology-canonical `IN` entry list: sorts `autoInNodes g` by `nV`-round `topoSig`! -/
def canonicalAutoInNodes {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    List (Fin nV) :=
  let colors := colorTable clex g nV
  sortBySig (fun v : Fin nV => colors[v.val]) (autoInNodes g)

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

private theorem finIso_perm {nV : Nat} (π : Fin nV → Fin nV)
    (hInj : Function.Injective π) (hSurj : Function.Surjective π) :
    List.Perm (List.finRange nV) ((List.finRange nV).map π) := by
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

private theorem rankCodes_iso {n : Nat} (π : Fin n → Fin n)
    (hp : List.Perm (List.finRange n) ((List.finRange n).map π))
    (f g : Fin n → List Rat) (h : ∀ v, g (π v) = f v) :
    ∀ v, (rankCodes g)[(π v).val] = (rankCodes f)[v.val] := by
  have he := hp.map g
  rw [List.map_map, show g ∘ π = f by funext v; exact h v] at he
  have hlist : ∀ k : Fin n → List Rat, (Vector.ofFn k).toList = (List.finRange n).map k := by
    intro k
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  intro v
  unfold rankCodes
  dsimp only
  rw [hlist g, hlist f, sortedCodes_perm he, Vector.getElem_ofFn, Vector.getElem_ofFn]
  simp only [Vector.getElem_ofFn, Fin.eta, h]

/-- Meta-Theorem (Order-B Topological Signature Isomorphism Invariance):
    `topoSig` is 100% invariant under vertex relabeling `π` and edge-list permutations! -/
theorem topoSig_iso_eq {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g1 g2 : FlowGraph nM nC nV) (π : Fin nV → Fin nV)
    (hiso : FlowGraphIso g1 g2 π) :
    ∀ (k : Nat) (v : Fin nV), topoSig clex g2 k (π v) = topoSig clex g1 k v := by
  rcases hiso with ⟨⟨hInj, hSurj⟩, hNodes, hEdgesPerm, _⟩
  have hp := finIso_perm π hInj hSurj
  intro k; induction k with
  | zero =>
    unfold topoSig colorTable; simp only [refineColors]
    apply rankCodes_iso π hp
    intro v; rw [hNodes]
  | succ k ih =>
    unfold topoSig colorTable; simp only [refineColors]
    apply rankCodes_iso π hp
    intro v
    simp only [Vector.getElem_ofFn, Fin.eta]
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
      encodeExitRat e.exit :: e.weight :: (encodeBwRat e.bandwidth ++ sub)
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
    have hsorted_eq := sortedCodes_perm hperm_codes
    rw [hfl1 g2.edges, hfl2 g1.edges]
    dsimp only [codeOf] at hsorted_eq
    unfold topoSig colorTable at ih hsorted_eq
    rw [hsorted_eq, ih v]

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
  have hperm_fin := finIso_perm π hInj hSurj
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
  change sortBySig (topoSig clex g2 nV) (autoInNodes g2) =
    (sortBySig (topoSig clex g1 nV) (autoInNodes g1)).map π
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
is lowered into two connected Core IR nodes: `.lif →(weight = 1, B = +∞) .worldOut`.

Parallel `B = +∞` edges with the same source, destination and exit sum their weights at the
first edge's position and ID. Finite-bandwidth pipes retain separate IDs and buffers. -/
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

/-- Single-step downstream drain bottleneck operator across stateless `.router` slots (`M1-c` & `M1-e`). -/
def coreDrainCapStep {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) (cur : Fin nCV → Bandwidth Rat) (u : Fin nCV) : Bandwidth Rat :=
  let relOut := edges.filter (fun ce =>
    decide (ce.fromNode = u ∧ 0 < ce.weight) &&
    (if isWorldOutSlot u then decide (ce.exit = some .flow) else true))
  relOut.foldl (fun acc ce =>
    let downCap : Bandwidth Rat :=
      if isRouter ce.toNode then
        match clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
        | some rt => bwDivPos rt.rateProd (cur ce.toNode)
        | none => .infinite
      else .infinite
    bwMin acc (bwDivPos ce.weight (bwMin ce.bandwidth downCap))) .infinite

/-- Materialize a whole drain row before the next relaxation. Indexing the previous
    vector is constant time even when several edges read the same slot. -/
private def coreDrainCapRow {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) : Nat → Vector (Bandwidth Rat) nCV
  | 0 => Vector.replicate nCV .infinite
  | k + 1 =>
    let prev := coreDrainCapRow clex slotMeasure isRouter isWorldOutSlot edges k
    Vector.ofFn (coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges (fun v => prev[v.val]))

/-- Pointwise projection of the materialized Bellman-Ford row after `k` rounds. -/
def coreDrainCap {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) : Nat → Fin nCV → Bandwidth Rat
  | 0 => fun _ => .infinite
  | k + 1 =>
    let row := coreDrainCapRow clex slotMeasure isRouter isWorldOutSlot edges (k + 1)
    fun v => row[v.val]

private def drainAmpPropagate {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) : Nat → (Fin nCV → Bool) → (Fin nCV → Bool)
  | 0, amp => amp
  | k + 1, amp =>
    let row := (List.finRange nCV).map (fun u =>
      amp u ||
      (edges.filter (fun ce =>
        decide (ce.fromNode = u ∧ 0 < ce.weight) &&
        (if isWorldOutSlot u then decide (ce.exit = some .flow) else true))).any
        (fun ce => isRouter ce.toNode && (clex.routes (slotMeasure u) (slotMeasure ce.toNode)).isSome && amp ce.toNode))
    drainAmpPropagate clex slotMeasure isRouter isWorldOutSlot edges k (fun u => row.getD u.val false)

/-- Exact fixed-point downstream drain bottleneck (`coreDrainCapExact`): runs `nCV` Bellman-Ford
    relaxations and checks step `nCV + 1` for amplifying router cycles feeding finite caps.
    On every validated graph (arbitrage-free Lexicon + edge weights `≤ 1`), `coreDrainCap` is
    proved to stabilize unconditionally within `nCV` steps (`coreDrainCap_stabilizes_of_valid`),
    yielding the exact, strictly positive (`> 0` or `+∞`), splice-invariant greatest fixed point.
    On hypothetical unvalidated amplifying inputs (`dN1 ≠ dN`), nodes reaching an amplifying
    finite-cap cycle along convertible edges return `.finite 0`. -/
def coreDrainCapExact {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) : Fin nCV → Bandwidth Rat :=
  let dN := coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges nCV
  let dN1 := coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges dN
  let seedRow := (List.finRange nCV).map (fun v => decide (dN1 v ≠ dN v))
  if !seedRow.any id then dN
  else
    let amp := drainAmpPropagate clex slotMeasure isRouter isWorldOutSlot edges nCV (fun u => seedRow.getD u.val false)
    fun u => if amp u then .finite 0 else dN u

/-- Single-step upstream supply bottleneck operator across non-entry stateless `.router` slots. -/
def coreSupplyCapStep {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) (cur : Fin nCV → Bandwidth Rat) (u : Fin nCV) : Bandwidth Rat :=
  if !isRouter u || isEntrySlot u then .infinite
  else
    let activeIn := edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))
    if activeIn.isEmpty then .infinite
    else activeIn.foldl (fun acc ce =>
      let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (cur ce.fromNode))
      let converted :=
        match clex.routes (slotMeasure ce.fromNode) (slotMeasure u) with
        | some rt => bwScalePos rt.rateProd srcShare
        | none => .infinite
      bwAdd acc converted) (.finite 0)

/-- Materialize a whole supply row before the next relaxation. Indexing the previous
    vector is constant time even when several edges read the same slot. -/
private def coreSupplyCapRow {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) : Nat → Vector (Bandwidth Rat) nCV
  | 0 => Vector.replicate nCV .infinite
  | k + 1 =>
    let prev := coreSupplyCapRow clex slotMeasure isRouter isEntrySlot edges k
    Vector.ofFn (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges (fun v => prev[v.val]))

/-- Pointwise projection of the materialized Bellman-Ford row after `k` rounds. -/
def coreSupplyCap {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) : Nat → Fin nCV → Bandwidth Rat
  | 0 => fun _ => .infinite
  | k + 1 =>
    let row := coreSupplyCapRow clex slotMeasure isRouter isEntrySlot edges (k + 1)
    fun v => row[v.val]

private def listZipWithSub (fac : Rat) : List Rat → List Rat → List Rat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - fac * y) :: listZipWithSub fac xs ys

private def mMatrixElimCol (k : Nat) (rows : List (List Rat)) : Option (List (List Rat)) :=
  let rowK := rows.getD k []
  let piv := rowK.getD k 0
  if piv ≤ 0 then none
  else
    let rec go (i : Nat) : List (List Rat) → List (List Rat)
      | [] => []
      | r :: rs =>
        let r' :=
          if i ≤ k then r
          else
            let aIK := r.getD k 0
            if aIK = 0 then r
            else listZipWithSub (aIK / piv) r rowK
        r' :: go (i + 1) rs
    some (go 0 rows)

private def mMatrixForward (m : Nat) (rows : List (List Rat)) : Option (List (List Rat)) :=
  (List.range m).foldl (fun acc k =>
    match acc with
    | none => none
    | some cur => mMatrixElimCol k cur) (some rows)

private def mMatrixBackSub (m : Nat) (rows : List (List Rat)) : List Rat :=
  (List.range m).reverse.foldl (fun xs k =>
    let rowK := rows.getD k []
    let piv := rowK.getD k 1
    let rhsK := rowK.getD m 0
    let tailCols := rowK.drop (k + 1)
    let dot := (tailCols.zip xs).foldl (fun s p => s + p.1 * p.2) 0
    ((rhsK - dot) / piv) :: xs) []

private def insertSccByRank {α : Type} (item : Nat × α) : List (Nat × α) → List (Nat × α)
  | [] => [item]
  | h :: t => if item.1 ≤ h.1 then item :: h :: t else h :: insertSccByRank item t

private def sortSccsByRank {α : Type} (xs : List (Nat × α)) : List (Nat × α) :=
  xs.foldl (fun acc x => insertSccByRank x acc) []

/-- Fast sparse Howard Policy Iteration step restricted strictly to `activeRouters` (`m ≤ nCV` nodes). -/
private def supplyPolicyStep {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM)
    (edges : List (CoreEdge nCV)) (activeRouters : List (Fin nCV))
    (prevS : Fin nCV → Bandwidth Rat) : Fin nCV → Bandwidth Rat :=
  let m := activeRouters.length
  let idxOf (u : Fin nCV) : Option Nat := activeRouters.findIdx? (fun x => decide (x = u))
  -- Build sparse policy (infInit, b, aRow) only on the `m` active routers
  let policyRows : List (Bool × Rat × List (Nat × Rat)) := activeRouters.map (fun u =>
    let activeIn := edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))
    let rec scan (es : List (CoreEdge nCV)) (infU : Bool) (bU : Rat) (aRow : List (Nat × Rat)) :
        Bool × Rat × List (Nat × Rat) :=
      match es with
      | [] => (infU, bU, aRow)
      | ce :: rest =>
        match clex.routes (slotMeasure ce.fromNode) (slotMeasure u) with
        | none => (true, bU, aRow)
        | some rt =>
          let aE := rt.rateProd * ce.weight
          let cE := bwScalePos rt.rateProd ce.bandwidth
          let useCap : Bool :=
            match cE with
            | .infinite => false
            | .finite cap =>
              match prevS ce.fromNode with
              | .infinite => true
              | .finite sp => decide (cap ≤ aE * sp)
          if useCap then
            match cE with
            | .finite cap => scan rest infU (bU + cap) aRow
            | .infinite => scan rest true bU aRow
          else
            match idxOf ce.fromNode with
            | none => scan rest true bU aRow
            | some j => scan rest infU bU ((j, aE) :: aRow)
    scan activeIn false 0 [])
  let infInit (i : Nat) : Bool := (policyRows.getD i (true, 0, [])).1
  let bVec (i : Nat) : Rat := (policyRows.getD i (true, 0, [])).2.1
  let matA (i j : Nat) : Rat :=
    ((policyRows.getD i (true, 0, [])).2.2).foldl (fun acc pr => if pr.1 = j then acc + pr.2 else acc) 0
  -- Propagate `.infinite` over the `m` active routers
  let rec propInf : Nat → List Bool → List Bool
    | 0, inf => inf
    | k + 1, inf =>
      let nxt := (List.range m).map (fun i =>
        inf.getD i true ||
        ((policyRows.getD i (true, 0, [])).2.2).any (fun pr => decide (0 < pr.2) && inf.getD pr.1 true))
      propInf k nxt
  let inf0List := propInf m ((List.range m).map infInit)
  let inf0 (i : Nat) : Bool := inf0List.getD i true
  -- Warshall reachability on the finite `m`-node subgraph (`p -> i` when `matA i p > 0`)
  let initReach : List (List Bool) := (List.range m).map (fun p =>
    (List.range m).map (fun i =>
      !inf0 p && !inf0 i && decide (0 < matA i p)))
  let reachRows := (List.finRange m).foldl reachRowStep initReach
  let reach (p i : Nat) : Bool := reachRowGet reachRows p i
  let sameScc (i j : Nat) : Bool := decide (i = j) || (reach i j && reach j i)
  let finiteSccs : List (Nat × List Nat) :=
    (List.range m).filterMap (fun i =>
      if inf0 i then none
      else
        let members := (List.range m).filter (sameScc i)
        let isRep := members.all (fun j => decide (i ≤ j))
        if !isRep then none
        else
          let strictAnc := ((List.range m).filter (fun p => reach p i && !reach i p)).length
          some (strictAnc, members))
  let orderedSccs := sortSccsByRank finiteSccs
  let initState : List (Bool × Rat) := (List.range m).map (fun i => (inf0 i, 0))
  let solveSubM (members : List Nat) (rhs : Nat → Rat) : Option (List Rat) :=
    let kLen := members.length
    let rec buildRows (rIdx : Nat) : List Nat → List (List Rat)
      | [] => []
      | u :: us =>
        let rec buildCols (cIdx : Nat) : List Nat → List Rat
          | [] => [rhs u]
          | p :: ps => ((if rIdx = cIdx then (1 : Rat) else 0) - matA u p) :: buildCols (cIdx + 1) ps
        buildCols 0 members :: buildRows (rIdx + 1) us
    match mMatrixForward kLen (buildRows 0 members) with
    | none => none
    | some upper => some (mMatrixBackSub kLen upper)
  let finalState : List (Bool × Rat) := orderedSccs.foldl (fun st pair =>
    let members := pair.2
    let isInfSt (p : Nat) : Bool := (st.getD p (true, 0)).1
    let valSt (p : Nat) : Rat := (st.getD p (true, 0)).2
    let anyInfUp := members.any (fun i =>
      ((policyRows.getD i (true, 0, [])).2.2).any (fun pr => !(members.contains pr.1) && decide (0 < pr.2) && isInfSt pr.1))
    if anyInfUp then
      st.zipIdx.map (fun pr => if members.contains pr.2 then (true, 0) else pr.1)
    else
      let rhsU (i : Nat) : Rat :=
        bVec i + ((policyRows.getD i (true, 0, [])).2.2).foldl (fun acc pr =>
          if !(members.contains pr.1) && decide (0 < pr.2) then acc + pr.2 * valSt pr.1 else acc) 0
      match solveSubM members rhsU with
      | some sol =>
        let pairs := members.zip sol
        st.zipIdx.map (fun pr =>
          match pairs.find? (fun kv => decide (kv.1 = pr.2)) with
          | some kv => (false, if kv.2 < 0 then 0 else kv.2)
          | none => pr.1)
      | none =>
        let allPrevFin := members.all (fun i =>
          match activeRouters[i]? with
          | some u => match prevS u with | .finite _ => true | .infinite => false
          | none => false)
        let allZeroRhs := members.all (fun i => decide (rhsU i = 0))
        if allPrevFin && allZeroRhs then
          st.zipIdx.map (fun pr =>
            if members.contains pr.2 then
              match activeRouters[pr.2]? with
              | some u =>
                match prevS u with
                | .finite q => (false, if q < 0 then 0 else q)
                | .infinite => (true, 0)
              | none => (true, 0)
            else pr.1)
        else
          st.zipIdx.map (fun pr => if members.contains pr.2 then (true, 0) else pr.1))
    initState
  fun u =>
    match idxOf u with
    | none => .infinite
    | some i =>
      let cell := finalState.getD i (true, 0)
      if cell.1 then .infinite else .finite (if cell.2 < 0 then 0 else cell.2)

private def supplyPolicyLoop {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) (activeRouters : List (Fin nCV)) :
    Nat → (Fin nCV → Bandwidth Rat) → (Fin nCV → Bandwidth Rat)
  | 0, cur => cur
  | k + 1, cur =>
    let nxt := supplyPolicyStep clex slotMeasure edges activeRouters cur
    let stepNxt := coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges nxt
    if activeRouters.all (fun u => decide (nxt u = cur u) && decide (stepNxt u = nxt u)) then nxt
    else supplyPolicyLoop clex slotMeasure isRouter isEntrySlot edges activeRouters k nxt

/-- True iff the active-router subgraph induced by positive-weight edges among `activeRouters`
    is acyclic (no directed cycle within `activeRouters`). Cyclic router subgraphs — including
    contractive infinite-bandwidth router loops — bypass the `+∞`-initialized fast path so they
    are solved directly to their exact steady-state fixed point by Howard Policy Iteration. -/
def activeRoutersAcyclic {nCV : Nat} (edges : List (CoreEdge nCV)) (activeRouters : List (Fin nCV)) : Bool :=
  let m := activeRouters.length
  let initReach : List (List Bool) := (List.range m).map (fun p =>
    (List.range m).map (fun i =>
      match activeRouters[p]?, activeRouters[i]? with
      | some u, some v =>
        edges.any (fun ce => decide (ce.fromNode = u ∧ ce.toNode = v ∧ 0 < ce.weight))
      | _, _ => false))
  let reachRows := (List.finRange m).foldl reachRowStep initReach
  (List.range m).all (fun i => !reachRowGet reachRows i i)

/-- Exact piecewise-linear upstream supply bottleneck solver (`coreSupplyCapExact`):
    checks `activeRoutersAcyclic` and `activeRouters.length`-step exact fixed-point convergence
    first (proved to attain the exact greatest fixed point whenever both hold), and falls back to
    bounded sparse exact rational Howard Policy Iteration on `activeRouters` (`≤ |E| + 1`
    iterations, stopping when policy output stabilizes and satisfies `coreSupplyCapStep nxt = nxt`
    on all `activeRouters`) for cyclic router graphs (including contractive infinite-bandwidth loops). -/
def coreSupplyCapExact {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) : Fin nCV → Bandwidth Rat :=
  let activeRouters := (List.finRange nCV).filter (fun u =>
    isRouter u && !isEntrySlot u &&
    !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty)
  if activeRouters.isEmpty then fun _ => .infinite
  else
    let sN := coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length
    let sN1 := coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges sN
    if activeRoutersAcyclic edges activeRouters &&
       activeRouters.all (fun u => decide (sN1 u = sN u)) then sN
    else supplyPolicyLoop clex slotMeasure isRouter isEntrySlot edges activeRouters (edges.length + 1) (fun _ => .infinite)

/-- Lowered `.worldOut` topological bottleneck: combines exact fixed-point transitive `.router`
    upstream supply with exact fixed-point transitive `.router` outgoing `FLOW` drain capacity.
    Each active incoming edge contributes `min(B_e, w_e * S(u))` before unit conversion.
    The range is `topoB ∈ [0, +∞]`. On a dead unfed pure-router cycle
    with zero steady-state supply, `coreWorldOutTopoB` accurately preserves the exact fixed point `0`. -/
def coreWorldOutTopoB {nM nC nCV : Nat} (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) (w : Fin nCV) : Bandwidth Rat :=
  let sup := coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges
  let activeIn := edges.filter (fun ce => decide (ce.toNode = w ∧ 0 < ce.weight))
  let inCapRaw : Bandwidth Rat :=
    if activeIn.isEmpty then .infinite
    else activeIn.foldl (fun acc ce =>
      let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (sup ce.fromNode))
      let converted :=
        match clex.routes (slotMeasure ce.fromNode) (slotMeasure w) with
        | some rt => bwScalePos rt.rateProd srcShare
        | none => .infinite
      bwAdd acc converted) (.finite 0)
  let flowCap := coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges w
  bwMin inCapRaw flowCap

private def mergeInfEdge {n : Nat} (u v : Fin n) (ex : Option ExitKind) (w : Rat) (nextId : Nat) :
    List (CoreEdge n) → List (CoreEdge n) × Nat
  | [] => ([⟨nextId, u, v, ex, w, .infinite⟩], nextId + 1)
  | c :: cs =>
    if c.fromNode = u ∧ c.toNode = v ∧ c.exit = ex ∧ c.bandwidth = .infinite then
      ({ c with weight := c.weight + w } :: cs, nextId)
    else
      let rest := mergeInfEdge u v ex w nextId cs
      (c :: rest.1, rest.2)

/-- Sum stateless parallel weights at the first occurrence. Each finite pipe owns a distinct buffer. -/
def addOrMergeInfEdge {nCV : Nat} (acc : List (CoreEdge nCV) × Nat)
    (fromNode toNode : Fin nCV) (exit : Option ExitKind) (weight : Rat) (bandwidth : Bandwidth Rat) :
    List (CoreEdge nCV) × Nat :=
  match bandwidth with
  | .infinite => mergeInfEdge fromNode toNode exit weight acc.2 acc.1
  | .finite b => (acc.1 ++ [⟨acc.2, fromNode, toNode, exit, weight, .finite b⟩], acc.2 + 1)

/-- Surface edges leave the action slot of a split LIF node and the entry slot otherwise. -/
def lowerOutSlot {nM nC nV : Nat} (nodes : Fin nV → NodeDef nM nC) (u : Fin nV) : Fin (2 * nV) :=
  if (nodes u).conceptId.isSome && decide ((nodes u).threshold > 0) then
    ⟨nV + u.val, by omega⟩
  else ⟨u.val, by omega⟩

/-- Lower surface channels before allocating any LIF-to-world bridges. -/
def lowerIntEdges {nM nC nV : Nat} (g : FlowGraph nM nC nV) : List (CoreEdge (2 * nV)) × Nat :=
  g.edges.foldl (fun acc e => addOrMergeInfEdge acc (lowerOutSlot g.nodes e.fromNode)
    ⟨e.toNode.val, by omega⟩ e.exit e.weight e.bandwidth) ([], 0)

/-- Lower with surface entry order intact, summing parallel infinite-bandwidth weights before
computing topology, allocating bridges or executing any callbacks. -/
def lowerGraph {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) :
    CoreGraph nM nC (2 * nV) :=
  let isSplit (v : Fin nV) : Bool := isWorldActionNode g v && decide ((g.nodes v).threshold > 0)
  let entrySlot (v : Fin nV) : Fin (2 * nV) := ⟨v.val, by omega⟩
  let outSlot := lowerOutSlot g.nodes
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
  let (intEdges, nextEid) := lowerIntEdges g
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
    coreDrainCapExact clex slotMeasure isRouterSlot isWorldOutSlot allEdges u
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

private theorem addOrMergeInfEdge_twice {n : Nat} (acc : List (CoreEdge n) × Nat)
    (u v : Fin n) (ex : Option ExitKind) (a b : Rat) :
    addOrMergeInfEdge (addOrMergeInfEdge acc u v ex a .infinite) u v ex b .infinite =
      addOrMergeInfEdge acc u v ex (a + b) .infinite := by
  obtain ⟨cs, i⟩ := acc
  simp only [addOrMergeInfEdge]
  induction cs with
  | nil => simp [mergeInfEdge]
  | cons c cs ih =>
    by_cases h : c.fromNode = u ∧ c.toNode = v ∧ c.exit = ex ∧ c.bandwidth = .infinite
    · simp [mergeInfEdge, h, Rat.add_assoc]
    · simp only [mergeInfEdge, h, ↓reduceIte, ih]

theorem lowerIntEdges_parallel_inf {nM nC nV : Nat} (g : FlowGraph nM nC nV)
    (pre post : List (EdgeDef nV)) (u v : Fin nV) (ex : Option ExitKind) (a b : Rat) :
    lowerIntEdges { g with edges := pre ++ ⟨u, v, ex, a, .infinite⟩ :: ⟨u, v, ex, b, .infinite⟩ :: post } =
    lowerIntEdges { g with edges := pre ++ ⟨u, v, ex, a + b, .infinite⟩ :: post } := by
  simp only [lowerIntEdges, List.foldl_append, List.foldl_cons, addOrMergeInfEdge_twice]

/-- All remaining lowering decisions depend only on nodes, surface entry order and internal edges. -/
theorem lowerGraph_congr {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    {g₁ g₂ : FlowGraph nM nC nV} (hn : g₁.nodes = g₂.nodes)
    (hi : canonicalAutoInNodes clex g₁ = canonicalAutoInNodes clex g₂)
    (he : lowerIntEdges g₁ = lowerIntEdges g₂) :
    lowerGraph clex g₁ = lowerGraph clex g₂ := by
  unfold lowerGraph isWorldActionNode
  rw [hi, he, hn]

/-- Replacing one infinite-bandwidth edge by any nonempty adjacent list of parallel edges
with the same total weight preserves the internal edges and next ID exactly. If the surface
automatic `IN` order is unchanged, the entire Core IR is identical. Every adapter then observes
the same execution and callback trace, including the weighted lists passed to `mergeLoci`. -/
@[ogmr_prop core_ir_lowering 40 "Exact Lowering Under Parallel Infinite-Bandwidth Subdivision"]
theorem lowerGraph_parallel_inf_merge {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) (pre post : List (EdgeDef nV)) (u v : Fin nV)
    (ex : Option ExitKind) (w : Rat) (ws : List Rat) :
    let edge := fun a => (⟨u, v, ex, a, .infinite⟩ : EdgeDef nV)
    let split := { g with edges := pre ++ edge w :: (ws.map edge ++ post) }
    let single := { g with edges := pre ++ edge (w + ws.sum) :: post }
    lowerIntEdges split = lowerIntEdges single ∧
      (canonicalAutoInNodes clex split = canonicalAutoInNodes clex single →
        lowerGraph clex split = lowerGraph clex single) := by
  intro edge split single
  suffices h : lowerIntEdges split = lowerIntEdges single from
    ⟨h, fun hi => lowerGraph_congr clex rfl hi h⟩
  dsimp only [split, single, edge]
  induction ws generalizing w with
  | nil => simp [Rat.add_zero]
  | cons a ws ih =>
    simp only [List.map_cons, List.cons_append, List.sum_cons, ← Rat.add_assoc]
    rw [lowerIntEdges_parallel_inf g pre _ u v ex w a, ih]

/-- Core derives a read-only, transitive, unit-consistent topological bottleneck bandwidth
`topologyBandwidth` across stateless routers and presents it as a hint to `openChannel`
(the Adapter retains full authority to return any effective bandwidth
$B_{\text{eff}} \in [0, +\infty]$):

- **Entry `IN` node**: $\in [0, +\infty]$, the exact greatest fixed-point downstream drain cap
  $\min$ over active outgoing edges of $B_e / w_e$ (recursively traversing stateless routers and
  scaling across measure conversions via the canonical APSP rate $R^*$).
- **Action `OUT` node**: $\in [0, +\infty]$, $\min(\text{transitive supply cap}, \text{transitive FLOW drain cap})$,
  where each active edge from $u$ is limited by its share of upstream supply $S(u)$ before conversion.
  The incoming cap is $\sum_{e=(u,v),\,w_e>0} \min(B_e,w_e S(u)) \cdot R^*(m_u \to m_v)$ (with $+\infty$ when unthrottled, and exact $0$ on a dead
  unfed pure-router cycle whose steady-state supply fixed point is $0$). -/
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

/-- Non-negative topological bandwidth predicate (`0 ≤ q` or `+∞`): all reachable boundaries carry
    strictly positive `validInternalBandwidth`, while dead unfed cyclic router SCCs preserve exact `0`. -/
def validTopoBandwidth (b : Bandwidth Rat) : Bool :=
  match b with
  | .infinite => true
  | .finite q => decide (0 ≤ q)

def CoreGraphValid {nM nC nCV : Nat} (cg : CoreGraph nM nC nCV) : Prop :=
  (∀ v : Fin nCV, match cg.nodes v with
    | .router _ => True
    | .lif _ theta gamma => (0 : Rat) < theta ∧ (0 : Rat) ≤ gamma
    | .worldOut _ _ _ topoB => validTopoBandwidth topoB = true) ∧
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

private theorem coreDrainCapStep_valid {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true)
    (cur : Fin nCV → Bandwidth Rat) (hCur : ∀ u, validInternalBandwidth (cur u) = true)
    (u : Fin nCV) :
    validInternalBandwidth (coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges cur u) = true := by
  unfold coreDrainCapStep
  have hfold : ∀ (es : List (CoreEdge nCV)) (acc : Bandwidth Rat),
      (∀ ce ∈ es, ce ∈ edges ∧ (0 : Rat) < ce.weight) →
      validInternalBandwidth acc = true →
      validInternalBandwidth (es.foldl (fun a ce =>
        let downCap : Bandwidth Rat :=
          if isRouter ce.toNode then
            match clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
            | some rt => bwDivPos rt.rateProd (cur ce.toNode)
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
        | some rt => exact bwDivPos_valid (clex.route_rateProd_pos _ _ rt hrt) (hCur ce.toNode)
      · rfl
  apply hfold _ .infinite _ rfl
  intro ce hmem
  rw [List.mem_filter] at hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
  exact ⟨hmem.1, hmem.2.1.2⟩

private theorem coreDrainCap_valid {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) :
    ∀ (k : Nat) (u : Fin nCV),
      validInternalBandwidth (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k u) = true := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro u
    have h := coreDrainCapStep_valid clex slotMeasure isRouter isWorldOutSlot edges hEdges _ ih u
    cases k <;> simp only [coreDrainCap, coreDrainCapRow, Vector.getElem_ofFn, Vector.getElem_replicate, Fin.eta] at h ⊢ <;> exact h

def bwLe : Bandwidth Rat → Bandwidth Rat → Prop
  | _, .infinite => True
  | .infinite, .finite _ => False
  | .finite x, .finite y => x ≤ y

private theorem bwLe_refl (a : Bandwidth Rat) : bwLe a a := by
  cases a with | infinite => trivial | finite x => exact Rat.le_refl

private theorem bwLe_trans {a b c : Bandwidth Rat} (h1 : bwLe a b) (h2 : bwLe b c) : bwLe a c := by
  cases a with
  | infinite => cases b with | infinite => exact h2 | finite _ => exact False.elim h1
  | finite x =>
    cases b with
    | infinite => cases c with | infinite => trivial | finite _ => exact False.elim h2
    | finite y => cases c with | infinite => trivial | finite z => exact Rat.le_trans h1 h2

private theorem bwLe_antisymm {a b : Bandwidth Rat} (h1 : bwLe a b) (h2 : bwLe b a) : a = b := by
  cases a with
  | infinite => cases b with | infinite => rfl | finite _ => exact False.elim h1
  | finite x =>
    cases b with
    | infinite => exact False.elim h2
    | finite y => congr 1; exact Rat.le_antisymm h1 h2

private theorem bwLe_total (a b : Bandwidth Rat) : bwLe a b ∨ bwLe b a := by
  cases a with
  | infinite => exact Or.inr trivial
  | finite x =>
    cases b with
    | infinite => exact Or.inl trivial
    | finite y =>
      by_cases h : x ≤ y
      · exact Or.inl h
      · exact Or.inr (Rat.le_of_lt (Rat.not_le.mp h))

private theorem bwMin_le_left (a b : Bandwidth Rat) : bwLe (bwMin a b) a := by
  cases a with
  | infinite => trivial
  | finite x =>
    cases b with
    | infinite => exact Rat.le_refl
    | finite y =>
      simp only [bwMin, bwLe]
      split
      · exact Rat.le_refl
      · rename_i h; exact Rat.le_of_lt (Rat.not_le.mp h)

private theorem bwMin_le_right (a b : Bandwidth Rat) : bwLe (bwMin a b) b := by
  cases a with
  | infinite => cases b with | infinite => trivial | finite _ => exact Rat.le_refl
  | finite x =>
    cases b with
    | infinite => trivial
    | finite y =>
      simp only [bwMin, bwLe]
      split
      · assumption
      · exact Rat.le_refl

private theorem le_bwMin {c a b : Bandwidth Rat} (ha : bwLe c a) (hb : bwLe c b) : bwLe c (bwMin a b) := by
  cases a with
  | infinite => exact hb
  | finite x =>
    cases b with
    | infinite => exact ha
    | finite y =>
      simp only [bwMin]
      split <;> assumption

private theorem bwMin_mono {a1 a2 b1 b2 : Bandwidth Rat} (ha : bwLe a1 a2) (hb : bwLe b1 b2) :
    bwLe (bwMin a1 b1) (bwMin a2 b2) :=
  le_bwMin (bwLe_trans (bwMin_le_left a1 b1) ha) (bwLe_trans (bwMin_le_right a1 b1) hb)

private theorem bwScalePos_mono {r : Rat} (hr : (0 : Rat) < r) {a b : Bandwidth Rat} (h : bwLe a b) :
    bwLe (bwScalePos r a) (bwScalePos r b) := by
  cases a with
  | infinite => cases b with | infinite => trivial | finite _ => exact False.elim h
  | finite x =>
    cases b with
    | infinite => trivial
    | finite y =>
      simp only [bwScalePos, bwLe] at h ⊢
      exact mul_le_mul_of_nonneg_left (α := Rat) h (Rat.le_of_lt hr)

private theorem bwDivPos_mono {r : Rat} (hr : (0 : Rat) < r) {a b : Bandwidth Rat} (h : bwLe a b) :
    bwLe (bwDivPos r a) (bwDivPos r b) := by
  cases a with
  | infinite => cases b with | infinite => trivial | finite _ => exact False.elim h
  | finite x =>
    cases b with
    | infinite => trivial
    | finite y =>
      simp only [bwDivPos, bwLe] at h ⊢
      have hinv : (0 : Rat) ≤ r⁻¹ := (OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hr, Rat.ne_of_lt hr⟩).1
      rw [Rat.div_def, Rat.div_def, Rat.mul_comm x r⁻¹, Rat.mul_comm y r⁻¹]
      exact mul_le_mul_of_nonneg_left (α := Rat) h hinv

private theorem bwScalePos_bwMin {r : Rat} (hr : (0 : Rat) < r) (a b : Bandwidth Rat) :
    bwScalePos r (bwMin a b) = bwMin (bwScalePos r a) (bwScalePos r b) := by
  apply bwLe_antisymm
  · exact le_bwMin (bwScalePos_mono hr (bwMin_le_left a b)) (bwScalePos_mono hr (bwMin_le_right a b))
  · cases a with
    | infinite => exact bwMin_le_right _ _
    | finite x =>
      cases b with
      | infinite => exact bwMin_le_left _ _
      | finite y =>
        simp only [bwMin, bwScalePos, bwLe]
        by_cases hxy : x ≤ y
        · have hrxy : r * x ≤ r * y := mul_le_mul_of_nonneg_left (α := Rat) hxy (Rat.le_of_lt hr)
          simp [hxy, hrxy]
        · have hyx : y ≤ x := Rat.le_of_lt (Rat.not_le.mp hxy)
          have hryx : r * y ≤ r * x := mul_le_mul_of_nonneg_left (α := Rat) hyx (Rat.le_of_lt hr)
          by_cases hrx : r * x ≤ r * y
          · have heq : r * x = r * y := Rat.le_antisymm hrx hryx
            simp [hxy, heq]
          · simp [hxy, hrx]

private theorem rat_mul_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) ≤ b) : (0 : Rat) ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left (α := Rat) hb ha
  change a * 0 ≤ a * b at h
  rwa [Rat.mul_zero] at h

private theorem rat_mul_left_cancel {c a b : Rat} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 := congrArg (c⁻¹ * ·) h
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hc, Rat.one_mul, Rat.one_mul] at h1
  exact h1

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (a b : List α), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, b, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hxb : x ∈ b := hsub x (List.Mem.head _)
    have hlen_er := List.length_erase_of_mem hxb
    have hsub_er : ∀ y ∈ xs, y ∈ b.erase x := by
      intro y hy
      have hne : y ≠ x := fun he => hnd.1 (he ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.Mem.tail _ hy))
    have hih := nodup_length_le_of_subset xs (b.erase x) hnd.2 hsub_er
    have hb_pos : 0 < b.length := List.length_pos_of_mem hxb
    simp only [List.length_cons]; omega

private theorem bwScalePos_nonneg {r : Rat} (hr : (0 : Rat) ≤ r) {b : Bandwidth Rat}
    (hb : validTopoBandwidth b = true) : validTopoBandwidth (bwScalePos r b) = true := by
  cases b with
  | infinite => rfl
  | finite x =>
    simp only [bwScalePos, validTopoBandwidth, decide_eq_true_eq] at hb ⊢
    exact rat_mul_nonneg hr hb

private theorem bwMin_nonneg {a b : Bandwidth Rat}
    (ha : validTopoBandwidth a = true) (hb : validTopoBandwidth b = true) :
    validTopoBandwidth (bwMin a b) = true := by
  cases a with
  | infinite => exact hb
  | finite x =>
    cases b with
    | infinite => exact ha
    | finite y =>
      simp only [bwMin, validTopoBandwidth, decide_eq_true_eq] at ha hb ⊢
      split <;> assumption

private theorem bwAdd_nonneg {a b : Bandwidth Rat}
    (ha : validTopoBandwidth a = true) (hb : validTopoBandwidth b = true) :
    validTopoBandwidth (bwAdd a b) = true := by
  cases a with
  | infinite => rfl
  | finite x =>
    cases b with
    | infinite => rfl
    | finite y =>
      simp only [bwAdd, validTopoBandwidth, decide_eq_true_eq] at ha hb ⊢
      have h1 : (0 : Rat) + y ≤ x + y := by
        rw [Rat.add_comm 0 y, Rat.add_comm x y]
        exact (Rat.add_le_add_left (c := y)).mpr ha
      exact Rat.le_trans (by simpa [Rat.zero_add] using hb) h1

private theorem validInternalBandwidth_imp_topo {b : Bandwidth Rat}
    (h : validInternalBandwidth b = true) : validTopoBandwidth b = true := by
  cases b with
  | infinite => rfl
  | finite x =>
    simp only [validInternalBandwidth, validTopoBandwidth, decide_eq_true_eq] at h ⊢
    exact Rat.le_of_lt h

private theorem clex_route_valuation_bound {nM nC : Nat} (clex : CompiledLexicon nM nC) :
    ∃ val : Fin nM → Rat,
      (∀ m : Fin nM, (0 : Rat) < val m) ∧
      (∀ (u v : Fin nM) (rt : ConvRoute nM), clex.routes u v = some rt → rt.rateProd * val v ≤ val u) := by
  have hs := validateLexicon_sound clex.lexicon clex.valid
  have hE := hs.2.2.2.2.2.1
  have hVal := hs.2.2.2.2.2.2
  refine ⟨bf clex.lexicon.converts nM, fun m => ?_, fun u v rt hrt => ?_⟩
  · have hp := hVal.1 m
    exact rat_lt_of_le_ne hp.1 hp.2
  · rw [CompiledLexicon.routes_eq] at hrt
    rcases compileApsp_sound clex.lexicon.converts u v rt hrt with ⟨w, hrtEq⟩
    rw [← hrtEq]
    have hwalk : ∀ {s t : Fin nM} (wk : Walk clex.lexicon.converts s t),
        walkRateProd wk * bf clex.lexicon.converts nM t ≤ bf clex.lexicon.converts nM s := by
      intro s t wk
      induction wk with
      | nil s =>
        change (1 : Rat) * bf clex.lexicon.converts nM s ≤ bf clex.lexicon.converts nM s
        rw [Rat.one_mul]; exact Rat.le_refl
      | @cons s m t e he hu hv rest ih =>
        subst hu; subst hv
        have hve := hVal.2 e he
        have hEdgeValid := hE e he
        have hloss_nn : (0 : Rat) ≤ e.loss * bf clex.lexicon.converts nM e.u :=
          rat_mul_nonneg hEdgeValid.2.1 (hVal.1 e.u).1
        have hstep : e.rate * bf clex.lexicon.converts nM e.v ≤ bf clex.lexicon.converts nM e.u := by
          have h1 : (0 : Rat) + e.rate * bf clex.lexicon.converts nM e.v ≤
              e.loss * bf clex.lexicon.converts nM e.u + e.rate * bf clex.lexicon.converts nM e.v := by
            rw [Rat.add_comm 0, Rat.add_comm (e.loss * _)]
            exact (Rat.add_le_add_left (c := e.rate * bf clex.lexicon.converts nM e.v)).mpr hloss_nn
          rw [Rat.zero_add] at h1
          exact Rat.le_trans h1 hve
        change (e.rate * walkRateProd rest) * bf clex.lexicon.converts nM t ≤ bf clex.lexicon.converts nM e.u
        rw [Rat.mul_assoc]
        have h2 : e.rate * (walkRateProd rest * bf clex.lexicon.converts nM t) ≤
            e.rate * bf clex.lexicon.converts nM e.v :=
          mul_le_mul_of_nonneg_left (α := Rat) ih hEdgeValid.1.1
        exact Rat.le_trans h2 hstep
    exact hwalk w

private theorem coreDrainCapStep_mono {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (f g : Fin nCV → Bandwidth Rat) (hfg : ∀ u, bwLe (f u) (g u)) (u : Fin nCV) :
    bwLe (coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges f u)
         (coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges g u) := by
  unfold coreDrainCapStep
  have hfold : ∀ (es : List (CoreEdge nCV)) (a1 a2 : Bandwidth Rat),
      (∀ ce ∈ es, (0 : Rat) < ce.weight) → bwLe a1 a2 →
      bwLe (es.foldl (fun acc ce =>
        let downCap : Bandwidth Rat :=
          if isRouter ce.toNode then
            match clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
            | some rt => bwDivPos rt.rateProd (f ce.toNode)
            | none => .infinite
          else .infinite
        bwMin acc (bwDivPos ce.weight (bwMin ce.bandwidth downCap))) a1)
      (es.foldl (fun acc ce =>
        let downCap : Bandwidth Rat :=
          if isRouter ce.toNode then
            match clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
            | some rt => bwDivPos rt.rateProd (g ce.toNode)
            | none => .infinite
          else .infinite
        bwMin acc (bwDivPos ce.weight (bwMin ce.bandwidth downCap))) a2) := by
    intro es; induction es with
    | nil => intro a1 a2 _ ha; exact ha
    | cons ce es ih =>
      intro a1 a2 hes ha
      simp only [List.foldl_cons]
      apply ih _ _ (fun x hx => hes x (List.Mem.tail _ hx))
      apply bwMin_mono ha
      apply bwDivPos_mono (hes ce (List.Mem.head _))
      apply bwMin_mono (bwLe_refl _)
      split
      · cases hrt : clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
        | none => trivial
        | some rt => exact bwDivPos_mono (clex.route_rateProd_pos _ _ rt hrt) (hfg ce.toNode)
      · trivial
  apply hfold _ .infinite .infinite _ trivial
  intro ce hmem
  rw [List.mem_filter] at hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
  exact hmem.2.1.2

theorem coreDrainCap_zero {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV)) :
    coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges 0 = fun _ => .infinite := rfl

theorem coreDrainCap_succ_eq {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (k : Nat) (u : Fin nCV) :
    coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges (k + 1) u =
      coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges
        (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k) u := by
  cases k <;> simp only [coreDrainCap, coreDrainCapRow, Vector.getElem_ofFn, Vector.getElem_replicate, Fin.eta]

private theorem coreDrainCap_antitone {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV)) :
    ∀ (k : Nat) (u : Fin nCV),
      bwLe (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges (k + 1) u)
           (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k u) := by
  intro k; induction k with
  | zero => intro u; simp [coreDrainCap, bwLe]
  | succ k ih =>
    intro u
    rw [coreDrainCap_succ_eq, coreDrainCap_succ_eq]
    exact coreDrainCapStep_mono clex slotMeasure isRouter isWorldOutSlot edges _ _ ih u

private theorem coreDrainCap_antitone_le {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV)) :
    ∀ {k j : Nat}, k ≤ j → ∀ u : Fin nCV,
      bwLe (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges j u)
           (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k u) := by
  intro k j hkj
  induction hkj with
  | refl => intro u; exact bwLe_refl _
  | step _ ih => intro u; exact bwLe_trans (coreDrainCap_antitone _ _ _ _ _ _ u) (ih u)

private theorem foldl_bwMin_le_of_mem {α : Type} (f : α → Bandwidth Rat)
    (es : List α) (acc : Bandwidth Rat) :
    bwLe (es.foldl (fun a x => bwMin a (f x)) acc) acc ∧
    ∀ x ∈ es, bwLe (es.foldl (fun a y => bwMin a (f y)) acc) (f x) := by
  induction es generalizing acc with
  | nil => exact ⟨bwLe_refl _, fun _ h => by cases h⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have h := ih (bwMin acc (f y))
    refine ⟨bwLe_trans h.1 (bwMin_le_left acc (f y)), fun x hx => ?_⟩
    cases hx with
    | head => exact bwLe_trans h.1 (bwMin_le_right acc (f y))
    | tail _ hmem => exact h.2 x hmem

private theorem le_foldl_bwMin {α : Type} (f : α → Bandwidth Rat)
    (es : List α) (acc lb : Bandwidth Rat)
    (hacc : bwLe lb acc) (hes : ∀ x ∈ es, bwLe lb (f x)) :
    bwLe lb (es.foldl (fun a x => bwMin a (f x)) acc) := by
  induction es generalizing acc with
  | nil => exact hacc
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih (bwMin acc (f y)) (le_bwMin hacc (hes y (List.Mem.head _)))
      (fun x hx => hes x (List.Mem.tail _ hx))

private theorem list_min_exists {α : Type} (f : α → Bandwidth Rat) :
    ∀ (xs : List α), xs ≠ [] → ∃ x ∈ xs, ∀ y ∈ xs, bwLe (f x) (f y)
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.Mem.head _, fun y hy => by
      simp only [List.mem_singleton] at hy; rw [hy]; exact bwLe_refl _⟩
  | a :: b :: rest, _ => by
    rcases list_min_exists f (b :: rest) (by simp) with ⟨m, hm, hle⟩
    rcases bwLe_total (f a) (f m) with ham | hma
    · refine ⟨a, List.Mem.head _, fun y hy => ?_⟩
      cases hy with
      | head => exact bwLe_refl _
      | tail _ hy' => exact bwLe_trans ham (hle y hy')
    · refine ⟨m, List.Mem.tail _ hm, fun y hy => ?_⟩
      cases hy with
      | head => exact hma
      | tail _ hy' => exact hle y hy'

/-- **General Executable Bellman-Ford Convergence Theorem (`coreDrainCap_stabilizes_of_valid`)**:
    For ANY arbitrage-free `CompiledLexicon` and ANY edge list with edge weights `≤ 1` and
    strictly positive internal bandwidths (in particular EVERY validated `FlowGraph`), the
    executable Bellman-Ford drain solver `coreDrainCap` unconditionally attains its exact
    greatest fixed point within `nCV` steps — via valuation-scaled potential monotonicity
    (`V(u) / (w * r * V(v)) ≥ 1` on every edge). -/
theorem coreDrainCap_stabilizes_of_valid {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdgesW : ∀ ce ∈ edges, ce.weight ≤ 1)
    (hEdgesBw : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) :
    ∀ u : Fin nCV,
      coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges
        (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges nCV) u =
      coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges nCV u := by
  rcases clex_route_valuation_bound clex with ⟨V, hVpos, hVrt⟩
  let D := coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges
  let DV (k : Nat) (u : Fin nCV) : Bandwidth Rat := bwScalePos (V (slotMeasure u)) (D k u)
  -- Key valuation-scaled lower bound: for any edge u -> v, V(u) * (b / (w * r)) ≥ V(v) * b when b ≥ 0
  have hEdgeScaleGe : ∀ (u v : Fin nCV) (w : Rat) (rt : ConvRoute nM) (b : Bandwidth Rat),
      (0 : Rat) < w → w ≤ 1 → clex.routes (slotMeasure u) (slotMeasure v) = some rt →
      validInternalBandwidth b = true →
      bwLe (bwScalePos (V (slotMeasure v)) b)
           (bwScalePos (V (slotMeasure u)) (bwDivPos w (bwDivPos rt.rateProd b))) := by
    intro u v w rt b hwpos hw1 hrt hb
    cases b with
    | infinite => trivial
    | finite q =>
      simp only [validInternalBandwidth, decide_eq_true_eq] at hb
      simp only [bwScalePos, bwDivPos, bwLe]
      have hrtPos : (0 : Rat) < rt.rateProd := clex.route_rateProd_pos _ _ rt hrt
      have hwrPos : (0 : Rat) < w * rt.rateProd :=
        rat_lt_of_le_ne (OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt hwpos, Rat.ne_of_lt hwpos⟩
          ⟨Rat.le_of_lt hrtPos, Rat.ne_of_lt hrtPos⟩).1
          (OGMR.mul_pos (α := Rat) ⟨Rat.le_of_lt hwpos, Rat.ne_of_lt hwpos⟩
          ⟨Rat.le_of_lt hrtPos, Rat.ne_of_lt hrtPos⟩).2
      have hwr_le : w * rt.rateProd * V (slotMeasure v) ≤ V (slotMeasure u) := by
        rw [Rat.mul_assoc]
        have h1 : w * (rt.rateProd * V (slotMeasure v)) ≤ 1 * (rt.rateProd * V (slotMeasure v)) := by
          have hrVnn : (0 : Rat) ≤ rt.rateProd * V (slotMeasure v) :=
            rat_mul_nonneg (Rat.le_of_lt hrtPos) (Rat.le_of_lt (hVpos _))
          rw [Rat.mul_comm w, Rat.mul_comm (1 : Rat)]
          exact mul_le_mul_of_nonneg_left (α := Rat) hw1 hrVnn
        rw [Rat.one_mul] at h1
        exact Rat.le_trans h1 (hVrt _ _ rt hrt)
      -- Multiply both sides of `V v * q ≤ V u * ((q / r) / w)` using `w * r * V v ≤ V u`
      have hqnn : (0 : Rat) ≤ q := Rat.le_of_lt hb
      have hmulq : (w * rt.rateProd * V (slotMeasure v)) * q ≤ V (slotMeasure u) * q := by
        rw [Rat.mul_comm _ q, Rat.mul_comm (V (slotMeasure u)) q]
        exact mul_le_mul_of_nonneg_left (α := Rat) hwr_le hqnn
      have hinv_nn : (0 : Rat) ≤ (w * rt.rateProd)⁻¹ :=
        (OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hwrPos, Rat.ne_of_lt hwrPos⟩).1
      have hscaled : (w * rt.rateProd)⁻¹ * ((w * rt.rateProd * V (slotMeasure v)) * q) ≤
          (w * rt.rateProd)⁻¹ * (V (slotMeasure u) * q) :=
        mul_le_mul_of_nonneg_left (α := Rat) hmulq hinv_nn
      have hlhs : (w * rt.rateProd)⁻¹ * ((w * rt.rateProd * V (slotMeasure v)) * q) = V (slotMeasure v) * q := by
        rw [← Rat.mul_assoc (w * rt.rateProd)⁻¹, ← Rat.mul_assoc (w * rt.rateProd)⁻¹]
        have hne : w * rt.rateProd ≠ 0 := Rat.ne_of_gt hwrPos
        rw [Rat.inv_mul_cancel _ hne, Rat.one_mul]
      have hrhs : (w * rt.rateProd)⁻¹ * (V (slotMeasure u) * q) = V (slotMeasure u) * (q / rt.rateProd / w) := by
        have hwne : w ≠ 0 := Rat.ne_of_gt hwpos
        have hrne : rt.rateProd ≠ 0 := Rat.ne_of_gt hrtPos
        rw [Rat.div_def, Rat.div_def]
        have hinv_mul : (w * rt.rateProd)⁻¹ = rt.rateProd⁻¹ * w⁻¹ := by
          apply rat_mul_left_cancel (c := w * rt.rateProd) (Rat.ne_of_gt hwrPos)
          rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hwrPos)]
          symm
          calc (w * rt.rateProd) * (rt.rateProd⁻¹ * w⁻¹)
              = w * ((rt.rateProd * rt.rateProd⁻¹) * w⁻¹) := by
                rw [Rat.mul_assoc, Rat.mul_assoc]
            _ = w * (1 * w⁻¹) := by rw [Rat.mul_inv_cancel _ hrne]
            _ = w * w⁻¹ := by rw [Rat.one_mul]
            _ = 1 := Rat.mul_inv_cancel _ hwne
        rw [hinv_mul]
        calc (rt.rateProd⁻¹ * w⁻¹) * (V (slotMeasure u) * q)
            = V (slotMeasure u) * (q * (rt.rateProd⁻¹ * w⁻¹)) := by
              rw [Rat.mul_comm (rt.rateProd⁻¹ * w⁻¹), Rat.mul_assoc]
          _ = V (slotMeasure u) * (q * rt.rateProd⁻¹ * w⁻¹) := by
              rw [Rat.mul_assoc q rt.rateProd⁻¹ w⁻¹]
      rw [hlhs, hrhs] at hscaled
      exact hscaled
  -- Inductively settle `k` distinct vertices by step `k` (`∀ k ≤ nCV`)
  have hSettle : ∀ k : Nat, k ≤ nCV →
      ∃ S : List (Fin nCV), S.Nodup ∧ S.length = k ∧
        ∀ w ∈ S, ∀ j : Nat, k ≤ j → D j w = D k w := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], List.Pairwise.nil, rfl, fun _ h => by cases h⟩
    | succ k ih =>
      intro hk1
      rcases ih (Nat.le_of_succ_le hk1) with ⟨S, hSnd, hSlen, hSfix⟩
      let U : List (Fin nCV) := (List.finRange nCV).filter (fun x => !S.contains x)
      have hU_ne : U ≠ [] := by
        intro hUempty
        have hsub : ∀ x ∈ List.finRange nCV, x ∈ S := by
          intro x hx
          have hnot : x ∉ U := by rw [hUempty]; simp
          by_cases hxs : x ∈ S
          · exact hxs
          · exfalso; apply hnot
            simp only [U, List.mem_filter, Bool.not_eq_true']
            refine ⟨hx, ?_⟩
            cases hc : S.contains x with
            | false => rfl
            | true => exact False.elim (hxs (List.contains_iff_mem.mp hc))
        have hlen_le : (List.finRange nCV).length ≤ S.length :=
          nodup_length_le_of_subset (List.finRange nCV) S (List.nodup_finRange nCV) hsub
        simp only [List.length_finRange] at hlen_le
        omega
      rcases list_min_exists (DV (k + 1)) U hU_ne with ⟨wStar, hwStarU, hmin⟩
      have hwStarNotS : wStar ∉ S := by
        simp only [U, List.mem_filter, Bool.not_eq_true'] at hwStarU
        intro hmem
        have hct : S.contains wStar = true := List.contains_iff_mem.mpr hmem
        rw [hwStarU.2] at hct; cases hct
      -- Prove ∀ j ≥ k + 1, ∀ u ∈ U, DV (k + 1) wStar ≤ DV j u
      have hLower : ∀ (d : Nat) (u : Fin nCV), u ∈ U → bwLe (DV (k + 1) wStar) (DV (k + 1 + d) u) := by
        intro d; induction d with
        | zero => intro u hu; exact hmin u hu
        | succ d ihd =>
          intro u hu
          have hVuPos : (0 : Rat) < V (slotMeasure u) := hVpos _
          -- Express DV (k + 1 + d + 1) u via coreDrainCapStep
          have hStepEq : D (k + 1 + (d + 1)) u =
              coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges (D (k + 1 + d)) u := by
            have heq : k + 1 + (d + 1) = (k + 1 + d) + 1 := by omega
            rw [heq]; exact coreDrainCap_succ_eq clex slotMeasure isRouter isWorldOutSlot edges (k + 1 + d) u
          -- Also D (k + 1) u = coreDrainCapStep ... (D k) u
          have hStepK : D (k + 1) u =
              coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges (D k) u :=
            coreDrainCap_succ_eq clex slotMeasure isRouter isWorldOutSlot edges k u
          -- Every term in coreDrainCapStep at (k+1+d) scaled by V u is ≥ DV (k+1) wStar
          change bwLe (DV (k + 1) wStar) (bwScalePos (V (slotMeasure u)) (D (k + 1 + (d + 1)) u))
          rw [hStepEq]
          unfold coreDrainCapStep
          -- Pull bwScalePos inside foldl bwMin
          let relOut := edges.filter (fun ce =>
            decide (ce.fromNode = u ∧ 0 < ce.weight) &&
            (if isWorldOutSlot u then decide (ce.exit = some .flow) else true))
          let termAt (cur : Fin nCV → Bandwidth Rat) (ce : CoreEdge nCV) : Bandwidth Rat :=
            let downCap : Bandwidth Rat :=
              if isRouter ce.toNode then
                match clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
                | some rt => bwDivPos rt.rateProd (cur ce.toNode)
                | none => .infinite
              else .infinite
            bwDivPos ce.weight (bwMin ce.bandwidth downCap)
          have hFoldScale : ∀ (es : List (CoreEdge nCV)) (acc : Bandwidth Rat),
              bwScalePos (V (slotMeasure u)) (es.foldl (fun a ce => bwMin a (termAt (D (k + 1 + d)) ce)) acc) =
              es.foldl (fun a ce => bwMin a (bwScalePos (V (slotMeasure u)) (termAt (D (k + 1 + d)) ce)))
                (bwScalePos (V (slotMeasure u)) acc) := by
            intro es; induction es with
            | nil => intro _; rfl
            | cons ce es ihe =>
              intro acc; simp only [List.foldl_cons]
              rw [ihe, bwScalePos_bwMin hVuPos]
          change bwLe (DV (k + 1) wStar)
            (bwScalePos (V (slotMeasure u)) (relOut.foldl (fun a ce => bwMin a (termAt (D (k + 1 + d)) ce)) .infinite))
          rw [hFoldScale]
          apply le_foldl_bwMin
          · trivial
          · intro ce hceMem
            have hceFilt := hceMem
            simp only [relOut, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hceFilt
            have hceIn : ce ∈ edges := hceFilt.1
            have hceWPos : (0 : Rat) < ce.weight := hceFilt.2.1.2
            have hceWLe1 : ce.weight ≤ 1 := hEdgesW ce hceIn
            -- Compare against `termAt (D k) ce` which is ≥ D (k + 1) u
            have hDkTerm : bwLe (D (k + 1) u) (termAt (D k) ce) := by
              rw [hStepK]; unfold coreDrainCapStep
              exact (foldl_bwMin_le_of_mem (termAt (D k)) relOut .infinite).2 ce hceMem
            have hWStarLeU : bwLe (DV (k + 1) wStar) (bwScalePos (V (slotMeasure u)) (termAt (D k) ce)) :=
              bwLe_trans (hmin u hu) (bwScalePos_mono hVuPos hDkTerm)
            -- Case split on whether `ce.toNode ∈ S` or `ce.toNode ∈ U`
            by_cases hToS : ce.toNode ∈ S
            · have hFix : D (k + 1 + d) ce.toNode = D k ce.toNode := hSfix ce.toNode hToS (k + 1 + d) (by omega)
              have hTermEq : termAt (D (k + 1 + d)) ce = termAt (D k) ce := by
                simp only [termAt, hFix]
              rw [hTermEq]; exact hWStarLeU
            · have hToU : ce.toNode ∈ U := by
                simp only [U, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true']
                cases hc : S.contains ce.toNode with
                | false => rfl
                | true => exact False.elim (hToS (List.contains_iff_mem.mp hc))
              -- Expand `bwDivPos ce.weight (bwMin ce.bandwidth downCap)` = `bwMin (bwDivPos ce.weight ce.bandwidth) (bwDivPos ce.weight downCap)`
              have hDivMin : ∀ (a b : Bandwidth Rat),
                  bwDivPos ce.weight (bwMin a b) = bwMin (bwDivPos ce.weight a) (bwDivPos ce.weight b) := by
                intro a b
                apply bwLe_antisymm
                · exact le_bwMin (bwDivPos_mono hceWPos (bwMin_le_left a b)) (bwDivPos_mono hceWPos (bwMin_le_right a b))
                · cases a with
                  | infinite => exact bwMin_le_right _ _
                  | finite x =>
                    cases b with
                    | infinite => exact bwMin_le_left _ _
                    | finite y =>
                      simp only [bwMin, bwDivPos, bwLe]
                      have hinv : (0 : Rat) ≤ ce.weight⁻¹ :=
                        (OGMR.inv_pos (α := Rat) ⟨Rat.le_of_lt hceWPos, Rat.ne_of_lt hceWPos⟩).1
                      by_cases hxy : x ≤ y
                      · have hd : x / ce.weight ≤ y / ce.weight := by
                          rw [Rat.div_def, Rat.div_def, Rat.mul_comm x, Rat.mul_comm y]
                          exact mul_le_mul_of_nonneg_left (α := Rat) hxy hinv
                        simp [hxy, hd]
                      · have hyx : y ≤ x := Rat.le_of_lt (Rat.not_le.mp hxy)
                        have hd : y / ce.weight ≤ x / ce.weight := by
                          rw [Rat.div_def, Rat.div_def, Rat.mul_comm y, Rat.mul_comm x]
                          exact mul_le_mul_of_nonneg_left (α := Rat) hyx hinv
                        by_cases hdx : x / ce.weight ≤ y / ce.weight
                        · simp [hxy, Rat.le_antisymm hdx hd]
                        · simp [hxy, hdx]
              simp only [termAt] at hWStarLeU ⊢
              rw [hDivMin, bwScalePos_bwMin hVuPos]
              apply le_bwMin
              · rw [hDivMin, bwScalePos_bwMin hVuPos] at hWStarLeU
                exact bwLe_trans hWStarLeU (bwMin_le_left _ _)
              · split
                · cases hrt : clex.routes (slotMeasure u) (slotMeasure ce.toNode) with
                  | none => trivial
                  | some rt =>
                    have hValidTo : validInternalBandwidth (D (k + 1 + d) ce.toNode) = true :=
                      coreDrainCap_valid clex slotMeasure isRouter isWorldOutSlot edges hEdgesBw (k + 1 + d) ce.toNode
                    exact bwLe_trans (ihd ce.toNode hToU)
                      (hEdgeScaleGe u ce.toNode ce.weight rt (D (k + 1 + d) ce.toNode) hceWPos hceWLe1 hrt hValidTo)
                · trivial
      -- Now wStar is permanently settled from step k + 1 onwards!
      have hwStarFix : ∀ j : Nat, k + 1 ≤ j → D j wStar = D (k + 1) wStar := by
        intro j hj
        have hdj : j = k + 1 + (j - (k + 1)) := by omega
        have hgeV : bwLe (DV (k + 1) wStar) (DV j wStar) := by
          rw [hdj]; exact hLower (j - (k + 1)) wStar hwStarU
        have hleV : bwLe (DV j wStar) (DV (k + 1) wStar) :=
          bwScalePos_mono (hVpos _) (coreDrainCap_antitone_le _ _ _ _ _ hj wStar)
        have heqV : DV j wStar = DV (k + 1) wStar := bwLe_antisymm hleV hgeV
        -- Cancel strictly positive V (slotMeasure wStar)
        have hVp : (0 : Rat) < V (slotMeasure wStar) := hVpos _
        cases h1 : D j wStar with
        | infinite =>
          cases h2 : D (k + 1) wStar with
          | infinite => rfl
          | finite y => simp [DV, h1, h2, bwScalePos] at heqV
        | finite x =>
          cases h2 : D (k + 1) wStar with
          | infinite => simp [DV, h1, h2, bwScalePos] at heqV
          | finite y =>
            simp only [DV, h1, h2, bwScalePos, Bandwidth.finite.injEq] at heqV
            congr 1
            exact rat_mul_left_cancel (Rat.ne_of_gt hVp) heqV
      refine ⟨wStar :: S, List.nodup_cons.mpr ⟨hwStarNotS, hSnd⟩, by simp [hSlen], fun w hw j hj => ?_⟩
      cases hw with
      | head => exact hwStarFix j hj
      | tail _ hwS =>
        have h1 := hSfix w hwS j (Nat.le_trans (Nat.le_succ k) hj)
        have h2 := hSfix w hwS (k + 1) (Nat.le_succ k)
        rw [h1, h2]
  -- Apply at k = nCV: S has length nCV and is Nodup on Fin nCV, so every u ∈ S!
  rcases hSettle nCV (Nat.le_refl _) with ⟨S, hSnd, hSlen, hSfix⟩
  intro u
  have huS : u ∈ S := by
    by_cases hmem : u ∈ S
    · exact hmem
    · exfalso
      have hnd2 : (u :: S).Nodup := List.nodup_cons.mpr ⟨hmem, hSnd⟩
      have hsub : ∀ x ∈ (u :: S), x ∈ List.finRange nCV := fun x _ => List.mem_finRange x
      have hle := nodup_length_le_of_subset (u :: S) (List.finRange nCV) hnd2 hsub
      simp only [List.length_cons, hSlen, List.length_finRange] at hle
      omega
  rw [← coreDrainCap_succ_eq]
  exact hSfix u huS (nCV + 1) (Nat.le_succ nCV)

/-- On every graph with `weights ≤ 1` and positive bandwidths (including every validated `FlowGraph`),
    `coreDrainCapExact` equals `coreDrainCap ... nCV` directly (zero amplifying fallback). -/
theorem coreDrainCapExact_eq_of_valid {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdgesW : ∀ ce ∈ edges, ce.weight ≤ 1)
    (hEdgesBw : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) :
    coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges =
      coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges nCV := by
  have hstab := coreDrainCap_stabilizes_of_valid clex slotMeasure isRouter isWorldOutSlot edges hEdgesW hEdgesBw
  unfold coreDrainCapExact
  dsimp only
  have hany : ((List.finRange nCV).map (fun v =>
      decide (coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges
        (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges nCV) v ≠
        coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges nCV v))).any id = false := by
    cases h : ((List.finRange nCV).map (fun v =>
        decide (coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges
          (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges nCV) v ≠
          coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges nCV v))).any id with
    | false => rfl
    | true =>
      rw [List.any_eq_true] at h
      rcases h with ⟨b, hb, hbid⟩
      rw [List.mem_map] at hb
      rcases hb with ⟨v, _, rfl⟩
      simp only [id, decide_eq_true_eq] at hbid
      exact absurd (hstab v) hbid
  simp only [hany, Bool.not_false, ↓reduceIte]

/-- **General Executable Drain Greatest-Fixed-Point & Positivity Theorem (`coreDrainCapExact_fixedPoint_of_valid`)**:
    For every validated graph (`weights ≤ 1` and strictly positive internal bandwidths),
    `coreDrainCapExact` is unconditionally:
    1. An exact fixed point of `coreDrainCapStep`;
    2. The **greatest** pre-fixed point (dominating every `X ≤ coreDrainCapStep ... X`);
    3. Strictly positive (`> 0` or `+∞`) at every slot. -/
theorem coreDrainCapExact_fixedPoint_of_valid {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdgesW : ∀ ce ∈ edges, ce.weight ≤ 1)
    (hEdgesBw : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) :
    (∀ u : Fin nCV,
      coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges
        (coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges) u =
      coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges u) ∧
    (∀ (X : Fin nCV → Bandwidth Rat),
      (∀ u, bwLe (X u) (coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges X u)) →
      ∀ u, bwLe (X u) (coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges u)) ∧
    (∀ u : Fin nCV,
      validInternalBandwidth (coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges u) = true) := by
  rw [coreDrainCapExact_eq_of_valid clex slotMeasure isRouter isWorldOutSlot edges hEdgesW hEdgesBw]
  refine ⟨coreDrainCap_stabilizes_of_valid clex slotMeasure isRouter isWorldOutSlot edges hEdgesW hEdgesBw, ?_,
          coreDrainCap_valid clex slotMeasure isRouter isWorldOutSlot edges hEdgesBw nCV⟩
  intro X hX
  have hdom : ∀ k u, bwLe (X u) (coreDrainCap clex slotMeasure isRouter isWorldOutSlot edges k u) := by
    intro k; induction k with
    | zero => intro _; trivial
    | succ k ih =>
      intro u
      rw [coreDrainCap_succ_eq]
      exact bwLe_trans (hX u) (coreDrainCapStep_mono clex slotMeasure isRouter isWorldOutSlot edges X _ ih u)
  exact hdom nCV

private theorem coreDrainCapExact_nonneg {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) (u : Fin nCV) :
    validTopoBandwidth (coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges u) = true := by
  unfold coreDrainCapExact
  dsimp only
  split
  · exact validInternalBandwidth_imp_topo (coreDrainCap_valid clex slotMeasure isRouter isWorldOutSlot edges hEdges nCV u)
  · dsimp only; split
    · decide
    · exact validInternalBandwidth_imp_topo (coreDrainCap_valid clex slotMeasure isRouter isWorldOutSlot edges hEdges nCV u)

private theorem coreSupplyCapStep_nonneg {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true)
    (cur : Fin nCV → Bandwidth Rat) (hCur : ∀ u, validTopoBandwidth (cur u) = true) (u : Fin nCV) :
    validTopoBandwidth (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges cur u) = true := by
  unfold coreSupplyCapStep
  split
  · rfl
  · dsimp only; split
    · rfl
    · have hfold : ∀ (es : List (CoreEdge nCV)) (acc : Bandwidth Rat),
          (∀ ce ∈ es, ce ∈ edges ∧ (0 : Rat) < ce.weight) →
          validTopoBandwidth acc = true →
          validTopoBandwidth (es.foldl (fun a ce =>
            let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (cur ce.fromNode))
            let converted :=
              match clex.routes (slotMeasure ce.fromNode) (slotMeasure u) with
              | some rt => bwScalePos rt.rateProd srcShare
              | none => .infinite
            bwAdd a converted) acc) = true := by
        intro es; induction es with
        | nil => intro acc _ hacc; exact hacc
        | cons ce es ihe =>
          intro acc hes hacc; simp only [List.foldl_cons]
          apply ihe _ (fun x hx => hes x (List.Mem.tail _ hx))
          have hce := hes ce (List.Mem.head _)
          apply bwAdd_nonneg hacc
          have hsrc : validTopoBandwidth (bwMin ce.bandwidth (bwScalePos ce.weight (cur ce.fromNode))) = true :=
            bwMin_nonneg (validInternalBandwidth_imp_topo (hEdges ce hce.1))
              (bwScalePos_nonneg (Rat.le_of_lt hce.2) (hCur ce.fromNode))
          cases hrt : clex.routes (slotMeasure ce.fromNode) (slotMeasure u) with
          | none => rfl
          | some rt => exact bwScalePos_nonneg (Rat.le_of_lt (clex.route_rateProd_pos _ _ rt hrt)) hsrc
      apply hfold _ (.finite 0) _ (by decide)
      intro ce hmem
      rw [List.mem_filter] at hmem
      simp only [decide_eq_true_eq] at hmem
      exact ⟨hmem.1, hmem.2.2⟩

private theorem coreSupplyCap_nonneg {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) :
    ∀ (k : Nat) (u : Fin nCV),
      validTopoBandwidth (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges k u) = true := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro u
    have h := coreSupplyCapStep_nonneg clex slotMeasure isRouter isEntrySlot edges hEdges _ ih u
    cases k <;> simp only [coreSupplyCap, coreSupplyCapRow, Vector.getElem_ofFn, Vector.getElem_replicate, Fin.eta] at h ⊢ <;> exact h

private theorem supplyPolicyStep_nonneg {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (edges : List (CoreEdge nCV)) (activeRouters : List (Fin nCV))
    (prevS : Fin nCV → Bandwidth Rat) (u : Fin nCV) :
    validTopoBandwidth (supplyPolicyStep clex slotMeasure edges activeRouters prevS u) = true := by
  unfold supplyPolicyStep
  dsimp only
  split
  · rfl
  · rename_i i _
    split
    · rfl
    · simp only [validTopoBandwidth, decide_eq_true_eq]
      split
      · exact Rat.le_refl
      · rename_i hnot; exact Rat.not_lt.mp hnot

private theorem bwAdd_mono {a1 a2 b1 b2 : Bandwidth Rat} (ha : bwLe a1 a2) (hb : bwLe b1 b2) :
    bwLe (bwAdd a1 b1) (bwAdd a2 b2) := by
  cases a1 with
  | infinite =>
    cases a2 with
    | infinite => trivial
    | finite _ => exact False.elim ha
  | finite x1 =>
    cases a2 with
    | infinite => trivial
    | finite x2 =>
      cases b1 with
      | infinite =>
        cases b2 with
        | infinite => trivial
        | finite _ => exact False.elim hb
      | finite y1 =>
        cases b2 with
        | infinite => trivial
        | finite y2 =>
          simp only [bwAdd, bwLe] at ha hb ⊢
          have h1 : x1 + y1 ≤ x2 + y1 := by
            rw [Rat.add_comm x1, Rat.add_comm x2]
            exact (Rat.add_le_add_left (c := y1)).mpr ha
          have h2 : x2 + y1 ≤ x2 + y2 := (Rat.add_le_add_left (c := x2)).mpr hb
          exact Rat.le_trans h1 h2

private theorem coreSupplyCapStep_mono {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (f g : Fin nCV → Bandwidth Rat) (hfg : ∀ u, bwLe (f u) (g u)) (u : Fin nCV) :
    bwLe (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges f u)
         (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges g u) := by
  unfold coreSupplyCapStep
  split
  · trivial
  · dsimp only; split
    · trivial
    · have hfold : ∀ (es : List (CoreEdge nCV)) (a1 a2 : Bandwidth Rat),
          (∀ ce ∈ es, (0 : Rat) < ce.weight) → bwLe a1 a2 →
          bwLe (es.foldl (fun acc ce =>
            let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (f ce.fromNode))
            let converted :=
              match clex.routes (slotMeasure ce.fromNode) (slotMeasure u) with
              | some rt => bwScalePos rt.rateProd srcShare
              | none => .infinite
            bwAdd acc converted) a1)
          (es.foldl (fun acc ce =>
            let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (g ce.fromNode))
            let converted :=
              match clex.routes (slotMeasure ce.fromNode) (slotMeasure u) with
              | some rt => bwScalePos rt.rateProd srcShare
              | none => .infinite
            bwAdd acc converted) a2) := by
        intro es; induction es with
        | nil => intro a1 a2 _ ha; exact ha
        | cons ce es ih =>
          intro a1 a2 hes ha; simp only [List.foldl_cons]
          apply ih _ _ (fun x hx => hes x (List.Mem.tail _ hx))
          apply bwAdd_mono ha
          have hsrc := bwMin_mono (bwLe_refl ce.bandwidth)
            (bwScalePos_mono (hes ce (List.Mem.head _)) (hfg ce.fromNode))
          cases hrt : clex.routes (slotMeasure ce.fromNode) (slotMeasure u) with
          | none => trivial
          | some rt => exact bwScalePos_mono (clex.route_rateProd_pos _ _ rt hrt) hsrc
      apply hfold _ (.finite 0) (.finite 0) _ (bwLe_refl _)
      intro ce hmem
      rw [List.mem_filter] at hmem
      simp only [decide_eq_true_eq] at hmem
      exact hmem.2.2

theorem coreSupplyCap_zero {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV)) :
    coreSupplyCap clex slotMeasure isRouter isEntrySlot edges 0 = fun _ => .infinite := rfl

theorem coreSupplyCap_succ_eq {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (k : Nat) (u : Fin nCV) :
    coreSupplyCap clex slotMeasure isRouter isEntrySlot edges (k + 1) u =
      coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges
        (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges k) u := by
  cases k <;> simp only [coreSupplyCap, coreSupplyCapRow, Vector.getElem_ofFn, Vector.getElem_replicate, Fin.eta]

private theorem coreSupplyCapStep_off_active {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (cur : Fin nCV → Bandwidth Rat) (u : Fin nCV)
    (hoff : !(isRouter u && !isEntrySlot u &&
      !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty) = true) :
    coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges cur u = .infinite := by
  unfold coreSupplyCapStep
  cases hr : isRouter u <;> cases he : isEntrySlot u <;>
    cases hin : (edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty <;>
    simp_all

/-- **General Executable Supply Fixed-Point Soundness Theorem (`coreSupplyCapExact_fixedPoint_of_active`)**:
    1. Whenever `coreSupplyCapExact` satisfies `coreSupplyCapStep S u = S u` on `activeRouters`
       (checked as the stopping condition of `supplyPolicyLoop`), it satisfies the exact
       `coreSupplyCapStep` fixed-point equation at **all** `nCV` slots (routers, non-routers,
       entries, and zero-indegree slots).
    2. Whenever the `activeRouters.length`-step fast path converges (in particular on **every**
       acyclic router graph of any size), `coreSupplyCapExact` unconditionally attains the **exact
       greatest fixed point** of `coreSupplyCapStep`. -/
theorem coreSupplyCapExact_fixedPoint_of_active {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV)) :
    let activeRouters := (List.finRange nCV).filter (fun u =>
      isRouter u && !isEntrySlot u &&
      !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty)
    let S := coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges
    ((∀ u ∈ activeRouters, coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u = S u) →
      ∀ u : Fin nCV, coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u = S u) ∧
    (activeRoutersAcyclic edges activeRouters = true ∧
      activeRouters.all (fun u =>
        decide (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges
          (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length) u =
          coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length u)) = true →
      (∀ u : Fin nCV, coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u = S u) ∧
      (∀ (X : Fin nCV → Bandwidth Rat),
        (∀ u, bwLe (X u) (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges X u)) →
        ∀ u, bwLe (X u) (S u))) := by
  dsimp only
  let activeRouters := (List.finRange nCV).filter (fun u =>
    isRouter u && !isEntrySlot u &&
    !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty)
  have hS_off : ∀ u : Fin nCV, u ∉ activeRouters →
      coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges u = .infinite := by
    intro u hun
    have hoff : !(isRouter u && !isEntrySlot u &&
        !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty) = true := by
      cases hb : (isRouter u && !isEntrySlot u &&
        !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty) with
      | false => rfl
      | true => exact False.elim (hun (List.mem_filter.mpr ⟨List.mem_finRange u, hb⟩))
    unfold coreSupplyCapExact; dsimp only
    split
    · rfl
    · split
      · cases hlen : activeRouters.length with
        | zero => rfl
        | succ k =>
          rw [coreSupplyCap_succ_eq]
          exact coreSupplyCapStep_off_active clex slotMeasure isRouter isEntrySlot edges _ u hoff
      · generalize edges.length + 1 = fuel
        have hloop : ∀ (n : Nat) (cur : Fin nCV → Bandwidth Rat), cur u = .infinite →
            supplyPolicyLoop clex slotMeasure isRouter isEntrySlot edges activeRouters n cur u = .infinite := by
          intro n; induction n with
          | zero => intro cur hc; exact hc
          | succ n ih =>
            intro cur _
            unfold supplyPolicyLoop; dsimp only
            have hstep : supplyPolicyStep clex slotMeasure edges activeRouters cur u = .infinite := by
              unfold supplyPolicyStep; dsimp only
              have hnone : activeRouters.findIdx? (fun x => decide (x = u)) = none := by
                cases hf : activeRouters.findIdx? (fun x => decide (x = u)) with
                | none => rfl
                | some idx =>
                  rcases List.findIdx?_eq_some_iff_getElem.mp hf with ⟨hidx, hpred, _⟩
                  have hmem : activeRouters[idx]'hidx ∈ activeRouters := List.getElem_mem hidx
                  have heq : activeRouters[idx]'hidx = u := decide_eq_true_eq.mp hpred
                  rw [heq] at hmem
                  exact absurd hmem hun
              simp [hnone]
            split
            · exact hstep
            · exact ih _ hstep
        exact hloop fuel (fun _ => .infinite) rfl
  refine ⟨?_, ?_⟩
  · intro hact u
    by_cases hu : u ∈ activeRouters
    · exact hact u hu
    · have hoff : !(isRouter u && !isEntrySlot u &&
          !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty) = true := by
        cases hb : (isRouter u && !isEntrySlot u &&
          !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty) with
        | false => rfl
        | true => exact False.elim (hu (List.mem_filter.mpr ⟨List.mem_finRange u, hb⟩))
      rw [hS_off u hu, coreSupplyCapStep_off_active clex slotMeasure isRouter isEntrySlot edges _ u hoff]
  · intro hfast
    rcases hfast with ⟨hacyc, hconv⟩
    have hfastBool :
        (activeRoutersAcyclic edges activeRouters &&
          activeRouters.all (fun u =>
            decide (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges
              (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length) u =
              coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length u))) = true :=
      Bool.and_eq_true_iff.mpr ⟨hacyc, hconv⟩
    have hSeq : coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges =
        coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length := by
      unfold coreSupplyCapExact; dsimp only
      change (if activeRouters.isEmpty = true then fun _ => .infinite else
        if (activeRoutersAcyclic edges activeRouters &&
            activeRouters.all (fun u =>
              decide (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges
                (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length) u =
                coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length u))) = true
        then coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length
        else supplyPolicyLoop clex slotMeasure isRouter isEntrySlot edges activeRouters (edges.length + 1) (fun _ => .infinite)) =
        coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length
      by_cases hemp : activeRouters.isEmpty = true
      · have hlen : activeRouters.length = 0 := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp hemp)
        rw [ite_eq_left hemp, hlen]; rfl
      · rw [ite_eq_right hemp, ite_eq_left hfastBool]
    have hfp : ∀ u : Fin nCV,
        coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges
          (coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges) u =
        coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges u := by
      intro u
      by_cases hu : u ∈ activeRouters
      · rw [hSeq]
        exact decide_eq_true_eq.mp (List.all_eq_true.mp hconv u hu)
      · have hoff : !(isRouter u && !isEntrySlot u &&
            !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty) = true := by
          cases hb : (isRouter u && !isEntrySlot u &&
            !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty) with
          | false => rfl
          | true => exact False.elim (hu (List.mem_filter.mpr ⟨List.mem_finRange u, hb⟩))
        rw [hS_off u hu, coreSupplyCapStep_off_active clex slotMeasure isRouter isEntrySlot edges _ u hoff]
    refine ⟨hfp, ?_⟩
    intro X hX
    rw [hSeq]
    have hdom : ∀ k u, bwLe (X u) (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges k u) := by
      intro k; induction k with
      | zero => intro _; trivial
      | succ k ih =>
        intro u
        rw [coreSupplyCap_succ_eq]
        exact bwLe_trans (hX u) (coreSupplyCapStep_mono clex slotMeasure isRouter isEntrySlot edges X _ ih u)
    exact hdom activeRouters.length

private theorem coreSupplyCapExact_nonneg {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) (u : Fin nCV) :
    validTopoBandwidth (coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges u) = true := by
  unfold coreSupplyCapExact
  dsimp only
  split
  · rfl
  · split
    · exact coreSupplyCap_nonneg clex slotMeasure isRouter isEntrySlot edges hEdges _ u
    · have hloop : ∀ (k : Nat) (cur : Fin nCV → Bandwidth Rat),
          (∀ x, validTopoBandwidth (cur x) = true) →
          validTopoBandwidth (supplyPolicyLoop clex slotMeasure isRouter isEntrySlot edges
            ((List.finRange nCV).filter (fun u =>
              isRouter u && !isEntrySlot u &&
              !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty)) k cur u) = true := by
        intro k; induction k with
        | zero => intro cur hcur; exact hcur u
        | succ k ih =>
          intro cur _
          unfold supplyPolicyLoop
          dsimp only
          split
          · exact supplyPolicyStep_nonneg clex slotMeasure edges _ cur u
          · exact ih _ (fun x => supplyPolicyStep_nonneg clex slotMeasure edges _ cur x)
      exact hloop (edges.length + 1) (fun _ => .infinite) (fun _ => rfl)

private theorem coreWorldOutTopoB_valid {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC) (slotMeasure : Fin nCV → Fin nM)
    (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV))
    (hEdges : ∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) (w : Fin nCV) :
    validTopoBandwidth (coreWorldOutTopoB clex slotMeasure isRouter isWorldOutSlot isEntrySlot edges w) = true := by
  unfold coreWorldOutTopoB
  apply bwMin_nonneg
  · dsimp only
    split
    · rfl
    · have hsup := coreSupplyCapExact_nonneg clex slotMeasure isRouter isEntrySlot edges hEdges
      have hfold : ∀ (es : List (CoreEdge nCV)) (acc : Bandwidth Rat),
          (∀ ce ∈ es, ce ∈ edges ∧ (0 : Rat) < ce.weight) →
          validTopoBandwidth acc = true →
          validTopoBandwidth (es.foldl (fun a ce =>
            let srcShare := bwMin ce.bandwidth (bwScalePos ce.weight (coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges ce.fromNode))
            let converted :=
              match clex.routes (slotMeasure ce.fromNode) (slotMeasure w) with
              | some rt => bwScalePos rt.rateProd srcShare
              | none => .infinite
            bwAdd a converted) acc) = true := by
        intro es; induction es with
        | nil => intro acc _ hacc; exact hacc
        | cons ce es ihe =>
          intro acc hes hacc; simp only [List.foldl_cons]
          apply ihe _ (fun x hx => hes x (List.Mem.tail _ hx))
          have hce := hes ce (List.Mem.head _)
          apply bwAdd_nonneg hacc
          have hsrc : validTopoBandwidth (bwMin ce.bandwidth (bwScalePos ce.weight
              (coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges ce.fromNode))) = true :=
            bwMin_nonneg (validInternalBandwidth_imp_topo (hEdges ce hce.1))
              (bwScalePos_nonneg (Rat.le_of_lt hce.2) (hsup ce.fromNode))
          cases hrt : clex.routes (slotMeasure ce.fromNode) (slotMeasure w) with
          | none => rfl
          | some rt => exact bwScalePos_nonneg (Rat.le_of_lt (clex.route_rateProd_pos _ _ rt hrt)) hsrc
      apply hfold _ (.finite 0) _ (by decide)
      intro ce hmem
      rw [List.mem_filter] at hmem
      simp only [decide_eq_true_eq] at hmem
      exact ⟨hmem.1, hmem.2.2⟩
  · exact coreDrainCapExact_nonneg clex slotMeasure isRouter isWorldOutSlot edges hEdges w

def sumCoreEdgeWeights {nCV : Nat} (es : List (CoreEdge nCV)) : Rat :=
  es.foldl (fun acc e => acc + e.weight) 0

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

private theorem addOrMergeInfEdge_all {n : Nat} (acc : List (CoreEdge n) × Nat)
    (u v : Fin n) (ex : Option ExitKind) (w : Rat) (bw : Bandwidth Rat)
    (P : CoreEdge n → Prop) (hold : ∀ c ∈ acc.1, P c) (hnew : P ⟨acc.2, u, v, ex, w, bw⟩)
    (hadd : ∀ c, P c → P { c with weight := c.weight + w }) :
    ∀ c ∈ (addOrMergeInfEdge acc u v ex w bw).1, P c := by
  obtain ⟨cs, i⟩ := acc
  cases bw with
  | finite =>
    intro c hc
    simp only [addOrMergeInfEdge, List.mem_append, List.mem_singleton] at hc
    exact hc.elim (hold c) (fun h => h.symm ▸ hnew)
  | infinite =>
    simp only [addOrMergeInfEdge] at *
    induction cs with
    | nil => simpa [mergeInfEdge] using hnew
    | cons c cs ih =>
      rw [List.forall_mem_cons] at hold
      rw [mergeInfEdge]
      split
      · exact List.forall_mem_cons.mpr ⟨hadd c hold.1, hold.2⟩
      · exact List.forall_mem_cons.mpr ⟨hold.1, ih hold.2⟩

private theorem lowerIntEdges_all {nM nC nV : Nat} (g : FlowGraph nM nC nV)
    (P : CoreEdge (2 * nV) → Prop)
    (hnew : ∀ e ∈ g.edges, ∀ i, P ⟨i, lowerOutSlot g.nodes e.fromNode, ⟨e.toNode.val, by omega⟩,
      e.exit, e.weight, e.bandwidth⟩)
    (hadd : ∀ e ∈ g.edges, ∀ c, P c → P { c with weight := c.weight + e.weight }) :
    ∀ c ∈ (lowerIntEdges g).1, P c := by
  unfold lowerIntEdges
  refine List.foldlRecOn (motive := fun acc : List (CoreEdge (2 * nV)) × Nat => ∀ c ∈ acc.1, P c) _ _ (by simp) ?_
  intro acc ih e he
  exact addOrMergeInfEdge_all _ _ _ _ _ _ P ih (hnew e he _) (hadd e he)

private def FreshIds {n : Nat} (acc : List (CoreEdge n) × Nat) : Prop :=
  (acc.1.map CoreEdge.edgeId).Nodup ∧ ∀ i ∈ acc.1.map CoreEdge.edgeId, i < acc.2

private theorem freshIds_append {n : Nat} {acc : List (CoreEdge n) × Nat} (h : FreshIds acc)
    (c : CoreEdge n) (hc : c.edgeId = acc.2) : FreshIds (acc.1 ++ [c], acc.2 + 1) := by
  simp only [FreshIds, List.map_append, List.map_singleton, hc, List.nodup_append,
    List.mem_append, List.mem_singleton]
  refine ⟨⟨h.1, by simp, fun i hi j hj => hj ▸ Nat.ne_of_lt (h.2 i hi)⟩, ?_⟩
  rintro i (hi | rfl)
  · exact Nat.lt_succ_of_lt (h.2 i hi)
  · exact Nat.lt_succ_self _

private theorem addOrMergeInfEdge_ids {n : Nat} (acc : List (CoreEdge n) × Nat)
    (u v : Fin n) (ex : Option ExitKind) (w : Rat) (bw : Bandwidth Rat) (h : FreshIds acc) :
    FreshIds (addOrMergeInfEdge acc u v ex w bw) := by
  cases bw with
  | finite => exact freshIds_append h _ rfl
  | infinite =>
    obtain ⟨cs, i⟩ := acc
    have ids : (mergeInfEdge u v ex w i cs).1.map CoreEdge.edgeId = cs.map CoreEdge.edgeId ∧
        (mergeInfEdge u v ex w i cs).2 = i ∨
        (mergeInfEdge u v ex w i cs).1.map CoreEdge.edgeId = cs.map CoreEdge.edgeId ++ [i] ∧
        (mergeInfEdge u v ex w i cs).2 = i + 1 := by
      clear h
      induction cs with
      | nil => simp [mergeInfEdge]
      | cons c cs ih =>
        rw [mergeInfEdge]
        split
        · exact .inl ⟨rfl, rfl⟩
        · simpa only [List.map_cons, List.cons_append, List.cons.injEq, true_and] using ih
    unfold FreshIds addOrMergeInfEdge
    rcases ids with ⟨hm, hi⟩ | ⟨hm, hi⟩
    · simpa only [FreshIds, hm, hi] using h
    · have ha := freshIds_append h ⟨i, u, v, ex, w, .infinite⟩ rfl
      simpa only [FreshIds, List.map_append, List.map_singleton, hm, hi] using ha

private theorem sumCore_cons {n : Nat} (c : CoreEdge n) (cs : List (CoreEdge n)) :
    sumCoreEdgeWeights (c :: cs) = c.weight + sumCoreEdgeWeights cs := by
  unfold sumCoreEdgeWeights
  rw [List.foldl_cons, Rat.zero_add, foldl_add_shift CoreEdge.weight]

private theorem addOrMergeInfEdge_sum {n : Nat} (p : Fin n → Option ExitKind → Bool)
    (acc : List (CoreEdge n) × Nat) (u v : Fin n) (ex : Option ExitKind) (w : Rat) (bw : Bandwidth Rat) :
    sumCoreEdgeWeights ((addOrMergeInfEdge acc u v ex w bw).1.filter (fun c => p c.fromNode c.exit)) =
      sumCoreEdgeWeights (acc.1.filter (fun c => p c.fromNode c.exit)) + if p u ex then w else 0 := by
  obtain ⟨cs, i⟩ := acc
  cases bw with
  | finite =>
    simp only [addOrMergeInfEdge, List.filter_append, sumCore_append]
    cases hp : p u ex <;> simp [hp, sumCoreEdgeWeights, Rat.zero_add]
  | infinite =>
    simp only [addOrMergeInfEdge]
    induction cs with
    | nil => cases hp : p u ex <;> simp [mergeInfEdge, hp, sumCoreEdgeWeights, Rat.zero_add]
    | cons c cs ih =>
      rw [mergeInfEdge]
      split
      · next h =>
        cases hp : p u ex <;> simp [h.1, h.2.2.1, hp, sumCore_cons, Rat.add_zero, Rat.add_assoc]
        rw [Rat.add_comm w]
      · cases hp : p c.fromNode c.exit <;> simp [hp, sumCore_cons, ih, Rat.add_assoc]

private theorem lowerIntEdges_sum {nM nC nV : Nat} (g : FlowGraph nM nC nV)
    (p : Fin (2 * nV) → Option ExitKind → Bool) :
    sumCoreEdgeWeights ((lowerIntEdges g).1.filter (fun c => p c.fromNode c.exit)) =
      sumEdgeWeights (g.edges.filter (fun e => p (lowerOutSlot g.nodes e.fromNode) e.exit)) := by
  unfold lowerIntEdges
  generalize g.edges = es
  suffices h : ∀ acc : List (CoreEdge (2 * nV)) × Nat,
      sumCoreEdgeWeights ((es.foldl (fun a e => addOrMergeInfEdge a (lowerOutSlot g.nodes e.fromNode)
        ⟨e.toNode.val, by omega⟩ e.exit e.weight e.bandwidth) acc).1.filter (fun c => p c.fromNode c.exit)) =
      sumCoreEdgeWeights (acc.1.filter (fun c => p c.fromNode c.exit)) +
        sumEdgeWeights (es.filter (fun e => p (lowerOutSlot g.nodes e.fromNode) e.exit)) by
    rw [h, List.filter_nil, show sumCoreEdgeWeights ([] : List (CoreEdge (2 * nV))) = 0 from rfl, Rat.zero_add]
  induction es with
  | nil => intro acc; simp [sumEdgeWeights, Rat.add_zero]
  | cons e es ih =>
    intro acc
    rw [List.foldl_cons, ih, addOrMergeInfEdge_sum p, List.filter_cons]
    split
    · simp only [sumEdgeWeights, List.foldl_cons, Rat.zero_add]
      rw [foldl_add_shift EdgeDef.weight (es.filter _) e.weight, Rat.add_assoc]
    · rw [Rat.add_zero]

private theorem weight_le_sumCore {n : Nat} {cs : List (CoreEdge n)}
    (hn : ∀ c ∈ cs, 0 ≤ c.weight) (c : CoreEdge n) (hc : c ∈ cs) :
    c.weight ≤ sumCoreEdgeWeights cs := by
  have nonneg : ∀ xs : List (CoreEdge n), (∀ e ∈ xs, 0 ≤ e.weight) → 0 ≤ sumCoreEdgeWeights xs := by
    intro xs h
    induction xs with
    | nil => exact Rat.le_refl
    | cons x xs ih =>
      rw [sumCore_cons]
      exact Rat.add_nonneg (h _ (.head _)) (ih fun _ m => h _ (.tail _ m))
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    rw [sumCore_cons]
    rw [List.forall_mem_cons] at hn
    rcases List.mem_cons.mp hc with rfl | ht
    · simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := c.weight)).mpr (nonneg xs hn.2)
    · exact Rat.le_trans (ih hn.2 ht) (by
        simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := sumCoreEdgeWeights xs)).mpr hn.1)

private theorem lowerOutSlot_inj {nM nC nV : Nat} (nodes : Fin nV → NodeDef nM nC) (a b : Fin nV)
    (h : lowerOutSlot nodes a = lowerOutSlot nodes b) : a = b := by
  unfold lowerOutSlot at h
  apply Fin.ext
  split at h <;> split at h <;> simp only [Fin.ext_iff] at h <;> omega

private theorem lowerIntEdges_valid {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) (hv : validateGraph clex g = true) :
    ∀ c ∈ (lowerIntEdges g).1, (0 ≤ c.weight ∧ c.weight ≤ 1) ∧ validInternalBandwidth c.bandwidth = true := by
  simp only [validateGraph, validatePattern, Bool.and_eq_true] at hv
  obtain ⟨_, ⟨⟨⟨_, hn⟩, he⟩, _⟩⟩ := hv
  simp only [List.all_eq_true, Bool.and_eq_true, validChannelWeight, decide_eq_true_eq] at he
  -- Rule 2 bounds the full group, even when no individual surface edge has the merged weight.
  let group := fun (v : Fin (2 * nV)) (ex : Option ExitKind) =>
    (lowerIntEdges g).1.filter (fun c => decide (c.fromNode = v ∧ c.exit = ex))
  have hgood : ∀ c ∈ (lowerIntEdges g).1, 0 ≤ c.weight ∧ validInternalBandwidth c.bandwidth = true ∧
      sumCoreEdgeWeights (group c.fromNode c.exit) ≤ 1 := by
    apply lowerIntEdges_all
    · intro e hem i
      have h := he e hem
      refine ⟨h.1.1.2.1, h.1.1.1, ?_⟩
      dsimp only [group]
      rw [lowerIntEdges_sum g (fun v ex => decide (v = lowerOutSlot g.nodes e.fromNode ∧ ex = e.exit))]
      have hf : ∀ a b, lowerOutSlot g.nodes a = lowerOutSlot g.nodes b ↔ a = b :=
        fun a b => ⟨lowerOutSlot_inj _ a b, congrArg _⟩
      simp only [hf]
      have hnode := List.all_eq_true.mp hn e.fromNode (List.mem_finRange _)
      have hex := h.1.2
      cases hwa : isWorldActionNode g e.fromNode <;>
        simp [validChannelExit, hwa] at hex hnode
      · have hfilt : g.edges.filter (fun x => decide (x.fromNode = e.fromNode ∧ x.exit = e.exit)) =
            outEdges g e.fromNode := by
          apply List.filter_congr
          intro x hx
          by_cases hxe : x.fromNode = e.fromNode
          · have hh := (he x hx).1.2
            simp [validChannelExit, hxe, hwa] at hh
            simp [hxe, hh, hex]
          · simp [hxe]
        rw [hfilt]
        exact hnode.2
      · obtain ⟨ex, hxe⟩ := Option.isSome_iff_exists.mp hex
        rw [hxe]
        cases ex with
        | flow => exact hnode.2.1.1
        | match_ => exact hnode.2.1.2
        | rest => exact hnode.2.2
    · intro e hem c hc
      exact ⟨Rat.add_nonneg hc.1 (he e hem).1.1.2.1, hc.2⟩
  intro c hc
  have h := hgood c hc
  refine ⟨⟨h.1, Rat.le_trans (weight_le_sumCore ?_ c ?_) h.2.2⟩, h.2.1⟩
  · exact fun x hx => (hgood x (List.mem_filter.mp hx).1).1
  · exact List.mem_filter.mpr ⟨hc, by simp⟩

theorem lowerGraph_preserves_valid {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateGraph clex g = true) :
    CoreGraphValid (lowerGraph clex g) := by
  have hint := lowerIntEdges_valid clex g hv
  unfold validateGraph validatePattern at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨hHasEntry, ⟨⟨⟨_, hNodes⟩, _⟩, _⟩⟩
  have hNodeOk : ∀ v : Fin nV, (0 : Rat) ≤ (g.nodes v).threshold ∧ (0 : Rat) ≤ (g.nodes v).leak := by
    intro v
    have h := List.all_eq_true.mp hNodes v (List.mem_finRange v)
    simp only [validNodeBasic, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  have hAllEdgesFull : ∀ ce ∈ (lowerGraph clex g).edges,
      ((0 : Rat) ≤ ce.weight ∧ ce.weight ≤ 1) ∧ validInternalBandwidth ce.bandwidth = true := by
    unfold lowerGraph
    dsimp only
    refine List.foldlRecOn (motive := fun acc : List (CoreEdge (2 * nV)) × Nat =>
      ∀ c ∈ acc.1, (0 ≤ c.weight ∧ c.weight ≤ 1) ∧ validInternalBandwidth c.bandwidth = true)
      (List.finRange nV) _ hint ?_
    intro acc ih v _
    split
    · intro c hc
      rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact ih c hc
      · exact ⟨⟨show (0 : Rat) ≤ 1 by decide +kernel, Rat.le_refl⟩, rfl⟩
    · exact ih
  have hAllEdgesOk : ∀ ce ∈ (lowerGraph clex g).edges,
      (0 : Rat) ≤ ce.weight ∧ validInternalBandwidth ce.bandwidth = true :=
    fun ce h => ⟨(hAllEdgesFull ce h).1.1, (hAllEdgesFull ce h).2⟩
  have hAllEdgesW : ∀ ce ∈ (lowerGraph clex g).edges, ce.weight ≤ 1 :=
    fun ce h => (hAllEdgesFull ce h).1.2
  have hAllEdgesBw : ∀ ce ∈ (lowerGraph clex g).edges, validInternalBandwidth ce.bandwidth = true :=
    fun ce h => (hAllEdgesFull ce h).2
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
    unfold lowerGraph at hAllEdgesW hAllEdgesBw ⊢
    dsimp only at hAllEdgesW hAllEdgesBw ⊢
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨v, _, rfl⟩
    exact (coreDrainCapExact_fixedPoint_of_valid clex _ _ _ _ hAllEdgesW hAllEdgesBw).2.2 _

/-! ## 6. Strengthened `CoreGraphWellTyped` Preservation (`edgeId` Uniqueness, Clamped Params, Exit Typing & Sub-Markovian Weights) -/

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
  -- Bridges follow all canonical internal edges.
  let mkBridges : List (Fin nV) → List (CoreEdge (2 * nV)) × Nat → List (CoreEdge (2 * nV)) × Nat :=
    fun vs init => vs.foldl (fun acc v =>
      if isSplit v then
        let bridge : CoreEdge (2 * nV) :=
          { edgeId := acc.2, fromNode := entrySlot v, toNode := outSlot v
          , exit := none, weight := 1, bandwidth := .infinite }
        (acc.1 ++ [bridge], acc.2 + 1)
      else acc) init
  have hIntIds : FreshIds (lowerIntEdges g) := by
    unfold lowerIntEdges
    refine List.foldlRecOn (motive := FreshIds) _ _ (by simp [FreshIds]) ?_
    exact fun acc ih _ _ => addOrMergeInfEdge_ids acc _ _ _ _ _ ih
  have hIds : FreshIds (mkBridges (List.finRange nV) (lowerIntEdges g)) := by
    unfold mkBridges
    refine List.foldlRecOn (motive := FreshIds) _ _ hIntIds ?_
    intro acc ih v _
    split
    · exact freshIds_append ih _ rfl
    · exact ih
  refine ⟨hcgValid, hIds.1, ?_, ?_, ?_⟩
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
    have hIntTyped : ∀ ce ∈ (lowerIntEdges g).1,
        (clex.routes (cg.nodes ce.fromNode).measure (cg.nodes ce.toNode).measure).isSome = true ∧
        ce.exit.isSome = (cg.nodes ce.fromNode).isWorldOut := by
      apply lowerIntEdges_all
      · intro e hem _
        have he := List.all_eq_true.mp hEdges e hem
        simp only [Bool.and_eq_true] at he
        change (clex.routes (cg.nodes (outSlot e.fromNode)).measure
          (cg.nodes (entrySlot e.toNode)).measure).isSome = true ∧
          e.exit.isSome = (cg.nodes (outSlot e.fromNode)).isWorldOut
        rw [hout_meas, hentry_meas, hout_kind]
        refine ⟨he.2, ?_⟩
        have hex := he.1.2
        cases hwa : isWorldActionNode g e.fromNode <;> cases hx : e.exit <;>
          simp [validChannelExit, hwa, hx] at hex ⊢
      · exact fun _ _ _ h => h
    change ∀ ce ∈ (mkBridges (List.finRange nV) (lowerIntEdges g)).1,
      (clex.routes (cg.nodes ce.fromNode).measure (cg.nodes ce.toNode).measure).isSome = true ∧
      ce.exit.isSome = (cg.nodes ce.fromNode).isWorldOut
    unfold mkBridges
    refine List.foldlRecOn (motive := fun acc : List (CoreEdge (2 * nV)) × Nat =>
      ∀ ce ∈ acc.1, (clex.routes (cg.nodes ce.fromNode).measure (cg.nodes ce.toNode).measure).isSome = true ∧
        ce.exit.isSome = (cg.nodes ce.fromNode).isWorldOut) _ _ hIntTyped ?_
    intro acc ih u _
    split
    · next hs =>
      intro ce hce
      rw [List.mem_append, List.mem_singleton] at hce
      rcases hce with hce | rfl
      · exact ih ce hce
      · dsimp only
        rw [hentry_meas u, hout_meas u, hentry_split_lif u hs]
        refine ⟨?_, rfl⟩
        rw [clex.routes_eq, compileApsp_self_identity clex.lexicon.converts hconv (g.nodes u).measure]
        rfl
    · exact ih
  · -- Sub-Markovian weight sums ≤ 1 on all CoreGraph nodes
    have houtSlot_inj : ∀ a b : Fin nV, outSlot a = outSlot b → a = b := lowerOutSlot_inj g.nodes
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
    have hIntSum : ∀ p : Fin (2 * nV) → Option ExitKind → Bool,
        sumCoreEdgeWeights ((lowerIntEdges g).1.filter (fun ce => p ce.fromNode ce.exit)) =
        sumEdgeWeights (g.edges.filter (fun e => p (outSlot e.fromNode) e.exit)) := lowerIntEdges_sum g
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
        change sumCoreEdgeWeights ((mkBridges (List.finRange nV) (lowerIntEdges g)).1.filter
          (fun ce => decide (ce.fromNode = v ∧ ce.exit = some ex))) ≤ 1
        rw [hBridgeZero (fun fn eopt => decide (fn = v ∧ eopt = some ex)) _ _ (hnoBridge ex)]
        rw [hIntSum (fun fn eopt => decide (fn = v ∧ eopt = some ex))]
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
      change sumCoreEdgeWeights ((mkBridges (List.finRange nV) (lowerIntEdges g)).1.filter
        (fun ce => decide (ce.fromNode = v))) ≤ 1
      by_cases hsp : ∃ u : Fin nV, isSplit u = true ∧ entrySlot u = v
      · rcases hsp with ⟨u, hsu, rfl⟩
        have hstep := hBridgeAtMostOne (entrySlot u) (List.finRange nV) (lowerIntEdges g)
          (List.nodup_finRange nV)
        have hint0 : sumCoreEdgeWeights ((lowerIntEdges g).1.filter (fun ce => decide (ce.fromNode = entrySlot u))) = 0 := by
          rw [hIntSum (fun fn _ => decide (fn = entrySlot u))]
          have hfilt : g.edges.filter (fun e => decide (outSlot e.fromNode = entrySlot u)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro e _; simp only [decide_eq_true_eq]
            exact fun h => hentry_ne_out u e.fromNode hsu h.symm
          rw [hfilt]; rfl
        rw [hint0, Rat.zero_add] at hstep
        exact hstep
      · rw [hBridgeZero (fun fn _ => decide (fn = v)) (List.finRange nV) _]
        · rw [hIntSum (fun fn _ => decide (fn = v))]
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

/-- **General Fixed-Point Stateless Router Contraction for `coreDrainCapStep` & `coreSupplyCapStep` (Arbitrary Cyclic or Acyclic Graph)**:
    Inside **ANY** arbitrary edge set `edges` on **ANY** `nCV` vertices (including cyclic graphs!),
    for ANY exact fixed point `D` of `coreDrainCapStep` and ANY exact fixed point `S` of
    `coreSupplyCapStep`, whenever `r : Fin nCV` is a stateless non-entry router spliced between
    `(u --(w=1, b1)--> r)` and `(r --(w=1, b2)--> v)` of equal measure:
    1. `D r = bwMin b2 (downCap v)` and `bwMin b1 (D r) = bwMin (bwMin b1 b2) (downCap v)` — ZERO fuel shift!
    2. `S r = bwMin b1 (S u)` and `bwMin b2 (S r) = bwMin (bwMin b1 b2) (S u)` — ZERO fuel shift! -/
theorem coreRouter_splice_cap_exact {nM nC nCV : Nat}
    (clex : CompiledLexicon nM nC)
    (slotMeasure : Fin nCV → Fin nM) (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
    (edges : List (CoreEdge nCV)) (u r v : Fin nCV)
    (e1 e2 : CoreEdge nCV)
    (D S : Fin nCV → Bandwidth Rat)
    (hD_fp : ∀ x, coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges D x = D x)
    (hS_fp : ∀ x, coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S x = S x)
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
    let downV := if isRouter v then D v else .infinite
    D r = bwMin e2.bandwidth downV ∧
    bwMin e1.bandwidth (D r) = bwMin (bwMin e1.bandwidth e2.bandwidth) downV ∧
    S r = bwMin e1.bandwidth (S u) ∧
    bwMin e2.bandwidth (S r) = bwMin (bwMin e1.bandwidth e2.bandwidth) (S u) := by
  have hdrain : D r = bwMin e2.bandwidth (if isRouter v then D v else .infinite) := by
    rw [← hD_fp r]
    unfold coreDrainCapStep
    rw [honlyOut]
    simp only [List.foldl_cons, List.foldl_nil, he2_to, he2_w, hm_rv, hself, bwDivPos_one_rat]
    cases isRouter v <;> rfl
  have hsup : S r = bwMin e1.bandwidth (S u) := by
    rw [← hS_fp r]
    unfold coreSupplyCapStep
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
      (lowerIntEdges g)).1.filter p =
      [{ edgeId := eid, fromNode := ⟨v.val, by omega⟩, toNode := ⟨nV + v.val, by omega⟩, exit := none, weight := 1, bandwidth := .infinite }]
  have hint_lt : ∀ e ∈ (lowerIntEdges g).1, e.toNode.val < nV :=
    lowerIntEdges_all g (fun c => c.toNode.val < nV) (fun e _ _ => e.toNode.isLt)
      (fun _ _ _ h => h)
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
    (hfilter_nil_of_lt _ hint_lt)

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

/-- Every validated `FlowGraph` lowers to a `CoreGraph` whose auto-`IN` entries carry strictly
positive `topologyBandwidth` ($> 0$ or $+\infty$), whose `.worldOut` nodes carry non-negative
`topologyBandwidth` ($\ge 0$ or $+\infty$), and whose `.worldOut` parameters have exact arity
and lie inside each concept's validated `ParamRange`. -/
@[ogmr_prop core_topo_bw 10 "Positivity/Non-Negativity of Derived Topological Bandwidth and Clamped Parameters"]
theorem lowerGraph_topoBandwidth_and_clamped_params {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateGraph clex g = true) :
    let cg := lowerGraph clex g
    (∀ e ∈ cg.inEntries, validInternalBandwidth e.topoB = true) ∧
    (∀ v : Fin (2 * nV), match cg.nodes v with
      | .worldOut _ c ps tb =>
        validTopoBandwidth tb = true ∧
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
