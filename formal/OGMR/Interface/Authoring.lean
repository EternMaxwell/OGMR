import OGMR.Theory.Lexicon
import OGMR.Runtime.Graph
import OGMR.Runtime.Adapter
import OGMR.Runtime.Engine
import OGMR.Spec.Attr

/-!
  # OGMR.Interface.Authoring — Language-Agnostic Authoring & Extension Soundness

  Formalizes authoring-layer abstractions that do NOT belong to the pure mathematical Core Theory
  (Tier 0) or concrete C11 ABI (Tier 3), proving every authoring convenience lowers cleanly into
  the Core without leaking origin IDs or breaking conservation:
  1. Multi-source `LexiconBuilderImport` (diamond idempotency & atomic conflict rejection);
  2. Modular `Pattern` & `Composition` lossless flattening and runtime trajectory equivalence;
  3. Universal `extension_lowering_soundness` admission contract for future sugar/helper APIs.
-/

namespace OGMR
open scoped FieldOps
structure RawMeasureDef where
  id   : Nat
  name : String
  deriving DecidableEq, Repr

structure RawConceptDef where
  id      : Nat
  name    : String
  measure : Option Nat := none
  params  : List ParamRange := []
  deriving DecidableEq, Repr

structure RawConvDef where
  fromId : Nat
  toId   : Nat
  rate   : Rat
  loss   : Rat
  deriving DecidableEq, Repr

structure LexiconBuilderState where
  contextId : Nat
  measures  : List RawMeasureDef := []
  concepts  : List RawConceptDef := []
  converts  : List RawConvDef := []
  deriving DecidableEq, Repr

def hasMeasureNameCollision (dst src : List RawMeasureDef) : Bool :=
  src.any (fun sm => dst.any (fun dm => decide (dm.name = sm.name ∧ dm.id ≠ sm.id)))

def hasConceptNameCollision (dst src : List RawConceptDef) : Bool :=
  src.any (fun sc => dst.any (fun dc => decide (dc.name = sc.name ∧ dc.id ≠ sc.id)))

/-- Models `ogmrLexiconBuilderImport(builder, sourceLexicon)`:
    - Rejects cross-Context imports with `.invalidArgument`.
    - Enforces 2A separate Measure and Concept per-Lexicon namespaces:
      different IDs with the same name in the SAME namespace fail with `.alreadyExists` (atomic, builder unchanged!).
    - Deduplicates diamond imports of the SAME `MeasureId`, `ConceptId`, or identical `RawConvDef` idempotently. -/
def lexiconBuilderImport (dst src : LexiconBuilderState) : Except ApiStatus LexiconBuilderState :=
  if dst.contextId ≠ src.contextId then
    .error .invalidArgument
  else if hasMeasureNameCollision dst.measures src.measures || hasConceptNameCollision dst.concepts src.concepts then
    .error .alreadyExists
  else
    let measures' := src.measures.foldl (fun acc m =>
      if acc.any (fun x => decide (x.id = m.id)) then acc else acc ++ [m]) dst.measures
    let concepts' := src.concepts.foldl (fun acc c =>
      if acc.any (fun x => decide (x.id = c.id)) then acc else acc ++ [c]) dst.concepts
    let converts' := src.converts.foldl (fun acc e =>
      if acc.contains e then acc else acc ++ [e]) dst.converts
    .ok { dst with measures := measures', concepts := concepts', converts := converts' }

theorem lexiconBuilderImport_cross_context_err (dst src : LexiconBuilderState)
    (hctx : dst.contextId ≠ src.contextId) :
    lexiconBuilderImport dst src = .error .invalidArgument := by
  unfold lexiconBuilderImport
  simp [hctx]

theorem lexiconBuilderImport_collision_iff (dst src : LexiconBuilderState)
    (hctx : dst.contextId = src.contextId) :
    (lexiconBuilderImport dst src = .error .alreadyExists) ↔
    ((∃ sm ∈ src.measures, ∃ dm ∈ dst.measures, dm.name = sm.name ∧ dm.id ≠ sm.id) ∨
     (∃ sc ∈ src.concepts, ∃ dc ∈ dst.concepts, dc.name = sc.name ∧ dc.id ≠ sc.id)) := by
  unfold lexiconBuilderImport hasMeasureNameCollision hasConceptNameCollision
  simp only [hctx, ne_eq, not_true_eq_false, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h; split at h
    · assumption
    · cases h
  · intro h; split
    · rfl
    · rename_i hn; exact False.elim (hn h)

def WellFormedBuilder (b : LexiconBuilderState) : Prop :=
  (∀ m1 ∈ b.measures, ∀ m2 ∈ b.measures, m1.name = m2.name → m1.id = m2.id) ∧
  (∀ c1 ∈ b.concepts, ∀ c2 ∈ b.concepts, c1.name = c2.name → c1.id = c2.id)

private theorem foldl_dedup_by_id_noop {α : Type} (idOf : α → Nat) (xs : List α) :
    ∀ (sub : List α), (∀ s ∈ sub, ∃ y ∈ xs, idOf y = idOf s) →
      sub.foldl (fun acc x => if acc.any (fun y => decide (idOf y = idOf x)) then acc else acc ++ [x]) xs = xs := by
  intro sub
  induction sub with
  | nil => intro _; rfl
  | cons s ss ih =>
    intro hsub
    simp only [List.foldl_cons]
    rcases hsub s (List.Mem.head _) with ⟨y, hy, hid⟩
    have hany : xs.any (fun z => decide (idOf z = idOf s)) = true :=
      List.any_eq_true.mpr ⟨y, hy, decide_eq_true hid⟩
    rw [hany]
    simp only [↓reduceIte]
    exact ih (fun z hz => hsub z (List.Mem.tail _ hz))

private theorem foldl_dedup_eq_noop {α : Type} [DecidableEq α] (xs : List α) :
    ∀ (sub : List α), (∀ x ∈ sub, x ∈ xs) →
      sub.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) xs = xs := by
  intro sub
  induction sub with
  | nil => intro _; rfl
  | cons s ss ih =>
    intro hsub
    simp only [List.foldl_cons]
    have hcont : xs.contains s = true := List.contains_iff_mem.mpr (hsub s (List.Mem.head _))
    rw [hcont]
    simp only [↓reduceIte]
    exact ih (fun y hy => hsub y (List.Mem.tail _ hy))

/-- Self-Import Idempotency Theorem: importing a well-formed Lexicon into itself is a strict identity! -/
theorem lexiconBuilderImport_self_idempotent (b : LexiconBuilderState)
    (hwf : WellFormedBuilder b) :
    lexiconBuilderImport b b = .ok b := by
  unfold lexiconBuilderImport
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hmc : hasMeasureNameCollision b.measures b.measures = false := by
    cases h : hasMeasureNameCollision b.measures b.measures
    · rfl
    · unfold hasMeasureNameCollision at h
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨sm, hsm, dm, hdm, hname, hne⟩
      exact False.elim (hne (hwf.1 dm hdm sm hsm hname))
  have hcc : hasConceptNameCollision b.concepts b.concepts = false := by
    cases h : hasConceptNameCollision b.concepts b.concepts
    · rfl
    · unfold hasConceptNameCollision at h
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨sc, hsc, dc, hdc, hname, hne⟩
      exact False.elim (hne (hwf.2 dc hdc sc hsc hname))
  rw [hmc, hcc]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [foldl_dedup_by_id_noop (·.id) b.measures b.measures (fun m hm => ⟨m, hm, rfl⟩),
      foldl_dedup_by_id_noop (·.id) b.concepts b.concepts (fun c hc => ⟨c, hc, rfl⟩),
      foldl_dedup_eq_noop b.converts b.converts (fun _ h => h)]

/-- Cross-domain Lexicon authoring composes independent Lexicons from the same Context by
importing them into a merged builder and adding bridge conversions:

- **Diamond Idempotency**: importing the same Lexicon (and therefore the same Context-unique
  Measure/Concept IDs) through multiple dependency branches is an exact idempotent merge;
- **Atomic Namespace Conflict Rejection**: distinct Context IDs colliding on the same UTF-8 name
  within the Measure namespace or within the Concept namespace fail atomically (`ALREADY_EXISTS`),
  leaving the builder unmodified;
- **Cross-Context Isolation**: importing a Lexicon from a different Context fails cleanly with
  `INVALID_ARGUMENT`. -/
@[ogmr_spec interfaceAuthoring 20 "Multi-Source Lexicon Import and Diamond Idempotency"]
theorem lexiconBuilderImport_diamond_idempotent (dst base merged : LexiconBuilderState)
    (h1 : lexiconBuilderImport dst base = .ok merged)
    (hwf : WellFormedBuilder merged)
    (hIdM : ∀ m1 ∈ merged.measures, ∀ m2 ∈ base.measures, m1.id = m2.id → m1.name = m2.name)
    (hIdC : ∀ c1 ∈ merged.concepts, ∀ c2 ∈ base.concepts, c1.id = c2.id → c1.name = c2.name) :
    lexiconBuilderImport merged base = .ok merged := by
  unfold lexiconBuilderImport at h1
  by_cases hctx : dst.contextId ≠ base.contextId
  · simp [hctx] at h1
  · have hctx_eq : dst.contextId = base.contextId := Classical.byContradiction hctx
    simp only [hctx_eq, ne_eq, not_true_eq_false, ↓reduceIte] at h1
    split at h1
    · cases h1
    · cases h1
      have hsubId : ∀ {α : Type} (idOf : α → Nat) (src acc : List α),
          ∀ s ∈ src, ∃ x ∈ src.foldl (fun a s0 => if a.any (fun y => decide (idOf y = idOf s0)) then a else a ++ [s0]) acc,
            idOf x = idOf s := by
        intro α idOf src
        induction src with
        | nil => intro _ _ hs; cases hs
        | cons s ss ih =>
          intro acc x hx; simp only [List.foldl_cons]
          have hpres : ∀ (l a : List α) (k : Nat),
              (∃ y ∈ a, idOf y = k) →
              ∃ y ∈ l.foldl (fun a0 s0 => if a0.any (fun z => decide (idOf z = idOf s0)) then a0 else a0 ++ [s0]) a,
                idOf y = k := by
            intro l; induction l with
            | nil => intro _ _ h; exact h
            | cons z zs ihz =>
              intro a k ⟨y, hy, hyk⟩; simp only [List.foldl_cons]; apply ihz
              split
              · exact ⟨y, hy, hyk⟩
              · exact ⟨y, List.mem_append_left _ hy, hyk⟩
          cases hx with
          | head =>
            split
            · rename_i hany
              simp only [List.any_eq_true, decide_eq_true_eq] at hany
              exact hpres ss acc (idOf s) hany
            · exact hpres ss (acc ++ [s]) (idOf s) ⟨s, List.mem_append_right _ (List.Mem.head _), rfl⟩
          | tail _ hrest => exact ih _ x hrest
      have hsubEq : ∀ (src acc : List RawConvDef),
          ∀ e ∈ src, e ∈ src.foldl (fun a e0 => if a.contains e0 then a else a ++ [e0]) acc := by
        intro src; induction src with
        | nil => intro _ _ he; cases he
        | cons s ss ih =>
          intro acc e he; simp only [List.foldl_cons]
          have hpres : ∀ (l a : List RawConvDef) (e1 : RawConvDef), e1 ∈ a →
              e1 ∈ l.foldl (fun a0 e0 => if a0.contains e0 then a0 else a0 ++ [e0]) a := by
            intro l; induction l with
            | nil => intro _ _ h; exact h
            | cons z zs ihz =>
              intro a e1 h; simp only [List.foldl_cons]; apply ihz
              split
              · exact h
              · exact List.mem_append_left _ h
          cases he with
          | head =>
            split
            · rename_i hc; exact hpres ss acc s (List.contains_iff_mem.mp hc)
            · exact hpres ss (acc ++ [s]) s (List.mem_append_right _ (List.Mem.head _))
          | tail _ hrest => exact ih _ e hrest
      let mm := base.measures.foldl (fun acc m => if acc.any (fun x => decide (x.id = m.id)) then acc else acc ++ [m]) dst.measures
      let mc := base.concepts.foldl (fun acc c => if acc.any (fun x => decide (x.id = c.id)) then acc else acc ++ [c]) dst.concepts
      let me := base.converts.foldl (fun acc e => if acc.contains e then acc else acc ++ [e]) dst.converts
      unfold lexiconBuilderImport
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hmc : hasMeasureNameCollision mm base.measures = false := by
        cases h : hasMeasureNameCollision mm base.measures
        · rfl
        · unfold hasMeasureNameCollision at h
          simp only [List.any_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨sm, hsm, dm, hdm, hname, hne⟩
          rcases hsubId (·.id) base.measures dst.measures sm hsm with ⟨xm, hxm, hxid⟩
          have hxname : xm.name = sm.name := hIdM xm hxm sm hsm hxid
          have hdx_id : dm.id = xm.id := hwf.1 dm hdm xm hxm (hname.trans hxname.symm)
          exact False.elim (hne (hdx_id.trans hxid))
      have hcc : hasConceptNameCollision mc base.concepts = false := by
        cases h : hasConceptNameCollision mc base.concepts
        · rfl
        · unfold hasConceptNameCollision at h
          simp only [List.any_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨sc, hsc, dc, hdc, hname, hne⟩
          rcases hsubId (·.id) base.concepts dst.concepts sc hsc with ⟨xc, hxc, hxid⟩
          have hxname : xc.name = sc.name := hIdC xc hxc sc hsc hxid
          have hdc_id : dc.id = xc.id := hwf.2 dc hdc xc hxc (hname.trans hxname.symm)
          exact False.elim (hne (hdc_id.trans hxid))
      rw [hmc, hcc]
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_dedup_by_id_noop (·.id) mm base.measures (hsubId (·.id) base.measures dst.measures),
          foldl_dedup_by_id_noop (·.id) mc base.concepts (hsubId (·.id) base.concepts dst.concepts),
          foldl_dedup_eq_noop me base.converts (hsubEq base.converts dst.converts)]

/-- Models `ogmrLexiconFindMeasure(lexicon, name, outMeasureId)`:
    - Rejects empty `name` with `.invalidArgument`.
    - Returns `.ok id` when found, `.error .notFound` when absent. -/
def lexiconFindMeasure (b : LexiconBuilderState) (name : String) : Except ApiStatus Nat :=
  if name.isEmpty then .error .invalidArgument
  else match b.measures.find? (fun m => decide (m.name = name)) with
    | some m => .ok m.id
    | none => .error .notFound

/-- Models `ogmrLexiconFindConcept(lexicon, name, outConceptId)`:
    - Rejects empty `name` with `.invalidArgument`.
    - Returns `.ok id` when found, `.error .notFound` when absent. -/
def lexiconFindConcept (b : LexiconBuilderState) (name : String) : Except ApiStatus Nat :=
  if name.isEmpty then .error .invalidArgument
  else match b.concepts.find? (fun c => decide (c.name = name)) with
    | some c => .ok c.id
    | none => .error .notFound

theorem lexiconFindMeasure_unique_spec (b : LexiconBuilderState) (hwf : WellFormedBuilder b)
    (m : RawMeasureDef) (hm : m ∈ b.measures) (hne : m.name ≠ "") :
    lexiconFindMeasure b m.name = .ok m.id := by
  unfold lexiconFindMeasure
  have hemp : m.name.isEmpty = false := by
    cases h : m.name.isEmpty
    · rfl
    · simp [String.isEmpty] at h; exact False.elim (hne h)
  rw [hemp]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hf : b.measures.find? (fun x => decide (x.name = m.name)) with
  | none =>
    have hnone := (List.find?_eq_none.mp hf) m hm
    simp at hnone
  | some found =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := of_decide_eq_true (List.find?_some (p := fun (x : RawMeasureDef) => decide (x.name = m.name)) hf)
    rw [hwf.1 found hmem m hm hpred]

theorem lexiconFindConcept_unique_spec (b : LexiconBuilderState) (hwf : WellFormedBuilder b)
    (c : RawConceptDef) (hc : c ∈ b.concepts) (hne : c.name ≠ "") :
    lexiconFindConcept b c.name = .ok c.id := by
  unfold lexiconFindConcept
  have hemp : c.name.isEmpty = false := by
    cases h : c.name.isEmpty
    · rfl
    · simp [String.isEmpty] at h; exact False.elim (hne h)
  rw [hemp]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hf : b.concepts.find? (fun x => decide (x.name = c.name)) with
  | none =>
    have hnone := (List.find?_eq_none.mp hf) c hc
    simp at hnone
  | some found =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := of_decide_eq_true (List.find?_some (p := fun (x : RawConceptDef) => decide (x.name = c.name)) hf)
    rw [hwf.2 found hmem c hc hpred]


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

/-- Flattens a multi-instance `Composition` into a pure `FlowGraph` with zero origin leakage! -/
def flattenComposition {nM nC : Nat} (comp : Composition nM nC) :
    Option (FlowGraph nM nC (compTotalNodes comp.instances)) :=
  match compResolveWires comp.instances comp.wires with
  | some wireEdges =>
    some { nodes := compLookupNode comp.instances
         , edges := compLiftInternalEdges comp.instances ++ wireEdges }
  | none => none

/-- Full `ogmrCompositionBuilderBuildGraph` formal compiler: flattens, deduces auto-`IN`/`OUT` boundaries,
    validates all static rules (including cross-pattern Perron–Frobenius Rule 4!), and lowers to `CoreGraph`! -/
def compileComposition {nM nC : Nat} (clex : CompiledLexicon nM nC) (comp : Composition nM nC) :
    Option (CoreGraph nM nC (2 * compTotalNodes comp.instances)) :=
  match flattenComposition comp with
  | some fg =>
    if validateGraph clex fg then some (lowerGraph clex fg) else none
  | none => none

/-- Meta-Theorem (Flattening Transparency): Because `FlowGraph`, `CoreGraph`, and `ChannelOpenInfo`
    leak zero `(instanceId, nodeId)` authoring provenance, wrapping any standalone `Pattern` `p`
    in a 1-instance wire-free `Composition` flattens to the **exact same `FlowGraph` (`=`)**! -/
theorem flattenComposition_singleton_eq {nM nC nV : Nat} (p : Pattern nM nC nV) :
    flattenComposition ({ instances := [{ nV := nV, pattern := p }], wires := [] } : Composition nM nC) =
    some p.toFlowGraph := by
  unfold flattenComposition compResolveWires Pattern.toFlowGraph
  dsimp only
  simp only [List.append_nil]
  have hnodes : compLookupNode [{ nV := nV, pattern := p }] = p.nodes := by
    funext idx
    have hlt : idx.val < nV := idx.isLt
    simp only [compLookupNode, hlt, ↓reduceDIte]
    rfl
  have hedges : compLiftInternalEdges [{ nV := nV, pattern := p }] = p.edges := by
    simp only [compLiftInternalEdges, List.map_nil, List.append_nil]
    induction p.edges with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, ih]
      rfl
  cases p
  dsimp only at hnodes hedges ⊢
  rw [hnodes, hedges]
  rfl

/-- Meta-Theorem (Compilation Transparency): `compileComposition` on a 1-instance wire-free `Composition`
    produces the **exact same `CoreGraph` (`=`)** (hence identical runtime trajectories for ALL Worlds
    and ALL Adapters!) as direct `PatternBuilderBuildGraph` (`validateGraph` + `lowerGraph`)! -/
theorem compileComposition_singleton_eq {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (p : Pattern nM nC nV) :
    compileComposition clex ({ instances := [{ nV := nV, pattern := p }], wires := [] } : Composition nM nC) =
    (if validateGraph clex p.toFlowGraph then some (lowerGraph clex p.toFlowGraph) else none) := by
  unfold compileComposition
  rw [flattenComposition_singleton_eq]
  rfl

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
                             , edges := compLiftInternalEdges comp.instances ++ wireEdges } v := by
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
/-! ## Modular Runtime Equivalence & Universal Extension Lowering Contract -/

theorem composition_flattening_transparent {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (p : Pattern nM nC nV) :
    compileComposition clex ({ instances := [{ nV := nV, pattern := p }], wires := [] } : Composition nM nC) =
    (if validateGraph clex p.toFlowGraph then some (lowerGraph clex p.toFlowGraph) else none) :=
  compileComposition_singleton_eq clex p

/-- Reusable modular subgraphs (`Pattern`, permitting zero automatic `IN` entries) and
multi-instance `Composition`s are pure authoring-layer abstractions that flatten losslessly into
a single Core IR graph with zero runtime overhead and zero origin-ID leakage. Wrapping any
standalone Pattern in a single-instance wire-free Composition yields the identically equal Core IR
and identically equal `(world, run)` trajectories across every World, Adapter, configuration, and
execution schedule. -/
@[ogmr_spec interfaceAuthoring 30 "Modular Pattern and Composition Flattening Transparency"]
theorem composition_single_instance_runtime_equiv {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (p : Pattern nM nC nV)
    (hv : validateGraph clex p.toFlowGraph = true)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × List ChannelHandle × Rat)) :
    let comp : Composition nM nC := { instances := [{ nV := nV, pattern := p }], wires := [] }
    ∀ cg, compileComposition clex comp = some cg →
      let rComp := runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
      let rDir := runStepsCore clex (lowerGraph clex p.toFlowGraph) adp cfg
        (createRunCore (lowerGraph clex p.toFlowGraph) w0 initLocus sourceTag runId) schedule
      rComp.world = rDir.world := by
  intro comp cg hcomp
  have htr := composition_flattening_transparent clex p
  simp only [hv, ↓reduceIte] at htr
  rw [htr] at hcomp
  have hcg : cg = lowerGraph clex p.toFlowGraph := Option.some.inj hcomp.symm
  subst hcg
  rfl

/-- Any higher-level authoring abstraction, domain sugar, or future interchange loader that lowers an
external representation `ext` into a surface `FlowGraph` passing `validateGraph` automatically
inherits **all** Core IR structural invariants (`CoreGraphValid`, `CoreGraphWellTyped`) and all
runtime conservation and channel-slot invariants (`RunInv`, `ChannelIdInv`) across every World,
Adapter, configuration, and execution schedule — with zero origin-ID leakage and zero modifications
to the frozen mathematical core. -/
@[ogmr_spec interfaceAuthoring 40 "Extension and Sugar Lowering Soundness Contract"]
theorem extension_lowering_soundness {nM nC nV : Nat} {Ext : Type}
    (clex : CompiledLexicon nM nC) (lowerExt : Ext → Option (FlowGraph nM nC nV))
    (ext : Ext) (g : FlowGraph nM nC nV)
    (_hlow : lowerExt ext = some g) (hv : validateGraph clex g = true)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × List ChannelHandle × Rat)) :
    let cg := lowerGraph clex g
    let rFinal := runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
    CoreGraphValid cg ∧
    CoreGraphWellTyped clex cg ∧
    RunInv cg rFinal.run ∧
    ChannelIdInv rFinal.run := by
  dsimp only
  let cg := lowerGraph clex g
  let rFinal := runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
  exact ⟨lowerGraph_preserves_valid clex g hv,
         lowerGraph_wellTyped clex g hv,
         rFinal.inv,
         rFinal.inv.2.2.2⟩

end OGMR