import OGMR.Theory.Lexicon
import OGMR.Runtime.Graph
import OGMR.Runtime.Adapter
import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems
import OGMR.Runtime.Engine.GlobalTheorems
import OGMR.Spec.Attr

/-!
  # OGMR.Interface.Authoring — Unified Graph Authoring, Nested Subgraph DAGs & Extension Soundness (v1.0.0)

  Machine-checked verification of OGMR's complete authoring-to-Core compilation pipeline:
  1. `LexiconBuilder` → `CompiledLexicon`:
     - Context-global monotonic 1-based ID allocation;
     - Atomic `addMeasure`, `addConcept` (static `allowedMeasures` whitelist + named `ParamRange`
       validation), `addConversion`, `clear` (preserving monotonic Context IDs), and multi-source
       `import` (cross-Context isolation, atomic namespace collision rejection, diamond idempotency);
     - `lexiconBuilderBuild` sorting sparse Context measure IDs strictly ascending into dense
       `Fin nM`, guaranteeing 4th-key measure-ID canonicality = Core `Fin nM` order, Theorem 2
       validity, concept `allowedMeasures` faithfulness, and import-order-independent APSP routing;
  2. Unified `GraphBuilder` → `GraphAsset` (merging direct authoring and nested subgraph DAG composition):
     - Node validation (`ConceptDef.allowedMeasures` enforcement: `[]` requires explicit measure,
       `[m]` allows `none` auto-inherit or `some m`, `≥ 2` requires explicit `some m ∈ allowedMeasures`;
       parameter arity; LIF threshold/leak validation), unified channel validation (`exitKind`,
       `weight ∈ [0, 1]`, `B ≥ 0` with `0` normalized to `+∞`);
     - Cross-Lexicon nested subgraph instantiation (`AddInstance`) supporting arbitrary nesting
       depth, `GetInstanceNode` coordinate lookup, lossless authored `FlowGraph` retention,
       node provenance `(instanceId, sourceNodeId)`, channel provenance `instanceId`, direct
       child `GraphInstanceRecord`s, and `Clear` (restarting local 1-based node and instance IDs
       from `1`);
     - Unified `Build`: rejects 0-node empty graphs (`EMPTY_GRAPH` / `VALIDATION_FAILED`),
       accepts 0-entry reusable graphs (`compiled = none`) and `≥ 1`-entry executable graphs
       (`compiled = some CoreGraph` with 1-ULP downward weight projection), leaving builder intact;
     - Complete structural faithfulness: bidirectional provenance soundness (`GetInstanceNode` /
       `InstanceInfo` / `NodeInfo` / `ChannelInfo`), exact bidirectional auto-`IN` deduction,
       direct-vs-nested flattening & runtime trajectory equivalence (Graph Orthogonality), and
       instance-order swap isomorphism (`FlowGraphIso`) instantiating
       `canonicalAutoInNodes_iso_equivariant`;
  3. Non-vacuous `compileExtension` & `extension_lowering_soundness` (observational equivalence +
     inherited `CoreGraphValid`, `CoreGraphWellTyped`, `RunInv`, `ChannelIdInv`, and `LedgerLyapunov`).
-/

namespace OGMR
open scoped FieldOps

/-! ## 1. Context-Global ID Allocation, `LexiconBuilder`, Multi-Source Import & `lexiconBuilderBuild` -/

structure RawMeasureDef where
  id   : Nat
  name : String
  deriving DecidableEq, Repr

structure RawConceptDef where
  id              : Nat
  name            : String
  allowedMeasures : List Nat := []
  params          : List ParamRange := []
  deriving DecidableEq, Repr

structure RawConvDef where
  fromId : Nat
  toId   : Nat
  rate   : Rat
  loss   : Rat
  deriving DecidableEq, Repr

/-- Monotonic 1-based Context-global symbol ID allocator (shared by all Lexicons in one Context). -/
structure ContextIdAlloc where
  contextId     : Nat
  nextMeasureId : Nat := 1
  nextConceptId : Nat := 1
  deriving DecidableEq, Repr

structure LexiconBuilderState where
  contextId : Nat
  measures  : List RawMeasureDef := []
  concepts  : List RawConceptDef := []
  converts  : List RawConvDef := []
  deriving DecidableEq, Repr

def lexiconBuilderCreate (ctxId : Nat) : LexiconBuilderState :=
  { contextId := ctxId }

/-- Models `LexiconBuilder.Clear`: empties staged measures, concepts, and conversions while
    preserving `contextId`; Context-global monotonic ID counters in `ContextIdAlloc` are untouched
    and never recycled. -/
def lexiconBuilderClear (b : LexiconBuilderState) : LexiconBuilderState :=
  { contextId := b.contextId, measures := [], concepts := [], converts := [] }

def hasMeasureNameCollision (dst src : List RawMeasureDef) : Bool :=
  src.any (fun sm => dst.any (fun dm => decide (dm.name = sm.name ∧ dm.id ≠ sm.id)))

def hasConceptNameCollision (dst src : List RawConceptDef) : Bool :=
  src.any (fun sc => dst.any (fun dc => decide (dc.name = sc.name ∧ dc.id ≠ sc.id)))

def lexiconBuilderAddMeasure (alloc : ContextIdAlloc) (b : LexiconBuilderState) (name : String) :
    Except ApiStatus (ContextIdAlloc × LexiconBuilderState × Nat) :=
  if alloc.contextId ≠ b.contextId || name.isEmpty then
    .error .invalidArgument
  else if b.measures.any (fun m => decide (m.name = name)) then
    .error .alreadyExists
  else
    let mid := alloc.nextMeasureId
    let alloc' := { alloc with nextMeasureId := mid + 1 }
    let b' := { b with measures := b.measures ++ [{ id := mid, name := name }] }
    .ok (alloc', b', mid)

/-- Models `LexiconBuilder.AddConcept`:
    - Accepts `allowedMeasureIds : List Nat` (`[]` = polymorphic/any measure, `[m]` = unique bound
      measure enabling auto-inheritance, `≥ 2` = explicit measure whitelist), rejecting sentinel `0`
      and duplicate measure IDs with `.invalidArgument` and unregistered non-zero IDs with `.notFound`;
    - Validates all `ParamRange` bounds (`lo ≤ hi`) and collision-free non-empty parameter names
      (`uniqueNonEmptyParamNames`);
    - Rejects duplicate concept names within the builder with `.alreadyExists`. -/
def lexiconBuilderAddConcept (alloc : ContextIdAlloc) (b : LexiconBuilderState)
    (name : String) (allowedMeasureIds : List Nat) (params : List ParamRange) :
    Except ApiStatus (ContextIdAlloc × LexiconBuilderState × Nat) :=
  if alloc.contextId ≠ b.contextId || name.isEmpty ||
     allowedMeasureIds.any (fun mid => decide (mid = 0)) ||
     allowedMeasureIds.eraseDups.length != allowedMeasureIds.length ||
     !(params.all ParamRange.valid) || !uniqueNonEmptyParamNames params then
    .error .invalidArgument
  else if !(allowedMeasureIds.all (fun mid => b.measures.any (fun m => decide (m.id = mid)))) then
    .error .notFound
  else if b.concepts.any (fun c => decide (c.name = name)) then
    .error .alreadyExists
  else
    let cid := alloc.nextConceptId
    let alloc' := { alloc with nextConceptId := cid + 1 }
    let b' := { b with concepts := b.concepts ++ [{ id := cid, name := name, allowedMeasures := allowedMeasureIds, params := params }] }
    .ok (alloc', b', cid)

def lexiconBuilderAddConversion (b : LexiconBuilderState) (fromId toId : Nat) (rate loss : Rat) :
    Except ApiStatus LexiconBuilderState :=
  if fromId = 0 || toId = 0 || !validConvEdgeParams rate loss then
    .error .invalidArgument
  else if !(b.measures.any (fun m => decide (m.id = fromId))) || !(b.measures.any (fun m => decide (m.id = toId))) then
    .error .notFound
  else
    .ok { b with converts := b.converts ++ [{ fromId := fromId, toId := toId, rate := rate, loss := loss }] }

/-- Models `LexiconBuilder.Import(sourceLexicon)`:
    - Rejects cross-Context imports with `.invalidArgument`.
    - Enforces separate Measure and Concept per-Lexicon namespaces:
      different IDs with the same name in the same namespace fail atomically with `.alreadyExists`.
    - Deduplicates diamond imports of the same measure ID, concept ID, or `RawConvDef` idempotently. -/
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

private theorem foldl_dedup_mem {α : Type} (has : List α → α → Bool) (P : List α → α → Prop)
    (hhas : ∀ a x, has a x = true → P a x)
    (hnew : ∀ a x, P (a ++ [x]) x)
    (hmono : ∀ a x y, P a y → P (a ++ [x]) y)
    (src acc : List α) :
    ∀ x ∈ src, P (src.foldl (fun a s => if has a s then a else a ++ [s]) acc) x := by
  have hpres : ∀ (l a : List α) (y : α), P a y →
      P (l.foldl (fun a0 s0 => if has a0 s0 then a0 else a0 ++ [s0]) a) y := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons z zs ihz =>
      intro a y h; simp only [List.foldl_cons]; apply ihz
      split
      · exact h
      · exact hmono a z y h
  induction src generalizing acc with
  | nil => intro _ hx; cases hx
  | cons s ss ih =>
    intro x hx; simp only [List.foldl_cons]
    cases hx with
    | head =>
      split
      · rename_i hc; exact hpres ss acc s (hhas acc s hc)
      · exact hpres ss (acc ++ [s]) s (hnew acc s)
    | tail _ hrest => exact ih _ x hrest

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
            idOf x = idOf s := fun idOf src acc =>
        foldl_dedup_mem (fun a s0 => a.any (fun y => decide (idOf y = idOf s0)))
          (fun a s => ∃ x ∈ a, idOf x = idOf s)
          (fun _ _ hc => by simpa only [List.any_eq_true, decide_eq_true_eq] using hc)
          (fun a s => ⟨s, List.mem_append_right _ (List.Mem.head _), rfl⟩)
          (fun a z _ ⟨y, hy, hyk⟩ => ⟨y, List.mem_append_left _ hy, hyk⟩) src acc
      have hsubEq : ∀ (src acc : List RawConvDef),
          ∀ e ∈ src, e ∈ src.foldl (fun a e0 => if a.contains e0 then a else a ++ [e0]) acc := fun src acc =>
        foldl_dedup_mem (fun a e0 => a.contains e0) (fun a e => e ∈ a)
          (fun _ _ hc => List.contains_iff_mem.mp hc)
          (fun a s => List.mem_append_right _ (List.Mem.head _))
          (fun a _ _ h => List.mem_append_left _ h) src acc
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
          exact False.elim (hne ((hwf.1 dm hdm xm hxm (hname.trans (hIdM xm hxm sm hsm hxid).symm)).trans hxid))
      have hcc : hasConceptNameCollision mc base.concepts = false := by
        cases h : hasConceptNameCollision mc base.concepts
        · rfl
        · unfold hasConceptNameCollision at h
          simp only [List.any_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨sc, hsc, dc, hdc, hname, hne⟩
          rcases hsubId (·.id) base.concepts dst.concepts sc hsc with ⟨xc, hxc, hxid⟩
          exact False.elim (hne ((hwf.2 dc hdc xc hxc (hname.trans (hIdC xc hxc sc hsc hxid).symm)).trans hxid))
      rw [hmc, hcc]
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_dedup_by_id_noop (·.id) mm base.measures (hsubId (·.id) base.measures dst.measures),
          foldl_dedup_by_id_noop (·.id) mc base.concepts (hsubId (·.id) base.concepts dst.concepts),
          foldl_dedup_eq_noop me base.converts (hsubEq base.converts dst.converts)]

/-! ### `lexiconBuilderBuild`: Canonical Sparse-ID → Dense `Fin nM` Compilation -/

def insertById {α : Type} (idOf : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if idOf x ≤ idOf y then x :: y :: ys else y :: insertById idOf x ys

def sortById {α : Type} (idOf : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertById idOf x (sortById idOf xs)

theorem insertById_perm {α : Type} (idOf : α → Nat) (x : α) (xs : List α) :
    List.Perm (insertById idOf x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertById]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortById_perm {α : Type} (idOf : α → Nat) (xs : List α) :
    List.Perm (sortById idOf xs) xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insertById_perm idOf x (sortById idOf xs)).trans (List.Perm.cons x ih)

theorem insertById_pairwise {α : Type} (idOf : α → Nat) (x : α) (xs : List α)
    (hp : xs.Pairwise (fun a b => idOf a ≤ idOf b)) :
    (insertById idOf x xs).Pairwise (fun a b => idOf a ≤ idOf b) := by
  induction xs with
  | nil => exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | cons y ys ih =>
    rw [List.pairwise_cons] at hp
    simp only [insertById]
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hp⟩
      intro z hz
      cases hz with
      | head => exact hxy
      | tail _ hzy => exact Nat.le_trans hxy (hp.1 z hzy)
    · rename_i hnot
      have hyx : idOf y ≤ idOf x := by omega
      refine List.pairwise_cons.mpr ⟨?_, ih hp.2⟩
      intro z hz
      have hmem := (insertById_perm idOf x ys).mem_iff.mp hz
      cases hmem with
      | head => exact hyx
      | tail _ hzy => exact hp.1 z hzy

theorem sortById_sorted {α : Type} (idOf : α → Nat) (xs : List α) :
    (sortById idOf xs).Pairwise (fun a b => idOf a ≤ idOf b) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertById_pairwise idOf x (sortById idOf xs) ih

/-- If `xs` is pairwise `idOf a ≤ idOf b` AND has pairwise distinct IDs, then indexing by `Fin xs.length`
    is strictly order-preserving: `i < j ↔ idOf xs[i] < idOf xs[j]`! -/
theorem sorted_distinct_strict_lt {α : Type} (idOf : α → Nat) (xs : List α)
    (hsort : xs.Pairwise (fun a b => idOf a ≤ idOf b))
    (hnd : (xs.map idOf).Nodup) :
    ∀ (i j : Fin xs.length), i.val < j.val → idOf xs[i.val] < idOf xs[j.val] := by
  induction xs with
  | nil => intro i; exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a as ih =>
    rw [List.pairwise_cons] at hsort
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    intro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
    dsimp only at hij ⊢
    cases iv with
    | zero =>
      cases jv with
      | zero => omega
      | succ j' =>
        have hlt : j' < as.length := by simp only [List.length_cons] at hj; omega
        have hmem : as[j'] ∈ as := List.getElem_mem hlt
        have hle : idOf a ≤ idOf as[j'] := hsort.1 as[j'] hmem
        have hne : idOf a ≠ idOf as[j'] := fun he => hnd.1 ⟨as[j'], hmem, he.symm⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        omega
    | succ i' =>
      cases jv with
      | zero => omega
      | succ j' =>
        have hi' : i' < as.length := by simp only [List.length_cons] at hi; omega
        have hj' : j' < as.length := by simp only [List.length_cons] at hj; omega
        simp only [List.getElem_cons_succ]
        exact ih hsort.2 hnd.2 ⟨i', hi'⟩ ⟨j', hj'⟩ (by dsimp only; omega)

private theorem mem_eq_of_map_nodup {α β : Type} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (hf : f x = f y) : x = y := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    cases hx <;> cases hy
    · rfl
    · rename_i hm; exact False.elim (hnd.1 ⟨y, hm, hf.symm⟩)
    · rename_i hm; exact False.elim (hnd.1 ⟨x, hm, hf⟩)
    · exact ih hnd.2 ‹_› ‹_›

/-- Strictly ordered lists with unique keys that are permutations of each other are identical. -/
theorem sorted_distinct_perm_eq {α : Type} (idOf : α → Nat) (xs ys : List α)
    (hperm : List.Perm xs ys)
    (hsx : xs.Pairwise (fun a b => idOf a ≤ idOf b))
    (hsy : ys.Pairwise (fun a b => idOf a ≤ idOf b))
    (hnd : (xs.map idOf).Nodup) :
    xs = ys :=
  List.Perm.eq_of_pairwise (fun _ _ hx hy h1 h2 =>
    mem_eq_of_map_nodup hnd hx (hperm.mem_iff.mpr hy) (Nat.le_antisymm h1 h2)) hsx hsy hperm

theorem sortById_perm_eq {α : Type} (idOf : α → Nat) (xs ys : List α)
    (hperm : List.Perm xs ys) (hnd : (xs.map idOf).Nodup) :
    sortById idOf xs = sortById idOf ys := by
  have hp : List.Perm (sortById idOf xs) (sortById idOf ys) :=
    (sortById_perm idOf xs).trans (hperm.trans (sortById_perm idOf ys).symm)
  have hnd' : ((sortById idOf xs).map idOf).Nodup :=
    ((sortById_perm idOf xs).map idOf).nodup_iff.mpr hnd
  exact sorted_distinct_perm_eq idOf _ _ hp (sortById_sorted idOf xs) (sortById_sorted idOf ys) hnd'

def findFinIdx {α : Type} (p : α → Bool) : (xs : List α) → Option (Fin xs.length)
  | [] => none
  | x :: xs =>
    if p x then some ⟨0, Nat.zero_lt_succ _⟩
    else (findFinIdx p xs).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def resolveRawConvs {nM : Nat} (lookupM : Nat → Option (Fin nM)) :
    List RawConvDef → Option (List (ConvEdge nM Rat))
  | [] => some []
  | e :: es =>
    match lookupM e.fromId, lookupM e.toId, resolveRawConvs lookupM es with
    | some u, some v, some tail => some ({ u := u, v := v, rate := e.rate, loss := e.loss } :: tail)
    | _, _, _ => none

def resolveRawMeasureIds {nM : Nat} (lookupM : Nat → Option (Fin nM)) :
    List Nat → Option (List (Fin nM))
  | [] => some []
  | mid :: mids =>
    match lookupM mid, resolveRawMeasureIds lookupM mids with
    | some m, some tail => some (m :: tail)
    | _, _ => none

def resolveRawConcepts {nM : Nat} (lookupM : Nat → Option (Fin nM)) :
    List RawConceptDef → Option (List (ConceptDef nM))
  | [] => some []
  | c :: cs =>
    match resolveRawMeasureIds lookupM c.allowedMeasures, resolveRawConcepts lookupM cs with
    | some ms, some tail => some ({ name := c.name, allowedMeasures := ms, params := c.params } :: tail)
    | _, _ => none

theorem resolveRawConcepts_length {nM : Nat} (lookupM : Nat → Option (Fin nM))
    (cs : List RawConceptDef) (out : List (ConceptDef nM))
    (h : resolveRawConcepts lookupM cs = some out) : out.length = cs.length := by
  induction cs generalizing out with
  | nil => cases h; rfl
  | cons c cs ih =>
    unfold resolveRawConcepts at h
    cases hm : resolveRawMeasureIds lookupM c.allowedMeasures with
    | none => simp [hm] at h
    | some ms =>
      cases ht : resolveRawConcepts lookupM cs with
      | none => simp [hm, ht] at h
      | some tail => simp only [hm, ht, Option.some.injEq] at h; subst h; simp [ih tail ht]

private theorem findFinIdx_spec {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (i : Fin xs.length),
      findFinIdx p xs = some i → p xs[i.val] = true
  | [], i, _ => False.elim (Nat.not_lt_zero _ i.isLt)
  | x :: xs, i, h => by
    unfold findFinIdx at h
    cases hp : p x with
    | true =>
      simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hp
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : findFinIdx p xs with
      | none => rw [hf] at h; cases h
      | some j =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact findFinIdx_spec p xs j hf

private theorem resolveRawMeasureIds_map_ids (sM : List RawMeasureDef) :
    ∀ (mids : List Nat) (ms : List (Fin sM.length)),
      resolveRawMeasureIds (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM) mids = some ms →
      ms.map (fun i => sM[i.val].id) = mids
  | [], ms, h => by cases h; rfl
  | mid :: mids, ms, h => by
    unfold resolveRawMeasureIds at h
    cases hf : findFinIdx (fun m => decide (m.id = mid)) sM with
    | none => simp [hf] at h
    | some i =>
      cases ht : resolveRawMeasureIds (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM) mids with
      | none => simp [hf, ht] at h
      | some tail =>
        simp only [hf, ht, Option.some.injEq] at h
        subst h
        have hi : sM[i.val].id = mid := of_decide_eq_true (findFinIdx_spec (fun m => decide (m.id = mid)) sM i hf)
        simp only [List.map_cons, hi, resolveRawMeasureIds_map_ids sM mids tail ht]

private theorem resolveRawConcepts_getElem (sM : List RawMeasureDef) :
    ∀ (cs : List RawConceptDef) (out : List (ConceptDef sM.length)),
      resolveRawConcepts (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM) cs = some out →
      ∀ (k : Nat) (hk : k < cs.length) (ho : k < out.length),
        out[k].name = cs[k].name ∧
        out[k].allowedMeasures.map (fun i => sM[i.val].id) = cs[k].allowedMeasures ∧
        out[k].params = cs[k].params
  | [], _, _, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | c :: cs, out, h, k, hk, ho => by
    unfold resolveRawConcepts at h
    cases hm : resolveRawMeasureIds (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM) c.allowedMeasures with
    | none => simp [hm] at h
    | some ms =>
      cases ht : resolveRawConcepts (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM) cs with
      | none => simp [hm, ht] at h
      | some tail =>
        simp only [hm, ht, Option.some.injEq] at h
        subst h
        cases k with
        | zero => exact ⟨rfl, resolveRawMeasureIds_map_ids sM c.allowedMeasures ms hm, rfl⟩
        | succ k' => exact resolveRawConcepts_getElem sM cs tail ht k' (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ ho)

private theorem resolveRawConvs_perm {nM : Nat} (lookupM : Nat → Option (Fin nM))
    {es1 es2 : List RawConvDef} (hp : List.Perm es1 es2) :
    ∀ out1, resolveRawConvs lookupM es1 = some out1 →
      ∃ out2, resolveRawConvs lookupM es2 = some out2 ∧ List.Perm out1 out2 := by
  induction hp with
  | nil => intro out1 h; cases h; exact ⟨[], rfl, List.Perm.nil⟩
  | @cons e l1 l2 _ ih =>
    intro out1 h; unfold resolveRawConvs at h
    cases hu : lookupM e.fromId with
    | none => simp [hu] at h
    | some u =>
      cases hv : lookupM e.toId with
      | none => simp [hu, hv] at h
      | some v =>
        cases ht : resolveRawConvs lookupM l1 with
        | none => simp [hu, hv, ht] at h
        | some t1 =>
          simp only [hu, hv, ht, Option.some.injEq] at h; subst h
          rcases ih t1 ht with ⟨t2, ht2, hpt⟩
          refine ⟨{ u := u, v := v, rate := e.rate, loss := e.loss } :: t2, ?_, List.Perm.cons _ hpt⟩
          unfold resolveRawConvs; simp [hu, hv, ht2]
  | swap e1 e2 es =>
    intro out1 h; unfold resolveRawConvs at h
    cases hu2 : lookupM e2.fromId with
    | none => simp [hu2] at h
    | some u2 =>
      cases hv2 : lookupM e2.toId with
      | none => simp [hu2, hv2] at h
      | some v2 =>
        cases hrest : resolveRawConvs lookupM (e1 :: es) with
        | none => simp [hu2, hv2, hrest] at h
        | some t =>
          simp only [hu2, hv2, hrest, Option.some.injEq] at h; subst h
          unfold resolveRawConvs at hrest
          cases hu1 : lookupM e1.fromId with
          | none => simp [hu1] at hrest
          | some u1 =>
            cases hv1 : lookupM e1.toId with
            | none => simp [hu1, hv1] at hrest
            | some v1 =>
              cases htail : resolveRawConvs lookupM es with
              | none => simp [hu1, hv1, htail] at hrest
              | some tail =>
                simp only [hu1, hv1, htail, Option.some.injEq] at hrest; subst hrest
                refine ⟨{ u := u1, v := v1, rate := e1.rate, loss := e1.loss } ::
                        { u := u2, v := v2, rate := e2.rate, loss := e2.loss } :: tail, ?_,
                        List.Perm.swap _ _ _⟩
                simp only [resolveRawConvs, hu1, hv1, hu2, hv2, htail]
  | trans _ _ ih1 ih2 =>
    intro out1 h1
    rcases ih1 out1 h1 with ⟨out2, h2, hp12⟩
    rcases ih2 out2 h2 with ⟨out3, h3, hp23⟩
    exact ⟨out3, h3, hp12.trans hp23⟩

/-- Sealed result of `lexiconBuilderBuild`: dense `CompiledLexicon` together with its sorted Context
    `MeasureId` and `ConceptId` lookup tables. -/
structure BuiltLexicon where
  nM    : Nat
  nC    : Nat
  clex  : CompiledLexicon nM nC
  mIds  : Fin nM → Nat
  cIds  : Fin nC → Nat

private def lexiconBuilderBuildSorted (sMeasures : List RawMeasureDef)
    (sConcepts : List RawConceptDef) (converts : List RawConvDef) : Except ApiStatus BuiltLexicon :=
  if !(sMeasures.map (·.id)).Nodup || !(sConcepts.map (·.id)).Nodup then
    .error .invalidArgument
  else
    let nM := sMeasures.length
    let nC := sConcepts.length
    let lookupM (mid : Nat) : Option (Fin nM) := findFinIdx (fun m => decide (m.id = mid)) sMeasures
    match hrc : resolveRawConcepts lookupM sConcepts, resolveRawConvs lookupM converts with
    | some cList, some eList =>
      have hlen : cList.length = nC := resolveRawConcepts_length lookupM sConcepts cList hrc
      let lex : Lexicon nM nC :=
        { measureNames := fun i => sMeasures[i.val].name
        , converts := eList
        , concepts := fun j => cList[j.val]'(by rw [hlen]; exact j.isLt) }
      match compileLexicon lex with
      | some clex =>
        .ok { nM := nM, nC := nC, clex := clex
            , mIds := fun i => sMeasures[i.val].id
            , cIds := fun j => sConcepts[j.val].id }
      | none => .error .validationFailed
    | _, _ => .error .notFound

/-- Full `LexiconBuilder.Build` compiler:
    1. Rejects duplicate Context IDs (`.invalidArgument`);
    2. Sorts `measures` strictly ascending by Context measure ID (guaranteeing 4th-key measure-ID
       vertex-sequence canonicality matches dense `Fin nM` numeric order);
    3. Remaps all concept `allowedMeasures` whitelists and conversions into dense `Fin nM`
       (`.notFound` on dangling IDs);
    4. Runs full `compileLexicon` (separate non-empty namespaces, duplicate-free `allowedMeasures`,
       valid `ParamRange`s and unique non-empty parameter names, Theorem 2 Bellman-Ford
       no-arbitrage, and canonical APSP compilation). -/
def lexiconBuilderBuild (b : LexiconBuilderState) : Except ApiStatus BuiltLexicon :=
  lexiconBuilderBuildSorted (sortById (·.id) b.measures) (sortById (·.id) b.concepts) b.converts

/-- Soundness of `lexiconBuilderBuild`: every successfully built Lexicon has:
    1. Strictly ascending sparse-to-dense measure-ID mapping (`i < j → mIds i < mIds j`), proving
       the 4th-key measure-ID tie-breaker agrees 1:1 with Core `Fin nM` order;
    2. Every raw measure in `b.measures` represented at a unique dense `Fin nM`;
    3. Every raw concept in `b.concepts` represented at a unique dense `Fin nC`, faithfully mapping
       `allowedMeasures` into `Fin nM` (`allowedMeasures.map mIds = c.allowedMeasures`), preserving
       named `ParamRange`s, and satisfying `ConceptDef.valid = true`;
    4. Exact `ValidEdge` on every conversion and Theorem 2 global no-arbitrage Lyapunov valuation. -/
theorem lexiconBuilderBuild_sound (b : LexiconBuilderState) (res : BuiltLexicon)
    (hbuild : lexiconBuilderBuild b = .ok res) :
    (∀ i j : Fin res.nM, i.val < j.val → res.mIds i < res.mIds j) ∧
    (∀ m ∈ b.measures, ∃ i : Fin res.nM, res.mIds i = m.id ∧ res.clex.lexicon.measureNames i = m.name) ∧
    (∀ c ∈ b.concepts, ∃ j : Fin res.nC,
      res.cIds j = c.id ∧
      (res.clex.lexicon.concepts j).name = c.name ∧
      (res.clex.lexicon.concepts j).allowedMeasures.map res.mIds = c.allowedMeasures ∧
      (res.clex.lexicon.concepts j).params = c.params ∧
      (res.clex.lexicon.concepts j).valid = true) ∧
    (∀ e ∈ res.clex.lexicon.converts, ValidEdge e) ∧
    IsValidValuation res.clex.lexicon.converts (bf res.clex.lexicon.converts res.nM) := by
  unfold lexiconBuilderBuild lexiconBuilderBuildSorted at hbuild
  dsimp only at hbuild
  let sM := sortById (·.id) b.measures
  let sC := sortById (·.id) b.concepts
  by_cases hnd : (!(decide (sM.map (·.id)).Nodup) || !(decide (sC.map (·.id)).Nodup)) = true
  · simp [sM, sC, hnd] at hbuild
  · simp only [sM, sC, hnd, Bool.false_eq_true, ↓reduceIte] at hbuild
    have hndM : (sM.map (·.id)).Nodup := by
      cases h : decide (sM.map (·.id)).Nodup
      · simp [h] at hnd
      · exact of_decide_eq_true h
    split at hbuild
    · rename_i cList eList hrc hre
      cases hcomp : compileLexicon _ with
      | none => rw [hcomp] at hbuild; cases hbuild
      | some clex =>
        rw [hcomp] at hbuild
        injection hbuild with hres
        subst hres
        rcases validateLexicon_sound clex.lexicon clex.valid with
          ⟨_, _, _, _, hConceptValid, _, _, _, hValidEdges, hVal⟩
        have hlenC : cList.length = sC.length := resolveRawConcepts_length _ sC cList hrc
        have hlex_eq : clex.lexicon =
            { measureNames := fun i => sM[i.val].name
            , converts := eList
            , concepts := fun j => cList[j.val]'(by rw [hlenC]; exact j.isLt) } := by
          unfold compileLexicon at hcomp
          split at hcomp
          · injection hcomp with hc; subst hc; rfl
          · cases hcomp
        refine ⟨?_, ?_, ?_, hValidEdges, hVal⟩
        · exact sorted_distinct_strict_lt (·.id) sM (sortById_sorted (·.id) b.measures) hndM
        · intro m hm
          have hmem_sM : m ∈ sM := (sortById_perm (·.id) b.measures).mem_iff.mpr hm
          rcases List.getElem_of_mem hmem_sM with ⟨k, hk, hget⟩
          refine ⟨⟨k, hk⟩, ?_, ?_⟩
          · dsimp only; rw [hget]
          · rw [hlex_eq]; dsimp only; rw [hget]
        · intro c hc
          have hmem_sC : c ∈ sC := (sortById_perm (·.id) b.concepts).mem_iff.mpr hc
          rcases List.getElem_of_mem hmem_sC with ⟨k, hk, hget⟩
          have hko : k < cList.length := by rw [hlenC]; exact hk
          have hge := resolveRawConcepts_getElem sM sC cList hrc k hk hko
          refine ⟨⟨k, hk⟩, ?_, ?_, ?_, ?_, hConceptValid ⟨k, hk⟩⟩
          · dsimp only; rw [hget]
          · rw [hlex_eq]; dsimp only; rw [hge.1, hget]
          · rw [hlex_eq]; dsimp only; rw [← hget]; exact hge.2.1
          · rw [hlex_eq]; dsimp only; rw [hge.2.2, hget]
    · cases hbuild

/-- Import-order / declaration-order invariance of `lexiconBuilderBuild`:
    any two Lexicon builders whose measure, concept, and conversion lists are permutations of each
    other (e.g., produced by importing disjoint source Lexicons in opposite orders) compile to the
    **identical** `nM`, `nC`, `mIds`, `cIds`, `measureNames`, `concepts`, and **identically equal**
    APSP conversion routing tables `compileApsp`! -/
theorem lexiconBuilderBuild_perm_invariant (b1 b2 : LexiconBuilderState) (res1 : BuiltLexicon)
    (hpM : List.Perm b1.measures b2.measures)
    (hpC : List.Perm b1.concepts b2.concepts)
    (hpE : List.Perm b1.converts b2.converts)
    (hbuild1 : lexiconBuilderBuild b1 = .ok res1) :
    ∃ res2 : BuiltLexicon,
      lexiconBuilderBuild b2 = .ok res2 ∧
      ∃ (hM : res1.nM = res2.nM) (hC : res1.nC = res2.nC),
        (∀ i : Fin res1.nM, res2.mIds (hM ▸ i) = res1.mIds i) ∧
        (∀ j : Fin res1.nC, res2.cIds (hC ▸ j) = res1.cIds j) ∧
        (∀ u v : Fin res1.nM,
          res2.clex.routes (hM ▸ u) (hM ▸ v) = hM ▸ res1.clex.routes u v) := by
  unfold lexiconBuilderBuild lexiconBuilderBuildSorted at hbuild1
  dsimp only at hbuild1
  let sM1 := sortById (·.id) b1.measures
  let sC1 := sortById (·.id) b1.concepts
  by_cases hnd1 : (!(decide (sM1.map (·.id)).Nodup) || !(decide (sC1.map (·.id)).Nodup)) = true
  · simp [sM1, sC1, hnd1] at hbuild1
  · simp only [sM1, sC1, hnd1, Bool.false_eq_true, ↓reduceIte] at hbuild1
    have hndM1 : (sM1.map (·.id)).Nodup := by
      cases h : decide (sM1.map (·.id)).Nodup
      · simp [h] at hnd1
      · exact of_decide_eq_true h
    have hndC1 : (sC1.map (·.id)).Nodup := by
      cases h : decide (sC1.map (·.id)).Nodup
      · simp [h] at hnd1
      · exact of_decide_eq_true h
    have hndM1_raw : (b1.measures.map (·.id)).Nodup :=
      ((sortById_perm (·.id) b1.measures).map (·.id)).nodup_iff.mp hndM1
    have hndC1_raw : (b1.concepts.map (·.id)).Nodup :=
      ((sortById_perm (·.id) b1.concepts).map (·.id)).nodup_iff.mp hndC1
    have hsMeq : sortById (·.id) b1.measures = sortById (·.id) b2.measures :=
      sortById_perm_eq (·.id) b1.measures b2.measures hpM hndM1_raw
    have hsCeq : sortById (·.id) b1.concepts = sortById (·.id) b2.concepts :=
      sortById_perm_eq (·.id) b1.concepts b2.concepts hpC hndC1_raw
    split at hbuild1
    · rename_i cList eList1 hrc hre1
      cases hcomp1 : compileLexicon _ with
      | none => rw [hcomp1] at hbuild1; cases hbuild1
      | some clex1 =>
        rw [hcomp1] at hbuild1
        injection hbuild1 with hres1; subst hres1
        rcases resolveRawConvs_perm (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM1) hpE eList1 hre1 with
          ⟨eList2, hre2, hpE_res⟩
        have hvl1 : validateLexicon { measureNames := fun i => sM1[i.val].name
                                    , converts := eList1
                                    , concepts := fun j => cList[j.val]'(by rw [resolveRawConcepts_length _ sC1 cList hrc]; exact j.isLt) } = true := by
          unfold compileLexicon at hcomp1
          split at hcomp1
          · assumption
          · cases hcomp1
        have hvc1 : validateConversions eList1 = true := by
          unfold validateLexicon at hvl1
          simp only [Bool.and_eq_true] at hvl1
          exact hvl1.1.2
        have hperm_res := compileApsp_perm_invariant hpE_res hvc1
        have hvc2 : validateConversions eList2 = true := hperm_res.1
        have hapsp_eq : compileApsp eList1 = compileApsp eList2 := hperm_res.2
        have hvl2 : validateLexicon { measureNames := fun i => sM1[i.val].name
                                    , converts := eList2
                                    , concepts := fun j => cList[j.val]'(by rw [resolveRawConcepts_length _ sC1 cList hrc]; exact j.isLt) } = true := by
          unfold validateLexicon at hvl1 ⊢
          simp only [Bool.and_eq_true] at hvl1 ⊢
          exact ⟨⟨hvl1.1.1, hvc2⟩, hvl1.2⟩
        let lex2 : Lexicon sM1.length sC1.length :=
          { measureNames := fun i => sM1[i.val].name
          , converts := eList2
          , concepts := fun j => cList[j.val]'(by rw [resolveRawConcepts_length _ sC1 cList hrc]; exact j.isLt) }
        let clex2 : CompiledLexicon sM1.length sC1.length := compileLexiconChecked lex2 hvl2
        refine ⟨{ nM := sM1.length, nC := sC1.length, clex := clex2
                , mIds := fun i => sM1[i.val].id
                , cIds := fun j => sC1[j.val].id }, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
        · unfold lexiconBuilderBuild
          rw [← hsMeq, ← hsCeq]
          unfold lexiconBuilderBuildSorted
          dsimp only
          simp only [sM1, sC1, hnd1, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i cL eL hrc' hre'
            rw [hrc] at hrc'; injection hrc' with hcL; subst hcL
            rw [hre2] at hre'; injection hre' with heL; subst heL
            have hcomp2 : compileLexicon { measureNames := fun i => sM1[i.val].name
                                         , converts := eList2
                                         , concepts := fun j => cList[j.val]'(by rw [resolveRawConcepts_length _ sC1 cList hrc]; exact j.isLt) } = some clex2 := by
              unfold compileLexicon
              simp only [hvl2, ↓reduceDIte]
              rfl
            rw [hcomp2]
          · rename_i hne
            exact False.elim (hne cList eList2 hrc hre2)
        · intro u v
          have hlex1_conv : clex1.lexicon.converts = eList1 := by
            have hcl : ∀ {m c : Nat} {l : Lexicon m c} {cl : CompiledLexicon m c},
                compileLexicon l = some cl → cl.lexicon = l := by
              intro m c l cl h
              unfold compileLexicon at h
              split at h
              · injection h with h'; rw [← h']
              · cases h
            exact congrArg Lexicon.converts (hcl hcomp1)
          rw [CompiledLexicon.routes_eq clex2, CompiledLexicon.routes_eq clex1, hlex1_conv]
          change compileApsp eList2 u v = compileApsp eList1 u v
          rw [hapsp_eq]
    · cases hbuild1

/-- `LexiconBuilder` merges independent Lexicons from the same `Context` via `Import` and
compiles them into an immutable `Lexicon` via `Build`:

1. Importing a `Lexicon` from another `Context` returns `INVALID_ARGUMENT`.
2. If two distinct Context IDs share the same UTF-8 name within the Measure or Concept namespace,
   `Import` fails atomically with `ALREADY_EXISTS` and preserves prior staged authored content
   (and ID allocator state on `LexiconBuilder`), while resetting `lastError` on entry per the
   builder error contract.
3. Re-importing the same `Lexicon` (including across diamond dependency graphs) is idempotent.
4. `Build` orders sparse Context measure IDs in ascending order into compact internal indices so
   tie-breaking stays deterministic, preserves every concept's `allowedMeasures` whitelist and
   parameter bounds (with optional non-empty names), validates conversion parameters, and verifies
   global no-arbitrage (Tier 0 §1).
5. For a fixed set of symbols with previously assigned context-global IDs, permuting stored
   measure, concept, and conversion records yields the same compiled symbol indices and canonical
   routing table; initial symbol registration assigns context-global IDs. -/
@[ogmr_unit interfaceAuthoring 10 iface_lexicon_builder "Lexicon Import and Build Soundness"]
theorem lexiconBuilder_import_and_build_sound :
    (∀ dst src : LexiconBuilderState, dst.contextId ≠ src.contextId →
      lexiconBuilderImport dst src = .error .invalidArgument) ∧
    (∀ dst src : LexiconBuilderState, dst.contextId = src.contextId →
      ((lexiconBuilderImport dst src = .error .alreadyExists) ↔
       ((∃ sm ∈ src.measures, ∃ dm ∈ dst.measures, dm.name = sm.name ∧ dm.id ≠ sm.id) ∨
        (∃ sc ∈ src.concepts, ∃ dc ∈ dst.concepts, dc.name = sc.name ∧ dc.id ≠ sc.id)))) ∧
    (∀ dst base merged : LexiconBuilderState,
      lexiconBuilderImport dst base = .ok merged → WellFormedBuilder merged →
      (∀ m1 ∈ merged.measures, ∀ m2 ∈ base.measures, m1.id = m2.id → m1.name = m2.name) →
      (∀ c1 ∈ merged.concepts, ∀ c2 ∈ base.concepts, c1.id = c2.id → c1.name = c2.name) →
      lexiconBuilderImport merged base = .ok merged) ∧
    (∀ (b : LexiconBuilderState) (res : BuiltLexicon),
      lexiconBuilderBuild b = .ok res →
      (∀ i j : Fin res.nM, i.val < j.val → res.mIds i < res.mIds j) ∧
      (∀ m ∈ b.measures, ∃ i : Fin res.nM, res.mIds i = m.id ∧ res.clex.lexicon.measureNames i = m.name) ∧
      (∀ c ∈ b.concepts, ∃ j : Fin res.nC,
        res.cIds j = c.id ∧
        (res.clex.lexicon.concepts j).name = c.name ∧
        (res.clex.lexicon.concepts j).allowedMeasures.map res.mIds = c.allowedMeasures ∧
        (res.clex.lexicon.concepts j).params = c.params ∧
        (res.clex.lexicon.concepts j).valid = true) ∧
      (∀ e ∈ res.clex.lexicon.converts, ValidEdge e) ∧
      IsValidValuation res.clex.lexicon.converts (bf res.clex.lexicon.converts res.nM)) ∧
    (∀ (b1 b2 : LexiconBuilderState) (res1 : BuiltLexicon),
      List.Perm b1.measures b2.measures →
      List.Perm b1.concepts b2.concepts →
      List.Perm b1.converts b2.converts →
      lexiconBuilderBuild b1 = .ok res1 →
      ∃ res2 : BuiltLexicon,
        lexiconBuilderBuild b2 = .ok res2 ∧
        ∃ (hM : res1.nM = res2.nM) (hC : res1.nC = res2.nC),
          (∀ i : Fin res1.nM, res2.mIds (hM ▸ i) = res1.mIds i) ∧
          (∀ j : Fin res1.nC, res2.cIds (hC ▸ j) = res1.cIds j) ∧
          (∀ u v : Fin res1.nM,
            res2.clex.routes (hM ▸ u) (hM ▸ v) = hM ▸ res1.clex.routes u v)) :=
  ⟨lexiconBuilderImport_cross_context_err,
   lexiconBuilderImport_collision_iff,
   lexiconBuilderImport_diamond_idempotent,
   lexiconBuilderBuild_sound,
   lexiconBuilderBuild_perm_invariant⟩

/-! ## 1B. Structured Validation Errors & Binary64 1-ULP Downward Weight Projection -/

/-- Structured static validation error codes reported by authoring builders (`LexiconBuilder`
    and `GraphBuilder`). Maps 1:1 to `OgmrValidationErrorCode` in Tier 3. -/
inductive ValidationErrorCode where
  | none
  | arbitrageCycle
  | emptyGraph
  | exitWeightOverflow
  | zeroLatencyCycle
  | unreachableConversion
  | unallowedMeasure
  | unresolvedMeasure
  | invalidParamCount
  | invalidExitKind
  | unresolvedConcept
  deriving DecidableEq, Repr

/-- Zero-allocation POD descriptor for the most recent static validation failure on an authoring
    builder (`LexiconBuilder` or `GraphBuilder`). Unused ID fields are `0` and `value` records
    the offending scalar when applicable. -/
structure ValidationError where
  code        : ValidationErrorCode := .none
  instanceId  : Nat := 0
  nodeId      : Nat := 0
  exitKind    : Option ExitKind := none
  measureId   : Nat := 0
  toMeasureId : Nat := 0
  conceptId   : Nat := 0
  value       : Rat := 0
  deriving DecidableEq, Repr

/-- Locates the first conversion edge violating the Bellman-Ford Lyapunov inequality after `nM`
    rounds (`edgeCost e * bf nM e.u < bf nM e.v`), returning `(e, gain)` with `gain > 1`. -/
def findArbitrageEdge {nM : Nat} (eList : List (ConvEdge nM Rat)) :
    Option (ConvEdge nM Rat × Rat) :=
  let vnArr := bfMemoVec eList nM
  let val (m : Fin nM) : Rat := vnArr.1[m.val]'(by rw [vnArr.2]; exact m.isLt)
  match eList.find? (fun e => decide (edgeCost e * val e.u < val e.v)) with
  | some e => some (e, edgeGain e * val e.v / val e.u)
  | none => none

private theorem findArbitrageEdge_some_of_invalid {nM : Nat} (eList : List (ConvEdge nM Rat))
    (hdom : eList.all (fun e => validConvEdgeParams e.rate e.loss) = true)
    (hfail : validateConversions eList = false) :
    ∃ e gain, findArbitrageEdge eList = some (e, gain) ∧ e ∈ eList ∧ (1 : Rat) < gain := by
  have hE : ∀ e ∈ eList, ValidEdge e := fun e he =>
    (validConvEdgeParams_iff e).mp (List.all_eq_true.mp hdom e he)
  unfold validateConversions at hfail
  simp only [hdom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfail
  have hnotAll : ¬ (∀ m : Fin nM,
      (bfMemoVec eList nM).1[m.val]'(by rw [(bfMemoVec eList nM).2]; exact m.isLt) =
      (bfStepVec eList (bfMemoVec eList nM)).1[m.val]'(by rw [(bfStepVec eList (bfMemoVec eList nM)).2]; exact m.isLt)) := by
    intro hall
    have ht : (List.finRange nM).all (fun m =>
        decide ((bfMemoVec eList nM).1[m.val]'(by rw [(bfMemoVec eList nM).2]; exact m.isLt) =
                (bfStepVec eList (bfMemoVec eList nM)).1[m.val]'(by rw [(bfStepVec eList (bfMemoVec eList nM)).2]; exact m.isLt))) = true :=
      List.all_eq_true.mpr (fun m _ => decide_eq_true (hall m))
    rw [ht] at hfail; cases hfail
  have hexM : ∃ m : Fin nM, bf eList (nM + 1) m ≠ bf eList nM m := by
    apply Classical.byContradiction; intro hno
    apply hnotAll; intro m
    have h0 : (bfMemoVec eList nM).1[m.val]'(by rw [(bfMemoVec eList nM).2]; exact m.isLt) = bf eList nM m :=
      bfFast_eq_bf eList nM m
    have h1 : (bfStepVec eList (bfMemoVec eList nM)).1[m.val]'(by rw [(bfStepVec eList (bfMemoVec eList nM)).2]; exact m.isLt) = bf eList (nM + 1) m :=
      bfFast_eq_bf eList (nM + 1) m
    rw [h0, h1]
    exact (Classical.byContradiction (fun hne => hno ⟨m, hne⟩)).symm
  rcases hexM with ⟨m, hmNe⟩
  have hwit := foldl_min_witness eList (bf eList nM) m (bf eList nM m)
  have hexE : ∃ e ∈ eList, edgeCost e * bf eList nM e.u < bf eList nM e.v := by
    rcases hwit with hEq | ⟨e, he, hv, hEq⟩
    · exact False.elim (hmNe hEq)
    · have hle : bf eList (nM + 1) m ≤ bf eList nM m := bf_le_prev eList nM m
      have hlt : bf eList (nM + 1) m < bf eList nM m :=
        Rat.lt_iff_le_and_ne.mpr ⟨hle, hmNe⟩
      have hstep : bf eList (nM + 1) m = edgeCost e * bf eList nM e.u := hEq
      rw [hstep, ← hv] at hlt
      exact ⟨e, he, hlt⟩
  let vnArr := bfMemoVec eList nM
  let val (x : Fin nM) : Rat := vnArr.1[x.val]'(by rw [vnArr.2]; exact x.isLt)
  have hvalEq : ∀ x : Fin nM, val x = bf eList nM x := fun x => bfFast_eq_bf eList nM x
  rcases hexE with ⟨eW, heW, hltW⟩
  cases hf : eList.find? (fun e => decide (edgeCost e * val e.u < val e.v)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf eW heW
    rw [hvalEq eW.u, hvalEq eW.v] at hnone
    exact False.elim (hnone (decide_eq_true hltW))
  | some e =>
    have heMem : e ∈ eList := List.mem_of_find?_eq_some hf
    have hdec : decide (edgeCost e * val e.u < val e.v) = true :=
      List.find?_some (p := fun e => decide (edgeCost e * val e.u < val e.v)) hf
    have hlt : edgeCost e * val e.u < val e.v := of_decide_eq_true hdec
    have hgp := edgeGain_pos (hE e heMem)
    have hvu : (0 : Rat) ≺ val e.u := by rw [hvalEq]; exact bf_pos eList hE nM e.u
    have hltF : edgeCost e ⊠ val e.u ≺ val e.v :=
      ⟨Rat.le_of_lt hlt, Rat.ne_of_lt hlt⟩
    have hmul : edgeGain e ⊠ (edgeCost e ⊠ val e.u) ≺ edgeGain e ⊠ val e.v := by
      have h1 : edgeGain e ⊠ (edgeCost e ⊠ val e.u) ≼ edgeGain e ⊠ val e.v :=
        mul_le_mul_of_nonneg_left (α := Rat) hltF.1 hgp.1
      refine ⟨h1, fun heq => ?_⟩
      have hgpNe : edgeGain e ≠ 0 := fun h0 => hgp.2 h0.symm
      have h2 := congrArg (fun z => (edgeGain e)⁻¹ * z) heq
      change (edgeGain e)⁻¹ * (edgeGain e * (edgeCost e * val e.u)) =
             (edgeGain e)⁻¹ * (edgeGain e * val e.v) at h2
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hgpNe, Rat.one_mul,
          ← Rat.mul_assoc, Rat.inv_mul_cancel _ hgpNe, Rat.one_mul] at h2
      exact hltF.2 h2
    have hcancel : edgeGain e ⊠ (edgeCost e ⊠ val e.u) = val e.u := by
      rw [← LinearOrderedField.mul_assoc (α := Rat), edgeGain_mul_edgeCost (hE e heMem),
          LinearOrderedField.one_mul (α := Rat)]
    rw [hcancel] at hmul
    have hinvPos := inv_pos (α := Rat) hvu
    have hdivLe : (val e.u) ⊠ LinearOrderedField.inv (val e.u) ≼
                  (edgeGain e ⊠ val e.v) ⊠ LinearOrderedField.inv (val e.u) :=
      mul_le_mul_of_nonneg_right (α := Rat) hmul.1 hinvPos.1
    have hvuNe : val e.u ≠ 0 := fun h0 => hvu.2 h0.symm
    have hdivNe : (1 : Rat) ≠ edgeGain e * val e.v / val e.u := fun heq => by
      have h1 := congrArg (fun z => z * val e.u) heq
      rw [Rat.one_mul] at h1
      change val e.u = (edgeGain e * val e.v * (val e.u)⁻¹) * val e.u at h1
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ hvuNe, Rat.mul_one] at h1
      exact hmul.2 h1
    have hdivLe' : (1 : Rat) ≤ edgeGain e * val e.v / val e.u := by
      change val e.u * (val e.u)⁻¹ ≤ edgeGain e * val e.v * (val e.u)⁻¹ at hdivLe
      rwa [Rat.mul_inv_cancel _ hvuNe] at hdivLe
    refine ⟨e, edgeGain e * val e.v / val e.u, ?_, heMem, Rat.lt_iff_le_and_ne.mpr ⟨hdivLe', hdivNe⟩⟩
    unfold findArbitrageEdge
    simp only [vnArr, val, hf]

private def findUnresolvedConceptMeasure (lookupM : Nat → Option (Fin nM)) :
    List RawConceptDef → Option (Nat × Nat)
  | [] => none
  | c :: rest =>
    match c.allowedMeasures.find? (fun mid => (lookupM mid).isNone) with
    | some badMid => some (badMid, c.id)
    | none => findUnresolvedConceptMeasure lookupM rest

private def findUnresolvedConvMeasure (lookupM : Nat → Option (Fin nM)) :
    List RawConvDef → Option (Nat × Nat)
  | [] => none
  | e :: rest =>
    if (lookupM e.fromId).isNone then some (e.fromId, e.toId)
    else if (lookupM e.toId).isNone then some (e.toId, e.toId)
    else findUnresolvedConvMeasure lookupM rest

private def lexiconBuilderBuildSortedWithDiag (sMeasures : List RawMeasureDef)
    (sConcepts : List RawConceptDef) (converts : List RawConvDef) :
    Except (ApiStatus × ValidationError) BuiltLexicon :=
  if !(sMeasures.map (·.id)).Nodup || !(sConcepts.map (·.id)).Nodup then
    .error (.invalidArgument, {})
  else
    let nM := sMeasures.length
    let nC := sConcepts.length
    let lookupM (mid : Nat) : Option (Fin nM) := findFinIdx (fun m => decide (m.id = mid)) sMeasures
    match hrc : resolveRawConcepts lookupM sConcepts, resolveRawConvs lookupM converts with
    | none, _ =>
      match findUnresolvedConceptMeasure lookupM sConcepts with
      | some (badMid, cid) =>
        .error (.notFound, { code := .unresolvedMeasure, measureId := badMid, conceptId := cid })
      | none =>
        .error (.notFound, { code := .unresolvedMeasure })
    | some _, none =>
      match findUnresolvedConvMeasure lookupM converts with
      | some (badMid, toMid) =>
        .error (.notFound, { code := .unresolvedMeasure, measureId := badMid, toMeasureId := toMid })
      | none =>
        .error (.notFound, { code := .unresolvedMeasure })
    | some cList, some eList =>
      have hlen : cList.length = nC := resolveRawConcepts_length lookupM sConcepts cList hrc
      let lex : Lexicon nM nC :=
        { measureNames := fun i => sMeasures[i.val].name
        , converts := eList
        , concepts := fun j => cList[j.val]'(by rw [hlen]; exact j.isLt) }
      match compileLexicon lex with
      | some clex =>
        .ok { nM := nM, nC := nC, clex := clex
            , mIds := fun i => sMeasures[i.val].id
            , cIds := fun j => sConcepts[j.val].id }
      | none =>
        let mNames := (List.finRange nM).map lex.measureNames
        let cNames := (List.finRange nC).map (fun c => (lex.concepts c).name)
        if !allNonEmptyDistinct mNames || !allNonEmptyDistinct cNames ||
           !(List.finRange nC).all (fun c => (lex.concepts c).valid) ||
           !eList.all (fun e => validConvEdgeParams e.rate e.loss) then
          .error (.invalidArgument, {})
        else
          match findArbitrageEdge eList with
          | some (e, gain) =>
            .error (.validationFailed,
              { code := .arbitrageCycle
              , measureId := sMeasures[e.u.val].id
              , toMeasureId := sMeasures[e.v.val].id
              , value := gain })
          | none =>
            .error (.validationFailed, { code := .arbitrageCycle })

/-- Models `LexiconBuilder.Build` with structured `ValidationError` reporting:
    - Succeeds on the exact same builders as `lexiconBuilderBuild`;
    - On dangling measure IDs in concepts or conversions, reports `.unresolvedMeasure` with
      offending `measureId` and `conceptId`/`toMeasureId`;
    - On Bellman-Ford arbitrage cycles, reports `(.validationFailed, err)` with
      `err.code = .arbitrageCycle`, offending `(measureId, toMeasureId)`, and `err.value > 1`;
    - Never returns `(.validationFailed, err)` with `err.code = .none`. -/
def lexiconBuilderBuildWithDiag (b : LexiconBuilderState) :
    Except (ApiStatus × ValidationError) BuiltLexicon :=
  lexiconBuilderBuildSortedWithDiag (sortById (·.id) b.measures) (sortById (·.id) b.concepts) b.converts

theorem lexiconBuilderBuildWithDiag_ok_iff (b : LexiconBuilderState) (res : BuiltLexicon) :
    lexiconBuilderBuildWithDiag b = .ok res ↔ lexiconBuilderBuild b = .ok res := by
  unfold lexiconBuilderBuildWithDiag lexiconBuilderBuild
  unfold lexiconBuilderBuildSortedWithDiag lexiconBuilderBuildSorted
  dsimp only
  constructor
  · intro hok
    split at hok
    · cases hok
    · rename_i hnd
      rw [ite_eq_right hnd]
      split at hok
      · split at hok <;> cases hok
      · split at hok <;> cases hok
      · rename_i cL eL h1 h2
        split
        · rename_i cL' eL' h1' h2'
          rw [h1] at h1'; injection h1' with hc; subst hc
          rw [h2] at h2'; injection h2' with he; subst he
          split at hok
          · rename_i clex hcomp; rw [hcomp]; injection hok with heq; exact congrArg Except.ok heq
          · split at hok
            · cases hok
            · split at hok <;> cases hok
        · rename_i hne; exact False.elim (hne cL eL h1 h2)
  · intro hok
    split at hok
    · cases hok
    · rename_i hnd
      rw [ite_eq_right hnd]
      split at hok
      · rename_i cL eL h1 h2
        split
        · rename_i _ hnone; rw [h1] at hnone; cases hnone
        · rename_i _ _ hnone; rw [h2] at hnone; cases hnone
        · rename_i cL' eL' h1' h2'
          rw [h1] at h1'; injection h1' with hc; subst hc
          rw [h2] at h2'; injection h2' with he; subst he
          split at hok
          · rename_i clex hcomp; rw [hcomp]; injection hok with heq; exact congrArg Except.ok heq
          · cases hok
      · cases hok

theorem lexiconBuilderBuildWithDiag_no_none_on_validationFailed (b : LexiconBuilderState)
    (err : ValidationError)
    (hfail : lexiconBuilderBuildWithDiag b = .error (.validationFailed, err)) :
    err.code ≠ .none := by
  unfold lexiconBuilderBuildWithDiag lexiconBuilderBuildSortedWithDiag at hfail
  dsimp only at hfail
  split at hfail
  · cases hfail
  · split at hfail
    · split at hfail <;> cases hfail
    · split at hfail <;> cases hfail
    · split at hfail
      · cases hfail
      · split at hfail
        · cases hfail
        · split at hfail <;> (injection hfail with hp; injection hp with _ herr; rw [← herr]; dsimp only; decide)

theorem lexiconBuilderBuildWithDiag_arbitrage (b : LexiconBuilderState) :
    let sM := sortById (·.id) b.measures
    let sC := sortById (·.id) b.concepts
    (sM.map (·.id)).Nodup →
    (sC.map (·.id)).Nodup →
    ∀ (cList : List (ConceptDef sM.length)) (eList : List (ConvEdge sM.length Rat))
      (hrc : resolveRawConcepts (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM) sC = some cList),
      resolveRawConvs (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM) b.converts = some eList →
      allNonEmptyDistinct ((List.finRange sM.length).map (fun i => sM[i.val].name)) = true →
      allNonEmptyDistinct ((List.finRange sC.length).map (fun j => (cList[j.val]'(by rw [resolveRawConcepts_length _ _ _ hrc]; exact j.isLt)).name)) = true →
      (List.finRange sC.length).all (fun j => (cList[j.val]'(by rw [resolveRawConcepts_length _ _ _ hrc]; exact j.isLt)).valid) = true →
      eList.all (fun e => validConvEdgeParams e.rate e.loss) = true →
      validateConversions eList = false →
      ∃ err : ValidationError,
        lexiconBuilderBuildWithDiag b = .error (.validationFailed, err) ∧
        err.code = .arbitrageCycle ∧
        (1 : Rat) < err.value ∧
        ∃ e ∈ eList, err.measureId = sM[e.u.val].id ∧ err.toMeasureId = sM[e.v.val].id := by
  dsimp only
  intro hndM hndC cList eList hrc hre hmDist hcDist hcVal hdom hfail
  have harb := findArbitrageEdge_some_of_invalid eList hdom hfail
  rcases harb with ⟨e, gain, hfind, heMem, hgt1⟩
  unfold lexiconBuilderBuildWithDiag lexiconBuilderBuildSortedWithDiag
  dsimp only
  have hndFalse : (!(decide ((sortById (·.id) b.measures).map (·.id)).Nodup) ||
                   !(decide ((sortById (·.id) b.concepts).map (·.id)).Nodup)) = false := by
    simp [hndM, hndC]
  simp only [hndFalse, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i _ hnone; rw [hrc] at hnone; cases hnone
  · rename_i _ _ hnone; rw [hre] at hnone; cases hnone
  · rename_i cL' eL' hrc' hre'
    rw [hrc] at hrc'; injection hrc' with hcEq; subst hcEq
    rw [hre] at hre'; injection hre' with heEq; subst heEq
    have hvlFalse : validateLexicon
        ({ measureNames := fun i => (sortById (·.id) b.measures)[i.val].name
         , converts := eList
         , concepts := fun j => cList[j.val]'(by rw [resolveRawConcepts_length _ _ _ hrc]; exact j.isLt) } :
         Lexicon (sortById (·.id) b.measures).length (sortById (·.id) b.concepts).length) = false := by
      unfold validateLexicon; simp [hfail]
    have hcompNone : compileLexicon
        ({ measureNames := fun i => (sortById (·.id) b.measures)[i.val].name
         , converts := eList
         , concepts := fun j => cList[j.val]'(by rw [resolveRawConcepts_length _ _ _ hrc]; exact j.isLt) } :
         Lexicon (sortById (·.id) b.measures).length (sortById (·.id) b.concepts).length) = none := by
      unfold compileLexicon; simp [hvlFalse]
    rw [hcompNone]
    dsimp only
    simp only [hmDist, hcDist, hcVal, hdom, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hfind]
    exact ⟨_, rfl, rfl, hgt1, e, heMem, rfl, rfl⟩

/-- Exact sum of a list of rational channel weights. -/
def sumRatList (ws : List Rat) : Rat :=
  ws.foldl (· + ·) 0

/-- One binary64 ULP at `1.0` (`2^-52 = 1 / 4503599627370496`). -/
def binary64UlpAtOne : Rat :=
  (1 : Rat) / (4503599627370496 : Rat)

/-- Maximum tolerated binary64 rounding excess sum `1 + n * 2^-52` for an outgoing `(node, exit)` group
    of `n` positive authored weights. -/
def exitWeightDustCap (n : Nat) : Rat :=
  1 + (n : Rat) * binary64UlpAtOne

/-- Exact rational value of a positive finite IEEE-754 binary64 bit pattern
    (`1 ≤ bits ≤ 0x7FEFFFFFFFFFFFFF`), using pure exact `Nat`/`Rat` arithmetic (zero `Float`). -/
def bin64ToRat (bits : Nat) : Rat :=
  let two52 : Nat := 4503599627370496
  if bits < two52 then
    (bits : Rat) / ((2 ^ 1074 : Nat) : Rat)
  else
    let e := bits / two52
    let mant := bits % two52
    let sig : Nat := two52 + mant
    if e ≥ 1075 then
      ((sig * (2 ^ (e - 1075)) : Nat) : Rat)
    else
      (sig : Rat) / ((2 ^ (1075 - e) : Nat) : Rat)

/-- Exact inverse of `bin64ToRat`: returns `some bits` iff `w` is an exact positive finite
    IEEE-754 binary64 value (`bin64ToRat bits == w`), and `none` for non-binary64 rationals. -/
def ratToBin64Bits (w : Rat) : Option Nat :=
  let two52 : Nat := 4503599627370496
  if w ≤ 0 then none
  else
    let den := w.den
    let denLog := Nat.log2 den
    if 2 ^ denLog ≠ den then none
    else
      let num := w.num.natAbs
      let numLog := Nat.log2 num
      let k : Int := (numLog : Int) - (denLog : Int)
      if k < -1074 || k > 1023 then none
      else if k < -1022 then
        if denLog > 1074 then none
        else
          let bits := num * (2 ^ (1074 - denLog))
          if 1 ≤ bits && bits < two52 && bin64ToRat bits == w then some bits else none
      else
        let e : Nat := (k + 1023).toNat
        if numLog ≤ 52 then
          let sig := num * (2 ^ (52 - numLog))
          let bits := e * two52 + (sig - two52)
          if bits ≥ two52 && bin64ToRat bits == w then some bits else none
        else
          let shift := numLog - 52
          let powShift := 2 ^ shift
          if num % powShift ≠ 0 then none
          else
            let sig := num / powShift
            let bits := e * two52 + (sig - two52)
            if bits ≥ two52 && bin64ToRat bits == w then some bits else none

/-- Lower floor bit pattern of the uniform binary64 ULP bin containing `curBits`
    (identical to `binFloorOf` in `native/src/graph.cpp`). -/
def bin64FloorOf (curBits : Nat) : Nat :=
  let two52 : Nat := 4503599627370496
  if curBits ≤ two52 then 1
  else
    let mant := curBits % two52
    if mant ≠ 0 then curBits - mant
    else curBits - two52

/-- Exact integer ceiling `⌈q⌉` for a positive rational `q`. -/
def ceilPosRat (q : Rat) : Nat :=
  if q ≤ 0 then 0
  else (q.num.natAbs + q.den - 1) / q.den

private def insertItemDesc (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys =>
    if x.1 > y.1 || (x.1 == y.1 && x.2 ≤ y.2) then x :: y :: ys
    else y :: insertItemDesc x ys

private def sortItemsDesc : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertItemDesc x (sortItemsDesc xs)

private def insertItemByIdx (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys =>
    if x.2 ≤ y.2 then x :: y :: ys
    else y :: insertItemByIdx x ys

private def sortItemsByIdx : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertItemByIdx x (sortItemsByIdx xs)

private def advanceTier (items : List (Nat × Nat)) (m targetBits : Nat) : Nat :=
  let rec go : Nat → List (Nat × Nat) → Nat
    | k, [] => k
    | k, (b, _) :: rest => if b == targetBits then go (k + 1) rest else k
  go m (items.drop m)

private def parseAllBin64Aux (idx : Nat) : List Rat → Option (List (Nat × Nat))
  | [] => some []
  | w :: rest =>
    match ratToBin64Bits w, parseAllBin64Aux (idx + 1) rest with
    | some b, some tail => some ((b, idx) :: tail)
    | _, _ => none

private def scatterBitsToRats (n : Nat) (pairs : List (Nat × Nat)) : List Rat :=
  (List.range n).map fun idx =>
    match pairs.find? (fun p => p.2 == idx) with
    | some (b, _) => bin64ToRat b
    | none => 0

private def waterFillLoop (n : Nat) :
    Nat → List (Nat × Nat) → Nat → Nat → Rat → Option (List Rat)
  | 0, _, _, _, _ => none
  | fuel + 1, items, m, curBits, excess =>
    if excess ≤ 0 then
      let top := (items.take m).map (fun p => (curBits, p.2))
      some (scatterBitsToRats n (top ++ items.drop m))
    else if curBits ≤ 1 || m == 0 then none
    else
      let nextBits := match items[m]? with | some (b, _) => b | none => 1
      let targetBits := Nat.max nextBits (bin64FloorOf curBits)
      if curBits ≤ targetBits then none
      else
        let maxRounds := curBits - targetBits
        let stepRat := bin64ToRat curBits - bin64ToRat (curBits - 1)
        if stepRat ≤ 0 then none
        else
          let maxShed := ((m * maxRounds : Nat) : Rat) * stepRat
          if excess > maxShed then
            let m' := advanceTier items m targetBits
            waterFillLoop n fuel items m' targetBits (excess - maxShed)
          else
            let kSteps := ceilPosRat (excess / stepRat)
            let fullRounds := kSteps / m
            let remSteps := kSteps % m
            if fullRounds > maxRounds || remSteps ≥ m || curBits < fullRounds then none
            else
              let finalBits := curBits - fullRounds
              if finalBits < 1 || (remSteps > 0 && finalBits ≤ 1) then none
              else
                let topSorted := sortItemsByIdx (items.take m)
                let topUpdated := topSorted.zipIdx.map fun ((_, edgeIdx), j) =>
                  (if j < remSteps then finalBits - 1 else finalBits, edgeIdx)
                some (scatterBitsToRats n (topUpdated ++ items.drop m))

/-- Canonical IEEE-754 binary64 downward 1-ULP water-filling projection: decrements the largest
    current binary64 weight(s) by 1 ULP (tie-breaking by smallest original edge index, keeping
    every weight strictly positive `≥ 2^-1074`) until exact rational sum `≤ 1`. Matches
    `native/src/graph.cpp:projectExitGroupWeights` bit-for-bit on every binary64 weight vector. -/
def projectBin64WaterFill (ws : List Rat) (s : Rat) : Option (List Rat) :=
  match parseAllBin64Aux 0 ws with
  | none => none
  | some rawItems =>
    match sortItemsDesc rawItems with
    | [] => some []
    | (b0, i0) :: rest =>
      let sorted := (b0, i0) :: rest
      let m0 := advanceTier sorted 1 b0
      waterFillLoop ws.length (ws.length + 1026) sorted m0 b0 (s - 1)

/-- Tier 2 authoring-to-Core 1-ULP downward weight projection for an outgoing `(node, exit)` group:
    - If `∑ w_i ≤ 1`: leaves authored weights unchanged;
    - If `1 < ∑ w_i ≤ 1 + n * 2^-52`: applies canonical binary64 downward 1-ULP water-filling
      (`projectBin64WaterFill`, decrementing largest weights first and tie-breaking by smallest
      edge index; falling back to exact proportional scaling `w_i / S` only on non-binary64
      abstract rationals) so compiled weights satisfy `0 < w'_i ≤ w_i` and exact `∑ w'_i ≤ 1`
      while leaving the authored `GraphAsset` lossless and unmodified;
    - If `∑ w_i > 1 + n * 2^-52`: rejects compilation with `.exitWeightOverflow`. -/
def snapExitWeightsDown (ws : List Rat) : Except ValidationErrorCode (List Rat) :=
  let s := sumRatList ws
  if s ≤ 1 then .ok ws
  else if s ≤ exitWeightDustCap ws.length then
    match projectBin64WaterFill ws s with
    | some ws' =>
      if ws'.length == ws.length &&
         (ws'.zip ws).all (fun p => decide (0 < p.1 ∧ p.1 ≤ p.2)) &&
         decide (sumRatList ws' ≤ 1)
      then .ok ws'
      else .ok (ws.map (fun w => w / s))
    | none => .ok (ws.map (fun w => w / s))
  else
    .error .exitWeightOverflow

/-- Replaces the weights of positive edges matching `pred` in `es` with the corresponding entries
    of `ws'` in ascending edge order, leaving non-matching and non-positive edges untouched. -/
def replacePosGroupWeights {nV : Nat} (pred : EdgeDef nV → Bool) :
    List (EdgeDef nV) → List Rat → List (EdgeDef nV)
  | [], _ => []
  | e :: rest, ws' =>
    if pred e && decide (0 < e.weight) then
      match ws' with
      | w' :: wRest => { e with weight := w' } :: replacePosGroupWeights pred rest wRest
      | []          => e :: replacePosGroupWeights pred rest []
    else
      e :: replacePosGroupWeights pred rest ws'

/-- Canonical pairwise-disjoint outgoing `(node, exit)` group predicates matching `validatePattern`. -/
def groupPreds {nM nC nV : Nat} (g : FlowGraph nM nC nV) : List (EdgeDef nV → Bool) :=
  (List.finRange nV).flatMap fun v =>
    if isWorldActionNode g v then
      [ fun e => decide (e.fromNode = v ∧ e.exit = some .flow)
      , fun e => decide (e.fromNode = v ∧ e.exit = some .match_)
      , fun e => decide (e.fromNode = v ∧ e.exit = some .rest) ]
    else
      [ fun e => decide (e.fromNode = v) ]

/-- Projects the positive weights of one outgoing `(node, exit)` group via `snapExitWeightsDown`. -/
def snapOneGroup {nV : Nat} (pred : EdgeDef nV → Bool) (es : List (EdgeDef nV)) :
    Except ValidationErrorCode (List (EdgeDef nV)) :=
  let posWs := (es.filter (fun e => pred e && decide (0 < e.weight))).map (·.weight)
  match snapExitWeightsDown posWs with
  | .error err => .error err
  | .ok ws' => .ok (replacePosGroupWeights pred es ws')

/-- Sequentially projects all pairwise-disjoint outgoing `(node, exit)` groups. -/
def snapGroups {nV : Nat} :
    List (EdgeDef nV → Bool) → List (EdgeDef nV) → Except ValidationErrorCode (List (EdgeDef nV))
  | [], es => .ok es
  | p :: ps, es =>
    match snapOneGroup p es with
    | .error err => .error err
    | .ok es' => snapGroups ps es'

/-- Applies Tier 2 binary64 1-ULP downward weight projection across every outgoing `(node, exit)`
    group of `g` prior to Tier 1 validation and lowering, rejecting individual weights `> 1` or
    group sums `> 1 + n_pos * 2^-52` with `.exitWeightOverflow` while leaving the authored
    `GraphAsset` untouched. -/
def snapFlowGraphExitWeights {nM nC nV : Nat} (g : FlowGraph nM nC nV) :
    Except ValidationErrorCode (FlowGraph nM nC nV) :=
  if g.edges.any (fun e => decide (1 < e.weight)) then
    .error .exitWeightOverflow
  else
    match snapGroups (groupPreds g) g.edges with
    | .error err => .error err
    | .ok es' => .ok { nodes := g.nodes, edges := es' }

/-- Validates a surface `FlowGraph` as an authored `GraphAsset`: accepts outgoing `(node, exit)`
    binary64 rounding excess `1 < S ≤ 1 + n_pos * 2^-52` whenever the downward-projected graph passes
    Tier 1 `validatePattern`, while keeping the authored `FlowGraph` unmodified and lossless. -/
def validateAuthoringGraph {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) : Bool :=
  match snapFlowGraphExitWeights g with
  | .error _ => false
  | .ok g' => validatePattern clex g'

/-- Canonical optional CoreGraph compilation: applies Tier 2 1-ULP downward weight projection,
    verifies Tier 1 structural validity via `validatePattern`, and compiles `CoreGraph` iff
    the projected graph has `≥ 1` automatic `IN` entry (`none` when `entryCount = 0`). -/
def compileCoreGraphOption {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) : Option (CoreGraph nM nC (2 * nV)) :=
  match snapFlowGraphExitWeights g with
  | .error _ => none
  | .ok g' =>
    if validatePattern clex g' then
      if (autoInNodes g').isEmpty then none
      else some (lowerGraph clex g')
    else none

private theorem foldl_rat_add_shift (acc : Rat) (ws : List Rat) :
    ws.foldl (· + ·) acc = acc + ws.foldl (· + ·) 0 := by
  induction ws generalizing acc with
  | nil => simp [Rat.add_zero]
  | cons w rest ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (acc + w), ih w, Rat.add_assoc]

private theorem sumRatList_cons (w : Rat) (ws : List Rat) :
    sumRatList (w :: ws) = w + sumRatList ws := by
  unfold sumRatList
  simp only [List.foldl_cons, Rat.zero_add]
  exact foldl_rat_add_shift w ws

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have h1' := Rat.lt_iff_le_and_ne.mp h1
  refine Rat.lt_iff_le_and_ne.mpr ⟨Rat.le_trans h1'.1 h2, fun he => ?_⟩
  subst he
  exact h1'.2 (Rat.le_antisymm h1'.1 h2)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have h2' := Rat.lt_iff_le_and_ne.mp h2
  refine Rat.lt_iff_le_and_ne.mpr ⟨Rat.le_trans h1 h2'.1, fun he => ?_⟩
  subst he
  exact h2'.2 (Rat.le_antisymm h2'.1 h1)

private theorem rat_lt_of_not_le {a b : Rat} (h : ¬ (a ≤ b)) : b < a := by
  cases LinearOrderedField.le_total (α := Rat) a b with
  | inl hle => exact False.elim (h hle)
  | inr hge => exact Rat.lt_iff_le_and_ne.mpr ⟨hge, fun he => h (he ▸ Rat.le_refl)⟩

private theorem rat_div_eq_mul_inv (a b : Rat) : a / b = a * b⁻¹ := rfl

private theorem rat_add_div (a b s : Rat) : (a + b) / s = a / s + b / s := by
  rw [rat_div_eq_mul_inv, rat_div_eq_mul_inv, rat_div_eq_mul_inv, Rat.add_mul]

private theorem rat_zero_div (s : Rat) : (0 : Rat) / s = 0 := by
  rw [rat_div_eq_mul_inv, Rat.zero_mul]

private theorem rat_inv_pos_of_pos {s : Rat} (hs : (0 : Rat) < s) : (0 : Rat) < s⁻¹ := by
  have h0 : (0 : Rat) ≺ s := ⟨Rat.le_of_lt hs, fun h => Rat.lt_irrefl (h ▸ hs)⟩
  have hi := inv_pos (α := Rat) h0
  exact Rat.lt_iff_le_and_ne.mpr ⟨hi.1, hi.2⟩

private theorem rat_div_pos_of_pos {w s : Rat} (hw : (0 : Rat) < w) (hs : (0 : Rat) < s) :
    (0 : Rat) < w / s := by
  rw [rat_div_eq_mul_inv]
  have hw0 : (0 : Rat) ≺ w := ⟨Rat.le_of_lt hw, fun h => Rat.lt_irrefl (h ▸ hw)⟩
  have hs0 : (0 : Rat) ≺ s⁻¹ :=
    have hp := rat_inv_pos_of_pos hs
    ⟨Rat.le_of_lt hp, fun h => Rat.lt_irrefl (h ▸ hp)⟩
  have hm := mul_pos (α := Rat) hw0 hs0
  exact Rat.lt_iff_le_and_ne.mpr ⟨hm.1, hm.2⟩

private theorem rat_div_nonneg_of_nonneg_pos {w s : Rat} (hw : (0 : Rat) ≤ w) (hs : (0 : Rat) < s) :
    (0 : Rat) ≤ w / s := by
  rw [rat_div_eq_mul_inv]
  exact Rat.mul_nonneg hw (Rat.le_of_lt (rat_inv_pos_of_pos hs))

private theorem rat_div_le_self_of_one_lt {w s : Rat} (hw : (0 : Rat) ≤ w) (hs : (1 : Rat) < s) :
    w / s ≤ w := by
  have hs_pos : (0 : Rat) < s := rat_lt_trans (by decide : (0 : Rat) < 1) hs
  have hs_ne : s ≠ 0 := fun h => Rat.lt_irrefl (h ▸ hs_pos)
  have hinv_nn : (0 : Rat) ≤ s⁻¹ := Rat.le_of_lt (rat_inv_pos_of_pos hs_pos)
  have h1 : w ≤ w * s := by
    have hmul : w * 1 ≤ w * s := mul_le_mul_of_nonneg_left (α := Rat) (Rat.le_of_lt hs) hw
    rwa [Rat.mul_one] at hmul
  have h2 : w * s⁻¹ ≤ (w * s) * s⁻¹ := mul_le_mul_of_nonneg_right (α := Rat) h1 hinv_nn
  rw [Rat.mul_assoc, Rat.mul_inv_cancel s hs_ne, Rat.mul_one] at h2
  exact h2

private theorem rat_div_self_of_pos {s : Rat} (hs : (0 : Rat) < s) : s / s = 1 := by
  have hne : s ≠ 0 := fun h => Rat.lt_irrefl (h ▸ hs)
  rw [rat_div_eq_mul_inv, Rat.mul_inv_cancel s hne]

private theorem sumRatList_map_div (ws : List Rat) (s : Rat) :
    sumRatList (ws.map (fun w => w / s)) = sumRatList ws / s := by
  induction ws with
  | nil => simp [sumRatList, rat_zero_div]
  | cons w rest ih =>
    rw [List.map_cons, sumRatList_cons, sumRatList_cons, ih, rat_add_div]

private theorem foldl_edgeWeights_shift {nV : Nat} (acc : Rat) (es : List (EdgeDef nV)) :
    es.foldl (fun a e => a + e.weight) acc = acc + es.foldl (fun a e => a + e.weight) 0 := by
  induction es generalizing acc with
  | nil => simp [Rat.add_zero]
  | cons e rest ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (acc + e.weight), ih e.weight, Rat.add_assoc]

private theorem sumEdgeWeights_cons {nV : Nat} (e : EdgeDef nV) (es : List (EdgeDef nV)) :
    sumEdgeWeights (e :: es) = e.weight + sumEdgeWeights es := by
  unfold sumEdgeWeights
  simp only [List.foldl_cons, Rat.zero_add]
  exact foldl_edgeWeights_shift e.weight es

private theorem exitWeightDustCap_ge_one (n : Nat) : (1 : Rat) ≤ exitWeightDustCap n := by
  unfold exitWeightDustCap binary64UlpAtOne
  have hnn : (0 : Rat) ≤ (n : Rat) * ((1 : Rat) / (4503599627370496 : Rat)) := by
    apply Rat.mul_nonneg
    · exact Rat.natCast_nonneg
    · exact rat_div_nonneg_of_nonneg_pos (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 4503599627370496)
  have h1 : (1 : Rat) + 0 ≤ (1 : Rat) + (n : Rat) * ((1 : Rat) / (4503599627370496 : Rat)) :=
    LinearOrderedField.add_le_add_left (α := Rat) (1 : Rat) hnn
  rwa [Rat.add_zero] at h1

private theorem sumEdgeWeights_nonneg_eq_pos_sum {nV : Nat} (es : List (EdgeDef nV))
    (hnn : ∀ e ∈ es, (0 : Rat) ≤ e.weight) :
    sumEdgeWeights es = sumRatList ((es.filter (fun e => decide (0 < e.weight))).map (·.weight)) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rw [sumEdgeWeights_cons, List.filter_cons]
    have he := hnn e (List.Mem.head _)
    have hrest := ih (fun x hx => hnn x (List.Mem.tail _ hx))
    by_cases hpos : (0 : Rat) < e.weight
    · simp only [decide_eq_true hpos, ↓reduceIte, List.map_cons, sumRatList_cons, hrest]
    · have hzero : e.weight = 0 := by
        by_cases h0 : e.weight = 0
        · exact h0
        · exact False.elim (hpos (Rat.lt_iff_le_and_ne.mpr ⟨he, fun hz => h0 hz.symm⟩))
      rw [decide_eq_false hpos]
      simp only [Bool.false_eq_true, ↓reduceIte, hzero, Rat.zero_add, hrest]

private theorem sumEdgeWeights_le_pos_sum {nV : Nat} (es : List (EdgeDef nV)) :
    sumEdgeWeights es ≤ sumRatList ((es.filter (fun e => decide (0 < e.weight))).map (·.weight)) := by
  induction es with
  | nil => exact Rat.le_refl
  | cons e rest ih =>
    rw [sumEdgeWeights_cons, List.filter_cons]
    by_cases hpos : (0 : Rat) < e.weight
    · simp only [decide_eq_true hpos, ↓reduceIte, List.map_cons, sumRatList_cons]
      exact LinearOrderedField.add_le_add_left (α := Rat) e.weight ih
    · simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
      have hle0 : e.weight ≤ 0 := by
        cases LinearOrderedField.le_total (α := Rat) e.weight 0 with
        | inl h => exact h
        | inr h =>
          have hz : e.weight = 0 := by
            by_cases he : (0 : Rat) = e.weight
            · exact he.symm
            · exact False.elim (hpos (Rat.lt_iff_le_and_ne.mpr ⟨h, he⟩))
          rw [hz]; exact Rat.le_refl
      have h1 : e.weight + sumEdgeWeights rest ≤ 0 + sumEdgeWeights rest :=
        add_le_add_right (α := Rat) (sumEdgeWeights rest) hle0
      rw [Rat.zero_add] at h1
      exact Rat.le_trans h1 ih

private theorem replacePosGroupWeights_length {nV : Nat} (pred : EdgeDef nV → Bool) :
    ∀ (es : List (EdgeDef nV)) (ws' : List Rat),
      (replacePosGroupWeights pred es ws').length = es.length
  | [], _ => rfl
  | e :: rest, ws' => by
    unfold replacePosGroupWeights
    split
    · cases ws' with
      | nil => simp [replacePosGroupWeights_length pred rest []]
      | cons w' wRest => simp [replacePosGroupWeights_length pred rest wRest]
    · simp [replacePosGroupWeights_length pred rest ws']

private theorem replacePosGroupWeights_self {nV : Nat} (pred : EdgeDef nV → Bool) :
    ∀ (es : List (EdgeDef nV)),
      replacePosGroupWeights pred es ((es.filter (fun e => pred e && decide (0 < e.weight))).map (·.weight)) = es
  | [] => rfl
  | e :: rest => by
    rw [List.filter_cons]
    cases h : (pred e && decide (0 < e.weight)) with
    | true =>
      simp only [List.map_cons, replacePosGroupWeights, h, ↓reduceIte]
      rw [replacePosGroupWeights_self pred rest]
    | false =>
      simp only [replacePosGroupWeights, h, Bool.false_eq_true, ↓reduceIte]
      rw [replacePosGroupWeights_self pred rest]

private theorem zip_all_getElem {α β : Type} (p : α × β → Bool) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (xs.zip ys).all p = true →
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), p (xs[i], ys[i]) = true
  | [], [], _, _, _, hx, _ => False.elim (Nat.not_lt_zero _ hx)
  | _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hall, i, hx, hy => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    cases i with
    | zero => exact hall.1
    | succ k =>
      exact zip_all_getElem p xs ys (by simpa using hlen) hall.2 k
        (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem snapExitWeightsDown_ok_spec (ws ws' : List Rat)
    (hpos : ∀ w ∈ ws, (0 : Rat) < w)
    (hok : snapExitWeightsDown ws = .ok ws') :
    ws'.length = ws.length ∧
    (∀ (i : Nat) (h1 : i < ws.length) (h2 : i < ws'.length),
      (0 : Rat) < ws'[i] ∧ ws'[i] ≤ ws[i]) ∧
    sumRatList ws' ≤ 1 := by
  unfold snapExitWeightsDown at hok
  dsimp only at hok
  by_cases hle : sumRatList ws ≤ 1
  · simp only [hle, ↓reduceIte, Except.ok.injEq] at hok
    subst hok
    exact ⟨rfl, fun i h1 _ => ⟨hpos ws[i] (List.getElem_mem h1), Rat.le_refl⟩, hle⟩
  · simp only [hle, ↓reduceIte] at hok
    by_cases hcap : sumRatList ws ≤ exitWeightDustCap ws.length
    · simp only [hcap, ↓reduceIte] at hok
      have hs_gt : (1 : Rat) < sumRatList ws := rat_lt_of_not_le hle
      have hs_pos : (0 : Rat) < sumRatList ws := rat_lt_trans (by decide : (0 : Rat) < 1) hs_gt
      have hFallback : (ws.map (fun w => w / sumRatList ws)).length = ws.length ∧
          (∀ (i : Nat) (h1 : i < ws.length) (h2 : i < (ws.map (fun w => w / sumRatList ws)).length),
            (0 : Rat) < (ws.map (fun w => w / sumRatList ws))[i] ∧
            (ws.map (fun w => w / sumRatList ws))[i] ≤ ws[i]) ∧
          sumRatList (ws.map (fun w => w / sumRatList ws)) ≤ 1 := by
        refine ⟨by simp, ?_, ?_⟩
        · intro i h1 h2
          rw [List.getElem_map]
          have hw : (0 : Rat) < ws[i] := hpos ws[i] (List.getElem_mem h1)
          exact ⟨rat_div_pos_of_pos hw hs_pos, rat_div_le_self_of_one_lt (Rat.le_of_lt hw) hs_gt⟩
        · rw [sumRatList_map_div, rat_div_self_of_pos hs_pos]
          exact Rat.le_refl
      cases hwf : projectBin64WaterFill ws (sumRatList ws) with
      | none =>
        rw [hwf] at hok; injection hok with heq; subst heq; exact hFallback
      | some cand =>
        rw [hwf] at hok
        by_cases hguard : (cand.length == ws.length &&
            (cand.zip ws).all (fun p => decide (0 < p.1 ∧ p.1 ≤ p.2)) &&
            decide (sumRatList cand ≤ 1)) = true
        · simp only [hguard, ↓reduceIte, Except.ok.injEq] at hok
          subst hok
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hguard
          refine ⟨hguard.1.1, ?_, hguard.2⟩
          intro i h1 h2
          exact of_decide_eq_true (zip_all_getElem _ cand ws hguard.1.1 hguard.1.2 i h2 h1)
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
          subst hok; exact hFallback
    · simp [hcap] at hok

private theorem snapExitWeightsDown_ok_of_le (ws : List Rat) (hle : sumRatList ws ≤ 1) :
    snapExitWeightsDown ws = .ok ws := by
  unfold snapExitWeightsDown; simp [hle]

private theorem snapExitWeightsDown_err_of_gt (ws : List Rat)
    (hgt : exitWeightDustCap ws.length < sumRatList ws) :
    snapExitWeightsDown ws = .error .exitWeightOverflow := by
  unfold snapExitWeightsDown
  have h1lt : (1 : Rat) < sumRatList ws := rat_lt_of_le_of_lt (exitWeightDustCap_ge_one ws.length) hgt
  have hnot1 : ¬ (sumRatList ws ≤ 1) := fun h => Rat.lt_irrefl (rat_lt_of_lt_of_le h1lt h)
  have hnot2 : ¬ (sumRatList ws ≤ exitWeightDustCap ws.length) := fun h =>
    Rat.lt_irrefl (rat_lt_of_lt_of_le hgt h)
  simp [hnot1, hnot2]

/-- A predicate on `EdgeDef nV` depends only on `(fromNode, exit)`. -/
private def EdgePredWeightIndep {nV : Nat} (p : EdgeDef nV → Bool) : Prop :=
  ∀ (e : EdgeDef nV) (w : Rat), p { e with weight := w } = p e

private theorem replacePosGroupWeights_getElem_prop {nV : Nat} (pred : EdgeDef nV → Bool) :
    ∀ (es : List (EdgeDef nV)) (ws' : List Rat),
      ws'.length = (es.filter (fun e => pred e && decide (0 < e.weight))).length →
      (∀ (j : Nat) (h1 : j < ws'.length) (h2 : j < (es.filter (fun e => pred e && decide (0 < e.weight))).length),
        (0 : Rat) < ws'[j] ∧ ws'[j] ≤ (es.filter (fun e => pred e && decide (0 < e.weight)))[j].weight) →
      ∀ (i : Nat) (hi : i < es.length) (hi' : i < (replacePosGroupWeights pred es ws').length),
        let e := es[i]
        let e' := (replacePosGroupWeights pred es ws')[i]
        e'.fromNode = e.fromNode ∧
        e'.toNode = e.toNode ∧
        e'.exit = e.exit ∧
        e'.bandwidth = e.bandwidth ∧
        ((0 : Rat) < e.weight → (0 : Rat) < e'.weight ∧ e'.weight ≤ e.weight) ∧
        ((0 : Rat) ≤ e.weight → (0 : Rat) ≤ e'.weight ∧ e'.weight ≤ e.weight) ∧
        (¬ (0 < e.weight) → e'.weight = e.weight)
  | [], _, _, _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | e :: rest, ws', hlen, hbd, i, hi, hi' => by
    rw [List.filter_cons] at hlen hbd
    cases hp : (pred e && decide (0 < e.weight)) with
    | true =>
      simp only [hp, ↓reduceIte, List.length_cons] at hlen
      cases ws' with
      | nil => simp at hlen
      | cons w' wRest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have h0 := hbd 0 (Nat.zero_lt_succ _) (by simp [hp])
        simp only [hp, ↓reduceIte, List.getElem_cons_zero] at h0
        cases i with
        | zero =>
          simp only [replacePosGroupWeights, hp, ↓reduceIte, List.getElem_cons_zero]
          have hepos : (0 : Rat) < e.weight := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hp).2
          exact ⟨trivial, trivial, trivial, trivial, fun _ => h0, fun _ => ⟨Rat.le_of_lt h0.1, h0.2⟩,
                 fun hn => False.elim (hn hepos)⟩
        | succ k =>
          have hbdRest : ∀ (j : Nat) (h1 : j < wRest.length)
              (h2 : j < (rest.filter (fun e => pred e && decide (0 < e.weight))).length),
              (0 : Rat) < wRest[j] ∧ wRest[j] ≤ (rest.filter (fun e => pred e && decide (0 < e.weight)))[j].weight := by
            intro j h1 h2
            have hs := hbd (j + 1) (Nat.succ_lt_succ h1) (by simp [hp, h2])
            simpa [hp] using hs
          have ih := replacePosGroupWeights_getElem_prop pred rest wRest hlen hbdRest k
            (Nat.lt_of_succ_lt_succ hi) (by rw [replacePosGroupWeights_length]; exact Nat.lt_of_succ_lt_succ hi)
          simpa [replacePosGroupWeights, hp] using ih
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hlen
      cases i with
      | zero =>
        simp only [replacePosGroupWeights, hp, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero]
        exact ⟨trivial, trivial, trivial, trivial, fun h => ⟨h, Rat.le_refl⟩, fun h => ⟨h, Rat.le_refl⟩, fun _ => trivial⟩
      | succ k =>
        have hbdRest : ∀ (j : Nat) (h1 : j < ws'.length)
            (h2 : j < (rest.filter (fun e => pred e && decide (0 < e.weight))).length),
            (0 : Rat) < ws'[j] ∧ ws'[j] ≤ (rest.filter (fun e => pred e && decide (0 < e.weight)))[j].weight := by
          intro j h1 h2
          simpa [hp] using hbd j h1 (by simpa [hp] using h2)
        have ih := replacePosGroupWeights_getElem_prop pred rest ws' hlen hbdRest k
          (Nat.lt_of_succ_lt_succ hi) (by rw [replacePosGroupWeights_length]; exact Nat.lt_of_succ_lt_succ hi)
        simpa [replacePosGroupWeights, hp] using ih

private theorem replacePosGroupWeights_filter_disjoint {nV : Nat} (pred q : EdgeDef nV → Bool)
    (hq : EdgePredWeightIndep q) (hdisj : ∀ e, ¬ (pred e = true ∧ q e = true)) :
    ∀ (es : List (EdgeDef nV)) (ws' : List Rat),
      (replacePosGroupWeights pred es ws').filter q = es.filter q
  | [], _ => rfl
  | e :: rest, ws' => by
    unfold replacePosGroupWeights
    cases hp : (pred e && decide (0 < e.weight)) with
    | true =>
      have hp1 : pred e = true := (Bool.and_eq_true _ _ |>.mp hp).1
      have hqf : q e = false := by
        cases h : q e with
        | false => rfl
        | true => exact False.elim (hdisj e ⟨hp1, h⟩)
      cases ws' with
      | nil =>
        simp only [↓reduceIte, List.filter_cons, hqf, Bool.false_eq_true]
        exact replacePosGroupWeights_filter_disjoint pred q hq hdisj rest []
      | cons w' wRest =>
        have hqf' : q { e with weight := w' } = false := by rw [hq e w', hqf]
        simp only [↓reduceIte, List.filter_cons, hqf, hqf', Bool.false_eq_true]
        exact replacePosGroupWeights_filter_disjoint pred q hq hdisj rest wRest
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases q e <;> simp [replacePosGroupWeights_filter_disjoint pred q hq hdisj rest ws']

private theorem replacePosGroupWeights_filter_self_sum_le {nV : Nat} (pred : EdgeDef nV → Bool)
    (hpInd : EdgePredWeightIndep pred) :
    ∀ (es : List (EdgeDef nV)) (ws' : List Rat),
      ws'.length = (es.filter (fun e => pred e && decide (0 < e.weight))).length →
      sumEdgeWeights ((replacePosGroupWeights pred es ws').filter pred) ≤ sumRatList ws'
  | [], [], _ => Rat.le_refl
  | [], _ :: _, hlen => by simp at hlen
  | e :: rest, ws', hlen => by
    rw [List.filter_cons] at hlen
    cases hpe : pred e with
    | false =>
      simp only [hpe, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
      simp only [replacePosGroupWeights, hpe, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                 List.filter_cons]
      exact replacePosGroupWeights_filter_self_sum_le pred hpInd rest ws' hlen
    | true =>
      by_cases hpos : (0 : Rat) < e.weight
      · have hboth : (pred e && decide (0 < e.weight)) = true := by simp [hpe, hpos]
        simp only [hboth, ↓reduceIte, List.length_cons] at hlen
        cases ws' with
        | nil => simp at hlen
        | cons w' wRest =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hp' : pred { e with weight := w' } = true := by rw [hpInd, hpe]
          simp only [replacePosGroupWeights, hboth, ↓reduceIte, List.filter_cons, hp',
                     sumEdgeWeights_cons, sumRatList_cons]
          exact LinearOrderedField.add_le_add_left (α := Rat) w'
            (replacePosGroupWeights_filter_self_sum_le pred hpInd rest wRest hlen)
      · have hboth : (pred e && decide (0 < e.weight)) = false := by simp [hpe, hpos]
        simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hlen
        unfold replacePosGroupWeights
        rw [hboth]
        simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hpe, sumEdgeWeights_cons]
        have hle0 : e.weight ≤ 0 := by
          cases LinearOrderedField.le_total (α := Rat) e.weight 0 with
          | inl h => exact h
          | inr h =>
            have hz : e.weight = 0 := by
              by_cases he : (0 : Rat) = e.weight
              · exact he.symm
              · exact False.elim (hpos (Rat.lt_iff_le_and_ne.mpr ⟨h, he⟩))
            rw [hz]; exact Rat.le_refl
        have ih := replacePosGroupWeights_filter_self_sum_le pred hpInd rest ws' hlen
        have h1 : e.weight + sumEdgeWeights ((replacePosGroupWeights pred rest ws').filter pred) ≤
                  0 + sumEdgeWeights ((replacePosGroupWeights pred rest ws').filter pred) :=
          add_le_add_right (α := Rat) _ hle0
        rw [Rat.zero_add] at h1
        exact Rat.le_trans h1 ih

private theorem snapOneGroup_ok_spec {nV : Nat} (pred : EdgeDef nV → Bool)
    (hpInd : EdgePredWeightIndep pred) (es es' : List (EdgeDef nV))
    (hok : snapOneGroup pred es = .ok es') :
    es'.length = es.length ∧
    (∀ (i : Nat) (h1 : i < es.length) (h2 : i < es'.length),
      es'[i].fromNode = es[i].fromNode ∧
      es'[i].toNode = es[i].toNode ∧
      es'[i].exit = es[i].exit ∧
      es'[i].bandwidth = es[i].bandwidth ∧
      ((0 : Rat) < es[i].weight → (0 : Rat) < es'[i].weight ∧ es'[i].weight ≤ es[i].weight) ∧
      ((0 : Rat) ≤ es[i].weight → (0 : Rat) ≤ es'[i].weight ∧ es'[i].weight ≤ es[i].weight) ∧
      (¬ (0 < es[i].weight) → es'[i].weight = es[i].weight)) ∧
    sumEdgeWeights (es'.filter pred) ≤ 1 ∧
    (∀ (q : EdgeDef nV → Bool), EdgePredWeightIndep q →
      (∀ e, ¬ (pred e = true ∧ q e = true)) → es'.filter q = es.filter q) := by
  unfold snapOneGroup at hok
  dsimp only at hok
  let posEs := es.filter (fun e => pred e && decide (0 < e.weight))
  let posWs := posEs.map (·.weight)
  cases hs : snapExitWeightsDown posWs with
  | error _ => rw [hs] at hok; cases hok
  | ok ws' =>
    rw [hs] at hok; injection hok with heq; subst heq
    have hposWs : ∀ w ∈ posWs, (0 : Rat) < w := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨e, he, rfl⟩
      have hf := (List.mem_filter.mp he).2
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hf).2
    rcases snapExitWeightsDown_ok_spec posWs ws' hposWs hs with ⟨hlen, hbd, hsum⟩
    have hlen' : ws'.length = posEs.length := by simpa [posWs] using hlen
    have hbd' : ∀ (j : Nat) (h1 : j < ws'.length) (h2 : j < posEs.length),
        (0 : Rat) < ws'[j] ∧ ws'[j] ≤ posEs[j].weight := by
      intro j h1 h2
      have h := hbd j (by simpa [posWs] using h2) h1
      simpa [posWs] using h
    refine ⟨replacePosGroupWeights_length pred es ws',
            replacePosGroupWeights_getElem_prop pred es ws' hlen' hbd',
            Rat.le_trans (replacePosGroupWeights_filter_self_sum_le pred hpInd es ws' hlen') hsum,
            fun q hq hdisj => replacePosGroupWeights_filter_disjoint pred q hq hdisj es ws'⟩

private theorem snapGroups_ok_spec {nV : Nat} :
    ∀ (ps : List (EdgeDef nV → Bool)) (es es' : List (EdgeDef nV)),
      (∀ p ∈ ps, EdgePredWeightIndep p) →
      ps.Pairwise (fun p q => ∀ e, ¬ (p e = true ∧ q e = true)) →
      snapGroups ps es = .ok es' →
      es'.length = es.length ∧
      (∀ (i : Nat) (h1 : i < es.length) (h2 : i < es'.length),
        es'[i].fromNode = es[i].fromNode ∧
        es'[i].toNode = es[i].toNode ∧
        es'[i].exit = es[i].exit ∧
        es'[i].bandwidth = es[i].bandwidth ∧
        ((0 : Rat) < es[i].weight → (0 : Rat) < es'[i].weight ∧ es'[i].weight ≤ es[i].weight) ∧
        ((0 : Rat) ≤ es[i].weight → (0 : Rat) ≤ es'[i].weight ∧ es'[i].weight ≤ es[i].weight) ∧
        (¬ (0 < es[i].weight) → es'[i].weight = es[i].weight)) ∧
      (∀ p ∈ ps, sumEdgeWeights (es'.filter p) ≤ 1) ∧
      (∀ (q : EdgeDef nV → Bool), EdgePredWeightIndep q →
        (∀ p ∈ ps, ∀ e, ¬ (p e = true ∧ q e = true)) → es'.filter q = es.filter q)
  | [], es, es', _, _, hok => by
    cases hok
    exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, fun h => ⟨h, Rat.le_refl⟩,
           fun h => ⟨h, Rat.le_refl⟩, fun _ => rfl⟩,
           fun _ h => False.elim (by cases h), fun _ _ _ => rfl⟩
  | p :: ps, es, es', hind, hpw, hok => by
    rw [List.pairwise_cons] at hpw
    unfold snapGroups at hok
    cases h1 : snapOneGroup p es with
    | error _ => rw [h1] at hok; cases hok
    | ok es1 =>
      rw [h1] at hok
      have hpInd : EdgePredWeightIndep p := hind p (List.Mem.head _)
      rcases snapOneGroup_ok_spec p hpInd es es1 h1 with ⟨hlen1, hget1, hsum1, hdisj1⟩
      rcases snapGroups_ok_spec ps es1 es' (fun q hq => hind q (List.Mem.tail _ hq)) hpw.2 hok with
        ⟨hlen2, hget2, hsum2, hdisj2⟩
      refine ⟨hlen2.trans hlen1, ?_, ?_, ?_⟩
      · intro i hi hi'
        have hi1 : i < es1.length := by rw [hlen1]; exact hi
        rcases hget1 i hi hi1 with ⟨hf1, ht1, hx1, hb1, hp1, hnn1, hnp1⟩
        rcases hget2 i hi1 hi' with ⟨hf2, ht2, hx2, hb2, hp2, hnn2, hnp2⟩
        refine ⟨hf2.trans hf1, ht2.trans ht1, hx2.trans hx1, hb2.trans hb1, ?_, ?_, ?_⟩
        · intro hw
          rcases hp1 hw with ⟨hpos1, hle1⟩
          rcases hp2 hpos1 with ⟨hpos2, hle2⟩
          exact ⟨hpos2, Rat.le_trans hle2 hle1⟩
        · intro hw
          rcases hnn1 hw with ⟨h01, hle1⟩
          rcases hnn2 h01 with ⟨h02, hle2⟩
          exact ⟨h02, Rat.le_trans hle2 hle1⟩
        · intro hnp
          have heq1 := hnp1 hnp
          have hnp1' : ¬ ((0 : Rat) < es1[i].weight) := by rw [heq1]; exact hnp
          exact (hnp2 hnp1').trans heq1
      · intro q hq
        cases hq with
        | head =>
          have hfilt : es'.filter p = es1.filter p :=
            hdisj2 p hpInd (fun r hr e ⟨hre, hpe⟩ => hpw.1 r hr e ⟨hpe, hre⟩)
          rw [hfilt]; exact hsum1
        | tail _ hmem => exact hsum2 q hmem
      · intro q hq hdisj
        rw [hdisj2 q hq (fun r hr => hdisj r (List.Mem.tail _ hr)),
            hdisj1 q hq (hdisj p (List.Mem.head _))]

private theorem snapExitWeightsDown_err_eq (ws : List Rat) (err : ValidationErrorCode)
    (h : snapExitWeightsDown ws = .error err) : err = .exitWeightOverflow := by
  unfold snapExitWeightsDown at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · injection h with heq; exact heq.symm

private theorem snapGroups_err_of_mem_overflow {nV : Nat} :
    ∀ (ps : List (EdgeDef nV → Bool)) (es : List (EdgeDef nV)),
      (∀ p ∈ ps, EdgePredWeightIndep p) →
      ps.Pairwise (fun p q => ∀ e, ¬ (p e = true ∧ q e = true)) →
      ∀ p ∈ ps,
        let posWs := (es.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)
        exitWeightDustCap posWs.length < sumRatList posWs →
        snapGroups ps es = .error .exitWeightOverflow
  | [], _, _, _, _, hmem, _ => by cases hmem
  | p0 :: ps, es, hind, hpw, p, hmem, hover => by
    rw [List.pairwise_cons] at hpw
    unfold snapGroups
    cases hmem with
    | head =>
      have herr : snapOneGroup p0 es = .error .exitWeightOverflow := by
        unfold snapOneGroup; dsimp only
        rw [snapExitWeightsDown_err_of_gt _ hover]
      rw [herr]
    | tail _ htail =>
      cases h1 : snapOneGroup p0 es with
      | error err =>
        have herr : err = .exitWeightOverflow := by
          unfold snapOneGroup at h1; dsimp only at h1
          cases hs : snapExitWeightsDown ((es.filter (fun e => p0 e && decide (0 < e.weight))).map (·.weight)) with
          | ok _ => rw [hs] at h1; cases h1
          | error e0 =>
            rw [hs] at h1; injection h1 with heq; subst heq
            exact snapExitWeightsDown_err_eq _ _ hs
        subst herr; rfl
      | ok es1 =>
        dsimp only
        have hp0Ind : EdgePredWeightIndep p0 := hind p0 (List.Mem.head _)
        have hpInd : EdgePredWeightIndep p := hind p (List.Mem.tail _ htail)
        have hfilt : es1.filter p = es.filter p :=
          (snapOneGroup_ok_spec p0 hp0Ind es es1 h1).2.2.2 p hpInd (hpw.1 p htail)
        have hposEq : es1.filter (fun e => p e && decide (0 < e.weight)) =
                      es.filter (fun e => p e && decide (0 < e.weight)) := by
          have hcomp : ∀ l : List (EdgeDef nV),
              l.filter (fun e => p e && decide (0 < e.weight)) =
              (l.filter p).filter (fun e => decide (0 < e.weight)) := fun l => by
            rw [List.filter_filter]
            apply List.filter_congr; intro e _; rw [Bool.and_comm]
          rw [hcomp es1, hcomp es, hfilt]
        apply snapGroups_err_of_mem_overflow ps es1
          (fun q hq => hind q (List.Mem.tail _ hq)) hpw.2 p htail
        simpa only [hposEq] using hover

private theorem groupPreds_indep {nM nC nV : Nat} (g : FlowGraph nM nC nV) :
    ∀ p ∈ groupPreds g, EdgePredWeightIndep p := by
  intro p hp
  unfold groupPreds at hp
  rcases List.mem_flatMap.mp hp with ⟨v, _, hvp⟩
  cases hva : isWorldActionNode g v with
  | true =>
    simp only [hva, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvp
    rcases hvp with rfl | rfl | rfl <;> (intro e w; rfl)
  | false =>
    simp only [hva, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hvp
    subst hvp; intro e w; rfl

private theorem groupPreds_pairwise_disjoint {nM nC nV : Nat} (g : FlowGraph nM nC nV) :
    (groupPreds g).Pairwise (fun p q => ∀ e, ¬ (p e = true ∧ q e = true)) := by
  have go : ∀ (vs : List (Fin nV)), vs.Nodup →
      (vs.flatMap fun v =>
        if isWorldActionNode g v then
          [ fun e : EdgeDef nV => decide (e.fromNode = v ∧ e.exit = some .flow)
          , fun e : EdgeDef nV => decide (e.fromNode = v ∧ e.exit = some .match_)
          , fun e : EdgeDef nV => decide (e.fromNode = v ∧ e.exit = some .rest) ]
        else
          [ fun e : EdgeDef nV => decide (e.fromNode = v) ]).Pairwise
        (fun p q => ∀ e, ¬ (p e = true ∧ q e = true)) := by
    intro vs
    induction vs with
    | nil => intro _; exact List.Pairwise.nil
    | cons v rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      have hCross : ∀ (p q : EdgeDef nV → Bool),
          (∀ e, p e = true → e.fromNode = v) →
          q ∈ (rest.flatMap fun u =>
            if isWorldActionNode g u then
              [ fun e : EdgeDef nV => decide (e.fromNode = u ∧ e.exit = some .flow)
              , fun e : EdgeDef nV => decide (e.fromNode = u ∧ e.exit = some .match_)
              , fun e : EdgeDef nV => decide (e.fromNode = u ∧ e.exit = some .rest) ]
            else
              [ fun e : EdgeDef nV => decide (e.fromNode = u) ]) →
          ∀ e, ¬ (p e = true ∧ q e = true) := by
        intro p q hpv hq e ⟨hpe, hqe⟩
        rcases List.mem_flatMap.mp hq with ⟨u, hu, hqu⟩
        have hne : v ≠ u := fun he => hnd.1 (he ▸ hu)
        have hv1 : e.fromNode = v := hpv e hpe
        have hu1 : e.fromNode = u := by
          cases hua : isWorldActionNode g u with
          | true =>
            simp only [hua, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqu
            rcases hqu with rfl | rfl | rfl <;> exact (of_decide_eq_true hqe).1
          | false =>
            simp only [hua, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hqu
            subst hqu; exact of_decide_eq_true hqe
        exact hne (hv1.symm.trans hu1)
      cases hva : isWorldActionNode g v with
      | true =>
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, ih hnd.2⟩⟩⟩
        · intro q hq
          cases hq with
          | head => intro e ⟨h1, h2⟩; cases (of_decide_eq_true h1).2.symm.trans (of_decide_eq_true h2).2
          | tail _ hq2 =>
            cases hq2 with
            | head => intro e ⟨h1, h2⟩; cases (of_decide_eq_true h1).2.symm.trans (of_decide_eq_true h2).2
            | tail _ hq3 => exact hCross _ q (fun e he => (of_decide_eq_true he).1) hq3
        · intro q hq
          cases hq with
          | head => intro e ⟨h1, h2⟩; cases (of_decide_eq_true h1).2.symm.trans (of_decide_eq_true h2).2
          | tail _ hq2 => exact hCross _ q (fun e he => (of_decide_eq_true he).1) hq2
        · intro q hq
          exact hCross _ q (fun e he => (of_decide_eq_true he).1) hq
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
        refine List.pairwise_cons.mpr ⟨?_, ih hnd.2⟩
        intro q hq
        exact hCross _ q (fun e he => of_decide_eq_true he) hq
  exact go (List.finRange nV) (List.nodup_finRange nV)

private theorem mem_groupPreds_worldAction {nM nC nV : Nat} (g : FlowGraph nM nC nV)
    (v : Fin nV) (hva : isWorldActionNode g v = true) (ex : ExitKind) :
    (fun e : EdgeDef nV => decide (e.fromNode = v ∧ e.exit = some ex)) ∈ groupPreds g := by
  unfold groupPreds
  apply List.mem_flatMap.mpr
  refine ⟨v, List.mem_finRange v, ?_⟩
  simp only [hva, ↓reduceIte]
  cases ex <;> simp

private theorem mem_groupPreds_internal {nM nC nV : Nat} (g : FlowGraph nM nC nV)
    (v : Fin nV) (hva : isWorldActionNode g v = false) :
    (fun e : EdgeDef nV => decide (e.fromNode = v)) ∈ groupPreds g := by
  unfold groupPreds
  apply List.mem_flatMap.mpr
  refine ⟨v, List.mem_finRange v, ?_⟩
  simp [hva]

/-- Any `FlowGraph` already satisfying `validatePattern` is an exact fixed point of
    `snapFlowGraphExitWeights`. -/
theorem snapFlowGraphExitWeights_id_of_valid {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validatePattern clex g = true) :
    snapFlowGraphExitWeights g = .ok g := by
  have hv' := hv
  unfold validatePattern at hv'
  simp only [Bool.and_eq_true] at hv'
  rcases hv' with ⟨⟨⟨_, hnodesOk⟩, hedgesOk⟩, _⟩
  have hEdgeBounds : ∀ e ∈ g.edges, (0 : Rat) ≤ e.weight ∧ e.weight ≤ 1 := by
    intro e he
    have h := List.all_eq_true.mp hedgesOk e he
    simp only [Bool.and_eq_true, validChannelWeight, decide_eq_true_eq] at h
    exact h.1.1.2
  have hNoGt1 : g.edges.any (fun e => decide (1 < e.weight)) = false := by
    cases h : g.edges.any (fun e => decide (1 < e.weight)) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp h with ⟨e, he, hgt⟩
      exact False.elim (Rat.lt_irrefl (rat_lt_of_lt_of_le (of_decide_eq_true hgt) (hEdgeBounds e he).2))
  have hGroupLe1 : ∀ p ∈ groupPreds g, sumEdgeWeights (g.edges.filter p) ≤ 1 := by
    intro p hp
    unfold groupPreds at hp
    rcases List.mem_flatMap.mp hp with ⟨v, hvMem, hvp⟩
    have hnd := List.all_eq_true.mp hnodesOk v hvMem
    simp only [Bool.and_eq_true] at hnd
    have hweightsOk := hnd.2
    cases hva : isWorldActionNode g v with
    | true =>
      simp only [hva, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hweightsOk
      simp only [hva, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvp
      rcases hvp with rfl | rfl | rfl
      · exact hweightsOk.1.1
      · exact hweightsOk.1.2
      · exact hweightsOk.2
    | false =>
      simp only [hva, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hweightsOk
      simp only [hva, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hvp
      subst hvp
      exact hweightsOk
  have hGroupsId : ∀ ps : List (EdgeDef nV → Bool),
      (∀ p ∈ ps, sumEdgeWeights (g.edges.filter p) ≤ 1) →
      snapGroups ps g.edges = .ok g.edges := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hall
      have hpLe : sumEdgeWeights (g.edges.filter p) ≤ 1 := hall p (List.Mem.head _)
      have hposSumEq : sumRatList ((g.edges.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)) =
          sumEdgeWeights (g.edges.filter p) := by
        have hcomp : g.edges.filter (fun e => p e && decide (0 < e.weight)) =
            (g.edges.filter p).filter (fun e => decide (0 < e.weight)) := by
          rw [List.filter_filter]
          apply List.filter_congr; intro e _; rw [Bool.and_comm]
        rw [hcomp]
        exact (sumEdgeWeights_nonneg_eq_pos_sum (g.edges.filter p)
          (fun e he => (hEdgeBounds e (List.mem_filter.mp he).1).1)).symm
      have hOne : snapOneGroup p g.edges = .ok g.edges := by
        unfold snapOneGroup; dsimp only
        rw [snapExitWeightsDown_ok_of_le _ (by rw [hposSumEq]; exact hpLe)]
        dsimp only
        rw [replacePosGroupWeights_self p g.edges]
      unfold snapGroups
      rw [hOne]
      exact ih (fun q hq => hall q (List.Mem.tail _ hq))
  unfold snapFlowGraphExitWeights
  rw [hNoGt1]
  simp only [Bool.false_eq_true, ↓reduceIte, hGroupsId (groupPreds g) hGroupLe1]

theorem validateAuthoringGraph_of_validatePattern {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validatePattern clex g = true) :
    validateAuthoringGraph clex g = true := by
  unfold validateAuthoringGraph
  rw [snapFlowGraphExitWeights_id_of_valid clex g hv]
  exact hv

/-- Structural invariants preserved by `snapFlowGraphExitWeights g = .ok g'`, including
    `validChannelWeight` recovery on the original authored graph `g` whenever `g'` validates. -/
theorem snapFlowGraphExitWeights_preserves_shape {nM nC nV : Nat} (g g' : FlowGraph nM nC nV)
    (hok : snapFlowGraphExitWeights g = .ok g') :
    g'.nodes = g.nodes ∧
    g'.edges.length = g.edges.length ∧
    (∀ e ∈ g.edges, e.weight ≤ 1) ∧
    (∀ (i : Nat) (h1 : i < g.edges.length) (h2 : i < g'.edges.length),
      g'.edges[i].fromNode = g.edges[i].fromNode ∧
      g'.edges[i].toNode = g.edges[i].toNode ∧
      g'.edges[i].exit = g.edges[i].exit ∧
      g'.edges[i].bandwidth = g.edges[i].bandwidth ∧
      ((0 : Rat) < g.edges[i].weight →
        (0 : Rat) < g'.edges[i].weight ∧ g'.edges[i].weight ≤ g.edges[i].weight) ∧
      ((0 : Rat) ≤ g.edges[i].weight →
        (0 : Rat) ≤ g'.edges[i].weight ∧ g'.edges[i].weight ≤ g.edges[i].weight) ∧
      (¬ (0 < g.edges[i].weight) → g'.edges[i].weight = g.edges[i].weight)) := by
  unfold snapFlowGraphExitWeights at hok
  cases hgt : g.edges.any (fun e => decide (1 < e.weight)) with
  | true => simp [hgt] at hok
  | false =>
    simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hok
    cases hsg : snapGroups (groupPreds g) g.edges with
    | error _ => rw [hsg] at hok; cases hok
    | ok es' =>
      rw [hsg] at hok; injection hok with hg'; subst hg'
      have hle1 : ∀ e ∈ g.edges, e.weight ≤ 1 := by
        intro e he
        cases LinearOrderedField.le_total (α := Rat) e.weight 1 with
        | inl h => exact h
        | inr h =>
          by_cases heq : e.weight = 1
          · rw [heq]; exact Rat.le_refl
          · have hlt : (1 : Rat) < e.weight := Rat.lt_iff_le_and_ne.mpr ⟨h, fun h1 => heq h1.symm⟩
            have hany : g.edges.any (fun e => decide (1 < e.weight)) = true :=
              List.any_eq_true.mpr ⟨e, he, decide_eq_true hlt⟩
            rw [hany] at hgt; cases hgt
      rcases snapGroups_ok_spec (groupPreds g) g.edges es' (groupPreds_indep g)
        (groupPreds_pairwise_disjoint g) hsg with ⟨hlen, hget, _, _⟩
      exact ⟨rfl, hlen, hle1, hget⟩

/-- Downward 1-ULP weight projection preserves `autoInNodes` identically. -/
theorem snapFlowGraphExitWeights_autoInNodes_eq {nM nC nV : Nat}
    (g g' : FlowGraph nM nC nV) (hok : snapFlowGraphExitWeights g = .ok g') :
    autoInNodes g' = autoInNodes g := by
  rcases snapFlowGraphExitWeights_preserves_shape g g' hok with ⟨hNodes, hLen, _, hGet⟩
  unfold autoInNodes
  apply List.filter_congr
  intro v _
  rw [hNodes]
  congr 1
  unfold inEdges
  have hin : ∀ (es1 es2 : List (EdgeDef nV)),
      es2.length = es1.length →
      (∀ (i : Nat) (h1 : i < es1.length) (h2 : i < es2.length), es2[i].toNode = es1[i].toNode) →
      (es2.filter (fun e => decide (e.toNode = v))).isEmpty =
      (es1.filter (fun e => decide (e.toNode = v))).isEmpty := by
    intro es1 es2 hlen hto
    cases h2 : (es2.filter (fun e => decide (e.toNode = v))).isEmpty <;>
    cases h1 : (es1.filter (fun e => decide (e.toNode = v))).isEmpty
    · rfl
    · exfalso
      cases hf : es2.filter (fun e => decide (e.toNode = v)) with
      | nil => rw [hf] at h2; cases h2
      | cons e _ =>
        have hmem : e ∈ es2.filter (fun e => decide (e.toNode = v)) := by rw [hf]; exact List.Mem.head _
        rw [List.mem_filter] at hmem
        rcases List.getElem_of_mem hmem.1 with ⟨i, hi2, rfl⟩
        have hi1 : i < es1.length := by rw [← hlen]; exact hi2
        have hEq : es1[i].toNode = v := (hto i hi1 hi2).symm.trans (of_decide_eq_true hmem.2)
        have hmem1 : es1[i] ∈ es1.filter (fun e => decide (e.toNode = v)) :=
          List.mem_filter.mpr ⟨List.getElem_mem hi1, decide_eq_true hEq⟩
        have hemp1 := List.isEmpty_iff.mp h1
        rw [hemp1] at hmem1; cases hmem1
    · exfalso
      cases hf : es1.filter (fun e => decide (e.toNode = v)) with
      | nil => rw [hf] at h1; cases h1
      | cons e _ =>
        have hmem : e ∈ es1.filter (fun e => decide (e.toNode = v)) := by rw [hf]; exact List.Mem.head _
        rw [List.mem_filter] at hmem
        rcases List.getElem_of_mem hmem.1 with ⟨i, hi1, rfl⟩
        have hi2 : i < es2.length := by rw [hlen]; exact hi1
        have hEq : es2[i].toNode = v := (hto i hi1 hi2).trans (of_decide_eq_true hmem.2)
        have hmem2 : es2[i] ∈ es2.filter (fun e => decide (e.toNode = v)) :=
          List.mem_filter.mpr ⟨List.getElem_mem hi2, decide_eq_true hEq⟩
        have hemp2 := List.isEmpty_iff.mp h2
        rw [hemp2] at hmem2; cases hmem2
    · rfl
  exact hin g.edges g'.edges hLen (fun i h1 h2 => (hGet i h1 h2).2.1)

theorem validateAuthoringGraph_nonempty {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateAuthoringGraph clex g = true) : 0 < nV := by
  unfold validateAuthoringGraph at hv
  cases hsnap : snapFlowGraphExitWeights g with
  | error _ => rw [hsnap] at hv; cases hv
  | ok g' =>
    rw [hsnap] at hv; unfold validatePattern at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1

theorem validateAuthoringGraph_edges_validInternalBandwidth {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateAuthoringGraph clex g = true) :
    ∀ e ∈ g.edges, validInternalBandwidth e.bandwidth = true := by
  unfold validateAuthoringGraph at hv
  cases hsnap : snapFlowGraphExitWeights g with
  | error _ => rw [hsnap] at hv; cases hv
  | ok g' =>
    rw [hsnap] at hv
    rcases snapFlowGraphExitWeights_preserves_shape g g' hsnap with ⟨_, hLen, _, hGet⟩
    unfold validatePattern at hv
    simp only [Bool.and_eq_true] at hv
    intro e he
    rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
    have hi' : i < g'.edges.length := by rw [hLen]; exact hi
    have hEdge := List.all_eq_true.mp hv.1.2 g'.edges[i] (List.getElem_mem hi')
    simp only [Bool.and_eq_true] at hEdge
    rw [← (hGet i hi hi').2.2.2.1]
    exact hEdge.1.1.1

theorem compileCoreGraphOption_spec {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validateAuthoringGraph clex g = true) :
    (compileCoreGraphOption clex g = none ↔ autoInNodes g = []) ∧
    (∀ cg, compileCoreGraphOption clex g = some cg →
      autoInNodes g ≠ [] ∧ CoreGraphValid cg ∧ CoreGraphWellTyped clex cg) := by
  unfold validateAuthoringGraph at hv
  unfold compileCoreGraphOption
  cases hsnap : snapFlowGraphExitWeights g with
  | error _ => rw [hsnap] at hv; cases hv
  | ok g' =>
    rw [hsnap] at hv
    have hauto := snapFlowGraphExitWeights_autoInNodes_eq g g' hsnap
    simp only [hv, ↓reduceIte, hauto]
    refine ⟨?_, ?_⟩
    · cases ha : autoInNodes g with
      | nil => simp
      | cons _ _ => simp
    · intro cg hcg
      cases ha : autoInNodes g with
      | nil => simp [ha] at hcg
      | cons _ _ =>
        simp only [ha, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcg
        subst hcg
        have hvg : validateGraph clex g' = true := by
          unfold validateGraph; rw [hauto, ha]; simp [hv]
        exact ⟨by simp, lowerGraph_preserves_valid clex g' hvg, lowerGraph_wellTyped clex g' hvg⟩

/-! ## 2. Unified `GraphAsset`, Provenance & Nested DAG `GraphBuilder` -/

/-- Node provenance metadata recorded on a built `GraphAsset` (cold-path static inspection only;
    never exposed to runtime `Adapter` callbacks).
    `(0, 0)` marks a direct local node; `(instId, sourceNodeId)` (both 1-based) marks a node
    instantiated from direct child instance `instId` at its 1-based `sourceNodeId`. -/
structure NodeProvenance where
  instanceId   : Nat := 0
  sourceNodeId : Nat := 0
  deriving DecidableEq, Repr

/-- Existentially packaged immutable `GraphAsset` tree enabling arbitrary-depth nested subgraph
    DAG records across same-Context Lexicons. -/
inductive AnyGraphAsset where
  | mk (nM nC nV : Nat)
       (contextId : Nat)
       (clex : CompiledLexicon nM nC)
       (authored : FlowGraph nM nC nV)
       (nodeOrigins : Fin nV → NodeProvenance)
       (edgeOrigins : List Nat)
       (instances : List (Nat × Nat × Nat × AnyGraphAsset))
       (compiled : Option (CoreGraph nM nC (2 * nV)))

def AnyGraphAsset.nV : AnyGraphAsset → Nat
  | .mk _ _ nV _ _ _ _ _ _ _ => nV

def AnyGraphAsset.contextId : AnyGraphAsset → Nat
  | .mk _ _ _ ctxId _ _ _ _ _ _ => ctxId

/-- Direct child instance record stored on a built `GraphAsset`:
    1-based `id`, 1-based contiguous start `firstNodeId` in the parent graph's unified node space,
    `nodeCount = graph.nV`, and direct child `graph`. -/
structure GraphInstanceRecord where
  id          : Nat
  firstNodeId : Nat
  nodeCount   : Nat
  graph       : AnyGraphAsset

/-- Unified immutable `GraphAsset` (covering both 0-entry reusable subgraphs and `≥ 1`-entry
    executable graphs) preserving:
    - lossless authored surface `FlowGraph` (original weights before 1-ULP projection);
    - cold-path node provenance `(instanceId, sourceNodeId)` and channel provenance `instanceId`;
    - direct child instance DAG records `instances`;
    - compiled Core IR `compiled = some cg` iff the projected graph has `≥ 1` automatic `IN`
      entry, or `compiled = none` when `entryCount == 0`. -/
structure GraphAsset (nM nC : Nat) where
  contextId   : Nat
  clex        : CompiledLexicon nM nC
  nV          : Nat
  authored    : FlowGraph nM nC nV
  nodeOrigins : Fin nV → NodeProvenance
  edgeOrigins : List Nat
  instances   : List GraphInstanceRecord
  compiled    : Option (CoreGraph nM nC (2 * nV))

def GraphAsset.toAny {nM nC : Nat} (g : GraphAsset nM nC) : AnyGraphAsset :=
  .mk nM nC g.nV g.contextId g.clex g.authored g.nodeOrigins g.edgeOrigins
    (g.instances.map fun r => (r.id, r.firstNodeId, r.nodeCount, r.graph))
    g.compiled

def GraphAsset.entryCount {nM nC : Nat} (g : GraphAsset nM nC) : Nat :=
  (autoInNodes g.authored).length

def GraphAsset.isExecutable {nM nC : Nat} (g : GraphAsset nM nC) : Bool :=
  g.compiled.isSome

/-- Cold-path static inspection: retrieve direct child `GraphInstanceRecord` by 1-based `instId`. -/
def graphAssetGetInstanceInfo {nM nC : Nat} (g : GraphAsset nM nC)
    (instId : Nat) : Except ApiStatus GraphInstanceRecord :=
  if instId = 0 then .error .invalidArgument
  else if hi : instId - 1 < g.instances.length then .ok g.instances[instId - 1]
  else .error .notFound

/-- Cold-path static inspection: resolve 1-based `(instId, childNodeId)` to unified 1-based `nodeId`. -/
def graphAssetGetInstanceNode {nM nC : Nat} (g : GraphAsset nM nC)
    (instId childNodeId : Nat) : Except ApiStatus Nat :=
  if instId = 0 ∨ childNodeId = 0 then .error .invalidArgument
  else if hi : instId - 1 < g.instances.length then
    let rec_ := g.instances[instId - 1]
    if childNodeId ≤ rec_.nodeCount then .ok (rec_.firstNodeId + (childNodeId - 1))
    else .error .notFound
  else .error .notFound

/-- Cold-path static inspection: retrieve `NodeProvenance` for 1-based `nodeId`. -/
def graphAssetGetNodeOrigin {nM nC : Nat} (g : GraphAsset nM nC)
    (nodeId : Nat) : Except ApiStatus NodeProvenance :=
  if nodeId = 0 then .error .invalidArgument
  else if hn : nodeId - 1 < g.nV then .ok (g.nodeOrigins ⟨nodeId - 1, hn⟩)
  else .error .notFound

/-- Cold-path static inspection: retrieve channel provenance `instanceId` (`0` = direct channel,
    `instId` = lifted from direct child instance `instId`) by 0-based channel index. -/
def graphAssetGetChannelOrigin {nM nC : Nat} (g : GraphAsset nM nC)
    (channelIndex : Nat) : Option Nat :=
  g.edgeOrigins[channelIndex]?

/-- Authoring-layer node descriptor (`measureId = none` auto-inherits when `concept.allowedMeasures = [m]`). -/
structure RawNodeDesc (nM nC : Nat) where
  measureId : Option (Fin nM) := none
  conceptId : Option (Fin nC) := none
  params    : List Rat := []
  threshold : Rat := 0
  leak      : Rat := 0
  deriving DecidableEq, Repr

/-- Unified authoring-layer channel descriptor (1-based unified node IDs). -/
structure RawChannelDesc where
  fromNodeId : Nat
  exitKind   : Option ExitKind := none
  toNodeId   : Nat
  weight     : Rat := 1
  bandwidth  : Bandwidth Rat := .infinite
  deriving DecidableEq, Repr

/-- Staged node entry inside `GraphBuilderState`: `NodeDef` paired with its `NodeProvenance`. -/
structure StagedNode (nM nC : Nat) where
  def_   : NodeDef nM nC
  origin : NodeProvenance := {}
  deriving DecidableEq, Repr

/-- Staged channel entry inside `GraphBuilderState`: unified `RawChannelDesc` paired with
    channel provenance (`0` = direct channel; `instId` = lifted child internal edge). -/
structure StagedChannel where
  desc       : RawChannelDesc
  instanceId : Nat := 0
  deriving DecidableEq, Repr

/-- Unified `GraphBuilder` state bound to a target `CompiledLexicon` inside `contextId`.
    Supports interleaving direct nodes (`AddNode`), nested subgraph instances (`AddInstance`),
    instance-node lookup (`GetInstanceNode`), unified channels (`AddChannel`), reset (`Clear`),
    atomic JSON replacement (`LoadJson`), and unified compilation (`Build`). -/
structure GraphBuilderState (nM nC : Nat) where
  contextId : Nat
  clex      : CompiledLexicon nM nC
  nodes     : List (StagedNode nM nC) := []
  edges     : List StagedChannel := []
  instances : List GraphInstanceRecord := []

def graphBuilderCreate {nM nC : Nat} (contextId : Nat) (clex : CompiledLexicon nM nC) :
    GraphBuilderState nM nC :=
  { contextId := contextId, clex := clex }

/-- Models `GraphBuilder.Clear`: empties staged nodes, channels, and instances while preserving
    `contextId` and `clex`; local 1-based node IDs and instance IDs both restart from `1`. -/
def graphBuilderClear {nM nC : Nat} (gb : GraphBuilderState nM nC) : GraphBuilderState nM nC :=
  { contextId := gb.contextId, clex := gb.clex, nodes := [], edges := [], instances := [] }

/-- Models `GraphBuilder.AddNode`:
    - Delegates basic `threshold ≥ 0 ∧ leak ≥ 0` checks to shared Tier 1 `validNodeBasic`
      (explicitly permitting `threshold = 0` with `leak > 0`, which lowers to `.router m`);
    - Enforces `ConceptDef.allowedMeasures`:
      - `allowedMeasures = []` requires explicit registered `measureId = some m`;
      - `allowedMeasures = [m]` permits `measureId = none` (auto-inheriting `m`) or `some m`;
      - `allowedMeasures.length ≥ 2` requires explicit `some m` with `m ∈ allowedMeasures`;
    - Rejects wrong parameter arity and missing/disallowed measures with `.invalidArgument`;
    - Appends the validated `NodeDef` with direct provenance `(0, 0)` and returns its unified
      1-based `nodeId`. -/
def graphBuilderAddNode {nM nC : Nat} (gb : GraphBuilderState nM nC) (desc : RawNodeDesc nM nC) :
    Except ApiStatus (GraphBuilderState nM nC × Nat) :=
  if !validNodeBasic desc.threshold desc.leak then
    .error .invalidArgument
  else
    match desc.conceptId with
    | none =>
      if !desc.params.isEmpty then .error .invalidArgument
      else match desc.measureId with
        | none => .error .invalidArgument
        | some m =>
          let nd : NodeDef nM nC :=
            { measure := m, conceptId := none, params := [], threshold := desc.threshold, leak := desc.leak }
          .ok ({ gb with nodes := gb.nodes ++ [{ def_ := nd, origin := {} }] }, gb.nodes.length + 1)
    | some c =>
      let cdef := gb.clex.lexicon.concepts c
      if desc.params.length ≠ cdef.params.length then .error .invalidArgument
      else
        let resolvedM : Option (Fin nM) :=
          match desc.measureId with
          | none => cdef.uniqueMeasure
          | some m => if cdef.acceptsMeasure m then some m else none
        match resolvedM with
        | none => .error .invalidArgument
        | some m =>
          let nd : NodeDef nM nC :=
            { measure := m, conceptId := some c, params := desc.params, threshold := desc.threshold, leak := desc.leak }
          .ok ({ gb with nodes := gb.nodes ++ [{ def_ := nd, origin := {} }] }, gb.nodes.length + 1)

/-- Cross-Lexicon node symbol remapping from a source Lexicon into a target Lexicon. -/
def remapNodeDef {nM1 nC1 nM2 nC2 : Nat} (fM : Fin nM1 → Fin nM2) (fC : Fin nC1 → Fin nC2)
    (nd : NodeDef nM1 nC1) : NodeDef nM2 nC2 :=
  { measure := fM nd.measure
  , conceptId := nd.conceptId.map fC
  , params := nd.params
  , threshold := nd.threshold
  , leak := nd.leak }

def remapFlowGraph {nM1 nC1 nM2 nC2 nV : Nat} (fM : Fin nM1 → Fin nM2) (fC : Fin nC1 → Fin nC2)
    (g : FlowGraph nM1 nC1 nV) : FlowGraph nM2 nC2 nV :=
  { nodes := fun v => remapNodeDef fM fC (g.nodes v)
  , edges := g.edges }

theorem remapFlowGraph_autoInNodes_eq {nM1 nC1 nM2 nC2 nV : Nat}
    (fM : Fin nM1 → Fin nM2) (fC : Fin nC1 → Fin nC2) (g : FlowGraph nM1 nC1 nV) :
    autoInNodes (remapFlowGraph fM fC g) = autoInNodes g := by
  unfold autoInNodes remapFlowGraph inEdges
  dsimp only
  apply List.filter_congr
  intro v _
  unfold remapNodeDef
  cases (g.nodes v).conceptId <;> rfl

/-- Same-Lexicon direct instantiation step: appends `child`'s nodes contiguously with provenance
    `(instId, childNodeId)`, lifts `child.authored.edges` with `instanceId = instId`, and records
    `GraphInstanceRecord`. -/
def stageSameLexiconInstance {nM nC : Nat} (gb : GraphBuilderState nM nC)
    (child : GraphAsset nM nC) : GraphBuilderState nM nC × Nat :=
  let instId := gb.instances.length + 1
  let firstNodeId := gb.nodes.length + 1
  let instNodes : List (StagedNode nM nC) :=
    (List.finRange child.nV).map fun v =>
      { def_ := child.authored.nodes v
      , origin := { instanceId := instId, sourceNodeId := v.val + 1 } }
  let instEdges : List StagedChannel :=
    child.authored.edges.map fun e =>
      { desc := { fromNodeId := firstNodeId + e.fromNode.val
                , exitKind   := e.exit
                , toNodeId   := firstNodeId + e.toNode.val
                , weight     := e.weight
                , bandwidth  := e.bandwidth }
      , instanceId := instId }
  let rec_ : GraphInstanceRecord :=
    { id := instId, firstNodeId := firstNodeId, nodeCount := child.nV, graph := child.toAny }
  ({ gb with
     nodes := gb.nodes ++ instNodes
   , edges := gb.edges ++ instEdges
   , instances := gb.instances ++ [rec_] }, instId)

/-- Models `GraphBuilder.AddInstance`:
    - Rejects cross-Context child graphs (`gb.contextId ≠ child.contextId`) with `.invalidArgument`;
    - Rejects child graphs referencing any Measure/Concept absent from the target Lexicon with `.notFound`;
    - Accepts any valid child `GraphAsset` regardless of whether its `entryCount` is `0` or `≥ 1`
      and regardless of arbitrary nesting depth;
    - Appends remapped child nodes contiguously at 1-based `[firstNodeId, firstNodeId + child.nV)`
      with provenance `(instId, childNodeId)`, lifts child edges with `instanceId = instId`,
      records `GraphInstanceRecord`, and returns 1-based `instId`. -/
def graphBuilderAddInstance {nM1 nC1 nM2 nC2 : Nat}
    (gb : GraphBuilderState nM2 nC2)
    (child : GraphAsset nM1 nC1)
    (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2)) :
    Except ApiStatus (GraphBuilderState nM2 nC2 × Nat) :=
  if gb.contextId ≠ child.contextId then
    .error .invalidArgument
  else
    let allOk : Bool := (List.finRange child.nV).all (fun v =>
      (embedM (child.authored.nodes v).measure).isSome &&
      match (child.authored.nodes v).conceptId with
      | none => true
      | some c => (embedC c).isSome)
    if hall : allOk = true then
      let instId := gb.instances.length + 1
      let firstNodeId := gb.nodes.length + 1
      let instNodes : List (StagedNode nM2 nC2) :=
        (List.finRange child.nV).map fun v =>
          let hv := List.all_eq_true.mp hall v (List.mem_finRange v)
          let hm : (embedM (child.authored.nodes v).measure).isSome = true := (Bool.and_eq_true _ _ |>.mp hv).1
          let hcOk := (Bool.and_eq_true _ _ |>.mp hv).2
          let m2 := (embedM (child.authored.nodes v).measure).get hm
          let c2 : Option (Fin nC2) := match hc : (child.authored.nodes v).conceptId with
            | none => none
            | some c => some ((embedC c).get (by rw [hc] at hcOk; exact hcOk))
          { def_ := { measure := m2, conceptId := c2, params := (child.authored.nodes v).params
                    , threshold := (child.authored.nodes v).threshold, leak := (child.authored.nodes v).leak }
          , origin := { instanceId := instId, sourceNodeId := v.val + 1 } }
      let instEdges : List StagedChannel :=
        child.authored.edges.map fun e =>
          { desc := { fromNodeId := firstNodeId + e.fromNode.val
                    , exitKind   := e.exit
                    , toNodeId   := firstNodeId + e.toNode.val
                    , weight     := e.weight
                    , bandwidth  := e.bandwidth }
          , instanceId := instId }
      let rec_ : GraphInstanceRecord :=
        { id := instId, firstNodeId := firstNodeId, nodeCount := child.nV, graph := child.toAny }
      .ok ({ gb with
             nodes := gb.nodes ++ instNodes
           , edges := gb.edges ++ instEdges
           , instances := gb.instances ++ [rec_] }, instId)
    else .error .notFound

theorem graphBuilderAddInstance_sameLexicon_eq {nM nC : Nat}
    (gb : GraphBuilderState nM nC) (child : GraphAsset nM nC)
    (hctx : gb.contextId = child.contextId) :
    graphBuilderAddInstance gb child some some = .ok (stageSameLexiconInstance gb child) := by
  unfold graphBuilderAddInstance stageSameLexiconInstance
  have hall : (List.finRange child.nV).all (fun v =>
      (some (child.authored.nodes v).measure).isSome &&
      match (child.authored.nodes v).conceptId with
      | none => true
      | some c => (some c).isSome) = true := by
    apply List.all_eq_true.mpr; intro v _; cases (child.authored.nodes v).conceptId <;> rfl
  simp only [hctx, ne_eq, not_true_eq_false, ↓reduceIte, hall, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq, and_true]
  congr 1
  congr 1
  apply List.map_congr_left
  intro v _
  congr 1
  simp only [Option.get_some]
  cases hc : (child.authored.nodes v).conceptId <;>
    (cases hnd : child.authored.nodes v; simp_all)

/-- Models `GraphBuilder.GetInstanceNode`:
    - Rejects sentinel `0` `instId` or `childNodeId` with `.invalidArgument`;
    - Rejects out-of-bounds `instId` or `childNodeId > rec.nodeCount` with `.notFound`;
    - Returns the unified 1-based `nodeId = rec.firstNodeId + (childNodeId - 1)`. -/
def graphBuilderGetInstanceNode {nM nC : Nat} (gb : GraphBuilderState nM nC)
    (instId childNodeId : Nat) : Except ApiStatus Nat :=
  if instId = 0 ∨ childNodeId = 0 then
    .error .invalidArgument
  else if hi : instId - 1 < gb.instances.length then
    let rec_ := gb.instances[instId - 1]
    if childNodeId ≤ rec_.nodeCount then
      .ok (rec_.firstNodeId + (childNodeId - 1))
    else
      .error .notFound
  else
    .error .notFound

/-- Models unified `GraphBuilder.AddChannel`:
    - Accepts unified `RawChannelDesc` over direct nodes and instantiated nodes alike;
    - Rejects sentinel `0` node IDs, invalid `weight ∉ [0, 1]`, or negative `bandwidth < 0`
      (`!validAuthoringBandwidth`) with `.invalidArgument`;
    - Rejects out-of-bounds 1-based `fromNodeId` / `toNodeId` with `.notFound`;
    - Delegates `exitKind` compatibility to shared Tier 1 `validChannelExit` (`.invalidArgument`);
    - Normalizes `bandwidth = 0` to `.infinite` via `normalizeAuthoringBandwidth` and sets direct
      channel provenance `instanceId = 0`. -/
def graphBuilderAddChannel {nM nC : Nat} (gb : GraphBuilderState nM nC) (ch : RawChannelDesc) :
    Except ApiStatus (GraphBuilderState nM nC) :=
  if hsent : ch.fromNodeId = 0 ∨ ch.toNodeId = 0 ∨
             !validChannelWeight ch.weight ∨ !validAuthoringBandwidth ch.bandwidth then
    .error .invalidArgument
  else if hoob : ch.fromNodeId > gb.nodes.length ∨ ch.toNodeId > gb.nodes.length then
    .error .notFound
  else
    let srcNd := gb.nodes[ch.fromNodeId - 1]'(by omega)
    if !validChannelExit srcNd.def_.conceptId.isSome ch.exitKind then .error .invalidArgument
    else
      let staged : StagedChannel :=
        { desc := { ch with bandwidth := normalizeAuthoringBandwidth ch.bandwidth }
        , instanceId := 0 }
      .ok { gb with edges := gb.edges ++ [staged] }

/-- Sparse-ID surface node descriptor mirroring C11 `OgmrNodeDesc` (`0` = none; non-zero IDs are
    resolved against the target Lexicon via `lookupM` / `lookupC`). -/
structure SparseNodeDesc where
  measureId : Nat := 0
  conceptId : Nat := 0
  params    : List Rat := []
  threshold : Rat := 0
  leak      : Rat := 0
  deriving DecidableEq, Repr

/-- Default 1-based dense lookup mapping `1..n` to `Fin n` and `0` or `> n` to `none`. -/
def defaultFinLookup (n id : Nat) : Option (Fin n) :=
  if h : 1 ≤ id ∧ id ≤ n then some ⟨id - 1, by omega⟩ else none

/-- Models `GraphBuilder.AddNode` with full structured `ValidationError` diagnostics:
    - Populates `.invalidParamCount` on parameter arity mismatch;
    - Populates `.unresolvedConcept` (`.notFound`) on missing non-zero `conceptId`;
    - Populates `.unresolvedMeasure` (`.invalidArgument` when omitted and not uniquely implied,
      or `.notFound` when non-zero and unregistered in target Lexicon);
    - Populates `.unallowedMeasure` (`.invalidArgument`) when `measureId` is rejected by
      `ConceptDef.allowedMeasures`. -/
def graphBuilderAddNodeWithDiag {nM nC : Nat} (gb : GraphBuilderState nM nC)
    (desc : SparseNodeDesc)
    (lookupM : Nat → Option (Fin nM) := defaultFinLookup nM)
    (lookupC : Nat → Option (Fin nC) := defaultFinLookup nC) :
    Except (ApiStatus × ValidationError) (GraphBuilderState nM nC × Nat) :=
  let candNodeId := gb.nodes.length + 1
  if !validNodeBasic desc.threshold desc.leak then
    .error (.invalidArgument, {})
  else if desc.conceptId = 0 then
    if !desc.params.isEmpty then
      .error (.invalidArgument,
        { code := .invalidParamCount
        , nodeId := candNodeId
        , conceptId := 0
        , value := (desc.params.length : Rat) })
    else if desc.measureId = 0 then
      .error (.invalidArgument,
        { code := .unresolvedMeasure
        , nodeId := candNodeId })
    else match lookupM desc.measureId with
      | none =>
        .error (.notFound,
          { code := .unresolvedMeasure
          , nodeId := candNodeId
          , measureId := desc.measureId })
      | some m =>
        let nd : NodeDef nM nC :=
          { measure := m, conceptId := none, params := []
          , threshold := desc.threshold, leak := desc.leak }
        .ok ({ gb with nodes := gb.nodes ++ [{ def_ := nd, origin := {} }] }, candNodeId)
  else
    match lookupC desc.conceptId with
    | none =>
      .error (.notFound,
        { code := .unresolvedConcept
        , nodeId := candNodeId
        , conceptId := desc.conceptId })
    | some c =>
      let cdef := gb.clex.lexicon.concepts c
      if desc.params.length ≠ cdef.params.length then
        .error (.invalidArgument,
          { code := .invalidParamCount
          , nodeId := candNodeId
          , conceptId := desc.conceptId
          , value := (desc.params.length : Rat) })
      else if desc.measureId = 0 then
        match cdef.uniqueMeasure with
        | none =>
          .error (.invalidArgument,
            { code := .unresolvedMeasure
            , nodeId := candNodeId
            , conceptId := desc.conceptId })
        | some m =>
          let nd : NodeDef nM nC :=
            { measure := m, conceptId := some c, params := desc.params
            , threshold := desc.threshold, leak := desc.leak }
          .ok ({ gb with nodes := gb.nodes ++ [{ def_ := nd, origin := {} }] }, candNodeId)
      else match lookupM desc.measureId with
        | none =>
          .error (.notFound,
            { code := .unresolvedMeasure
            , nodeId := candNodeId
            , measureId := desc.measureId
            , conceptId := desc.conceptId })
        | some m =>
          if !cdef.acceptsMeasure m then
            .error (.invalidArgument,
              { code := .unallowedMeasure
              , nodeId := candNodeId
              , measureId := desc.measureId
              , conceptId := desc.conceptId })
          else
            let nd : NodeDef nM nC :=
              { measure := m, conceptId := some c, params := desc.params
              , threshold := desc.threshold, leak := desc.leak }
            .ok ({ gb with nodes := gb.nodes ++ [{ def_ := nd, origin := {} }] }, candNodeId)

private def checkInstanceSymbolsWithDiag {nM1 nC1 nM2 nC2 : Nat}
    (baseNodeCount candInstId : Nat)
    (child : GraphAsset nM1 nC1)
    (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2))
    (childMIds : Fin nM1 → Nat) (childCIds : Fin nC1 → Nat) :
    List (Fin child.nV) → Except ValidationError Unit
  | [] => .ok ()
  | v :: rest =>
    let nd := child.authored.nodes v
    let candNodeId := baseNodeCount + v.val + 1
    let rawM := childMIds nd.measure
    let rawC := (nd.conceptId.map childCIds).getD 0
    if (embedM nd.measure).isNone then
      .error { code := .unresolvedMeasure
             , instanceId := candInstId
             , nodeId := candNodeId
             , measureId := rawM
             , conceptId := rawC }
    else
      match nd.conceptId with
      | some c =>
        if (embedC c).isNone then
          .error { code := .unresolvedConcept
                 , instanceId := candInstId
                 , nodeId := candNodeId
                 , measureId := rawM
                 , conceptId := rawC }
        else checkInstanceSymbolsWithDiag baseNodeCount candInstId child embedM embedC childMIds childCIds rest
      | none => checkInstanceSymbolsWithDiag baseNodeCount candInstId child embedM embedC childMIds childCIds rest

private theorem checkInstanceSymbolsWithDiag_ok_iff {nM1 nC1 nM2 nC2 : Nat}
    (baseNodeCount candInstId : Nat) (child : GraphAsset nM1 nC1)
    (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2))
    (childMIds : Fin nM1 → Nat) (childCIds : Fin nC1 → Nat)
    (vs : List (Fin child.nV)) :
    checkInstanceSymbolsWithDiag baseNodeCount candInstId child embedM embedC childMIds childCIds vs = .ok () ↔
    vs.all (fun v =>
      (embedM (child.authored.nodes v).measure).isSome &&
      match (child.authored.nodes v).conceptId with
      | none => true
      | some c => (embedC c).isSome) = true := by
  induction vs with
  | nil => simp [checkInstanceSymbolsWithDiag]
  | cons v rest ih =>
    unfold checkInstanceSymbolsWithDiag
    simp only [List.all_cons, Bool.and_eq_true]
    cases hm : embedM (child.authored.nodes v).measure with
    | none => simp
    | some m2 =>
      simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, true_and]
      cases hc : (child.authored.nodes v).conceptId with
      | none =>
        simp only [true_and]; exact ih
      | some c =>
        cases hec : embedC c with
        | none => simp [hec]
        | some c2 =>
          simp only [hec, Option.isNone_some, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, true_and]
          exact ih

/-- Models `GraphBuilder.AddInstance` with full structured `ValidationError` diagnostics:
    - Rejects cross-Context child graphs with `(.invalidArgument, {})`;
    - On the first child node referencing an unregistered measure, returns `(.notFound, err)`
      with `err.code = .unresolvedMeasure`, candidate `instanceId`, unified `nodeId`, and `measureId`;
    - On the first child node referencing an unregistered concept, returns `(.notFound, err)`
      with `err.code = .unresolvedConcept`, candidate `instanceId`, unified `nodeId`, and `conceptId`;
    - On success, produces the identical `(GraphBuilderState, instId)` as `graphBuilderAddInstance`. -/
def graphBuilderAddInstanceWithDiag {nM1 nC1 nM2 nC2 : Nat}
    (gb : GraphBuilderState nM2 nC2)
    (child : GraphAsset nM1 nC1)
    (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2))
    (childMIds : Fin nM1 → Nat := fun i => i.val + 1)
    (childCIds : Fin nC1 → Nat := fun j => j.val + 1) :
    Except (ApiStatus × ValidationError) (GraphBuilderState nM2 nC2 × Nat) :=
  if gb.contextId ≠ child.contextId then
    .error (.invalidArgument, {})
  else
    let candInstId := gb.instances.length + 1
    match checkInstanceSymbolsWithDiag gb.nodes.length candInstId child embedM embedC childMIds childCIds (List.finRange child.nV) with
    | .error err => .error (.notFound, err)
    | .ok () =>
      match graphBuilderAddInstance gb child embedM embedC with
      | .ok res => .ok res
      | .error st => .error (st, {})

theorem graphBuilderAddInstanceWithDiag_ok_iff {nM1 nC1 nM2 nC2 : Nat}
    (gb : GraphBuilderState nM2 nC2) (child : GraphAsset nM1 nC1)
    (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2))
    (childMIds : Fin nM1 → Nat) (childCIds : Fin nC1 → Nat)
    (res : GraphBuilderState nM2 nC2 × Nat) :
    graphBuilderAddInstanceWithDiag gb child embedM embedC childMIds childCIds = .ok res ↔
    graphBuilderAddInstance gb child embedM embedC = .ok res := by
  unfold graphBuilderAddInstanceWithDiag
  by_cases hctx : gb.contextId ≠ child.contextId
  · simp [hctx, graphBuilderAddInstance]
  · simp only [hctx, ↓reduceIte]
    cases hchk : checkInstanceSymbolsWithDiag gb.nodes.length (gb.instances.length + 1) child embedM embedC childMIds childCIds (List.finRange child.nV) with
    | error err =>
      simp only [reduceCtorEq, false_iff]
      intro hok
      unfold graphBuilderAddInstance at hok
      simp only [hctx, ↓reduceIte] at hok
      split at hok
      · rename_i hall
        have hok2 := (checkInstanceSymbolsWithDiag_ok_iff gb.nodes.length (gb.instances.length + 1) child embedM embedC childMIds childCIds (List.finRange child.nV)).mpr hall
        rw [hok2] at hchk; cases hchk
      · cases hok
    | ok u =>
      cases u
      cases hadd : graphBuilderAddInstance gb child embedM embedC <;> simp

/-- Models unified `GraphBuilder.AddChannel` with structured `ValidationError` diagnostics:
    populates `.invalidExitKind` with offending unified `nodeId`, owning `instanceId`, and
    `exitKind` whenever `validChannelExit` rejects the channel's exit kind. -/
def graphBuilderAddChannelWithDiag {nM nC : Nat} (gb : GraphBuilderState nM nC) (ch : RawChannelDesc) :
    Except (ApiStatus × ValidationError) (GraphBuilderState nM nC) :=
  if hsent : ch.fromNodeId = 0 ∨ ch.toNodeId = 0 ∨
             !validChannelWeight ch.weight ∨ !validAuthoringBandwidth ch.bandwidth then
    .error (.invalidArgument, {})
  else if hoob : ch.fromNodeId > gb.nodes.length ∨ ch.toNodeId > gb.nodes.length then
    .error (.notFound, {})
  else
    let srcNd := gb.nodes[ch.fromNodeId - 1]'(by omega)
    if !validChannelExit srcNd.def_.conceptId.isSome ch.exitKind then
      .error (.invalidArgument,
        { code := .invalidExitKind
        , instanceId := srcNd.origin.instanceId
        , nodeId := ch.fromNodeId
        , exitKind := ch.exitKind })
    else
      let staged : StagedChannel :=
        { desc := { ch with bandwidth := normalizeAuthoringBandwidth ch.bandwidth }
        , instanceId := 0 }
      .ok { gb with edges := gb.edges ++ [staged] }

theorem graphBuilderAddChannelWithDiag_ok_iff {nM nC : Nat} (gb gb' : GraphBuilderState nM nC)
    (ch : RawChannelDesc) :
    graphBuilderAddChannelWithDiag gb ch = .ok gb' ↔ graphBuilderAddChannel gb ch = .ok gb' := by
  unfold graphBuilderAddChannelWithDiag graphBuilderAddChannel
  split
  · simp
  · split
    · simp
    · dsimp only
      split <;> simp

/-- Outgoing `(node, exit)` group specification pairing its predicate with node/exit provenance. -/
structure ExitGroupSpec (nV : Nat) where
  node : Fin nV
  exit : Option ExitKind
  pred : EdgeDef nV → Bool

/-- Canonical pairwise-disjoint outgoing `(node, exit)` group specs whose `.pred` list equals
    `groupPreds g`. -/
def groupSpecs {nM nC nV : Nat} (g : FlowGraph nM nC nV) : List (ExitGroupSpec nV) :=
  (List.finRange nV).flatMap fun v =>
    if isWorldActionNode g v then
      [ { node := v, exit := some .flow,   pred := fun e => decide (e.fromNode = v ∧ e.exit = some .flow) }
      , { node := v, exit := some .match_, pred := fun e => decide (e.fromNode = v ∧ e.exit = some .match_) }
      , { node := v, exit := some .rest,   pred := fun e => decide (e.fromNode = v ∧ e.exit = some .rest) } ]
    else
      [ { node := v, exit := none, pred := fun e => decide (e.fromNode = v) } ]

private theorem groupSpecs_map_pred {nM nC nV : Nat} (g : FlowGraph nM nC nV) :
    (groupSpecs g).map (·.pred) = groupPreds g := by
  unfold groupSpecs groupPreds
  rw [List.map_flatMap]
  congr 1; funext v
  cases isWorldActionNode g v <;> rfl

/-- Projects all outgoing `(node, exit)` groups while reporting structured `.exitWeightOverflow`
    diagnostics carrying offending unified 1-based `nodeId`, owning `instanceId`, `exitKind`,
    and exact overflowing weight sum `value`. -/
def snapGroupsWithDiag {nV : Nat} (origins : Fin nV → NodeProvenance) :
    List (ExitGroupSpec nV) → List (EdgeDef nV) → Except ValidationError (List (EdgeDef nV))
  | [], es => .ok es
  | spec :: rest, es =>
    let posWs := (es.filter (fun e => spec.pred e && decide (0 < e.weight))).map (·.weight)
    match snapExitWeightsDown posWs with
    | .error errCode =>
      .error { code := errCode
             , instanceId := (origins spec.node).instanceId
             , nodeId := spec.node.val + 1
             , exitKind := spec.exit
             , value := sumRatList posWs }
    | .ok ws' =>
      snapGroupsWithDiag origins rest (replacePosGroupWeights spec.pred es ws')

private theorem snapGroupsWithDiag_ok_iff {nV : Nat} (origins : Fin nV → NodeProvenance) :
    ∀ (specs : List (ExitGroupSpec nV)) (es es' : List (EdgeDef nV)),
      snapGroupsWithDiag origins specs es = .ok es' ↔
      snapGroups (specs.map (·.pred)) es = .ok es'
  | [], es, es' => by simp [snapGroupsWithDiag, snapGroups]
  | spec :: rest, es, es' => by
    unfold snapGroupsWithDiag
    simp only [List.map_cons, snapGroups, snapOneGroup]
    cases hs : snapExitWeightsDown ((es.filter (fun e => spec.pred e && decide (0 < e.weight))).map (·.weight)) with
    | error errCode => simp
    | ok ws' => exact snapGroupsWithDiag_ok_iff origins rest _ es'

private theorem snapGroupsWithDiag_err_spec {nV : Nat} (origins : Fin nV → NodeProvenance) :
    ∀ (specs : List (ExitGroupSpec nV)) (es : List (EdgeDef nV)) (err : ValidationError),
      snapGroupsWithDiag origins specs es = .error err →
      err.code = .exitWeightOverflow ∧
      ∃ spec ∈ specs,
        err.nodeId = spec.node.val + 1 ∧
        err.instanceId = (origins spec.node).instanceId ∧
        err.exitKind = spec.exit
  | [], _, _, h => by cases h
  | spec :: rest, es, err, h => by
    unfold snapGroupsWithDiag at h
    cases hs : snapExitWeightsDown ((es.filter (fun e => spec.pred e && decide (0 < e.weight))).map (·.weight)) with
    | error errCode =>
      simp only [hs, Except.error.injEq] at h
      subst h
      exact ⟨snapExitWeightsDown_err_eq _ _ hs, spec, List.Mem.head _, rfl, rfl, rfl⟩
    | ok ws' =>
      simp only [hs] at h
      rcases snapGroupsWithDiag_err_spec origins rest _ err h with ⟨hcode, s, hsMem, hn, hi, hx⟩
      exact ⟨hcode, s, List.Mem.tail _ hsMem, hn, hi, hx⟩

/-- Applies Tier 2 binary64 1-ULP downward weight projection across every outgoing `(node, exit)`
    group with full structured `.exitWeightOverflow` provenance reporting. -/
def snapFlowGraphExitWeightsWithDiag {nM nC nV : Nat} (g : FlowGraph nM nC nV)
    (origins : Fin nV → NodeProvenance) :
    Except ValidationError (FlowGraph nM nC nV) :=
  match g.edges.find? (fun e => decide (1 < e.weight)) with
  | some e =>
    .error { code := .exitWeightOverflow
           , instanceId := (origins e.fromNode).instanceId
           , nodeId := e.fromNode.val + 1
           , exitKind := e.exit
           , value := e.weight }
  | none =>
    match snapGroupsWithDiag origins (groupSpecs g) g.edges with
    | .error err => .error err
    | .ok es' => .ok { nodes := g.nodes, edges := es' }

theorem snapFlowGraphExitWeightsWithDiag_ok_iff {nM nC nV : Nat} (g g' : FlowGraph nM nC nV)
    (origins : Fin nV → NodeProvenance) :
    snapFlowGraphExitWeightsWithDiag g origins = .ok g' ↔
    snapFlowGraphExitWeights g = .ok g' := by
  unfold snapFlowGraphExitWeightsWithDiag snapFlowGraphExitWeights
  cases hf : g.edges.find? (fun e => decide (1 < e.weight)) with
  | some e =>
    have hdec : decide (1 < e.weight) = true :=
      List.find?_some (p := fun e : EdgeDef nV => decide (1 < e.weight)) hf
    have hany : g.edges.any (fun e => decide (1 < e.weight)) = true :=
      List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some hf, hdec⟩
    simp [hany]
  | none =>
    have hany : g.edges.any (fun e => decide (1 < e.weight)) = false := by
      cases h : g.edges.any (fun e => decide (1 < e.weight)) with
      | false => rfl
      | true =>
        rcases List.any_eq_true.mp h with ⟨e, he, hp⟩
        exact False.elim (List.find?_eq_none.mp hf e he hp)
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    cases hd : snapGroupsWithDiag origins (groupSpecs g) g.edges with
    | error err =>
      simp only [reduceCtorEq, false_iff]
      intro hok
      cases hs : snapGroups (groupPreds g) g.edges with
      | error _ => rw [hs] at hok; cases hok
      | ok es' =>
        rw [← groupSpecs_map_pred g] at hs
        have hd' := (snapGroupsWithDiag_ok_iff origins (groupSpecs g) g.edges es').mpr hs
        rw [hd'] at hd; cases hd
    | ok es' =>
      have hs := (snapGroupsWithDiag_ok_iff origins (groupSpecs g) g.edges es').mp hd
      rw [groupSpecs_map_pred g] at hs
      rw [hs]; simp

theorem snapFlowGraphExitWeightsWithDiag_err_spec {nM nC nV : Nat} (g : FlowGraph nM nC nV)
    (origins : Fin nV → NodeProvenance) (err : ValidationError)
    (herr : snapFlowGraphExitWeightsWithDiag g origins = .error err) :
    err.code = .exitWeightOverflow ∧
    ∃ v : Fin nV, err.nodeId = v.val + 1 ∧ err.instanceId = (origins v).instanceId := by
  unfold snapFlowGraphExitWeightsWithDiag at herr
  cases hf : g.edges.find? (fun e => decide (1 < e.weight)) with
  | some e =>
    simp only [hf, Except.error.injEq] at herr; subst herr
    exact ⟨rfl, e.fromNode, rfl, rfl⟩
  | none =>
    simp only [hf] at herr
    cases hd : snapGroupsWithDiag origins (groupSpecs g) g.edges with
    | ok _ => simp [hd] at herr
    | error err0 =>
      simp only [hd, Except.error.injEq] at herr; subst herr
      rcases snapGroupsWithDiag_err_spec origins (groupSpecs g) g.edges err0 hd with ⟨hcode, spec, _, hn, hi, _⟩
      exact ⟨hcode, spec.node, hn, hi⟩

private def checkRule4UsersWithDiag {nV : Nat}
    (zeroEdges : List (Fin nV × Fin nV × Rat))
    (reach : Fin nV → Fin nV → Bool)
    (origins : Fin nV → NodeProvenance) :
    List (Fin nV) → Except ValidationError Unit
  | [] => .ok ()
  | u :: rest =>
    if !reach u u then checkRule4UsersWithDiag zeroEdges reach origins rest
    else
      let sccNodes := (List.finRange nV).filter (fun x => reach u x && reach x u)
      match sccNodes.find? (fun x => decide (1 < rule4SccSum zeroEdges reach u x)) with
      | some x =>
        .error { code := .zeroLatencyCycle
               , instanceId := (origins x).instanceId
               , nodeId := x.val + 1
               , value := rule4SccSum zeroEdges reach u x }
      | none =>
        if sccNodes.any (fun x => decide (rule4SccSum zeroEdges reach u x < 1)) then
          checkRule4UsersWithDiag zeroEdges reach origins rest
        else
          .error { code := .zeroLatencyCycle
                 , instanceId := (origins u).instanceId
                 , nodeId := u.val + 1
                 , value := 1 }

/-- Validates Rule 4 contractive zero-latency cycles while reporting structured
    `.zeroLatencyCycle` diagnostics carrying offending unified 1-based `nodeId`, owning
    `instanceId`, and offending SCC row sum `value ≥ 1`. -/
def validateRule4ZeroLatencyCyclesWithDiag {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) (origins : Fin nV → NodeProvenance) :
    Except ValidationError Unit :=
  let zeroEdges := rule4ZeroEdges clex g
  let reach := rule4Reach zeroEdges
  checkRule4UsersWithDiag zeroEdges reach origins (List.finRange nV)

private theorem sccSums_eq_map_filter {nV : Nat}
    (zeroEdges : List (Fin nV × Fin nV × Rat)) (reach : Fin nV → Fin nV → Bool) (u : Fin nV)
    (xs : List (Fin nV)) :
    xs.filterMap (fun x => if !(reach u x && reach x u) then none else some (rule4SccSum zeroEdges reach u x)) =
    (xs.filter (fun x => reach u x && reach x u)).map (rule4SccSum zeroEdges reach u) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases h : (reach u x && reach x u) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact ih
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      rw [ih]

private theorem checkRule4UsersWithDiag_ok_iff {nV : Nat}
    (zeroEdges : List (Fin nV × Fin nV × Rat)) (reach : Fin nV → Fin nV → Bool)
    (origins : Fin nV → NodeProvenance) (us : List (Fin nV)) :
    checkRule4UsersWithDiag zeroEdges reach origins us = .ok () ↔
    us.all (fun u =>
      if !reach u u then true
      else
        let sccSums : List Rat := (List.finRange nV).filterMap (fun x =>
          if !(reach u x && reach x u) then none
          else some (rule4SccSum zeroEdges reach u x))
        sccSums.all (fun s => decide (s ≤ 1)) && sccSums.any (fun s => decide (s < 1))) = true := by
  induction us with
  | nil => simp [checkRule4UsersWithDiag]
  | cons u rest ih =>
    unfold checkRule4UsersWithDiag
    simp only [List.all_cons, Bool.and_eq_true]
    cases hrr : reach u u with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, true_and]
      exact ih
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let sccNodes := (List.finRange nV).filter (fun x => reach u x && reach x u)
      have hfm := sccSums_eq_map_filter zeroEdges reach u (List.finRange nV)
      have hallLe : (sccNodes.find? (fun x => decide (1 < rule4SccSum zeroEdges reach u x)) = none) ↔
          (sccNodes.map (rule4SccSum zeroEdges reach u)).all (fun s => decide (s ≤ 1)) = true := by
        rw [List.find?_eq_none, List.all_eq_true]
        constructor
        · intro hnone s hs
          rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
          have hnot : ¬ ((1 : Rat) < rule4SccSum zeroEdges reach u x) := fun hgt =>
            hnone x hx (decide_eq_true hgt)
          exact decide_eq_true (Rat.not_lt.mp hnot)
        · intro hall x hx hdec
          have hle : rule4SccSum zeroEdges reach u x ≤ 1 :=
            of_decide_eq_true (hall _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
          exact Rat.lt_irrefl (rat_lt_of_lt_of_le (of_decide_eq_true hdec) hle)
      have hanyLt : sccNodes.any (fun x => decide (rule4SccSum zeroEdges reach u x < 1)) =
          (sccNodes.map (rule4SccSum zeroEdges reach u)).any (fun s => decide (s < 1)) := by
        simp [List.any_map]; rfl
      rw [hfm]
      cases hf : sccNodes.find? (fun x => decide (1 < rule4SccSum zeroEdges reach u x)) with
      | some x =>
        have hfalse : (sccNodes.map (rule4SccSum zeroEdges reach u)).all (fun s => decide (s ≤ 1)) = false := by
          cases h : (sccNodes.map (rule4SccSum zeroEdges reach u)).all (fun s => decide (s ≤ 1)) with
          | false => rfl
          | true =>
            have hnone := hallLe.mpr h
            rw [hnone] at hf; cases hf
        simp [sccNodes, hfalse]
      | none =>
        have htrue := hallLe.mp hf
        simp only [sccNodes] at htrue hanyLt ⊢
        rw [htrue, Bool.true_and, ← hanyLt]
        cases hany : sccNodes.any (fun x => decide (rule4SccSum zeroEdges reach u x < 1)) with
        | false => simp
        | true =>
          simp only [sccNodes] at hany
          simp only [↓reduceIte, true_and]
          exact ih

theorem validateRule4ZeroLatencyCyclesWithDiag_ok_iff {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) (origins : Fin nV → NodeProvenance) :
    validateRule4ZeroLatencyCyclesWithDiag clex g origins = .ok () ↔
    validateRule4ZeroLatencyCycles clex g = true :=
  checkRule4UsersWithDiag_ok_iff _ _ origins (List.finRange nV)

private theorem checkRule4UsersWithDiag_err_spec {nV : Nat}
    (zeroEdges : List (Fin nV × Fin nV × Rat)) (reach : Fin nV → Fin nV → Bool)
    (origins : Fin nV → NodeProvenance) (us : List (Fin nV)) (err : ValidationError)
    (herr : checkRule4UsersWithDiag zeroEdges reach origins us = .error err) :
    err.code = .zeroLatencyCycle ∧
    (1 : Rat) ≤ err.value ∧
    ∃ v : Fin nV, err.nodeId = v.val + 1 ∧ err.instanceId = (origins v).instanceId := by
  induction us with
  | nil => cases herr
  | cons u rest ih =>
    unfold checkRule4UsersWithDiag at herr
    split at herr
    · exact ih herr
    · cases hf : ((List.finRange nV).filter (fun x => reach u x && reach x u)).find?
          (fun x => decide (1 < rule4SccSum zeroEdges reach u x)) with
      | some x =>
        simp only [hf, Except.error.injEq] at herr; subst herr
        have hdec : decide (1 < rule4SccSum zeroEdges reach u x) = true :=
          List.find?_some (p := fun x => decide (1 < rule4SccSum zeroEdges reach u x)) hf
        have hgt : (1 : Rat) < rule4SccSum zeroEdges reach u x := of_decide_eq_true hdec
        exact ⟨rfl, Rat.le_of_lt hgt, x, rfl, rfl⟩
      | none =>
        simp only [hf] at herr
        split at herr
        · exact ih herr
        · injection herr with heq; subst heq
          exact ⟨rfl, Rat.le_refl, u, rfl, rfl⟩

theorem validateRule4ZeroLatencyCyclesWithDiag_err_spec {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) (origins : Fin nV → NodeProvenance)
    (err : ValidationError)
    (herr : validateRule4ZeroLatencyCyclesWithDiag clex g origins = .error err) :
    err.code = .zeroLatencyCycle ∧
    (1 : Rat) ≤ err.value ∧
    ∃ v : Fin nV, err.nodeId = v.val + 1 ∧ err.instanceId = (origins v).instanceId :=
  checkRule4UsersWithDiag_err_spec _ _ origins (List.finRange nV) err herr

def checkNodesWithDiag {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) (origins : Fin nV → NodeProvenance)
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat) :
    List (Fin nV) → Except (ApiStatus × ValidationError) Unit
  | [] => .ok ()
  | v :: rest =>
    let nd := g.nodes v
    let orig := origins v
    if !validNodeBasic nd.threshold nd.leak then
      .error (.invalidArgument, {})
    else
      match nd.conceptId with
      | none =>
        if !nd.params.isEmpty then
          .error (.validationFailed,
            { code := .invalidParamCount
            , instanceId := orig.instanceId
            , nodeId := v.val + 1
            , conceptId := 0
            , value := (nd.params.length : Rat) })
        else checkNodesWithDiag clex g origins mIds cIds rest
      | some c =>
        let cdef := clex.lexicon.concepts c
        if !cdef.acceptsMeasure nd.measure then
          .error (.validationFailed,
            { code := .unallowedMeasure
            , instanceId := orig.instanceId
            , nodeId := v.val + 1
            , measureId := mIds nd.measure
            , conceptId := cIds c })
        else if nd.params.length ≠ cdef.params.length then
          .error (.validationFailed,
            { code := .invalidParamCount
            , instanceId := orig.instanceId
            , nodeId := v.val + 1
            , conceptId := cIds c
            , value := (nd.params.length : Rat) })
        else checkNodesWithDiag clex g origins mIds cIds rest

private theorem checkNodesWithDiag_ok_iff {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) (origins : Fin nV → NodeProvenance)
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat) (vs : List (Fin nV)) :
    checkNodesWithDiag clex g origins mIds cIds vs = .ok () ↔
    vs.all (fun v =>
      let nd := g.nodes v
      validNodeBasic nd.threshold nd.leak &&
      match nd.conceptId with
      | some c =>
        let cdef := clex.lexicon.concepts c
        cdef.acceptsMeasure nd.measure && decide (nd.params.length = cdef.params.length)
      | none => decide nd.params.isEmpty) = true := by
  induction vs with
  | nil => simp [checkNodesWithDiag]
  | cons v rest ih =>
    unfold checkNodesWithDiag
    simp only [List.all_cons, Bool.and_eq_true]
    cases hvb : validNodeBasic (g.nodes v).threshold (g.nodes v).leak with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      cases hc : (g.nodes v).conceptId with
      | none =>
        cases he : (g.nodes v).params.isEmpty with
        | false => simp
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_true, true_and]
          exact ih
      | some c =>
        cases ha : (clex.lexicon.concepts c).acceptsMeasure (g.nodes v).measure with
        | false => simp [ha]
        | true =>
          simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          by_cases hlen : (g.nodes v).params.length = (clex.lexicon.concepts c).params.length
          · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, decide_true, true_and]
            exact ih
          · simp [hlen]

private theorem checkNodesWithDiag_no_none_on_validationFailed {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) (origins : Fin nV → NodeProvenance)
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat) (vs : List (Fin nV)) (err : ValidationError)
    (hfail : checkNodesWithDiag clex g origins mIds cIds vs = .error (.validationFailed, err)) :
    err.code ≠ .none := by
  induction vs with
  | nil => cases hfail
  | cons v rest ih =>
    unfold checkNodesWithDiag at hfail
    dsimp only at hfail
    split at hfail
    · cases hfail
    · cases hc : (g.nodes v).conceptId with
      | none =>
        simp only [hc] at hfail
        split at hfail
        · injection hfail with hp; injection hp with _ he; rw [← he]; dsimp only; decide
        · exact ih hfail
      | some c =>
        simp only [hc] at hfail
        split at hfail
        · injection hfail with hp; injection hp with _ he; rw [← he]; dsimp only; decide
        · split at hfail
          · injection hfail with hp; injection hp with _ he; rw [← he]; dsimp only; decide
          · exact ih hfail

def checkEdgesWithDiag {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) (origins : Fin nV → NodeProvenance)
    (mIds : Fin nM → Nat) :
    List (EdgeDef nV) → Except (ApiStatus × ValidationError) Unit
  | [] => .ok ()
  | e :: rest =>
    let orig := origins e.fromNode
    if !validInternalBandwidth e.bandwidth || decide (e.weight < 0) then
      .error (.invalidArgument, {})
    else if decide (1 < e.weight) then
      .error (.validationFailed,
        { code := .exitWeightOverflow
        , instanceId := orig.instanceId
        , nodeId := e.fromNode.val + 1
        , exitKind := e.exit
        , value := e.weight })
    else if !validChannelExit (isWorldActionNode g e.fromNode) e.exit then
      .error (.validationFailed,
        { code := .invalidExitKind
        , instanceId := orig.instanceId
        , nodeId := e.fromNode.val + 1
        , exitKind := e.exit })
    else if (clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure).isNone then
      .error (.validationFailed,
        { code := .unreachableConversion
        , instanceId := orig.instanceId
        , nodeId := e.fromNode.val + 1
        , exitKind := e.exit
        , measureId := mIds (g.nodes e.fromNode).measure
        , toMeasureId := mIds (g.nodes e.toNode).measure })
    else checkEdgesWithDiag clex g origins mIds rest

private theorem checkEdgesWithDiag_ok_iff {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) (origins : Fin nV → NodeProvenance)
    (mIds : Fin nM → Nat) (es : List (EdgeDef nV)) :
    checkEdgesWithDiag clex g origins mIds es = .ok () ↔
    es.all (fun e =>
      validInternalBandwidth e.bandwidth &&
      validChannelWeight e.weight &&
      validChannelExit (isWorldActionNode g e.fromNode) e.exit &&
      (clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure).isSome) = true := by
  induction es with
  | nil => simp [checkEdgesWithDiag]
  | cons e rest ih =>
    unfold checkEdgesWithDiag
    simp only [List.all_cons, Bool.and_eq_true, validChannelWeight, decide_eq_true_eq]
    cases hbw : validInternalBandwidth e.bandwidth with
    | false => simp
    | true =>
      by_cases hneg : e.weight < 0
      · have hnot0 : ¬ ((0 : Rat) ≤ e.weight) := Rat.not_le.mpr hneg
        simp [hneg, hnot0]
      · have hge0 : (0 : Rat) ≤ e.weight := Rat.not_lt.mp hneg
        by_cases hgt1 : 1 < e.weight
        · have hnot1 : ¬ (e.weight ≤ 1) := Rat.not_le.mpr hgt1
          simp [hneg, hgt1, hnot1]
        · have hle1 : e.weight ≤ 1 := Rat.not_lt.mp hgt1
          simp only [Bool.not_true, decide_eq_false hneg, Bool.or_self, Bool.false_eq_true,
                     ↓reduceIte, hgt1, hge0, hle1, true_and]
          cases hex : validChannelExit (isWorldActionNode g e.fromNode) e.exit with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
            cases hrt : clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure with
            | none => simp
            | some rt =>
              simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, true_and]
              simpa only [validChannelWeight] using ih

private theorem checkEdgesWithDiag_no_none_on_validationFailed {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV) (origins : Fin nV → NodeProvenance)
    (mIds : Fin nM → Nat) (es : List (EdgeDef nV)) (err : ValidationError)
    (hfail : checkEdgesWithDiag clex g origins mIds es = .error (.validationFailed, err)) :
    err.code ≠ .none := by
  induction es with
  | nil => cases hfail
  | cons e rest ih =>
    unfold checkEdgesWithDiag at hfail
    dsimp only at hfail
    split at hfail
    · cases hfail
    · split at hfail
      · injection hfail with hp; injection hp with _ he; rw [← he]; dsimp only; decide
      · split at hfail
        · injection hfail with hp; injection hp with _ he; rw [← he]; dsimp only; decide
        · split at hfail
          · injection hfail with hp; injection hp with _ he; rw [← he]; dsimp only; decide
          · exact ih hfail

/-- Full surface `FlowGraph` validator with structured `ValidationError` reporting:
    - Returns `.ok snapped` iff `snapFlowGraphExitWeights g = .ok snapped ∧ validatePattern clex snapped = true`;
    - On every `.validationFailed` failure, populates a non-`.none` structured `ValidationError`
      (`.emptyGraph`, `.unallowedMeasure`, `.invalidParamCount`, `.invalidExitKind`,
      `.unreachableConversion`, `.exitWeightOverflow`, or `.zeroLatencyCycle`) carrying exact
      offending unified 1-based `nodeId`, owning `instanceId`, `exitKind`, `measureId`/`toMeasureId`,
      `conceptId`, and offending scalar `value`. -/
def validateFlowGraphWithDiag {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (origins : Fin nV → NodeProvenance)
    (mIds : Fin nM → Nat := fun i => i.val + 1)
    (cIds : Fin nC → Nat := fun j => j.val + 1) :
    Except (ApiStatus × ValidationError) (FlowGraph nM nC nV) :=
  if nV == 0 then
    .error (.validationFailed, { code := .emptyGraph })
  else
    match checkNodesWithDiag clex g origins mIds cIds (List.finRange nV) with
    | .error e => .error e
    | .ok () =>
      match checkEdgesWithDiag clex g origins mIds g.edges with
      | .error e => .error e
      | .ok () =>
        match snapFlowGraphExitWeightsWithDiag g origins with
        | .error err => .error (.validationFailed, err)
        | .ok snapped =>
          match validateRule4ZeroLatencyCyclesWithDiag clex snapped origins with
          | .error err => .error (.validationFailed, err)
          | .ok () => .ok snapped

theorem validateFlowGraphWithDiag_ok_iff {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g snapped : FlowGraph nM nC nV)
    (origins : Fin nV → NodeProvenance)
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat) :
    validateFlowGraphWithDiag clex g origins mIds cIds = .ok snapped ↔
    snapFlowGraphExitWeights g = .ok snapped ∧ validatePattern clex snapped = true := by
  constructor
  · intro hok
    unfold validateFlowGraphWithDiag at hok
    by_cases h0 : nV = 0
    · simp [h0] at hok
    · simp only [beq_iff_eq, h0, ↓reduceIte] at hok
      cases hn : checkNodesWithDiag clex g origins mIds cIds (List.finRange nV) with
      | error _ => simp [hn] at hok
      | ok u =>
        cases u; simp only [hn] at hok
        cases he : checkEdgesWithDiag clex g origins mIds g.edges with
        | error _ => simp [he] at hok
        | ok u2 =>
          cases u2; simp only [he] at hok
          cases hs : snapFlowGraphExitWeightsWithDiag g origins with
          | error _ => simp [hs] at hok
          | ok sn =>
            simp only [hs] at hok
            cases hr4 : validateRule4ZeroLatencyCyclesWithDiag clex sn origins with
            | error _ => simp [hr4] at hok
            | ok u3 =>
              cases u3; simp only [hr4, Except.ok.injEq] at hok
              subst hok
              have hsnap := (snapFlowGraphExitWeightsWithDiag_ok_iff g sn origins).mp hs
              have hr4Ok := (validateRule4ZeroLatencyCyclesWithDiag_ok_iff clex sn origins).mp hr4
              have hNodesPre := (checkNodesWithDiag_ok_iff clex g origins mIds cIds (List.finRange nV)).mp hn
              have hEdgesPre := (checkEdgesWithDiag_ok_iff clex g origins mIds g.edges).mp he
              rcases snapFlowGraphExitWeights_preserves_shape g sn hsnap with ⟨hNodesEq, hLenEq, _, hGetEq⟩
              have hSnapSums : (∀ v : Fin nV, isWorldActionNode g v = true → ∀ ex : ExitKind,
                    sumEdgeWeights (exitOutEdges sn v ex) ≤ 1) ∧
                  (∀ v : Fin nV, isWorldActionNode g v = false →
                    sumEdgeWeights (outEdges sn v) ≤ 1) := by
                unfold snapFlowGraphExitWeights at hsnap
                cases hgt : g.edges.any (fun e => decide (1 < e.weight)) with
                | true => simp [hgt] at hsnap
                | false =>
                  simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hsnap
                  cases hsg : snapGroups (groupPreds g) g.edges with
                  | error _ => rw [hsg] at hsnap; cases hsnap
                  | ok es' =>
                    rw [hsg] at hsnap; injection hsnap with hsn; subst hsn
                    have hspec := snapGroups_ok_spec (groupPreds g) g.edges es' (groupPreds_indep g)
                      (groupPreds_pairwise_disjoint g) hsg
                    exact ⟨fun v hva ex => hspec.2.2.1 _ (mem_groupPreds_worldAction g v hva ex),
                           fun v hva => hspec.2.2.1 _ (mem_groupPreds_internal g v hva)⟩
              refine ⟨hsnap, ?_⟩
              unfold validatePattern
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, hr4Ok⟩
              · apply List.all_eq_true.mpr
                intro v hvMem
                have hndPre := List.all_eq_true.mp hNodesPre v hvMem
                simp only [Bool.and_eq_true] at hndPre ⊢
                refine ⟨⟨by rw [hNodesEq]; exact hndPre.1, by rw [hNodesEq]; exact hndPre.2⟩, ?_⟩
                have hvaEq : isWorldActionNode sn v = isWorldActionNode g v := by
                  unfold isWorldActionNode; rw [hNodesEq]
                rw [hvaEq]
                cases hva : isWorldActionNode g v with
                | true =>
                  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨hSnapSums.1 v hva .flow, hSnapSums.1 v hva .match_⟩, hSnapSums.1 v hva .rest⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
                  exact hSnapSums.2 v hva
              · apply List.all_eq_true.mpr
                intro e heMem
                rcases List.getElem_of_mem heMem with ⟨i, hiSn, rfl⟩
                have hiG : i < g.edges.length := by rw [← hLenEq]; exact hiSn
                have hePre := List.all_eq_true.mp hEdgesPre g.edges[i] (List.getElem_mem hiG)
                simp only [Bool.and_eq_true, validChannelWeight, decide_eq_true_eq] at hePre ⊢
                rcases hGetEq i hiG hiSn with ⟨hFrom, hTo, hExit, hBw, _, hnn, _⟩
                have hwBounds := hnn hePre.1.1.2.1
                refine ⟨⟨⟨by rw [hBw]; exact hePre.1.1.1,
                          ⟨hwBounds.1, Rat.le_trans hwBounds.2 hePre.1.1.2.2⟩⟩, ?_⟩, ?_⟩
                · unfold isWorldActionNode; rw [hNodesEq, hFrom, hExit]; exact hePre.1.2
                · rw [hNodesEq, hFrom, hTo]; exact hePre.2
  · rintro ⟨hsnap, hvp⟩
    rcases snapFlowGraphExitWeights_preserves_shape g snapped hsnap with ⟨hNodesEq, hLenEq, hLe1, hGetEq⟩
    have hvp' := hvp
    unfold validatePattern at hvp'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvp'
    rcases hvp' with ⟨⟨⟨hPos, hNodesOk⟩, hEdgesOk⟩, hRule4Ok⟩
    have hne0 : nV ≠ 0 := by omega
    have hNodesCheck : checkNodesWithDiag clex g origins mIds cIds (List.finRange nV) = .ok () := by
      apply (checkNodesWithDiag_ok_iff clex g origins mIds cIds (List.finRange nV)).mpr
      apply List.all_eq_true.mpr
      intro v hvMem
      have hnd := List.all_eq_true.mp hNodesOk v hvMem
      simp only [Bool.and_eq_true] at hnd ⊢
      rw [hNodesEq] at hnd
      exact hnd.1
    have hEdgesCheck : checkEdgesWithDiag clex g origins mIds g.edges = .ok () := by
      apply (checkEdgesWithDiag_ok_iff clex g origins mIds g.edges).mpr
      apply List.all_eq_true.mpr
      intro e heMem
      rcases List.getElem_of_mem heMem with ⟨i, hiG, rfl⟩
      have hiSn : i < snapped.edges.length := by rw [hLenEq]; exact hiG
      have hSnE := List.all_eq_true.mp hEdgesOk snapped.edges[i] (List.getElem_mem hiSn)
      simp only [Bool.and_eq_true, validChannelWeight, decide_eq_true_eq] at hSnE ⊢
      rcases hGetEq i hiG hiSn with ⟨hFrom, hTo, hExit, hBw, _, _, hnp⟩
      have hnonneg : (0 : Rat) ≤ g.edges[i].weight := by
        by_cases hpos : (0 : Rat) < g.edges[i].weight
        · exact Rat.le_of_lt hpos
        · rw [← hnp hpos]; exact hSnE.1.1.2.1
      refine ⟨⟨⟨by rw [← hBw]; exact hSnE.1.1.1, ⟨hnonneg, hLe1 g.edges[i] (List.getElem_mem hiG)⟩⟩, ?_⟩, ?_⟩
      · have := hSnE.1.2; unfold isWorldActionNode at this ⊢; rw [hNodesEq, hFrom, hExit] at this; exact this
      · have := hSnE.2; rw [hNodesEq, hFrom, hTo] at this; exact this
    have hSnapDiag := (snapFlowGraphExitWeightsWithDiag_ok_iff g snapped origins).mpr hsnap
    have hR4Diag := (validateRule4ZeroLatencyCyclesWithDiag_ok_iff clex snapped origins).mpr hRule4Ok
    unfold validateFlowGraphWithDiag
    simp only [beq_iff_eq, hne0, ↓reduceIte, hNodesCheck, hEdgesCheck, hSnapDiag, hR4Diag]

theorem validateFlowGraphWithDiag_no_none_on_validationFailed {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (origins : Fin nV → NodeProvenance)
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat) (err : ValidationError)
    (hfail : validateFlowGraphWithDiag clex g origins mIds cIds = .error (.validationFailed, err)) :
    err.code ≠ .none := by
  unfold validateFlowGraphWithDiag at hfail
  split at hfail
  · injection hfail with hp; injection hp with _ he; rw [← he]; decide
  · cases hn : checkNodesWithDiag clex g origins mIds cIds (List.finRange nV) with
    | error e =>
      simp only [hn, Except.error.injEq] at hfail
      rw [hfail] at hn
      exact checkNodesWithDiag_no_none_on_validationFailed clex g origins mIds cIds (List.finRange nV) err hn
    | ok u =>
      cases u; simp only [hn] at hfail
      cases he : checkEdgesWithDiag clex g origins mIds g.edges with
      | error e =>
        simp only [he, Except.error.injEq] at hfail
        rw [hfail] at he
        exact checkEdgesWithDiag_no_none_on_validationFailed clex g origins mIds g.edges err he
      | ok u2 =>
        cases u2; simp only [he] at hfail
        cases hs : snapFlowGraphExitWeightsWithDiag g origins with
        | error e0 =>
          simp only [hs, Except.error.injEq, Prod.mk.injEq] at hfail
          rw [← hfail.2]
          rw [(snapFlowGraphExitWeightsWithDiag_err_spec g origins e0 hs).1]; decide
        | ok sn =>
          simp only [hs] at hfail
          cases hr4 : validateRule4ZeroLatencyCyclesWithDiag clex sn origins with
          | ok u3 => cases u3; simp [hr4] at hfail
          | error e0 =>
            simp only [hr4, Except.error.injEq, Prod.mk.injEq] at hfail
            rw [← hfail.2]
            rw [(validateRule4ZeroLatencyCyclesWithDiag_err_spec clex sn origins e0 hr4).1]; decide

def resolveStagedChannels (nV : Nat) : List StagedChannel → Option (List (EdgeDef nV))
  | [] => some []
  | ch :: rest =>
    if h : 0 < ch.desc.fromNodeId ∧ ch.desc.fromNodeId ≤ nV ∧
           0 < ch.desc.toNodeId ∧ ch.desc.toNodeId ≤ nV then
      match resolveStagedChannels nV rest with
      | some tail =>
        some ({ fromNode  := ⟨ch.desc.fromNodeId - 1, by omega⟩
              , toNode    := ⟨ch.desc.toNodeId - 1, by omega⟩
              , exit      := ch.desc.exitKind
              , weight    := ch.desc.weight
              , bandwidth := ch.desc.bandwidth } :: tail)
      | none => none
    else none

private theorem resolveStagedChannels_spec (nV : Nat) :
    ∀ (chs : List StagedChannel) (es : List (EdgeDef nV)),
      resolveStagedChannels nV chs = some es →
      es.length = chs.length ∧
      ∀ (k : Nat) (hk : k < es.length) (hkc : k < chs.length),
        es[k].fromNode.val + 1 = chs[k].desc.fromNodeId ∧
        es[k].toNode.val + 1 = chs[k].desc.toNodeId ∧
        es[k].exit = chs[k].desc.exitKind ∧
        es[k].weight = chs[k].desc.weight ∧
        es[k].bandwidth = chs[k].desc.bandwidth
  | [], es, h => by cases h; exact ⟨rfl, fun _ hk _ => False.elim (Nat.not_lt_zero _ hk)⟩
  | ch :: rest, es, h => by
    unfold resolveStagedChannels at h
    split at h
    · rename_i hbd
      cases htail : resolveStagedChannels nV rest with
      | none => simp [htail] at h
      | some tail =>
        simp only [htail, Option.some.injEq] at h
        subst h
        rcases resolveStagedChannels_spec nV rest tail htail with ⟨hlen, hget⟩
        refine ⟨by simp [hlen], ?_⟩
        intro k hk hkc
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          exact ⟨by omega, by omega, trivial, trivial, trivial⟩
        | succ k' =>
          simp only [List.getElem_cons_succ]
          exact hget k' (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hkc)
    · cases h

private theorem resolveStagedChannels_some_of_bounds (nV : Nat) :
    ∀ (chs : List StagedChannel),
      (∀ ch ∈ chs, 1 ≤ ch.desc.fromNodeId ∧ ch.desc.fromNodeId ≤ nV ∧
                   1 ≤ ch.desc.toNodeId ∧ ch.desc.toNodeId ≤ nV) →
      ∃ es, resolveStagedChannels nV chs = some es
  | [], _ => ⟨[], rfl⟩
  | ch :: rest, hbd => by
    have h0 := hbd ch (List.Mem.head _)
    rcases resolveStagedChannels_some_of_bounds nV rest (fun x hx => hbd x (List.Mem.tail _ hx)) with ⟨tail, htail⟩
    have hcond : 0 < ch.desc.fromNodeId ∧ ch.desc.fromNodeId ≤ nV ∧
                 0 < ch.desc.toNodeId ∧ ch.desc.toNodeId ≤ nV := by omega
    refine ⟨{ fromNode  := ⟨ch.desc.fromNodeId - 1, by omega⟩
            , toNode    := ⟨ch.desc.toNodeId - 1, by omega⟩
            , exit      := ch.desc.exitKind
            , weight    := ch.desc.weight
            , bandwidth := ch.desc.bandwidth } :: tail, ?_⟩
    unfold resolveStagedChannels
    simp [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, htail]

/-- Models `GraphBuilder.Build` with full structured `ValidationError` reporting:
    - Rejects 0-node empty graphs (`gb.nodes = []`) with `(.validationFailed, { code := .emptyGraph })`;
    - Delegates validation and Tier 2 binary64 1-ULP downward weight projection to
      `validateFlowGraphWithDiag`, reporting the exact non-`.none` `ValidationError`
      (`.emptyGraph`, `.unallowedMeasure`, `.invalidParamCount`, `.invalidExitKind`,
      `.unreachableConversion`, `.exitWeightOverflow`, `.zeroLatencyCycle`) together with
      offending unified 1-based `nodeId`, owning `instanceId`, `exitKind`, `measureId`/`toMeasureId`,
      `conceptId`, and scalar `value` on every validation failure;
    - Preserves lossless authored `FlowGraph`, node provenance, channel provenance, and direct
      child `GraphInstanceRecord`s;
    - Compiles `CoreGraph` (`compiled = some cg`) iff `autoInNodes snapped ≠ []` (`entryCount ≥ 1`),
      and sets `compiled = none` for valid 0-entry reusable graphs (`entryCount == 0`);
    - Leaves `gb` intact for repeated builds. -/
def graphBuilderBuildWithDiag {nM nC : Nat} (gb : GraphBuilderState nM nC)
    (mIds : Fin nM → Nat := fun i => i.val + 1)
    (cIds : Fin nC → Nat := fun j => j.val + 1) :
    Except (ApiStatus × ValidationError) (GraphAsset nM nC) :=
  if gb.nodes.isEmpty then
    .error (.validationFailed, { code := .emptyGraph })
  else
    match resolveStagedChannels gb.nodes.length gb.edges with
    | none => .error (.notFound, {})
    | some es =>
      let authored : FlowGraph nM nC gb.nodes.length :=
        { nodes := fun i => gb.nodes[i.val].def_, edges := es }
      let origins : Fin gb.nodes.length → NodeProvenance := fun i => gb.nodes[i.val].origin
      match validateFlowGraphWithDiag gb.clex authored origins mIds cIds with
      | .error e => .error e
      | .ok snapped =>
        let compiled : Option (CoreGraph nM nC (2 * gb.nodes.length)) :=
          if (autoInNodes snapped).isEmpty then none
          else some (lowerGraph gb.clex snapped)
        .ok { contextId := gb.contextId
            , clex := gb.clex
            , nV := gb.nodes.length
            , authored := authored
            , nodeOrigins := origins
            , edgeOrigins := gb.edges.map (·.instanceId)
            , instances := gb.instances
            , compiled := compiled }

theorem graphBuilderBuildWithDiag_no_none_on_validationFailed {nM nC : Nat}
    (gb : GraphBuilderState nM nC)
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat) (err : ValidationError)
    (hfail : graphBuilderBuildWithDiag gb mIds cIds = .error (.validationFailed, err)) :
    err.code ≠ .none := by
  unfold graphBuilderBuildWithDiag at hfail
  split at hfail
  · injection hfail with hp; injection hp with _ he; rw [← he]; decide
  · cases hre : resolveStagedChannels gb.nodes.length gb.edges with
    | none => simp [hre] at hfail
    | some es =>
      simp only [hre] at hfail
      cases hv : validateFlowGraphWithDiag gb.clex
          { nodes := fun i => gb.nodes[i.val].def_, edges := es }
          (fun i => gb.nodes[i.val].origin) mIds cIds with
      | ok _ => simp [hv] at hfail
      | error e =>
        simp only [hv, Except.error.injEq] at hfail
        rw [hfail] at hv
        exact validateFlowGraphWithDiag_no_none_on_validationFailed _ _ _ _ _ err hv

/-- Models `GraphBuilder.Build` returning `ApiStatus` + unified `GraphAsset`. -/
def graphBuilderBuild {nM nC : Nat} (gb : GraphBuilderState nM nC) :
    Except ApiStatus (GraphAsset nM nC) :=
  match graphBuilderBuildWithDiag gb with
  | .ok asset => .ok asset
  | .error (st, _) => .error st

/-- `GraphBuilder.Build` validates both 0-entry reusable fragments and executable graphs into one
immutable `Graph` asset handle:

1. Empty graphs (0 nodes) fail with `VALIDATION_FAILED` and structured error `EMPTY_GRAPH`.
2. Every successful `Build` produces a non-empty `Graph` asset retaining its lossless authored
   topology, acyclic child instance dependency DAG, and node/channel provenance, while tolerating
   binary64 rounding excess in $(1, 1 + n \cdot 2^{-52}]$ via downward weight projection during
   compilation.
3. Executable Core IR is compiled only when `entryCount >= 1`; a non-empty `Graph` asset with
   `entryCount == 0` omits executable Core IR (reusable via `AddInstance`, rejected by
   `Execution.Create` with `VALIDATION_FAILED`).
4. Whenever `entryCount >= 1`, `Build` compiles valid, well-typed executable Core IR ready for
   `Execution.Create`. -/
@[ogmr_prop iface_composition 10 "Unified Graph Builder Soundness"]
theorem graphBuilderBuild_sound {nM nC : Nat} (gb : GraphBuilderState nM nC) :
    (gb.nodes = [] →
      graphBuilderBuildWithDiag gb = .error (.validationFailed, { code := .emptyGraph }) ∧
      graphBuilderBuild gb = .error .validationFailed) ∧
    (∀ asset, graphBuilderBuild gb = .ok asset →
      0 < asset.nV ∧
      asset.nV = gb.nodes.length ∧
      asset.contextId = gb.contextId ∧
      asset.clex = gb.clex ∧
      validateAuthoringGraph gb.clex asset.authored = true ∧
      asset.compiled = compileCoreGraphOption gb.clex asset.authored ∧
      (asset.compiled = none ↔ asset.entryCount = 0) ∧
      (∀ cg, asset.compiled = some cg →
        0 < asset.entryCount ∧ CoreGraphValid cg ∧ CoreGraphWellTyped gb.clex cg)) := by
  refine ⟨?_, ?_⟩
  · intro hemp
    have hdiag : graphBuilderBuildWithDiag gb = .error (.validationFailed, { code := .emptyGraph }) := by
      unfold graphBuilderBuildWithDiag; simp [hemp]
    exact ⟨hdiag, by unfold graphBuilderBuild; rw [hdiag]⟩
  · intro asset hok
    unfold graphBuilderBuild at hok
    cases hdiag : graphBuilderBuildWithDiag gb with
    | error err => rw [hdiag] at hok; cases hok
    | ok a =>
      rw [hdiag] at hok; injection hok with ha; subst ha
      unfold graphBuilderBuildWithDiag at hdiag
      cases hemp : gb.nodes.isEmpty with
      | true => simp [hemp] at hdiag
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hdiag
        cases hre : resolveStagedChannels gb.nodes.length gb.edges with
        | none => simp [hre] at hdiag
        | some es =>
          simp only [hre] at hdiag
          let authored : FlowGraph nM nC gb.nodes.length :=
            { nodes := fun i => gb.nodes[i.val].def_, edges := es }
          cases hvf : validateFlowGraphWithDiag gb.clex authored (fun i => gb.nodes[i.val].origin) with
          | error _ => simp [authored, hvf] at hdiag
          | ok snapped =>
            simp only [authored, hvf, Except.ok.injEq] at hdiag
            subst hdiag
            rcases (validateFlowGraphWithDiag_ok_iff gb.clex authored snapped
              (fun i => gb.nodes[i.val].origin) _ _).mp hvf with ⟨hsnap, hvp⟩
            have hvalAuth : validateAuthoringGraph gb.clex authored = true := by
              unfold validateAuthoringGraph; rw [hsnap]; exact hvp
            have hpos : 0 < gb.nodes.length := validateAuthoringGraph_nonempty gb.clex authored hvalAuth
            have hcompEq : (if (autoInNodes snapped).isEmpty then none else some (lowerGraph gb.clex snapped)) =
                compileCoreGraphOption gb.clex authored := by
              unfold compileCoreGraphOption; rw [hsnap]; simp [hvp]
            have hspec := compileCoreGraphOption_spec gb.clex authored hvalAuth
            refine ⟨hpos, rfl, rfl, rfl, hvalAuth, hcompEq, ?_, ?_⟩
            · rw [hcompEq, hspec.1]
              unfold GraphAsset.entryCount
              exact List.length_eq_zero_iff.symm
            · intro cg hcg
              rw [hcompEq] at hcg
              rcases hspec.2 cg hcg with ⟨hne, hcv, hcw⟩
              have hgt : 0 < (autoInNodes authored).length := by
                cases ha : autoInNodes authored with
                | nil => exact False.elim (hne ha)
                | cons _ _ => simp
              exact ⟨hgt, hcv, hcw⟩

/-! ### 2B. Bidirectional Node, Channel, and Instance Provenance Soundness -/

/-- Structural provenance invariant maintained across all `GraphBuilderState` operations
    (`Create`, `Clear`, `AddNode`, `AddInstance`, `AddChannel`, and `LoadJson`). -/
def GraphBuilderInv {nM nC : Nat} (gb : GraphBuilderState nM nC) : Prop :=
  (∀ (i : Nat) (hi : i < gb.instances.length), gb.instances[i].id = i + 1) ∧
  (∀ r ∈ gb.instances,
    1 ≤ r.firstNodeId ∧ r.firstNodeId - 1 + r.nodeCount ≤ gb.nodes.length ∧
    r.nodeCount = r.graph.nV) ∧
  (∀ (i j : Nat) (hi : i < gb.instances.length) (hj : j < gb.instances.length), i ≠ j →
    let ri := gb.instances[i]
    let rj := gb.instances[j]
    ri.firstNodeId - 1 + ri.nodeCount ≤ rj.firstNodeId - 1 ∨
    rj.firstNodeId - 1 + rj.nodeCount ≤ ri.firstNodeId - 1) ∧
  (∀ (i : Nat) (hi : i < gb.instances.length) (k : Nat) (hk : k < gb.instances[i].nodeCount),
    let r := gb.instances[i]
    let pos := r.firstNodeId - 1 + k
    ∃ hpos : pos < gb.nodes.length,
      gb.nodes[pos].origin = { instanceId := r.id, sourceNodeId := k + 1 }) ∧
  (∀ (v : Nat) (hv : v < gb.nodes.length),
    let orig := gb.nodes[v].origin
    (orig = { instanceId := 0, sourceNodeId := 0 } ∧
      ∀ r ∈ gb.instances, ¬ (r.firstNodeId - 1 ≤ v ∧ v < r.firstNodeId - 1 + r.nodeCount)) ∨
    (1 ≤ orig.instanceId ∧ orig.instanceId ≤ gb.instances.length ∧
      ∃ hi : orig.instanceId - 1 < gb.instances.length,
        let r := gb.instances[orig.instanceId - 1]
        1 ≤ orig.sourceNodeId ∧ orig.sourceNodeId ≤ r.nodeCount ∧
        v = r.firstNodeId - 1 + (orig.sourceNodeId - 1))) ∧
  (∀ ch ∈ gb.edges,
    1 ≤ ch.desc.fromNodeId ∧ ch.desc.fromNodeId ≤ gb.nodes.length ∧
    1 ≤ ch.desc.toNodeId ∧ ch.desc.toNodeId ≤ gb.nodes.length ∧
    validInternalBandwidth ch.desc.bandwidth = true ∧
    (ch.instanceId = 0 ∨
      (1 ≤ ch.instanceId ∧ ch.instanceId ≤ gb.instances.length ∧
       ∃ (hf : ch.desc.fromNodeId - 1 < gb.nodes.length)
         (ht : ch.desc.toNodeId - 1 < gb.nodes.length),
         gb.nodes[ch.desc.fromNodeId - 1].origin.instanceId = ch.instanceId ∧
         gb.nodes[ch.desc.toNodeId - 1].origin.instanceId = ch.instanceId)))

/-- Structural provenance invariant on an immutable built `GraphAsset`. -/
def GraphAssetInv {nM nC : Nat} (g : GraphAsset nM nC) : Prop :=
  g.edgeOrigins.length = g.authored.edges.length ∧
  (∀ (i : Nat) (hi : i < g.instances.length), g.instances[i].id = i + 1) ∧
  (∀ r ∈ g.instances,
    1 ≤ r.firstNodeId ∧ r.firstNodeId - 1 + r.nodeCount ≤ g.nV ∧ r.nodeCount = r.graph.nV) ∧
  (∀ (i j : Nat) (hi : i < g.instances.length) (hj : j < g.instances.length), i ≠ j →
    let ri := g.instances[i]
    let rj := g.instances[j]
    ri.firstNodeId - 1 + ri.nodeCount ≤ rj.firstNodeId - 1 ∨
    rj.firstNodeId - 1 + rj.nodeCount ≤ ri.firstNodeId - 1) ∧
  (∀ (i : Nat) (hi : i < g.instances.length) (k : Nat) (hk : k < g.instances[i].nodeCount),
    let r := g.instances[i]
    let pos := r.firstNodeId - 1 + k
    ∃ hpos : pos < g.nV,
      g.nodeOrigins ⟨pos, hpos⟩ = { instanceId := r.id, sourceNodeId := k + 1 }) ∧
  (∀ (v : Fin g.nV),
    let orig := g.nodeOrigins v
    (orig = { instanceId := 0, sourceNodeId := 0 } ∧
      ∀ r ∈ g.instances, ¬ (r.firstNodeId - 1 ≤ v.val ∧ v.val < r.firstNodeId - 1 + r.nodeCount)) ∨
    (1 ≤ orig.instanceId ∧ orig.instanceId ≤ g.instances.length ∧
      ∃ hi : orig.instanceId - 1 < g.instances.length,
        let r := g.instances[orig.instanceId - 1]
        1 ≤ orig.sourceNodeId ∧ orig.sourceNodeId ≤ r.nodeCount ∧
        v.val = r.firstNodeId - 1 + (orig.sourceNodeId - 1))) ∧
  (∀ (k : Nat) (hk : k < g.authored.edges.length) (hko : k < g.edgeOrigins.length),
    let chInst := g.edgeOrigins[k]
    let e := g.authored.edges[k]
    chInst = 0 ∨
      (1 ≤ chInst ∧ chInst ≤ g.instances.length ∧
       (g.nodeOrigins e.fromNode).instanceId = chInst ∧
       (g.nodeOrigins e.toNode).instanceId = chInst))

theorem graphBuilderCreate_inv {nM nC : Nat} (ctxId : Nat) (clex : CompiledLexicon nM nC) :
    GraphBuilderInv (graphBuilderCreate ctxId clex) := by
  refine ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi),
          fun _ h => (by cases h),
          fun _ _ hi => False.elim (Nat.not_lt_zero _ hi),
          fun _ hi => False.elim (Nat.not_lt_zero _ hi),
          fun _ hv => False.elim (Nat.not_lt_zero _ hv),
          fun _ h => (by cases h)⟩

theorem graphBuilderClear_inv {nM nC : Nat} (gb : GraphBuilderState nM nC) :
    GraphBuilderInv (graphBuilderClear gb) :=
  graphBuilderCreate_inv gb.contextId gb.clex

private theorem graphBuilderAppendLocalNode_inv {nM nC : Nat}
    (gb : GraphBuilderState nM nC) (nd : NodeDef nM nC) (hinv : GraphBuilderInv gb) :
    GraphBuilderInv { gb with nodes := gb.nodes ++ [{ def_ := nd, origin := {} }] } := by
  rcases hinv with ⟨hIds, hBounds, hDisj, hFwd, hBwd, hEdges⟩
  refine ⟨hIds, ?_, hDisj, ?_, ?_, ?_⟩
  · intro r hr
    rcases hBounds r hr with ⟨h1, h2, h3⟩
    exact ⟨h1, by simp; omega, h3⟩
  · intro i hi k hk
    rcases hFwd i hi k hk with ⟨hpos, horig⟩
    refine ⟨by simp; omega, ?_⟩
    rw [List.getElem_append_left hpos]; exact horig
  · intro v hv
    simp only [List.length_append, List.length_singleton] at hv
    by_cases hlt : v < gb.nodes.length
    · rw [List.getElem_append_left hlt]
      exact hBwd v hlt
    · have hveq : v = gb.nodes.length := by omega
      subst hveq
      left
      refine ⟨by simp, ?_⟩
      intro r hr ⟨_, hlt2⟩
      have hb := (hBounds r hr).2.1
      omega
  · intro ch hch
    rcases hEdges ch hch with ⟨hf1, hf2, ht1, ht2, hbw, horig⟩
    refine ⟨hf1, by simp; omega, ht1, by simp; omega, hbw, ?_⟩
    rcases horig with hz | ⟨hi1, hi2, hf, ht, hfo, hto⟩
    · exact Or.inl hz
    · right
      refine ⟨hi1, hi2, by simp; omega, by simp; omega, ?_, ?_⟩
      · rw [List.getElem_append_left hf]; exact hfo
      · rw [List.getElem_append_left ht]; exact hto

theorem graphBuilderAddNode_inv {nM nC : Nat}
    (gb gb' : GraphBuilderState nM nC) (desc : RawNodeDesc nM nC) (nid : Nat)
    (hinv : GraphBuilderInv gb) (hok : graphBuilderAddNode gb desc = .ok (gb', nid)) :
    GraphBuilderInv gb' ∧ nid = gb.nodes.length + 1 := by
  unfold graphBuilderAddNode at hok
  split at hok
  · cases hok
  · cases hcid : desc.conceptId with
    | none =>
      simp only [hcid] at hok
      split at hok
      · cases hok
      · cases hmid : desc.measureId with
        | none => simp [hmid] at hok
        | some m =>
          simp only [hmid, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          exact ⟨graphBuilderAppendLocalNode_inv gb _ hinv, rfl⟩
    | some c =>
      simp only [hcid] at hok
      split at hok
      · cases hok
      · cases hrm : (match desc.measureId with
            | none => (gb.clex.lexicon.concepts c).uniqueMeasure
            | some m => if (gb.clex.lexicon.concepts c).acceptsMeasure m then some m else none) with
        | none => simp [hrm] at hok
        | some m =>
          simp only [hrm, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          exact ⟨graphBuilderAppendLocalNode_inv gb _ hinv, rfl⟩

private theorem graphBuilderAppendInstance_inv {nM nC : Nat}
    (gb : GraphBuilderState nM nC) (childNV : Nat) (childAny : AnyGraphAsset)
    (hAnyNV : childAny.nV = childNV)
    (instNodes : List (StagedNode nM nC))
    (hNodesLen : instNodes.length = childNV)
    (hNodesOrig : ∀ (k : Nat) (hk : k < instNodes.length),
      instNodes[k].origin = { instanceId := gb.instances.length + 1, sourceNodeId := k + 1 })
    (childEdges : List (EdgeDef childNV))
    (hEdgesBw : ∀ e ∈ childEdges, validInternalBandwidth e.bandwidth = true)
    (hinv : GraphBuilderInv gb) :
    let instId := gb.instances.length + 1
    let firstNodeId := gb.nodes.length + 1
    let instEdges : List StagedChannel :=
      childEdges.map fun e =>
        { desc := { fromNodeId := firstNodeId + e.fromNode.val
                  , exitKind   := e.exit
                  , toNodeId   := firstNodeId + e.toNode.val
                  , weight     := e.weight
                  , bandwidth  := e.bandwidth }
        , instanceId := instId }
    let rec_ : GraphInstanceRecord :=
      { id := instId, firstNodeId := firstNodeId, nodeCount := childNV, graph := childAny }
    GraphBuilderInv { gb with
      nodes := gb.nodes ++ instNodes
    , edges := gb.edges ++ instEdges
    , instances := gb.instances ++ [rec_] } := by
  rcases hinv with ⟨hIds, hBounds, hDisj, hFwd, hBwd, hEdges⟩
  intro instId firstNodeId instEdges rec_
  have hNewNodesLen : (gb.nodes ++ instNodes).length = gb.nodes.length + childNV := by
    simp [hNodesLen]
  have hNewInstLen : (gb.instances ++ [rec_]).length = gb.instances.length + 1 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gb.instances.length
    · rw [List.getElem_append_left hlt]; exact hIds i hlt
    · have heq : i = gb.instances.length := by omega
      subst heq; simp [rec_, instId]
  · intro r hr
    rw [List.mem_append, List.mem_singleton] at hr
    rcases hr with hOld | rfl
    · rcases hBounds r hOld with ⟨h1, h2, h3⟩
      exact ⟨h1, by rw [hNewNodesLen]; omega, h3⟩
    · refine ⟨by simp [rec_, firstNodeId], ?_, by simp [rec_, hAnyNV]⟩
      rw [hNewNodesLen]; simp [rec_, firstNodeId]
  · intro i j hi hj hne
    simp only [List.length_append, List.length_singleton] at hi hj
    by_cases hiOld : i < gb.instances.length
    · by_cases hjOld : j < gb.instances.length
      · rw [List.getElem_append_left hiOld, List.getElem_append_left hjOld]
        exact hDisj i j hiOld hjOld hne
      · have hjEq : j = gb.instances.length := by omega
        subst hjEq
        rw [List.getElem_append_left hiOld]
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        left
        have hb := (hBounds gb.instances[i] (List.getElem_mem hiOld)).2.1
        simpa [rec_, firstNodeId] using hb
    · have hiEq : i = gb.instances.length := by omega
      subst hiEq
      have hjOld : j < gb.instances.length := by omega
      rw [List.getElem_append_left hjOld]
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      right
      have hb := (hBounds gb.instances[j] (List.getElem_mem hjOld)).2.1
      simpa [rec_, firstNodeId] using hb
  · intro i hi k hk
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hiOld : i < gb.instances.length
    · simp only [List.getElem_append_left hiOld] at hk ⊢
      rcases hFwd i hiOld k hk with ⟨hpos, horig⟩
      refine ⟨by rw [hNewNodesLen]; omega, ?_⟩
      rw [List.getElem_append_left hpos]; exact horig
    · have hiEq : i = gb.instances.length := by omega
      subst hiEq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hk ⊢
      have hk' : k < instNodes.length := by rw [hNodesLen]; exact hk
      have hpos : rec_.firstNodeId - 1 + k < (gb.nodes ++ instNodes).length := by
        rw [hNewNodesLen]; simp [rec_, firstNodeId]; exact hk
      refine ⟨hpos, ?_⟩
      have hge : gb.nodes.length ≤ rec_.firstNodeId - 1 + k := by simp [rec_, firstNodeId]
      rw [List.getElem_append_right hge]
      have hidx : rec_.firstNodeId - 1 + k - gb.nodes.length = k := by simp [rec_, firstNodeId]
      simp only [hidx]
      exact hNodesOrig k hk'
  · intro v hv
    by_cases hvOld : v < gb.nodes.length
    · rw [List.getElem_append_left hvOld]
      rcases hBwd v hvOld with ⟨hz, hout⟩ | ⟨hi1, hi2, hiLt, hs1, hs2, hveq⟩
      · left
        refine ⟨hz, ?_⟩
        intro r hr
        rw [List.mem_append, List.mem_singleton] at hr
        rcases hr with hOld | rfl
        · exact hout r hOld
        · simp only [rec_, firstNodeId]; omega
      · right
        refine ⟨hi1, by rw [hNewInstLen]; omega, by rw [hNewInstLen]; omega, ?_⟩
        rw [List.getElem_append_left hiLt]
        exact ⟨hs1, hs2, hveq⟩
    · have hge : gb.nodes.length ≤ v := Nat.le_of_not_lt hvOld
      have hk : v - gb.nodes.length < instNodes.length := by
        rw [hNewNodesLen] at hv; rw [hNodesLen]; omega
      rw [List.getElem_append_right hge]
      have horig := hNodesOrig (v - gb.nodes.length) hk
      rw [horig]
      right
      dsimp only
      refine ⟨by omega, by rw [hNewInstLen]; exact Nat.le_refl _, by rw [hNewInstLen]; omega, ?_⟩
      have hlast : (gb.instances ++ [rec_])[gb.instances.length + 1 - 1]'(by rw [hNewInstLen]; omega) = rec_ := by
        simp
      rw [hlast]
      refine ⟨by omega, ?_, ?_⟩
      · simp only [rec_]; rw [hNodesLen] at hk; omega
      · simp only [rec_, firstNodeId]; omega
  · intro ch hch
    rw [List.mem_append] at hch
    rcases hch with hOld | hNew
    · rcases hEdges ch hOld with ⟨hf1, hf2, ht1, ht2, hbw, horig⟩
      refine ⟨hf1, by rw [hNewNodesLen]; omega, ht1, by rw [hNewNodesLen]; omega, hbw, ?_⟩
      rcases horig with hz | ⟨hi1, hi2, hf, ht, hfo, hto⟩
      · exact Or.inl hz
      · right
        refine ⟨hi1, by rw [hNewInstLen]; omega, by rw [hNewNodesLen]; omega, by rw [hNewNodesLen]; omega, ?_, ?_⟩
        · rw [List.getElem_append_left hf]; exact hfo
        · rw [List.getElem_append_left ht]; exact hto
    · rcases List.mem_map.mp hNew with ⟨e, he, rfl⟩
      have hfl : e.fromNode.val < childNV := e.fromNode.isLt
      have htl : e.toNode.val < childNV := e.toNode.isLt
      have hfBd : firstNodeId + e.fromNode.val ≤ (gb.nodes ++ instNodes).length := by
        rw [hNewNodesLen]; simp [firstNodeId]; omega
      have htBd : firstNodeId + e.toNode.val ≤ (gb.nodes ++ instNodes).length := by
        rw [hNewNodesLen]; simp [firstNodeId]; omega
      refine ⟨by dsimp only [firstNodeId]; omega, hfBd, by dsimp only [firstNodeId]; omega, htBd, hEdgesBw e he, Or.inr ?_⟩
      refine ⟨by dsimp only [instId]; omega, by rw [hNewInstLen]; dsimp only [instId]; omega,
              by dsimp only [firstNodeId]; rw [hNewNodesLen]; omega,
              by dsimp only [firstNodeId]; rw [hNewNodesLen]; omega, ?_, ?_⟩
      · have hge : gb.nodes.length ≤ firstNodeId + e.fromNode.val - 1 := by simp [firstNodeId]
        rw [List.getElem_append_right hge]
        have hidx : firstNodeId + e.fromNode.val - 1 - gb.nodes.length = e.fromNode.val := by simp [firstNodeId]
        simp only [hidx]
        rw [hNodesOrig e.fromNode.val (by rw [hNodesLen]; exact hfl)]
      · have hge : gb.nodes.length ≤ firstNodeId + e.toNode.val - 1 := by simp [firstNodeId]
        rw [List.getElem_append_right hge]
        have hidx : firstNodeId + e.toNode.val - 1 - gb.nodes.length = e.toNode.val := by simp [firstNodeId]
        simp only [hidx]
        rw [hNodesOrig e.toNode.val (by rw [hNodesLen]; exact htl)]

theorem stageSameLexiconInstance_inv {nM nC : Nat}
    (gb : GraphBuilderState nM nC) (child : GraphAsset nM nC)
    (hinv : GraphBuilderInv gb)
    (hchildBw : ∀ e ∈ child.authored.edges, validInternalBandwidth e.bandwidth = true) :
    GraphBuilderInv (stageSameLexiconInstance gb child).1 ∧
    (stageSameLexiconInstance gb child).2 = gb.instances.length + 1 := by
  refine ⟨?_, rfl⟩
  unfold stageSameLexiconInstance
  exact graphBuilderAppendInstance_inv gb child.nV child.toAny rfl _
    (by simp) (fun k hk => by simp) child.authored.edges hchildBw hinv

theorem graphBuilderAddInstance_inv {nM1 nC1 nM2 nC2 : Nat}
    (gb gb' : GraphBuilderState nM2 nC2) (child : GraphAsset nM1 nC1)
    (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2)) (instId : Nat)
    (hinv : GraphBuilderInv gb)
    (hchildValid : validateAuthoringGraph child.clex child.authored = true)
    (hok : graphBuilderAddInstance gb child embedM embedC = .ok (gb', instId)) :
    GraphBuilderInv gb' ∧ instId = gb.instances.length + 1 := by
  unfold graphBuilderAddInstance at hok
  split at hok
  · cases hok
  · dsimp only at hok
    split at hok
    · rename_i hall
      simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      exact graphBuilderAppendInstance_inv gb child.nV child.toAny rfl _
        (by simp)
        (fun k hk => by simp)
        child.authored.edges
        (validateAuthoringGraph_edges_validInternalBandwidth child.clex child.authored hchildValid)
        hinv
    · cases hok

theorem graphBuilderAddChannel_inv {nM nC : Nat}
    (gb gb' : GraphBuilderState nM nC) (ch : RawChannelDesc)
    (hinv : GraphBuilderInv gb) (hok : graphBuilderAddChannel gb ch = .ok gb') :
    GraphBuilderInv gb' := by
  unfold graphBuilderAddChannel at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · dsimp only at hok
      split at hok
      · cases hok
      · rename_i hnotSent hnotOob _
        injection hok with hgb'; subst hgb'
        have hf0 : ch.fromNodeId ≠ 0 := fun h => hnotSent (Or.inl h)
        have ht0 : ch.toNodeId ≠ 0 := fun h => hnotSent (Or.inr (Or.inl h))
        have hbw : validAuthoringBandwidth ch.bandwidth = true := by
          cases hb : validAuthoringBandwidth ch.bandwidth with
          | true => rfl
          | false => exact False.elim (hnotSent (Or.inr (Or.inr (Or.inr (by simp [hb])))))
        have hfLe : ch.fromNodeId ≤ gb.nodes.length :=
          Nat.le_of_not_lt fun hgt => hnotOob (Or.inl hgt)
        have htLe : ch.toNodeId ≤ gb.nodes.length :=
          Nat.le_of_not_lt fun hgt => hnotOob (Or.inr hgt)
        rcases hinv with ⟨hIds, hBounds, hDisj, hFwd, hBwd, hEdges⟩
        refine ⟨hIds, hBounds, hDisj, hFwd, hBwd, ?_⟩
        intro c hc
        rw [List.mem_append, List.mem_singleton] at hc
        rcases hc with hOld | rfl
        · exact hEdges c hOld
        · exact ⟨by dsimp only; omega, hfLe, by dsimp only; omega, htLe,
                 normalizeAuthoringBandwidth_valid ch.bandwidth hbw, Or.inl rfl⟩

theorem graphBuilderBuild_inv {nM nC : Nat}
    (gb : GraphBuilderState nM nC) (asset : GraphAsset nM nC)
    (hinv : GraphBuilderInv gb) (hok : graphBuilderBuild gb = .ok asset) :
    GraphAssetInv asset ∧
    asset.instances = gb.instances ∧
    (∃ hV : asset.nV = gb.nodes.length,
      ∀ (i : Fin asset.nV), asset.nodeOrigins i = (gb.nodes[i.val]'(by rw [← hV]; exact i.isLt)).origin) ∧
    asset.edgeOrigins = gb.edges.map (·.instanceId) := by
  unfold graphBuilderBuild at hok
  cases hdiag : graphBuilderBuildWithDiag gb with
  | error _ => rw [hdiag] at hok; cases hok
  | ok a =>
    rw [hdiag] at hok; injection hok with ha; subst ha
    unfold graphBuilderBuildWithDiag at hdiag
    cases hemp : gb.nodes.isEmpty with
    | true => simp [hemp] at hdiag
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hdiag
      cases hre : resolveStagedChannels gb.nodes.length gb.edges with
      | none => simp [hre] at hdiag
      | some es =>
        simp only [hre] at hdiag
        cases hvf : validateFlowGraphWithDiag gb.clex
            ({ nodes := fun i => gb.nodes[i.val].def_, edges := es } : FlowGraph nM nC gb.nodes.length)
            (fun i => gb.nodes[i.val].origin) with
        | error _ => simp [hvf] at hdiag
        | ok snapped =>
          simp only [hvf, Except.ok.injEq] at hdiag
          subst hdiag
          rcases hinv with ⟨hIds, hBounds, hDisj, hFwd, hBwd, hEdges⟩
          rcases resolveStagedChannels_spec gb.nodes.length gb.edges es hre with ⟨hEsLen, hEsGet⟩
          refine ⟨⟨by simp [hEsLen], hIds, hBounds, hDisj, hFwd, fun v => hBwd v.val v.isLt, ?_⟩,
                  rfl, ⟨rfl, fun _ => rfl⟩, rfl⟩
          intro k hk hko
          have hkc : k < gb.edges.length := by rw [← hEsLen]; exact hk
          rcases hEsGet k hk hkc with ⟨hfEq, htEq, _, _, _⟩
          rcases hEdges gb.edges[k] (List.getElem_mem hkc) with ⟨_, _, _, _, _, horig⟩
          simp only [List.getElem_map]
          rcases horig with hz | ⟨hi1, hi2, hf, ht, hfo, hto⟩
          · exact Or.inl hz
          · right
            refine ⟨hi1, hi2, ?_, ?_⟩
            · have hfv : es[k].fromNode.val = gb.edges[k].desc.fromNodeId - 1 := by omega
              simp only [hfv]; exact hfo
            · have htv : es[k].toNode.val = gb.edges[k].desc.toNodeId - 1 := by omega
              simp only [htv]; exact hto

/-- Cold-path inspection preserves a bidirectional provenance map between a parent `Graph` (or
`GraphBuilder`) and its direct child instances:

1. **Forward correspondence**: `GraphBuilder.GetInstanceNode(instanceId, childNodeId)` agrees with
   `Graph.GetInstanceInfo(instanceId)` on the built `Graph`: the builder lookup succeeds with
   parent `nodeId` if and only if `Graph.GetInstanceInfo(instanceId)` reports a contiguous parent
   node slice `[firstNodeId, firstNodeId + nodeCount)` with `1 <= childNodeId <= nodeCount` and
   `nodeId = firstNodeId + (childNodeId - 1)`, in which case `Graph.GetNodeInfo(nodeId)` reports
   `(instanceId, sourceNodeId = childNodeId)`.
2. **Reverse lookup**: for every 1-based `nodeId` in the built `Graph`, `Graph.GetNodeInfo(nodeId)`
   identifies either a direct local node (`instanceId == 0` and `sourceNodeId == 0`, outside every
   child instance slice) or an instantiated child node (`instanceId != 0`, where
   `Graph.GetInstanceInfo(instanceId)` covers `nodeId = firstNodeId + (sourceNodeId - 1)` and
   matches `GraphBuilder.GetInstanceNode(instanceId, sourceNodeId)`).
3. **Channel provenance**: every channel reported by `Graph.GetChannelAt` carries either
   `instanceId == 0` (added directly on the parent) or a valid direct child `instanceId` matching
   the owning instance reported by `Graph.GetNodeInfo` for both endpoints. -/
@[ogmr_prop iface_composition 30 "Bidirectional Node, Channel, and Instance Provenance Soundness"]
theorem graphAsset_provenance_bidirectional_sound {nM nC : Nat}
    (gb : GraphBuilderState nM nC) (asset : GraphAsset nM nC)
    (hinv : GraphBuilderInv gb) (hok : graphBuilderBuild gb = .ok asset) :
    GraphAssetInv asset ∧
    -- (1) Forward: `GetInstanceNode` on builder/asset ↔ `GetInstanceInfo` → `GetNodeOrigin`
    (∀ (instId childNodeId : Nat),
      graphBuilderGetInstanceNode gb instId childNodeId =
        graphAssetGetInstanceNode asset instId childNodeId) ∧
    (∀ (instId childNodeId nodeId : Nat),
      (graphAssetGetInstanceNode asset instId childNodeId = .ok nodeId ↔
        ∃ rec_, graphAssetGetInstanceInfo asset instId = .ok rec_ ∧
          1 ≤ childNodeId ∧ childNodeId ≤ rec_.nodeCount ∧
          nodeId = rec_.firstNodeId + (childNodeId - 1)) ∧
      (graphAssetGetInstanceNode asset instId childNodeId = .ok nodeId →
        graphAssetGetNodeOrigin asset nodeId = .ok { instanceId := instId, sourceNodeId := childNodeId })) ∧
    -- (2) Backward: `GetNodeOrigin` ↔ direct local node vs instantiated node
    (∀ (nodeId : Nat) (h1 : 1 ≤ nodeId) (h2 : nodeId ≤ asset.nV),
      let orig := asset.nodeOrigins ⟨nodeId - 1, by omega⟩
      graphAssetGetNodeOrigin asset nodeId = .ok orig ∧
      (orig.instanceId = 0 ↔
        orig.sourceNodeId = 0 ∧
        ∀ instId childNodeId, graphAssetGetInstanceNode asset instId childNodeId ≠ .ok nodeId) ∧
      (orig.instanceId ≠ 0 →
        graphAssetGetInstanceNode asset orig.instanceId orig.sourceNodeId = .ok nodeId ∧
        ∃ rec_, graphAssetGetInstanceInfo asset orig.instanceId = .ok rec_ ∧
          1 ≤ orig.sourceNodeId ∧ orig.sourceNodeId ≤ rec_.nodeCount ∧
          nodeId = rec_.firstNodeId + (orig.sourceNodeId - 1))) ∧
    -- (3) Channel provenance: `edgeOrigins` agrees with `GetInstanceInfo` and endpoint `nodeOrigins`
    (asset.edgeOrigins.length = asset.authored.edges.length ∧
     ∀ (k : Nat) (hk : k < asset.authored.edges.length) (hko : k < asset.edgeOrigins.length),
       let chInst := asset.edgeOrigins[k]
       let e := asset.authored.edges[k]
       graphAssetGetChannelOrigin asset k = some chInst ∧
       (chInst = 0 ∨
         ((∃ rec_, graphAssetGetInstanceInfo asset chInst = .ok rec_) ∧
          (asset.nodeOrigins e.fromNode).instanceId = chInst ∧
          (asset.nodeOrigins e.toNode).instanceId = chInst))) := by
  rcases graphBuilderBuild_inv gb asset hinv hok with ⟨haInv, hInstEq, _, _⟩
  rcases haInv with ⟨hEoLen, hIds, hBounds, hDisj, hFwd, hBwd, hChOrig⟩
  have hGetAgree : ∀ instId childNodeId,
      graphBuilderGetInstanceNode gb instId childNodeId =
      graphAssetGetInstanceNode asset instId childNodeId := by
    intro instId childNodeId
    unfold graphBuilderGetInstanceNode graphAssetGetInstanceNode
    simp only [hInstEq]
  have hFwdIff : ∀ (instId childNodeId nodeId : Nat),
      graphAssetGetInstanceNode asset instId childNodeId = .ok nodeId ↔
      ∃ rec_, graphAssetGetInstanceInfo asset instId = .ok rec_ ∧
        1 ≤ childNodeId ∧ childNodeId ≤ rec_.nodeCount ∧
        nodeId = rec_.firstNodeId + (childNodeId - 1) := by
    intro instId childNodeId nodeId
    unfold graphAssetGetInstanceNode graphAssetGetInstanceInfo
    constructor
    · intro h
      split at h
      · cases h
      · rename_i hnz
        have hi0 : instId ≠ 0 := fun h0 => hnz (Or.inl h0)
        have hc0 : childNodeId ≠ 0 := fun h0 => hnz (Or.inr h0)
        split at h
        · rename_i hiLt
          dsimp only at h
          split at h
          · rename_i hle
            injection h with hnEq
            refine ⟨asset.instances[instId - 1], ?_, by omega, hle, hnEq.symm⟩
            simp [hi0, hiLt]
          · cases h
        · cases h
    · rintro ⟨rec_, hinfo, hc1, hcle, hneq⟩
      split at hinfo
      · cases hinfo
      · rename_i hi0
        split at hinfo
        · rename_i hiLt
          injection hinfo with hrec; subst hrec
          have hnot0 : ¬ (instId = 0 ∨ childNodeId = 0) := by omega
          simp only [hnot0, ↓reduceIte, hiLt, ↓reduceDIte, hcle, hneq]
        · cases hinfo
  refine ⟨⟨hEoLen, hIds, hBounds, hDisj, hFwd, hBwd, hChOrig⟩, hGetAgree, ?_, ?_, ?_⟩
  · intro instId childNodeId nodeId
    refine ⟨hFwdIff instId childNodeId nodeId, ?_⟩
    intro hget
    rcases (hFwdIff instId childNodeId nodeId).mp hget with ⟨rec_, hinfo, hc1, hcle, hneq⟩
    unfold graphAssetGetInstanceInfo at hinfo
    split at hinfo
    · cases hinfo
    · rename_i hi0
      split at hinfo
      · rename_i hiLt
        injection hinfo with hrec; subst hrec
        have hIdEq : asset.instances[instId - 1].id = instId := by
          have := hIds (instId - 1) hiLt; omega
        have hFirst1 : 1 ≤ asset.instances[instId - 1].firstNodeId :=
          (hBounds _ (List.getElem_mem hiLt)).1
        rcases hFwd (instId - 1) hiLt (childNodeId - 1) (by omega) with ⟨hpos, horig⟩
        have hposEq : nodeId - 1 = asset.instances[instId - 1].firstNodeId - 1 + (childNodeId - 1) := by omega
        have hnodeNz : nodeId ≠ 0 := by omega
        have hnodeLt : nodeId - 1 < asset.nV := by rw [hposEq]; exact hpos
        unfold graphAssetGetNodeOrigin
        simp only [hnodeNz, ↓reduceIte, hnodeLt, ↓reduceDIte]
        have hFinEq : (⟨nodeId - 1, hnodeLt⟩ : Fin asset.nV) =
            ⟨asset.instances[instId - 1].firstNodeId - 1 + (childNodeId - 1), hpos⟩ :=
          Fin.ext hposEq
        rw [hFinEq, horig, hIdEq]
        have hck : childNodeId - 1 + 1 = childNodeId := by omega
        rw [hck]
      · cases hinfo
  · intro nodeId h1 h2
    have hnz : nodeId ≠ 0 := by omega
    have hlt : nodeId - 1 < asset.nV := by omega
    refine ⟨by unfold graphAssetGetNodeOrigin; simp [hnz, hlt], ?_, ?_⟩
    · constructor
      · intro hz
        rcases hBwd ⟨nodeId - 1, hlt⟩ with ⟨heq0, hout⟩ | ⟨hi1, _, _, _, _, _⟩
        · refine ⟨by rw [heq0], ?_⟩
          intro instId childNodeId hok'
          rcases (hFwdIff instId childNodeId nodeId).mp hok' with ⟨rec_, hinfo, hc1, hcle, hneq⟩
          unfold graphAssetGetInstanceInfo at hinfo
          split at hinfo
          · cases hinfo
          · split at hinfo
            · rename_i hiLt
              injection hinfo with hrec; subst hrec
              have hFirst1 := (hBounds _ (List.getElem_mem hiLt)).1
              exact hout _ (List.getElem_mem hiLt) ⟨by dsimp only; omega, by dsimp only; omega⟩
            · cases hinfo
        · omega
      · intro ⟨_, hno⟩
        exact Classical.byContradiction fun hne0 => by
          rcases hBwd ⟨nodeId - 1, hlt⟩ with ⟨heq0, _⟩ | ⟨hi1, hi2, hiLt, hs1, hs2, hveq⟩
          · exact hne0 (by rw [heq0])
          · have hFirst1 := (hBounds _ (List.getElem_mem hiLt)).1
            have hget : graphAssetGetInstanceNode asset (asset.nodeOrigins ⟨nodeId - 1, hlt⟩).instanceId
                (asset.nodeOrigins ⟨nodeId - 1, hlt⟩).sourceNodeId = .ok nodeId := by
              apply (hFwdIff _ _ _).mpr
              refine ⟨asset.instances[(asset.nodeOrigins ⟨nodeId - 1, hlt⟩).instanceId - 1], ?_, hs1, hs2, by dsimp only at hveq; omega⟩
              unfold graphAssetGetInstanceInfo; simp [hne0, hiLt]
            exact hno _ _ hget
    · intro hne0
      rcases hBwd ⟨nodeId - 1, hlt⟩ with ⟨heq0, _⟩ | ⟨hi1, hi2, hiLt, hs1, hs2, hveq⟩
      · exact False.elim (hne0 (by rw [heq0]))
      · have hFirst1 := (hBounds _ (List.getElem_mem hiLt)).1
        have hinfo : graphAssetGetInstanceInfo asset (asset.nodeOrigins ⟨nodeId - 1, hlt⟩).instanceId =
            .ok asset.instances[(asset.nodeOrigins ⟨nodeId - 1, hlt⟩).instanceId - 1] := by
          unfold graphAssetGetInstanceInfo; simp [hne0, hiLt]
        have hrecEx : ∃ rec_, graphAssetGetInstanceInfo asset (asset.nodeOrigins ⟨nodeId - 1, hlt⟩).instanceId = .ok rec_ ∧
            1 ≤ (asset.nodeOrigins ⟨nodeId - 1, hlt⟩).sourceNodeId ∧
            (asset.nodeOrigins ⟨nodeId - 1, hlt⟩).sourceNodeId ≤ rec_.nodeCount ∧
            nodeId = rec_.firstNodeId + ((asset.nodeOrigins ⟨nodeId - 1, hlt⟩).sourceNodeId - 1) :=
          ⟨_, hinfo, hs1, hs2, by dsimp only at hveq; omega⟩
        exact ⟨(hFwdIff _ _ _).mpr hrecEx, hrecEx⟩
  · refine ⟨hEoLen, ?_⟩
    intro k hk hko
    refine ⟨by unfold graphAssetGetChannelOrigin; simp [hko], ?_⟩
    rcases hChOrig k hk hko with hz | ⟨hi1, hi2, hfo, hto⟩
    · exact Or.inl hz
    · right
      have hiNz : asset.edgeOrigins[k] ≠ 0 := by omega
      have hiLt : asset.edgeOrigins[k] - 1 < asset.instances.length := by omega
      exact ⟨⟨asset.instances[asset.edgeOrigins[k] - 1], by unfold graphAssetGetInstanceInfo; simp [hiNz, hiLt]⟩,
             hfo, hto⟩

/-! ### 2C. Declarative `GraphAssembly`, Nested Subgraph Flattening, Auto-`IN` & Permutation Invariance -/

/-- Declarative unified graph assembly: direct `localNodes` (`1 .. localNodes.length`),
    ordered child `instances` (occupying contiguous blocks after `localNodes`, supporting
    arbitrary nesting depth since every `GraphAsset` may itself contain nested instances),
    and unified direct `channels` (1-based endpoints over the combined node space). -/
structure GraphAssembly (nM nC : Nat) where
  localNodes : List (NodeDef nM nC) := []
  instances  : List (GraphAsset nM nC) := []
  channels   : List RawChannelDesc := []

def instListTotalNodes {nM nC : Nat} : List (GraphAsset nM nC) → Nat
  | [] => 0
  | g :: rest => g.nV + instListTotalNodes rest

def assemblyTotalNodes {nM nC : Nat} (a : GraphAssembly nM nC) : Nat :=
  a.localNodes.length + instListTotalNodes a.instances

def instListLookupNode {nM nC : Nat} :
    (insts : List (GraphAsset nM nC)) → Fin (instListTotalNodes insts) → NodeDef nM nC
  | [], idx => False.elim (Nat.not_lt_zero _ idx.isLt)
  | inst :: rest, idx =>
    if h : idx.val < inst.nV then
      inst.authored.nodes ⟨idx.val, h⟩
    else
      instListLookupNode rest
        ⟨idx.val - inst.nV, by have hlt := idx.isLt; simp only [instListTotalNodes] at hlt; omega⟩

def assemblyLookupNode {nM nC : Nat} (a : GraphAssembly nM nC)
    (idx : Fin (assemblyTotalNodes a)) : NodeDef nM nC :=
  if h : idx.val < a.localNodes.length then
    a.localNodes[idx.val]
  else
    instListLookupNode a.instances
      ⟨idx.val - a.localNodes.length, by have hlt := idx.isLt; simp only [assemblyTotalNodes] at hlt; omega⟩

def instListResolveEndpoint {nM nC : Nat} :
    (insts : List (GraphAsset nM nC)) → (instId childNodeId : Nat) → Option (Fin (instListTotalNodes insts))
  | [], _, _ => none
  | _, 0, _ => none
  | _, _, 0 => none
  | inst :: _, 1, k + 1 =>
    if h : k < inst.nV then
      some ⟨k, by simp only [instListTotalNodes]; omega⟩
    else none
  | inst :: rest, i + 2, k + 1 =>
    match instListResolveEndpoint rest (i + 1) (k + 1) with
    | some sub => some ⟨inst.nV + sub.val, by have hs := sub.isLt; simp only [instListTotalNodes]; omega⟩
    | none => none

def assemblyResolveInstEndpoint {nM nC : Nat} (a : GraphAssembly nM nC)
    (instId childNodeId : Nat) : Option (Fin (assemblyTotalNodes a)) :=
  (instListResolveEndpoint a.instances instId childNodeId).map fun sub =>
    ⟨a.localNodes.length + sub.val, by have hs := sub.isLt; simp only [assemblyTotalNodes]; omega⟩

def instListLiftEdges {nM nC : Nat} :
    (insts : List (GraphAsset nM nC)) → List (EdgeDef (instListTotalNodes insts))
  | [] => []
  | inst :: rest =>
    let localEdges := inst.authored.edges.map (fun e =>
      { fromNode  := ⟨e.fromNode.val, by have hf := e.fromNode.isLt; simp only [instListTotalNodes]; omega⟩
      , toNode    := ⟨e.toNode.val, by have ht := e.toNode.isLt; simp only [instListTotalNodes]; omega⟩
      , exit      := e.exit
      , weight    := e.weight
      , bandwidth := e.bandwidth })
    let tailEdges := (instListLiftEdges rest).map (fun e =>
      { fromNode  := ⟨inst.nV + e.fromNode.val, by have hf := e.fromNode.isLt; simp only [instListTotalNodes]; omega⟩
      , toNode    := ⟨inst.nV + e.toNode.val, by have ht := e.toNode.isLt; simp only [instListTotalNodes]; omega⟩
      , exit      := e.exit
      , weight    := e.weight
      , bandwidth := e.bandwidth })
    localEdges ++ tailEdges

def assemblyLiftInstEdges {nM nC : Nat} (a : GraphAssembly nM nC) :
    List (EdgeDef (assemblyTotalNodes a)) :=
  (instListLiftEdges a.instances).map fun e =>
    { fromNode  := ⟨a.localNodes.length + e.fromNode.val, by have hf := e.fromNode.isLt; simp only [assemblyTotalNodes]; omega⟩
    , toNode    := ⟨a.localNodes.length + e.toNode.val, by have ht := e.toNode.isLt; simp only [assemblyTotalNodes]; omega⟩
    , exit      := e.exit
    , weight    := e.weight
    , bandwidth := e.bandwidth }

def resolveRawChannels (nV : Nat) : List RawChannelDesc → Option (List (EdgeDef nV))
  | [] => some []
  | ch :: rest =>
    if h : 0 < ch.fromNodeId ∧ ch.fromNodeId ≤ nV ∧ 0 < ch.toNodeId ∧ ch.toNodeId ≤ nV then
      match resolveRawChannels nV rest with
      | some tail =>
        some ({ fromNode  := ⟨ch.fromNodeId - 1, by omega⟩
              , toNode    := ⟨ch.toNodeId - 1, by omega⟩
              , exit      := ch.exitKind
              , weight    := ch.weight
              , bandwidth := ch.bandwidth } :: tail)
      | none => none
    else none

/-- Flattens a `GraphAssembly` (mixed local nodes, arbitrarily nested child `GraphAsset`
    instances, and unified direct channels) into a pure `FlowGraph` with zero provenance leakage. -/
def flattenGraphAssembly {nM nC : Nat} (a : GraphAssembly nM nC) :
    Option (FlowGraph nM nC (assemblyTotalNodes a)) :=
  match resolveRawChannels (assemblyTotalNodes a) a.channels with
  | some chEdges =>
    some { nodes := assemblyLookupNode a
         , edges := assemblyLiftInstEdges a ++ chEdges }
  | none => none

/-- Stages a `GraphAssembly` into a fresh `GraphBuilderState`: local nodes first (`1..L`),
    followed by child instances (`L+1..`), followed by direct channels (`instanceId = 0`). -/
def stageGraphAssembly {nM nC : Nat} (ctxId : Nat) (clex : CompiledLexicon nM nC)
    (a : GraphAssembly nM nC) : GraphBuilderState nM nC :=
  let gbLoc : GraphBuilderState nM nC :=
    { contextId := ctxId
    , clex := clex
    , nodes := a.localNodes.map fun nd => { def_ := nd, origin := {} }
    , edges := []
    , instances := [] }
  let gbInst := a.instances.foldl (fun acc child => (stageSameLexiconInstance acc child).1) gbLoc
  let directEdges : List StagedChannel := a.channels.map fun ch => { desc := ch, instanceId := 0 }
  { gbInst with edges := gbInst.edges ++ directEdges }

theorem instListResolveEndpoint_injective {nM nC : Nat} (insts : List (GraphAsset nM nC)) :
    ∀ {i1 k1 i2 k2 : Nat} {v : Fin (instListTotalNodes insts)},
      instListResolveEndpoint insts i1 k1 = some v →
      instListResolveEndpoint insts i2 k2 = some v →
      i1 = i2 ∧ k1 = k2 := by
  induction insts with
  | nil => intro _ _ _ _ _ h1; cases h1
  | cons inst rest ih =>
    intro i1 k1 i2 k2 v h1 h2
    cases i1 with
    | zero => cases h1
    | succ i1' =>
      cases k1 with
      | zero => cases h1
      | succ k1' =>
        cases i2 with
        | zero => cases h2
        | succ i2' =>
          cases k2 with
          | zero => cases h2
          | succ k2' =>
            cases i1' with
            | zero =>
              cases i2' with
              | zero =>
                unfold instListResolveEndpoint at h1 h2
                split at h1
                · split at h2
                  · injection h1 with h1'; injection h2 with h2'
                    have hval : k1' = k2' := congrArg Fin.val (h1'.trans h2'.symm)
                    exact ⟨rfl, congrArg Nat.succ hval⟩
                  · cases h2
                · cases h1
              | succ i2'' =>
                unfold instListResolveEndpoint at h1 h2
                split at h1
                · rename_i hlt1
                  cases hsub : instListResolveEndpoint rest (i2'' + 1) (k2' + 1) with
                  | none => rw [hsub] at h2; cases h2
                  | some sub =>
                    rw [hsub] at h2; injection h1 with h1'; injection h2 with h2'
                    have hval := congrArg Fin.val (h1'.trans h2'.symm)
                    dsimp only at hval; omega
                · cases h1
            | succ i1'' =>
              cases i2' with
              | zero =>
                unfold instListResolveEndpoint at h1 h2
                split at h2
                · rename_i hlt2
                  cases hsub : instListResolveEndpoint rest (i1'' + 1) (k1' + 1) with
                  | none => rw [hsub] at h1; cases h1
                  | some sub =>
                    rw [hsub] at h1; injection h1 with h1'; injection h2 with h2'
                    have hval := congrArg Fin.val (h1'.trans h2'.symm)
                    dsimp only at hval; omega
                · cases h2
              | succ i2'' =>
                unfold instListResolveEndpoint at h1 h2
                cases hs1 : instListResolveEndpoint rest (i1'' + 1) (k1' + 1) with
                | none => rw [hs1] at h1; cases h1
                | some s1 =>
                  cases hs2 : instListResolveEndpoint rest (i2'' + 1) (k2' + 1) with
                  | none => rw [hs2] at h2; cases h2
                  | some s2 =>
                    rw [hs1] at h1; rw [hs2] at h2
                    injection h1 with h1'; injection h2 with h2'
                    have hsval : s1.val = s2.val := by
                      have := congrArg Fin.val (h1'.trans h2'.symm); dsimp only at this; omega
                    have hseq : s1 = s2 := Fin.ext hsval
                    subst hseq
                    have hrec := ih hs1 hs2
                    exact ⟨by omega, hrec.2⟩

private theorem instListLookup_and_internal_inEdges {nM nC : Nat} (insts : List (GraphAsset nM nC)) :
    ∀ (instId nodeId : Nat) (v : Fin (instListTotalNodes insts)),
      instListResolveEndpoint insts instId nodeId = some v →
      ∃ (inst : GraphAsset nM nC) (hk : nodeId - 1 < inst.nV),
        insts[instId - 1]? = some inst ∧
        instListLookupNode insts v = inst.authored.nodes ⟨nodeId - 1, hk⟩ ∧
        ((∃ e ∈ instListLiftEdges insts, e.toNode = v) ↔
         (∃ e ∈ inst.authored.edges, e.toNode = ⟨nodeId - 1, hk⟩)) := by
  induction insts with
  | nil => intro _ _ _ h; cases h
  | cons inst rest ih =>
    intro instId nodeId v hv
    cases instId with
    | zero => cases hv
    | succ i' =>
      cases nodeId with
      | zero => cases hv
      | succ k' =>
        cases i' with
        | zero =>
          unfold instListResolveEndpoint at hv
          split at hv
          · rename_i hlt
            injection hv with hv'; subst hv'
            refine ⟨inst, hlt, rfl, ?_, ?_⟩
            · simp only [instListLookupNode, hlt, ↓reduceDIte]; congr 1
            · simp only [instListLiftEdges, List.mem_append, List.mem_map]
              constructor
              · rintro ⟨e, (⟨e0, he0, rfl⟩ | ⟨e0, _, rfl⟩), hto⟩
                · exact ⟨e0, he0, Fin.ext (by have hvval := congrArg Fin.val hto; dsimp only at hvval ⊢; omega)⟩
                · have hvval := congrArg Fin.val hto; dsimp only at hvval; omega
              · rintro ⟨e0, he0, hto⟩
                exact ⟨_, Or.inl ⟨e0, he0, rfl⟩, Fin.ext (by have hvval := congrArg Fin.val hto; dsimp only at hvval ⊢; omega)⟩
          · cases hv
        | succ i'' =>
          unfold instListResolveEndpoint at hv
          cases hsub : instListResolveEndpoint rest (i'' + 1) (k' + 1) with
          | none => rw [hsub] at hv; cases hv
          | some sub =>
            rw [hsub] at hv; injection hv with hv'; subst hv'
            rcases ih (i'' + 1) (k' + 1) sub hsub with ⟨srcInst, hk, hget, hnode, hin⟩
            refine ⟨srcInst, hk, ?_, ?_, ?_⟩
            · simpa using hget
            · have hnotlt : ¬ (inst.nV + sub.val < inst.nV) := by omega
              simp only [instListLookupNode, hnotlt, ↓reduceDIte]
              have heqSub : (⟨inst.nV + sub.val - inst.nV, by have := sub.isLt; omega⟩ : Fin (instListTotalNodes rest)) = sub :=
                Fin.ext (by dsimp only; omega)
              rw [heqSub]; exact hnode
            · simp only [instListLiftEdges, List.mem_append, List.mem_map]
              rw [← hin]
              constructor
              · rintro ⟨e, (⟨e0, _, rfl⟩ | ⟨e0, he0, rfl⟩), hto⟩
                · have := e0.toNode.isLt; have hvval := congrArg Fin.val hto; dsimp only at hvval; omega
                · exact ⟨e0, he0, Fin.ext (by have hvval := congrArg Fin.val hto; dsimp only at hvval; omega)⟩
              · rintro ⟨e0, he0, hto⟩
                exact ⟨_, Or.inr ⟨e0, he0, rfl⟩, Fin.ext (by dsimp only; rw [hto])⟩

private theorem mem_resolveRawChannels_toNode_iff (nV : Nat)
    (chs : List RawChannelDesc) (es : List (EdgeDef nV))
    (hres : resolveRawChannels nV chs = some es) (v : Fin nV) :
    (∃ e ∈ es, e.toNode = v) ↔ (∃ ch ∈ chs, ch.toNodeId = v.val + 1) := by
  induction chs generalizing es with
  | nil => cases hres; simp
  | cons ch0 chs ih =>
    unfold resolveRawChannels at hres
    split at hres
    · rename_i hbd
      cases ht : resolveRawChannels nV chs with
      | none => simp [ht] at hres
      | some tail =>
        simp only [ht, Option.some.injEq] at hres
        subst hres
        constructor
        · rintro ⟨e, he, hto⟩
          cases he with
          | head =>
            have hval := congrArg Fin.val hto; dsimp only at hval
            exact ⟨ch0, List.Mem.head _, by omega⟩
          | tail _ hmem =>
            rcases (ih tail ht).mp ⟨e, hmem, hto⟩ with ⟨ch, hch, hEq⟩
            exact ⟨ch, List.Mem.tail _ hch, hEq⟩
        · rintro ⟨ch, hch, hEq⟩
          cases hch with
          | head =>
            exact ⟨_, List.Mem.head _, Fin.ext (by dsimp only; omega)⟩
          | tail _ hmem =>
            rcases (ih tail ht).mpr ⟨ch, hmem, hEq⟩ with ⟨e, he, hto⟩
            exact ⟨e, List.Mem.tail _ he, hto⟩
    · cases hres

/-- Complete Bidirectional Auto-`IN` Deduction for Unified `GraphAssembly` (local nodes +
    arbitrarily nested child `GraphAsset` instances + unified direct channels):
    1. A direct local node `k < a.localNodes.length` is an automatic `IN` entry iff it has
       `conceptId = none` and no direct channel targets `k + 1`.
    2. An instantiated node `(instId, childNodeId) ↦ v` from child `GraphAsset` `inst` is an
       automatic `IN` entry iff `childNodeId` is an automatic `IN` entry of `inst.authored` AND
       no direct channel targets `v.val + 1`! -/
theorem flattenGraphAssembly_autoIn_iff {nM nC : Nat} (a : GraphAssembly nM nC)
    (fg : FlowGraph nM nC (assemblyTotalNodes a))
    (hflat : flattenGraphAssembly a = some fg) :
    (∀ (k : Nat) (hk : k < a.localNodes.length),
      let v : Fin (assemblyTotalNodes a) := ⟨k, by simp only [assemblyTotalNodes]; omega⟩
      v ∈ autoInNodes fg ↔
        (a.localNodes[k].conceptId.isNone = true ∧ ∀ ch ∈ a.channels, ch.toNodeId ≠ k + 1)) ∧
    (∀ (instId childNodeId : Nat) (v : Fin (assemblyTotalNodes a)),
      assemblyResolveInstEndpoint a instId childNodeId = some v →
      ∃ (inst : GraphAsset nM nC) (hk : childNodeId - 1 < inst.nV),
        a.instances[instId - 1]? = some inst ∧
        (v ∈ autoInNodes fg ↔
          (⟨childNodeId - 1, hk⟩ ∈ autoInNodes inst.authored ∧
           ∀ ch ∈ a.channels, ch.toNodeId ≠ v.val + 1))) := by
  unfold flattenGraphAssembly at hflat
  cases hrc : resolveRawChannels (assemblyTotalNodes a) a.channels with
  | none => simp [hrc] at hflat
  | some chEdges =>
    simp only [hrc, Option.some.injEq] at hflat
    subst hflat
    have hauto_iff : ∀ {nV : Nat} (g : FlowGraph nM nC nV) (u : Fin nV),
        u ∈ autoInNodes g ↔ (g.nodes u).conceptId.isNone = true ∧ ¬ (∃ e ∈ g.edges, e.toNode = u) := by
      intro nV g u
      unfold autoInNodes inEdges
      rw [List.mem_filter]
      simp only [List.mem_finRange, true_and, Bool.and_eq_true, List.isEmpty_iff]
      constructor
      · intro ⟨hc, hemp⟩
        refine ⟨hc, ?_⟩
        rintro ⟨e, he, hto⟩
        have hm : e ∈ g.edges.filter (fun e => decide (e.toNode = u)) :=
          List.mem_filter.mpr ⟨he, decide_eq_true hto⟩
        rw [hemp] at hm; cases hm
      · intro ⟨hc, hno⟩
        refine ⟨hc, ?_⟩
        cases hf : g.edges.filter (fun e => decide (e.toNode = u)) with
        | nil => rfl
        | cons e _ =>
          have hm : e ∈ g.edges.filter (fun e => decide (e.toNode = u)) := by rw [hf]; exact List.Mem.head _
          rw [List.mem_filter] at hm
          exact False.elim (hno ⟨e, hm.1, of_decide_eq_true hm.2⟩)
    refine ⟨?_, ?_⟩
    · intro k hk
      dsimp only
      let v : Fin (assemblyTotalNodes a) := ⟨k, by simp only [assemblyTotalNodes]; omega⟩
      change v ∈ autoInNodes { nodes := assemblyLookupNode a, edges := assemblyLiftInstEdges a ++ chEdges } ↔ _
      rw [hauto_iff]
      dsimp only
      have hnd : assemblyLookupNode a v = a.localNodes[k] := by
        unfold assemblyLookupNode; simp [v, hk]
      rw [hnd]
      have hnoInstEdge : ¬ ∃ e ∈ assemblyLiftInstEdges a, e.toNode = v := by
        rintro ⟨e, he, hto⟩
        unfold assemblyLiftInstEdges at he
        rcases List.mem_map.mp he with ⟨e0, _, rfl⟩
        have hval := congrArg Fin.val hto; dsimp only [v] at hval; omega
      have hchIff := mem_resolveRawChannels_toNode_iff (assemblyTotalNodes a) a.channels chEdges hrc v
      constructor
      · intro ⟨hc, hno⟩
        refine ⟨hc, fun ch hch hEq => hno ?_⟩
        rcases hchIff.mpr ⟨ch, hch, hEq⟩ with ⟨e, he, hto⟩
        exact ⟨e, List.mem_append_right _ he, hto⟩
      · intro ⟨hc, hnoCh⟩
        refine ⟨hc, ?_⟩
        rintro ⟨e, he, hto⟩
        rw [List.mem_append] at he
        rcases he with h1 | h2
        · exact hnoInstEdge ⟨e, h1, hto⟩
        · rcases hchIff.mp ⟨e, h2, hto⟩ with ⟨ch, hch, hEq⟩
          exact hnoCh ch hch hEq
    · intro instId childNodeId v hv
      unfold assemblyResolveInstEndpoint at hv
      cases hsub : instListResolveEndpoint a.instances instId childNodeId with
      | none => simp [hsub] at hv
      | some sub =>
        simp only [hsub, Option.map_some, Option.some.injEq] at hv
        subst hv
        rcases instListLookup_and_internal_inEdges a.instances instId childNodeId sub hsub with
          ⟨inst, hk, hget, hnode, hin⟩
        refine ⟨inst, hk, hget, ?_⟩
        let vFin : Fin (assemblyTotalNodes a) :=
          ⟨a.localNodes.length + sub.val, by have hs := sub.isLt; simp only [assemblyTotalNodes]; omega⟩
        change vFin ∈ autoInNodes { nodes := assemblyLookupNode a, edges := assemblyLiftInstEdges a ++ chEdges } ↔ _
        rw [hauto_iff, hauto_iff]
        dsimp only
        have hnd : assemblyLookupNode a vFin = inst.authored.nodes ⟨childNodeId - 1, hk⟩ := by
          unfold assemblyLookupNode
          have hnotlt : ¬ (a.localNodes.length + sub.val < a.localNodes.length) := by omega
          simp only [vFin, hnotlt, ↓reduceDIte]
          have hSubEq : (⟨a.localNodes.length + sub.val - a.localNodes.length,
              by have hs := sub.isLt; omega⟩ : Fin (instListTotalNodes a.instances)) = sub :=
            Fin.ext (by dsimp only; omega)
          rw [hSubEq, hnode]
        rw [hnd]
        have hLiftIff : (∃ e ∈ assemblyLiftInstEdges a, e.toNode = vFin) ↔
            (∃ e ∈ instListLiftEdges a.instances, e.toNode = sub) := by
          unfold assemblyLiftInstEdges
          simp only [List.mem_map]
          constructor
          · rintro ⟨_, ⟨e0, he0, rfl⟩, hto⟩
            have hval := congrArg Fin.val hto; dsimp only [vFin] at hval
            exact ⟨e0, he0, Fin.ext (by omega)⟩
          · rintro ⟨e0, he0, hto⟩
            exact ⟨_, ⟨e0, he0, rfl⟩, Fin.ext (by dsimp only [vFin]; rw [hto])⟩
        have hchIff := mem_resolveRawChannels_toNode_iff (assemblyTotalNodes a) a.channels chEdges hrc vFin
        constructor
        · intro ⟨hc, hno⟩
          refine ⟨⟨hc, ?_⟩, fun ch hch hEq => hno ?_⟩
          · intro hex
            rcases hLiftIff.mpr (hin.mpr hex) with ⟨e, he, hto⟩
            exact hno ⟨e, List.mem_append_left _ he, hto⟩
          · rcases hchIff.mpr ⟨ch, hch, hEq⟩ with ⟨e, he, hto⟩
            exact ⟨e, List.mem_append_right _ he, hto⟩
        · intro ⟨⟨hc, hnoInt⟩, hnoCh⟩
          refine ⟨hc, ?_⟩
          rintro ⟨e, he, hto⟩
          rw [List.mem_append] at he
          rcases he with h1 | h2
          · exact hnoInt (hin.mp (hLiftIff.mp ⟨e, h1, hto⟩))
          · rcases hchIff.mp ⟨e, h2, hto⟩ with ⟨ch, hch, hEq⟩
            exact hnoCh ch hch hEq

/-- Graph Orthogonality & Direct-vs-Nested Flattening Runtime Equivalence:
    under the explicit premise `hAuthEq : asset.authored = manualFg` (i.e., given that the built
    `GraphAsset` produced by `graphBuilderBuild gb` has a flattened `authored` `FlowGraph` equal
    to a directly authored `FlowGraph` `manualFg` with zero instances and `(0, 0)` provenance),
    both yield the **identical** `compiled` `CoreGraph` (with zero provenance leakage) and
    **identical `(world, run)` trajectories** across every World, Adapter, configuration, and
    execution schedule. -/
theorem graph_flattening_runtime_equiv {nM nC : Nat}
    (gb : GraphBuilderState nM nC) (asset : GraphAsset nM nC)
    (hbuild : graphBuilderBuild gb = .ok asset)
    (manualFg : FlowGraph nM nC asset.nV)
    (hAuthEq : asset.authored = manualFg)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × Rat)) :
    asset.compiled = compileCoreGraphOption gb.clex manualFg ∧
    ∀ cg, asset.compiled = some cg →
      ∀ cgMan, compileCoreGraphOption gb.clex manualFg = some cgMan →
        cg = cgMan ∧
        let rBuilt := runStepsCore gb.clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
        let rMan := runStepsCore gb.clex cgMan adp cfg (createRunCore cgMan w0 initLocus sourceTag runId) schedule
        rBuilt.world = rMan.world ∧ rBuilt.run = rMan.run := by
  have hcomp := (graphBuilderBuild_sound gb).2 asset hbuild |>.2.2.2.2.2.1
  rw [hAuthEq] at hcomp
  refine ⟨hcomp, ?_⟩
  intro cg h1 cgMan h2
  rw [hcomp] at h1
  rw [h1] at h2
  injection h2 with heq
  subst heq
  exact ⟨rfl, rfl, rfl⟩

/-! ### Instance-Order Permutation Invariance (`FlowGraphIso` → `canonicalAutoInNodes_iso_equivariant`) -/

def swapTwoInstanceNodeId (L n1 n2 : Nat) (nodeId : Nat) : Nat :=
  if nodeId = 0 then 0
  else if nodeId ≤ L then nodeId
  else if nodeId ≤ L + n1 then nodeId + n2
  else if nodeId ≤ L + n1 + n2 then nodeId - n1
  else nodeId

def swapFirstTwoAssemblyChannels (L n1 n2 : Nat) (chs : List RawChannelDesc) : List RawChannelDesc :=
  chs.map fun ch =>
    { ch with
      fromNodeId := swapTwoInstanceNodeId L n1 n2 ch.fromNodeId
    , toNodeId   := swapTwoInstanceNodeId L n1 n2 ch.toNodeId }

/-- Adjacent block-swap permutation on `Fin nTot` swapping contiguous blocks `[off, off + n1)`
    and `[off + n1, off + n1 + n2)` while fixing all indices `< off` and `≥ off + n1 + n2`. -/
def swapAdjFin (off n1 n2 nTot : Nat) (h : off + n1 + n2 ≤ nTot) (v : Fin nTot) : Fin nTot :=
  if h0 : v.val < off then v
  else if h1 : v.val < off + n1 then ⟨v.val + n2, by omega⟩
  else if h2 : v.val < off + n1 + n2 then ⟨v.val - n1, by omega⟩
  else v

theorem swapAdjFin_inv (off n1 n2 nTot : Nat) (h : off + n1 + n2 ≤ nTot) (v : Fin nTot) :
    swapAdjFin off n2 n1 nTot (by omega) (swapAdjFin off n1 n2 nTot h v) = v := by
  unfold swapAdjFin
  by_cases h0 : v.val < off
  · simp only [h0, ↓reduceDIte]
  · by_cases h1 : v.val < off + n1
    · have hn0 : ¬ (v.val + n2 < off) := by omega
      have hn1 : ¬ (v.val + n2 < off + n2) := by omega
      have hl2 : v.val + n2 < off + n2 + n1 := by omega
      simp only [h0, h1, ↓reduceDIte, hn0, hn1, hl2]
      apply Fin.ext; dsimp only; omega
    · by_cases h2 : v.val < off + n1 + n2
      · have hn0 : ¬ (v.val - n1 < off) := by omega
        have hl1 : v.val - n1 < off + n2 := by omega
        simp only [h0, h1, h2, ↓reduceDIte, hn0, hl1]
        apply Fin.ext; dsimp only; omega
      · have hn1 : ¬ (v.val < off + n2) := by omega
        have hn2 : ¬ (v.val < off + n2 + n1) := by omega
        simp only [h0, h1, h2, ↓reduceDIte, hn1, hn2]

private theorem swapAdjFin_bijective (off n1 n2 nTot : Nat) (h : off + n1 + n2 ≤ nTot) :
    Function.Injective (swapAdjFin off n1 n2 nTot h) ∧
    Function.Surjective (swapAdjFin off n1 n2 nTot h) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hinv := congrArg (swapAdjFin off n2 n1 nTot (by omega)) hxy
    rwa [swapAdjFin_inv, swapAdjFin_inv] at hinv
  · intro y
    exact ⟨swapAdjFin off n2 n1 nTot (by omega) y, swapAdjFin_inv off n2 n1 nTot (by omega) y⟩

theorem instListTotalNodes_append {nM nC : Nat} (xs ys : List (GraphAsset nM nC)) :
    instListTotalNodes (xs ++ ys) = instListTotalNodes xs + instListTotalNodes ys := by
  induction xs with
  | nil => simp [instListTotalNodes]
  | cons x rest ih =>
    simp only [List.cons_append, instListTotalNodes, ih, Nat.add_assoc]

private theorem instListLookupNode_append_left {nM nC : Nat}
    (xs ys : List (GraphAsset nM nC)) (idx : Fin (instListTotalNodes (xs ++ ys)))
    (hlt : idx.val < instListTotalNodes xs) :
    instListLookupNode (xs ++ ys) idx = instListLookupNode xs ⟨idx.val, hlt⟩ := by
  induction xs with
  | nil => exact False.elim (Nat.not_lt_zero _ hlt)
  | cons x rest ih =>
    simp only [List.cons_append, instListLookupNode]
    by_cases h : idx.val < x.nV
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hlt' : idx.val - x.nV < instListTotalNodes rest := by
        simp only [instListTotalNodes] at hlt; omega
      exact ih ⟨idx.val - x.nV, by have := idx.isLt; simp only [List.cons_append, instListTotalNodes] at this; omega⟩ hlt'

private theorem instListLookupNode_append_right {nM nC : Nat}
    (xs ys : List (GraphAsset nM nC)) (idx : Fin (instListTotalNodes (xs ++ ys)))
    (hge : instListTotalNodes xs ≤ idx.val) :
    instListLookupNode (xs ++ ys) idx =
      instListLookupNode ys
        ⟨idx.val - instListTotalNodes xs, by
          have hlt : idx.val < instListTotalNodes xs + instListTotalNodes ys := by
            rw [← instListTotalNodes_append]; exact idx.isLt
          omega⟩ := by
  induction xs with
  | nil =>
    simp only [List.nil_append, instListTotalNodes, Nat.sub_zero]
    congr 1
  | cons x rest ih =>
    simp only [List.cons_append, instListLookupNode]
    have hnot : ¬ (idx.val < x.nV) := by simp only [instListTotalNodes] at hge; omega
    simp only [hnot, ↓reduceDIte]
    have hge' : instListTotalNodes rest ≤ idx.val - x.nV := by
      simp only [instListTotalNodes] at hge; omega
    have hsub := ih ⟨idx.val - x.nV, by have := idx.isLt; simp only [List.cons_append, instListTotalNodes] at this; omega⟩ hge'
    rw [hsub]
    congr 1; apply Fin.ext; dsimp only [instListTotalNodes]; omega

private theorem instListLiftEdges_append {nM nC : Nat} (xs ys : List (GraphAsset nM nC)) :
    instListLiftEdges (xs ++ ys) =
      (instListLiftEdges xs).map (fun e =>
        { fromNode  := ⟨e.fromNode.val, by have := e.fromNode.isLt; rw [instListTotalNodes_append]; omega⟩
        , toNode    := ⟨e.toNode.val, by have := e.toNode.isLt; rw [instListTotalNodes_append]; omega⟩
        , exit      := e.exit, weight := e.weight, bandwidth := e.bandwidth }) ++
      (instListLiftEdges ys).map (fun e =>
        { fromNode  := ⟨instListTotalNodes xs + e.fromNode.val, by have := e.fromNode.isLt; rw [instListTotalNodes_append]; omega⟩
        , toNode    := ⟨instListTotalNodes xs + e.toNode.val, by have := e.toNode.isLt; rw [instListTotalNodes_append]; omega⟩
        , exit      := e.exit, weight := e.weight, bandwidth := e.bandwidth }) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, instListLiftEdges, List.map_nil, instListTotalNodes, Nat.zero_add]
    induction instListLiftEdges ys with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by cases e; simp, ih⟩
  | cons x rest ih =>
    simp only [List.cons_append, instListLiftEdges, ih, List.map_append, List.map_map, List.append_assoc]
    congr 1
    · congr 1
      apply List.map_congr_left; intro e _
      simp only [Function.comp]
      congr 1 <;> (apply Fin.ext; dsimp only [instListTotalNodes]; omega)

theorem assemblyTotalNodes_prefix_bound {nM nC : Nat}
    (localNodes : List (NodeDef nM nC))
    (pre : List (GraphAsset nM nC))
    (i1 i2 : GraphAsset nM nC) (suf : List (GraphAsset nM nC)) (chs : List RawChannelDesc) :
    localNodes.length + instListTotalNodes pre + i1.nV + i2.nV ≤
    assemblyTotalNodes { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf, channels := chs } := by
  simp only [assemblyTotalNodes, instListTotalNodes_append, instListTotalNodes]; omega

theorem assemblyTotalNodes_swap {nM nC : Nat}
    (localNodes : List (NodeDef nM nC))
    (pre : List (GraphAsset nM nC))
    (i1 i2 : GraphAsset nM nC) (suf : List (GraphAsset nM nC)) (chs1 chs2 : List RawChannelDesc) :
    assemblyTotalNodes { localNodes := localNodes, instances := pre ++ i2 :: i1 :: suf, channels := chs2 } =
    assemblyTotalNodes { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf, channels := chs1 } := by
  simp only [assemblyTotalNodes, instListTotalNodes_append, instListTotalNodes]; omega

/-- Swapping ANY two adjacent child `GraphAsset` instances across an arbitrary prefix `pre` and
    suffix `suf` (`pre ++ i1 :: i2 :: suf` → `pre ++ i2 :: i1 :: suf`) in a unified `GraphAssembly`
    (preserving arbitrary local nodes `localNodes` and prefix instances `pre`, and remapping
    unified channel endpoints across offset `off = localNodes.length + instListTotalNodes pre`
    via `swapFirstTwoAssemblyChannels`) induces a genuine `FlowGraphIso` with explicit block-swap
    bijection `π = swapAdjFin off i1.nV i2.nV`. Consequently, under the premise that the
    automatic `IN` entries have pairwise distinct topological signatures
    (`((autoInNodes fg1).map (topoSig clex fg1 _)).Nodup`), `canonicalAutoInNodes_iso_equivariant`
    guarantees that canonical topological entry order for automatic `IN` openings is preserved
    identically. -/
theorem assembly_swap_instances_iso {nM nC : Nat}
    (localNodes : List (NodeDef nM nC))
    (pre : List (GraphAsset nM nC))
    (i1 i2 : GraphAsset nM nC) (suf : List (GraphAsset nM nC))
    (channels : List RawChannelDesc)
    (fg1 : FlowGraph nM nC (assemblyTotalNodes { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf, channels := channels }))
    (hflat1 : flattenGraphAssembly { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf, channels := channels } = some fg1) :
    let off := localNodes.length + instListTotalNodes pre
    let a2 : GraphAssembly nM nC :=
      { localNodes := localNodes, instances := pre ++ i2 :: i1 :: suf
      , channels := swapFirstTwoAssemblyChannels off i1.nV i2.nV channels }
    ∃ fg2 : FlowGraph nM nC (assemblyTotalNodes a2),
      flattenGraphAssembly a2 = some fg2 ∧
      FlowGraphIso fg1
        (cast (congrArg (FlowGraph nM nC) (assemblyTotalNodes_swap localNodes pre i1 i2 suf channels a2.channels)) fg2)
        (swapAdjFin off i1.nV i2.nV _ (assemblyTotalNodes_prefix_bound localNodes pre i1 i2 suf channels)) := by
  unfold flattenGraphAssembly at hflat1
  let off := localNodes.length + instListTotalNodes pre
  let a1 : GraphAssembly nM nC :=
    { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf, channels := channels }
  let a2 : GraphAssembly nM nC :=
    { localNodes := localNodes, instances := pre ++ i2 :: i1 :: suf
    , channels := swapFirstTwoAssemblyChannels off i1.nV i2.nV channels }
  have hEqTot : assemblyTotalNodes a2 = assemblyTotalNodes a1 :=
    assemblyTotalNodes_swap localNodes pre i1 i2 suf channels a2.channels
  have hBound : off + i1.nV + i2.nV ≤ assemblyTotalNodes a1 :=
    assemblyTotalNodes_prefix_bound localNodes pre i1 i2 suf channels
  let π : Fin (assemblyTotalNodes a1) → Fin (assemblyTotalNodes a1) :=
    swapAdjFin off i1.nV i2.nV (assemblyTotalNodes a1) hBound
  let π2 : Fin (assemblyTotalNodes a1) → Fin (assemblyTotalNodes a2) :=
    fun v => ⟨(π v).val, by rw [hEqTot]; exact (π v).isLt⟩
  cases hrc : resolveRawChannels (assemblyTotalNodes a1) channels with
  | none => simp [a1, hrc] at hflat1
  | some chEdges1 =>
    simp only [a1, hrc, Option.some.injEq] at hflat1
    subst hflat1
    have hSwapId : ∀ (nid : Nat) (h1 : 0 < nid) (h2 : nid ≤ assemblyTotalNodes a1),
        let nid' := swapTwoInstanceNodeId off i1.nV i2.nV nid
        0 < nid' ∧ nid' ≤ assemblyTotalNodes a2 ∧
        (∀ hlt : nid' - 1 < assemblyTotalNodes a2, (⟨nid' - 1, hlt⟩ : Fin (assemblyTotalNodes a2)) = π2 ⟨nid - 1, by omega⟩) := by
      intro nid h1 h2
      dsimp only [swapTwoInstanceNodeId, π2, π, swapAdjFin]
      have hnz : nid ≠ 0 := by omega
      simp only [hnz, ↓reduceIte]
      by_cases hL : nid ≤ off
      · have hL' : nid - 1 < off := by omega
        simp only [hL, ↓reduceIte, hL', ↓reduceDIte]
        exact ⟨by omega, by rw [hEqTot]; exact h2, fun _ => trivial⟩
      · have hL' : ¬ (nid - 1 < off) := by omega
        by_cases h1b : nid ≤ off + i1.nV
        · have h1b' : nid - 1 < off + i1.nV := by omega
          simp only [hL, h1b, ↓reduceIte, hL', h1b', ↓reduceDIte]
          exact ⟨by omega, by rw [hEqTot]; omega, fun _ => Fin.ext (by dsimp only; omega)⟩
        · have h1b' : ¬ (nid - 1 < off + i1.nV) := by omega
          by_cases h2b : nid ≤ off + i1.nV + i2.nV
          · have h2b' : nid - 1 < off + i1.nV + i2.nV := by omega
            simp only [hL, h1b, h2b, ↓reduceIte, hL', h1b', h2b', ↓reduceDIte]
            exact ⟨by omega, by rw [hEqTot]; omega, fun _ => Fin.ext (by dsimp only; omega)⟩
          · have h2b' : ¬ (nid - 1 < off + i1.nV + i2.nV) := by omega
            simp only [hL, h1b, h2b, ↓reduceIte, hL', h1b', h2b', ↓reduceDIte]
            exact ⟨by omega, by rw [hEqTot]; exact h2, fun _ => trivial⟩
    have hmapChs : ∀ (chs : List RawChannelDesc) (es : List (EdgeDef (assemblyTotalNodes a1))),
        resolveRawChannels (assemblyTotalNodes a1) chs = some es →
        resolveRawChannels (assemblyTotalNodes a2) (swapFirstTwoAssemblyChannels off i1.nV i2.nV chs) =
          some (es.map (fun e => { fromNode := π2 e.fromNode, toNode := π2 e.toNode
                                 , exit := e.exit, weight := e.weight, bandwidth := e.bandwidth })) := by
      intro chs; induction chs with
      | nil => intro es h; cases h; rfl
      | cons ch restCh ih =>
        intro es h; unfold resolveRawChannels at h
        split at h
        · rename_i hbd
          cases ht : resolveRawChannels (assemblyTotalNodes a1) restCh with
          | none => simp [ht] at h
          | some tail =>
            simp only [ht, Option.some.injEq] at h; subst h
            have hsub := ih tail ht
            have hf := hSwapId ch.fromNodeId hbd.1 hbd.2.1
            have ht' := hSwapId ch.toNodeId hbd.2.2.1 hbd.2.2.2
            unfold swapFirstTwoAssemblyChannels at hsub ⊢
            simp only [List.map_cons, resolveRawChannels]
            have hcond : 0 < swapTwoInstanceNodeId off i1.nV i2.nV ch.fromNodeId ∧
                         swapTwoInstanceNodeId off i1.nV i2.nV ch.fromNodeId ≤ assemblyTotalNodes a2 ∧
                         0 < swapTwoInstanceNodeId off i1.nV i2.nV ch.toNodeId ∧
                         swapTwoInstanceNodeId off i1.nV i2.nV ch.toNodeId ≤ assemblyTotalNodes a2 :=
              ⟨hf.1, hf.2.1, ht'.1, ht'.2.1⟩
            simp only [hcond, ↓reduceDIte, hsub, Option.some.injEq, List.cons.injEq, and_true]
            congr 1
            · exact hf.2.2 _
            · exact ht'.2.2 _
        · cases h
    have hrc2 := hmapChs channels chEdges1 hrc
    refine ⟨{ nodes := assemblyLookupNode a2
            , edges := assemblyLiftInstEdges a2 ++
                       chEdges1.map (fun e => { fromNode := π2 e.fromNode, toNode := π2 e.toNode
                                              , exit := e.exit, weight := e.weight, bandwidth := e.bandwidth }) },
            by
              unfold flattenGraphAssembly
              change (match resolveRawChannels (assemblyTotalNodes a2) a2.channels with
                      | some chEdges => some ({ nodes := assemblyLookupNode a2, edges := assemblyLiftInstEdges a2 ++ chEdges } : FlowGraph nM nC (assemblyTotalNodes a2))
                      | none => none) = _
              rw [hrc2], ?_⟩
    have hiso_gen : ∀ (n1 n2 : Nat) (hEq : n2 = n1)
        (g1 : FlowGraph nM nC n1) (g2 : FlowGraph nM nC n2) (f : Fin n1 → Fin n1),
        let f2 : Fin n1 → Fin n2 := fun v => ⟨(f v).val, by rw [hEq]; exact (f v).isLt⟩
        Function.Injective f → Function.Surjective f →
        (∀ v, g2.nodes (f2 v) = g1.nodes v) →
        List.Perm g2.edges (g1.edges.map (fun e =>
          { fromNode := f2 e.fromNode, toNode := f2 e.toNode, exit := e.exit, weight := e.weight, bandwidth := e.bandwidth })) →
        FlowGraphIso g1 (cast (congrArg (FlowGraph nM nC) hEq) g2) f := by
      intro n1 n2 hEq; subst hEq
      intro g1 g2 f f2 hInj hSurj hNd hPerm
      have hf2 : f2 = f := by funext v; rfl
      rw [hf2] at hNd hPerm
      refine ⟨⟨hInj, hSurj⟩, hNd, ?_, ?_⟩
      · have hPerm' : g2.edges.Perm (g1.edges.map (mapEdgeIso f)) := hPerm
        have hp := List.Perm.filter (fun e => decide (0 < e.weight)) hPerm'
        have hmf : ∀ (es : List (EdgeDef n2)),
            (es.map (mapEdgeIso f)).filter (fun e => decide (0 < e.weight)) =
            (es.filter (fun e => decide (0 < e.weight))).map (mapEdgeIso f) := by
          intro es; induction es with
          | nil => rfl
          | cons e es ihe =>
            simp only [List.map_cons, List.filter]
            have hw : (mapEdgeIso f e).weight = e.weight := rfl
            rw [hw]
            cases decide (0 < e.weight) <;> simp [ihe]
        rw [hmf] at hp; exact hp
      · intro v; unfold inEdges
        have hPerm' : g2.edges.Perm (g1.edges.map (mapEdgeIso f)) := hPerm
        have hp := List.Perm.filter (fun e => decide (e.toNode = f v)) hPerm'
        have hmf : ∀ (es : List (EdgeDef n2)),
            (es.map (mapEdgeIso f)).filter (fun e => decide (e.toNode = f v)) =
            (es.filter (fun e => decide (e.toNode = v))).map (mapEdgeIso f) := by
          intro es; induction es with
          | nil => rfl
          | cons e es ihe =>
            simp only [List.map_cons, List.filter]
            have hto : (mapEdgeIso f e).toNode = f e.toNode := rfl
            rw [hto]
            have hdec : decide (f e.toNode = f v) = decide (e.toNode = v) := by
              by_cases h : e.toNode = v
              · subst h; simp
              · have hne : f e.toNode ≠ f v := fun he => h (hInj he)
                simp [h, hne]
            rw [hdec]
            cases decide (e.toNode = v) <;> simp [ihe]
        rw [hmf] at hp
        have hlen := hp.length_eq; rw [List.length_map] at hlen
        cases h2 : g2.edges.filter (fun e => decide (e.toNode = f v)) <;>
        cases h1 : g1.edges.filter (fun e => decide (e.toNode = v)) <;>
          simp [h1, h2] at hlen ⊢
    apply hiso_gen _ _ hEqTot _ _ π (swapAdjFin_bijective off i1.nV i2.nV _ hBound).1
      (swapAdjFin_bijective off i1.nV i2.nV _ hBound).2
    · intro v; dsimp only [π2, π, swapAdjFin, assemblyLookupNode, a2, a1]
      by_cases h0 : v.val < off
      · simp only [h0, ↓reduceDIte]
        by_cases hLoc : v.val < localNodes.length
        · simp only [hLoc, ↓reduceDIte]
        · simp only [hLoc, ↓reduceDIte]
          have hPreLt : v.val - localNodes.length < instListTotalNodes pre := by omega
          rw [instListLookupNode_append_left pre (i2 :: i1 :: suf) _ hPreLt,
              instListLookupNode_append_left pre (i1 :: i2 :: suf) _ hPreLt]
      · have hNotLoc1 : ¬ (v.val < localNodes.length) := by omega
        by_cases h1 : v.val < off + i1.nV
        · have hnLoc2 : ¬ (v.val + i2.nV < localNodes.length) := by omega
          have hGe1 : instListTotalNodes pre ≤ v.val - localNodes.length := by omega
          have hGe2 : instListTotalNodes pre ≤ v.val + i2.nV - localNodes.length := by omega
          simp only [h0, h1, ↓reduceDIte, hNotLoc1, hnLoc2]
          rw [instListLookupNode_append_right pre (i2 :: i1 :: suf) _ hGe2,
              instListLookupNode_append_right pre (i1 :: i2 :: suf) _ hGe1]
          have hn2 : ¬ (v.val + i2.nV - localNodes.length - instListTotalNodes pre < i2.nV) := by omega
          have hl1 : v.val + i2.nV - localNodes.length - instListTotalNodes pre - i2.nV < i1.nV := by omega
          have hl1' : v.val - localNodes.length - instListTotalNodes pre < i1.nV := by omega
          simp only [instListLookupNode, hn2, hl1, hl1', ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · by_cases h2 : v.val < off + i1.nV + i2.nV
          · have hnLoc2 : ¬ (v.val - i1.nV < localNodes.length) := by omega
            have hGe1 : instListTotalNodes pre ≤ v.val - localNodes.length := by omega
            have hGe2 : instListTotalNodes pre ≤ v.val - i1.nV - localNodes.length := by omega
            simp only [h0, h1, h2, ↓reduceDIte, hNotLoc1, hnLoc2]
            rw [instListLookupNode_append_right pre (i2 :: i1 :: suf) _ hGe2,
                instListLookupNode_append_right pre (i1 :: i2 :: suf) _ hGe1]
            have hl2 : v.val - i1.nV - localNodes.length - instListTotalNodes pre < i2.nV := by omega
            have hn1' : ¬ (v.val - localNodes.length - instListTotalNodes pre < i1.nV) := by omega
            have hl2' : v.val - localNodes.length - instListTotalNodes pre - i1.nV < i2.nV := by omega
            simp only [instListLookupNode, hl2, hn1', hl2', ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · have hGe : instListTotalNodes pre ≤ v.val - localNodes.length := by omega
            simp only [h0, h1, h2, ↓reduceDIte, hNotLoc1]
            rw [instListLookupNode_append_right pre (i2 :: i1 :: suf) _ hGe,
                instListLookupNode_append_right pre (i1 :: i2 :: suf) _ hGe]
            have hn2 : ¬ (v.val - localNodes.length - instListTotalNodes pre < i2.nV) := by omega
            have hn12 : ¬ (v.val - localNodes.length - instListTotalNodes pre - i2.nV < i1.nV) := by omega
            have hn1' : ¬ (v.val - localNodes.length - instListTotalNodes pre < i1.nV) := by omega
            have hn21 : ¬ (v.val - localNodes.length - instListTotalNodes pre - i1.nV < i2.nV) := by omega
            simp only [instListLookupNode, hn2, hn12, hn1', hn21, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
    · dsimp only [assemblyLiftInstEdges, a2, a1]
      rw [instListLiftEdges_append pre (i2 :: i1 :: suf),
          instListLiftEdges_append pre (i1 :: i2 :: suf)]
      simp only [instListLiftEdges, List.map_append, List.map_map]
      apply List.Perm.append_right
      apply List.Perm.append
      · have hpeq : ∀ {x y : List (EdgeDef (assemblyTotalNodes a2))}, x = y → x.Perm y :=
          fun h => by subst h; exact List.Perm.refl _
        apply hpeq
        apply List.map_congr_left; intro e _
        have hf0 : localNodes.length + e.fromNode.val < off := by have := e.fromNode.isLt; omega
        have ht0 : localNodes.length + e.toNode.val < off := by have := e.toNode.isLt; omega
        simp only [Function.comp, π, swapAdjFin, hf0, ht0, ↓reduceDIte]
      · rw [← List.append_assoc, ← List.append_assoc]
        refine (List.Perm.append_right _ List.perm_append_comm).trans ?_
        have hpeq : ∀ {x y : List (EdgeDef (assemblyTotalNodes a2))}, x = y → x.Perm y :=
          fun h => by subst h; exact List.Perm.refl _
        apply hpeq
        congr 1
        · congr 1
          · apply List.map_congr_left; intro e _
            have hf0 : ¬ (localNodes.length + (instListTotalNodes pre + e.fromNode.val) < off) := by omega
            have hf1 : localNodes.length + (instListTotalNodes pre + e.fromNode.val) < off + i1.nV := by have := e.fromNode.isLt; omega
            have ht0 : ¬ (localNodes.length + (instListTotalNodes pre + e.toNode.val) < off) := by omega
            have ht1 : localNodes.length + (instListTotalNodes pre + e.toNode.val) < off + i1.nV := by have := e.toNode.isLt; omega
            simp only [Function.comp, π, swapAdjFin, hf0, hf1, ht0, ht1, ↓reduceDIte]
            congr 1 <;> (apply Fin.ext; dsimp only; omega)
          · apply List.map_congr_left; intro e _
            have hf0 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + e.fromNode.val)) < off) := by omega
            have hf1 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + e.fromNode.val)) < off + i1.nV) := by omega
            have hf2 : localNodes.length + (instListTotalNodes pre + (i1.nV + e.fromNode.val)) < off + i1.nV + i2.nV := by have := e.fromNode.isLt; omega
            have ht0 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + e.toNode.val)) < off) := by omega
            have ht1 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + e.toNode.val)) < off + i1.nV) := by omega
            have ht2 : localNodes.length + (instListTotalNodes pre + (i1.nV + e.toNode.val)) < off + i1.nV + i2.nV := by have := e.toNode.isLt; omega
            simp only [Function.comp, π, swapAdjFin, hf0, hf1, hf2, ht0, ht1, ht2, ↓reduceDIte]
            congr 1 <;> (apply Fin.ext; dsimp only; omega)
        · apply List.map_congr_left; intro e _
          have hf0 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + (i2.nV + e.fromNode.val))) < off) := by omega
          have hf1 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + (i2.nV + e.fromNode.val))) < off + i1.nV) := by omega
          have hf2 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + (i2.nV + e.fromNode.val))) < off + i1.nV + i2.nV) := by omega
          have ht0 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + (i2.nV + e.toNode.val))) < off) := by omega
          have ht1 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + (i2.nV + e.toNode.val))) < off + i1.nV) := by omega
          have ht2 : ¬ (localNodes.length + (instListTotalNodes pre + (i1.nV + (i2.nV + e.toNode.val))) < off + i1.nV + i2.nV) := by omega
          simp only [Function.comp, π, swapAdjFin, hf0, hf1, hf2, ht0, ht1, ht2, ↓reduceDIte]
          congr 1 <;> (apply Fin.ext; dsimp only; omega)

/-- Unified `GraphBuilder` authoring and acyclic subgraph instance DAG composition separate the
authored `Graph` asset (topology, child instance DAG, and provenance) from executable Core IR
without exposing composition structure to runtime callbacks:

1. `GraphBuilder.Build` rejects empty 0-node graphs with `EMPTY_GRAPH` (`VALIDATION_FAILED`),
   accepts non-empty 0-entry `Graph` assets as reusable subgraphs without executable Core IR, and
   compiles executable Core IR whenever `entryCount >= 1`.
2. In a composed `Graph` asset mixing local nodes, child `Graph` instances, and channels, a local
   node becomes an automatic `IN` entry iff it has no concept and no incoming channel; a child
   instance node becomes an automatic `IN` entry iff it was already an entry in the child graph and
   receives no incoming channel from the parent.
3. **Flattening transparency**: a composed `Graph` asset whose flattened flow topology matches a
   directly authored graph compiles to the same Core IR (with no provenance exposed to callbacks)
   and produces identical runtime traces across all worlds, adapters, configurations, and schedules.
4. **Instance-order invariance**: swapping the registration order of two adjacent child instances
   and updating channel endpoints yields an isomorphic flow graph; whenever automatic `IN` entries
   have distinct topological signatures, their canonical opening order is unchanged. -/
@[ogmr_unit interfaceAuthoring 20 iface_composition "Unified Graph Authoring, Nested Composition, and Permutation Invariance"]
theorem authoring_builder_and_composition_sound {nM nC : Nat} :
    (∀ (gb : GraphBuilderState nM nC),
      (gb.nodes = [] →
        graphBuilderBuildWithDiag gb = .error (.validationFailed, { code := .emptyGraph }) ∧
        graphBuilderBuild gb = .error .validationFailed) ∧
      (∀ asset, graphBuilderBuild gb = .ok asset →
        0 < asset.nV ∧
        asset.nV = gb.nodes.length ∧
        asset.contextId = gb.contextId ∧
        asset.clex = gb.clex ∧
        validateAuthoringGraph gb.clex asset.authored = true ∧
        asset.compiled = compileCoreGraphOption gb.clex asset.authored ∧
        (asset.compiled = none ↔ asset.entryCount = 0) ∧
        (∀ cg, asset.compiled = some cg →
          0 < asset.entryCount ∧ CoreGraphValid cg ∧ CoreGraphWellTyped gb.clex cg))) ∧
    (∀ (a : GraphAssembly nM nC) (fg : FlowGraph nM nC (assemblyTotalNodes a)),
      flattenGraphAssembly a = some fg →
      (∀ (k : Nat) (hk : k < a.localNodes.length),
        let v : Fin (assemblyTotalNodes a) := ⟨k, by simp only [assemblyTotalNodes]; omega⟩
        v ∈ autoInNodes fg ↔
          (a.localNodes[k].conceptId.isNone = true ∧ ∀ ch ∈ a.channels, ch.toNodeId ≠ k + 1)) ∧
      (∀ (instId childNodeId : Nat) (v : Fin (assemblyTotalNodes a)),
        assemblyResolveInstEndpoint a instId childNodeId = some v →
        ∃ (inst : GraphAsset nM nC) (hk : childNodeId - 1 < inst.nV),
          a.instances[instId - 1]? = some inst ∧
          (v ∈ autoInNodes fg ↔
            (⟨childNodeId - 1, hk⟩ ∈ autoInNodes inst.authored ∧
             ∀ ch ∈ a.channels, ch.toNodeId ≠ v.val + 1)))) ∧
    (∀ (gb : GraphBuilderState nM nC) (asset : GraphAsset nM nC),
      graphBuilderBuild gb = .ok asset →
      ∀ (manualFg : FlowGraph nM nC asset.nV),
        asset.authored = manualFg →
        ∀ {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
          (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
          (schedule : List ((W → W) × Rat)),
          asset.compiled = compileCoreGraphOption gb.clex manualFg ∧
          ∀ cg, asset.compiled = some cg →
            ∀ cgMan, compileCoreGraphOption gb.clex manualFg = some cgMan →
              cg = cgMan ∧
              let rBuilt := runStepsCore gb.clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
              let rMan := runStepsCore gb.clex cgMan adp cfg (createRunCore cgMan w0 initLocus sourceTag runId) schedule
              rBuilt.world = rMan.world ∧ rBuilt.run = rMan.run) ∧
    (∀ (localNodes : List (NodeDef nM nC)) (pre : List (GraphAsset nM nC))
       (i1 i2 : GraphAsset nM nC) (suf : List (GraphAsset nM nC))
       (channels : List RawChannelDesc)
       (fg1 : FlowGraph nM nC (assemblyTotalNodes { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf, channels := channels })),
      flattenGraphAssembly { localNodes := localNodes, instances := pre ++ i1 :: i2 :: suf, channels := channels } = some fg1 →
      let off := localNodes.length + instListTotalNodes pre
      let a2 : GraphAssembly nM nC :=
        { localNodes := localNodes, instances := pre ++ i2 :: i1 :: suf
        , channels := swapFirstTwoAssemblyChannels off i1.nV i2.nV channels }
      ∃ fg2 : FlowGraph nM nC (assemblyTotalNodes a2),
        flattenGraphAssembly a2 = some fg2 ∧
        FlowGraphIso fg1
          (cast (congrArg (FlowGraph nM nC) (assemblyTotalNodes_swap localNodes pre i1 i2 suf channels a2.channels)) fg2)
          (swapAdjFin off i1.nV i2.nV _ (assemblyTotalNodes_prefix_bound localNodes pre i1 i2 suf channels))) :=
  ⟨graphBuilderBuild_sound,
   fun a fg hf => flattenGraphAssembly_autoIn_iff a fg hf,
   fun gb asset hb mfg ha {_W _Locus} _ adp cfg w0 il st rid sch =>
     graph_flattening_runtime_equiv gb asset hb mfg ha adp cfg w0 il st rid sch,
   fun loc pre i1 i2 suf chs fg1 hf => assembly_swap_instances_iso loc pre i1 i2 suf chs fg1 hf⟩

/-! ## 3. Non-Vacuous Extension & Sugar Lowering Soundness Contract -/

/-- Generic extension compiler: lowers an external authoring representation `ext : Ext` via
    `lowerExt`, validates all static graph rules via `validateGraph`, and lowers to `CoreGraph`. -/
def compileExtension {nM nC nV : Nat} {Ext : Type}
    (clex : CompiledLexicon nM nC) (lowerExt : Ext → Option (FlowGraph nM nC nV))
    (ext : Ext) : Option (CoreGraph nM nC (2 * nV)) :=
  match lowerExt ext with
  | some g => if validateGraph clex g then some (lowerGraph clex g) else none
  | none => none

/-- Any higher-level authoring builder, domain DSL, or custom loader built on top of OGMR
satisfies three soundness rules when lowered into the core flow-graph validator:

1. Compilation succeeds if and only if the extension lowers to a flow graph that passes all static
   validation checks.
2. Every compiled result automatically inherits all Core IR type and validity guarantees, as well
   as runtime measure conservation, unique `ChannelId` allocation, and the global no-arbitrage
   valuation bound across every schedule.
3. Two extensions that lower to the same flow graph compile to identical Core IR and produce
   identical runtime traces under every execution schedule. -/
@[ogmr_unit interfaceAuthoring 30 iface_extension "Extension Lowering Soundness"]
theorem extension_lowering_soundness {nM nC nV : Nat} {Ext : Type}
    (clex : CompiledLexicon nM nC) (lowerExt : Ext → Option (FlowGraph nM nC nV))
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × Rat)) :
    (∀ (ext : Ext) (cg : CoreGraph nM nC (2 * nV)),
      (compileExtension clex lowerExt ext = some cg ↔
        ∃ g, lowerExt ext = some g ∧ validateGraph clex g = true ∧ cg = lowerGraph clex g) ∧
      (compileExtension clex lowerExt ext = some cg →
        CoreGraphValid cg ∧
        CoreGraphWellTyped clex cg ∧
        let rFinal := runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
        RunInv cg rFinal.run ∧
        ChannelIdInv rFinal.run ∧
        LedgerLyapunov (bf clex.lexicon.converts nM) rFinal.run.ledger)) ∧
    (∀ (ext1 ext2 : Ext), lowerExt ext1 = lowerExt ext2 →
      compileExtension clex lowerExt ext1 = compileExtension clex lowerExt ext2 ∧
      ∀ cg, compileExtension clex lowerExt ext1 = some cg →
        ∀ cg2, compileExtension clex lowerExt ext2 = some cg2 →
          let r1 := runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
          let r2 := runStepsCore clex cg2 adp cfg (createRunCore cg2 w0 initLocus sourceTag runId) schedule
          r1.world = r2.world ∧ r1.run = r2.run) := by
  refine ⟨?_, ?_⟩
  · intro ext cg
    have iffValid : compileExtension clex lowerExt ext = some cg ↔
        ∃ g, lowerExt ext = some g ∧ validateGraph clex g = true ∧ cg = lowerGraph clex g := by
      constructor
      · intro hcomp
        unfold compileExtension at hcomp
        cases hlow : lowerExt ext with
        | none => rw [hlow] at hcomp; cases hcomp
        | some g =>
          rw [hlow] at hcomp
          by_cases hv : validateGraph clex g = true
          · simp only [hv, ↓reduceIte, Option.some.injEq] at hcomp
            exact ⟨g, rfl, hv, hcomp.symm⟩
          · simp [hv] at hcomp
      · rintro ⟨g, hlow, hv, rfl⟩
        simp [compileExtension, hlow, hv]
    refine ⟨iffValid, ?_⟩
    intro hcomp
    obtain ⟨g, _, hv, rfl⟩ := iffValid.mp hcomp
    let rFinal := runStepsCore clex (lowerGraph clex g) adp cfg
      (createRunCore (lowerGraph clex g) w0 initLocus sourceTag runId) schedule
    have hlyap : LedgerLyapunov (bf clex.lexicon.converts nM) rFinal.run.ledger :=
      engine_runStepsCore_preserves_lyapunov clex (lowerGraph clex g) adp cfg _ schedule Rat.le_refl
    exact ⟨lowerGraph_preserves_valid clex g hv, lowerGraph_wellTyped clex g hv,
           rFinal.inv, rFinal.inv.2.2.2, hlyap⟩
  · intro ext1 ext2 hlowEq
    have hce : compileExtension clex lowerExt ext1 = compileExtension clex lowerExt ext2 := by
      unfold compileExtension; rw [hlowEq]
    refine ⟨hce, ?_⟩
    intro cg h1 cg2 h2
    rw [hce, h2] at h1; injection h1 with heq; subst heq
    exact ⟨rfl, rfl⟩

/-! ## 3B. Complete Builder Status-Matrix & `Clear` Theorems (`LexiconBuilder` + `GraphBuilder`) -/

/-- `LexiconBuilder` and `GraphBuilder` share uniform error precedence and delegate static checks
to Tier 0–1 validators:

1. Sentinel `0` IDs, duplicate whitelist entries, invalid parameter bounds (`min > max`, `NaN`,
   $+\infty$ lower, or $-\infty$ upper; $-\infty$ lower and $+\infty$ upper are permitted),
   duplicate non-empty parameter names (unnamed positional parameters are permitted), and invalid
   builder scalars (negative threshold or leak, negative authored internal bandwidth, channel
   weight outside `[0, 1]`, non-positive conversion rate, conversion loss outside `[0, 1)`, or
   non-finite builder scalars except $+\infty$ on authored internal bandwidth; finite concept
   parameter values outside `[lo, hi]` are accepted and clamped during compilation) return
   `INVALID_ARGUMENT` before unknown non-zero domain ID lookups return `NOT_FOUND` (whereas
   out-of-range 0-based positional indices in inspection queries return `INVALID_ARGUMENT`).
2. Concept measure resolution follows `allowedMeasures`: an empty whitelist requires an explicit
   measure, a single-element whitelist `[m]` allows omitting the measure (inheriting `m`) or
   passing `m`, and whitelists of two or more require an explicit listed member.
3. Node threshold and leak checks follow Tier 1 node rules ($\Theta = 0$ accepts any $\gamma \ge 0$),
   channel exit checks follow Tier 1 exit rules, and authored internal-channel bandwidth rejects
   negative values with `INVALID_ARGUMENT` while lowering `0` to unbounded ($+\infty$) (distinct
   from boundary `OpenScope.SetBandwidth`, where `0` seals a channel in hold mode and negative
   values clamp to `0` with `BANDWIDTH_CLAMPED`).
4. `GraphBuilder.AddInstance` rejects child graphs from another `Context` with `INVALID_ARGUMENT`;
   `GraphBuilder.GetInstanceNode` rejects sentinel `0` IDs with `INVALID_ARGUMENT` before unknown
   non-zero instance or child-node IDs return `NOT_FOUND`; `GraphBuilder.Build` produces a
   validated `Graph` asset ready for reuse or execution. -/
@[ogmr_prop iface_lexicon_builder 10 "Builder Status Precedence and Validation"]
theorem builders_status_matrix_sound :
    -- (1) `lexiconBuilderAddConversion` error precedence (sentinel `0` / domain → `.invalidArgument` before `.notFound`)
    (∀ (b : LexiconBuilderState) (fromId toId : Nat) (rate loss : Rat),
      (fromId = 0 ∨ toId = 0 ∨ validConvEdgeParams rate loss = false) →
      lexiconBuilderAddConversion b fromId toId rate loss = .error .invalidArgument) ∧
    (∀ (b : LexiconBuilderState) (fromId toId : Nat) (rate loss : Rat),
      fromId ≠ 0 → toId ≠ 0 → validConvEdgeParams rate loss = true →
      (b.measures.any (fun m => decide (m.id = fromId)) = false ∨
       b.measures.any (fun m => decide (m.id = toId)) = false) →
      lexiconBuilderAddConversion b fromId toId rate loss = .error .notFound) ∧
    -- (2) `lexiconBuilderAddConcept` whitelist & named `ParamRange` error precedence
    (∀ (alloc : ContextIdAlloc) (b : LexiconBuilderState) (name : String)
       (allowedMeasureIds : List Nat) (params : List ParamRange),
      (alloc.contextId ≠ b.contextId ∨ name.isEmpty = true ∨
       allowedMeasureIds.any (fun mid => decide (mid = 0)) = true ∨
       allowedMeasureIds.eraseDups.length ≠ allowedMeasureIds.length ∨
       params.all ParamRange.valid = false ∨ uniqueNonEmptyParamNames params = false) →
      lexiconBuilderAddConcept alloc b name allowedMeasureIds params = .error .invalidArgument) ∧
    (∀ (alloc : ContextIdAlloc) (b : LexiconBuilderState) (name : String)
       (allowedMeasureIds : List Nat) (params : List ParamRange),
      alloc.contextId = b.contextId → name.isEmpty = false →
      allowedMeasureIds.any (fun mid => decide (mid = 0)) = false →
      allowedMeasureIds.eraseDups.length = allowedMeasureIds.length →
      params.all ParamRange.valid = true → uniqueNonEmptyParamNames params = true →
      allowedMeasureIds.all (fun mid => b.measures.any (fun m => decide (m.id = mid))) = false →
      lexiconBuilderAddConcept alloc b name allowedMeasureIds params = .error .notFound) ∧
    -- (3) `graphBuilderAddNode` basic domain and `ConceptDef.allowedMeasures` enforcement
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (desc : RawNodeDesc nM nC),
      validNodeBasic desc.threshold desc.leak = false →
      graphBuilderAddNode gb desc = .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (m : Fin nM) (leak : Rat),
      (0 : Rat) ≤ leak →
      graphBuilderAddNode gb { measureId := some m, conceptId := none, params := [], threshold := 0, leak := leak } =
        .ok ({ gb with nodes := gb.nodes ++ [{ def_ := { measure := m, conceptId := none, params := [], threshold := 0, leak := leak }, origin := {} }] },
             gb.nodes.length + 1)) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (c : Fin nC) (cm : Fin nM)
       (ps : List Rat) (th lk : Rat),
      validNodeBasic th lk = true →
      ps.length = (gb.clex.lexicon.concepts c).params.length →
      (gb.clex.lexicon.concepts c).allowedMeasures = [cm] →
      graphBuilderAddNode gb { measureId := none, conceptId := some c, params := ps, threshold := th, leak := lk } =
        .ok ({ gb with nodes := gb.nodes ++ [{ def_ := { measure := cm, conceptId := some c, params := ps, threshold := th, leak := lk }, origin := {} }] },
             gb.nodes.length + 1)) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (c : Fin nC) (ps : List Rat) (th lk : Rat),
      (gb.clex.lexicon.concepts c).uniqueMeasure = none →
      graphBuilderAddNode gb { measureId := none, conceptId := some c, params := ps, threshold := th, leak := lk } =
        .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (c : Fin nC) (m : Fin nM) (ps : List Rat) (th lk : Rat),
      (gb.clex.lexicon.concepts c).acceptsMeasure m = false →
      graphBuilderAddNode gb { measureId := some m, conceptId := some c, params := ps, threshold := th, leak := lk } =
        .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (c : Fin nC) (m : Fin nM) (ps : List Rat) (th lk : Rat),
      validNodeBasic th lk = true →
      ps.length = (gb.clex.lexicon.concepts c).params.length →
      (gb.clex.lexicon.concepts c).acceptsMeasure m = true →
      graphBuilderAddNode gb { measureId := some m, conceptId := some c, params := ps, threshold := th, leak := lk } =
        .ok ({ gb with nodes := gb.nodes ++ [{ def_ := { measure := m, conceptId := some c, params := ps, threshold := th, leak := lk }, origin := {} }] },
             gb.nodes.length + 1)) ∧
    -- (4) `graphBuilderAddChannel` error precedence (sentinel `0` / weight / negative bandwidth → `.invalidArgument` before `.notFound`, `0` → `.infinite`)
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (ch : RawChannelDesc),
      (ch.fromNodeId = 0 ∨ ch.toNodeId = 0 ∨ validChannelWeight ch.weight = false ∨ validAuthoringBandwidth ch.bandwidth = false) →
      graphBuilderAddChannel gb ch = .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (ch : RawChannelDesc),
      ch.fromNodeId ≠ 0 → ch.toNodeId ≠ 0 →
      validChannelWeight ch.weight = true → validAuthoringBandwidth ch.bandwidth = true →
      (ch.fromNodeId > gb.nodes.length ∨ ch.toNodeId > gb.nodes.length) →
      graphBuilderAddChannel gb ch = .error .notFound) ∧
    (∀ {nM nC : Nat} (gb gb' : GraphBuilderState nM nC) (ch : RawChannelDesc),
      graphBuilderAddChannel gb ch = .ok gb' →
      gb'.edges = gb.edges ++ [{ desc := { ch with bandwidth := normalizeAuthoringBandwidth ch.bandwidth }, instanceId := 0 }] ∧
      validInternalBandwidth (normalizeAuthoringBandwidth ch.bandwidth) = true ∧
      (ch.bandwidth = .finite 0 → normalizeAuthoringBandwidth ch.bandwidth = .infinite)) ∧
    -- (5) `graphBuilderAddInstance`, `graphBuilderGetInstanceNode`, `graphBuilderBuild`
    (∀ {nM1 nC1 nM2 nC2 : Nat} (gb : GraphBuilderState nM2 nC2)
       (child : GraphAsset nM1 nC1) (eM : Fin nM1 → Option (Fin nM2)) (eC : Fin nC1 → Option (Fin nC2)),
      gb.contextId ≠ child.contextId →
      graphBuilderAddInstance gb child eM eC = .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (instId childNodeId : Nat),
      (instId = 0 ∨ childNodeId = 0) →
      graphBuilderGetInstanceNode gb instId childNodeId = .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (instId childNodeId : Nat),
      instId ≠ 0 → childNodeId ≠ 0 → instId > gb.instances.length →
      graphBuilderGetInstanceNode gb instId childNodeId = .error .notFound) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (asset : GraphAsset nM nC),
      graphBuilderBuild gb = .ok asset →
      validateAuthoringGraph gb.clex asset.authored = true ∧
      ∀ cg, asset.compiled = some cg → CoreGraphValid cg ∧ CoreGraphWellTyped gb.clex cg) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b fromId toId rate loss hbad
    unfold lexiconBuilderAddConversion
    rcases hbad with h | h | h <;> simp [h]
  · intro b fromId toId rate loss hf ht hv hnf
    unfold lexiconBuilderAddConversion
    rcases hnf with h | h <;> simp [hf, ht, hv, h]
  · intro alloc b name allowedMeasureIds params hbad
    unfold lexiconBuilderAddConcept
    rcases hbad with h | h | h | h | h | h <;> simp [h]
  · intro alloc b name allowedMeasureIds params hctx hne hno0 hnodup hpv hpn hnf
    unfold lexiconBuilderAddConcept
    simp [hctx, hne, hno0, hnodup, hpv, hpn, hnf]
  · intro _ _ gb desc hbad
    unfold graphBuilderAddNode; simp [hbad]
  · intro _ _ gb m leak hleak
    unfold graphBuilderAddNode validNodeBasic
    simp [hleak]
  · intro _ _ gb c cm ps th lk hbasic hplen hallow
    unfold graphBuilderAddNode
    have huniq : (gb.clex.lexicon.concepts c).uniqueMeasure = some cm := by
      cases hc : gb.clex.lexicon.concepts c
      rw [hc] at hallow; dsimp only at hallow; subst hallow; rfl
    simp [hbasic, hplen, huniq]
  · intro _ _ gb c ps th lk huniq
    unfold graphBuilderAddNode
    by_cases hbasic : validNodeBasic th lk = true
    · by_cases hplen : ps.length = (gb.clex.lexicon.concepts c).params.length
      · simp [hbasic, hplen, huniq]
      · simp [hbasic, hplen]
    · simp [hbasic]
  · intro _ _ gb c m ps th lk hrej
    unfold graphBuilderAddNode
    by_cases hbasic : validNodeBasic th lk = true
    · by_cases hplen : ps.length = (gb.clex.lexicon.concepts c).params.length
      · simp [hbasic, hplen, hrej]
      · simp [hbasic, hplen]
    · simp [hbasic]
  · intro _ _ gb c m ps th lk hbasic hplen hacc
    unfold graphBuilderAddNode
    simp [hbasic, hplen, hacc]
  · intro _ _ gb ch hbad
    unfold graphBuilderAddChannel
    rcases hbad with h | h | h | h <;> simp [h]
  · intro _ _ gb ch hf ht hw hb hoob
    unfold graphBuilderAddChannel
    simp [hf, ht, hw, hb, hoob]
  · intro _ _ gb gb' ch hok
    unfold graphBuilderAddChannel at hok
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · dsimp only at hok
        split at hok
        · cases hok
        · rename_i hnotSent _ _
          injection hok with hgb
          subst hgb
          have hbw : validAuthoringBandwidth ch.bandwidth = true := by
            cases hb : validAuthoringBandwidth ch.bandwidth with
            | true => rfl
            | false => exact False.elim (hnotSent (Or.inr (Or.inr (Or.inr (by simp [hb])))))
          exact ⟨rfl, normalizeAuthoringBandwidth_valid ch.bandwidth hbw, fun h0 => by rw [h0]; rfl⟩
  · intro _ _ _ _ gb child eM eC hne
    unfold graphBuilderAddInstance; simp [hne]
  · intro _ _ gb instId childNodeId hbad
    unfold graphBuilderGetInstanceNode; simp [hbad]
  · intro _ _ gb instId childNodeId hi0 hc0 hgt
    unfold graphBuilderGetInstanceNode
    have hnot0 : ¬ (instId = 0 ∨ childNodeId = 0) := by omega
    have hnotLt : ¬ (instId - 1 < gb.instances.length) := by omega
    simp [hnot0, hnotLt]
  · intro _ _ gb asset hok
    have hs := (graphBuilderBuild_sound gb).2 asset hok
    exact ⟨hs.2.2.2.2.1, fun cg hcg => ⟨(hs.2.2.2.2.2.2.2 cg hcg).2.1, (hs.2.2.2.2.2.2.2 cg hcg).2.2⟩⟩

/-- Calling `Clear` on either authoring builder idempotently removes staged items while keeping
its `Context` and `Lexicon` bindings intact:

1. `LexiconBuilder.Clear` clears staged measures, concepts, and conversions without resetting or
   recycling context-global measure or concept IDs.
2. `GraphBuilder.Clear` clears staged nodes, channels, and child instances while keeping its
   owning `Context` and target `Lexicon`, restarting both local 1-based node IDs and local
   1-based instance IDs from `1`. -/
@[ogmr_prop iface_lexicon_builder 20 "Builder Clear Semantics"]
theorem builders_clear_preserves_inv :
    (∀ (alloc : ContextIdAlloc) (b : LexiconBuilderState),
      let b' := lexiconBuilderClear b
      b'.contextId = b.contextId ∧
      b'.measures = [] ∧ b'.concepts = [] ∧ b'.converts = [] ∧
      WellFormedBuilder b' ∧
      lexiconBuilderClear b' = b' ∧
      (alloc.contextId = b.contextId → ∀ name : String, name.isEmpty = false →
        lexiconBuilderAddMeasure alloc b' name =
          .ok ({ alloc with nextMeasureId := alloc.nextMeasureId + 1 },
               { contextId := b.contextId, measures := [{ id := alloc.nextMeasureId, name := name }] },
               alloc.nextMeasureId) ∧
        lexiconBuilderAddConcept alloc b' name [] [] =
          .ok ({ alloc with nextConceptId := alloc.nextConceptId + 1 },
               { contextId := b.contextId, concepts := [{ id := alloc.nextConceptId, name := name, allowedMeasures := [], params := [] }] },
               alloc.nextConceptId))) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC),
      let gb' := graphBuilderClear gb
      gb'.contextId = gb.contextId ∧ gb'.clex = gb.clex ∧
      gb'.nodes = [] ∧ gb'.edges = [] ∧ gb'.instances = [] ∧
      GraphBuilderInv gb' ∧
      graphBuilderClear gb' = gb' ∧
      (∀ (m : Fin nM) (th lk : Rat), (0 : Rat) ≤ th → (0 : Rat) ≤ lk →
        graphBuilderAddNode gb'
          { measureId := some m, conceptId := none, params := [], threshold := th, leak := lk } =
          .ok ({ contextId := gb.contextId, clex := gb.clex
               , nodes := [{ def_ := { measure := m, conceptId := none, params := [], threshold := th, leak := lk }, origin := {} }]
               , edges := [], instances := [] }, 1)) ∧
      (∀ (child : GraphAsset nM nC), child.contextId = gb.contextId →
        ∃ gb1, graphBuilderAddInstance gb' child some some = .ok (gb1, 1) ∧
          gb1.instances.length = 1)) := by
  refine ⟨?_, ?_⟩
  · intro alloc b
    refine ⟨rfl, rfl, rfl, rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, rfl, ?_⟩
    intro hctx name hne
    refine ⟨?_, ?_⟩
    · unfold lexiconBuilderAddMeasure lexiconBuilderClear
      simp [hctx, hne]
    · unfold lexiconBuilderAddConcept lexiconBuilderClear uniqueNonEmptyParamNames allNonEmptyDistinct
      simp [hctx, hne]
  · intro _ _ gb
    refine ⟨rfl, rfl, rfl, rfl, rfl, graphBuilderClear_inv gb, rfl, ?_, ?_⟩
    · intro m th lk hth hlk
      unfold graphBuilderAddNode graphBuilderClear validNodeBasic
      simp [hth, hlk]
    · intro child hctx
      refine ⟨(stageSameLexiconInstance (graphBuilderClear gb) child).1, ?_, by simp [stageSameLexiconInstance, graphBuilderClear]⟩
      rw [graphBuilderAddInstance_sameLexicon_eq (graphBuilderClear gb) child hctx.symm]
      rfl

/-! ## 3C. Authoring 1-ULP Downward Weight Projection & Structured Builder Validation Errors -/

/-- Compiles a `FlowGraph` into a `CoreGraph` through `compileExtension` using Tier 2 binary64
    1-ULP downward weight projection so Tier 0–1 static validators and runtime laws remain unchanged. -/
def compileFlowGraphWithSnap {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) : Option (CoreGraph nM nC (2 * nV)) :=
  compileExtension clex (fun fg => (snapFlowGraphExitWeights fg).toOption) g

/-- Because binary64 weights such as `0.1 + 0.9` (exact rational sum $1 + 2^{-55} > 1$) can
slightly exceed `1` due to representation rounding, `GraphBuilder.Build` applies deterministic
downward weight projection when compiling Core IR while leaving authored weights untouched:

1. For an outgoing `(node, exit)` group of $n$ positive weights with exact rational sum
   $S = \sum w_i$:
   - If $S \le 1$, weights pass through unchanged.
   - If $1 < S \le 1 + n \cdot 2^{-52}$, compilation projects the group downward into weights
     $w'_i$ satisfying $0 < w'_i \le w_i$ and $\sum w'_i \le 1$: on binary64 inputs, downward
     projection repeatedly decrements the largest current positive weight by 1 binary64 ULP,
     breaking equal-weight ties by smallest edge index, until $\sum w'_i \le 1$ (with exact
     proportional rational scaling $w_i / S$ as fallback for non-binary64 rationals). The authored
     `Graph` asset and `DumpJson` output retain the original authored weights losslessly.
   - If $S > 1 + n \cdot 2^{-52}$, compilation fails with `EXIT_WEIGHT_OVERFLOW`.
2. Across the whole graph, projection preserves all endpoints, exit kinds, bandwidths, and
   positive weight signs, ensuring sub-Markov conservation ($\sum w'_i \le 1$) inside Core IR. -/
@[ogmr_prop iface_composition 20 "Authoring 1-ULP Downward Weight Projection"]
theorem snapExitWeightsDown_sound :
    -- (1) List-level weight projection trichotomy
    (∀ ws : List Rat, sumRatList ws ≤ 1 → snapExitWeightsDown ws = .ok ws) ∧
    (∀ ws : List Rat,
      (∀ w ∈ ws, (0 : Rat) < w) →
      (1 : Rat) < sumRatList ws →
      sumRatList ws ≤ exitWeightDustCap ws.length →
      ∃ ws', snapExitWeightsDown ws = .ok ws' ∧
        ws'.length = ws.length ∧
        (∀ (i : Nat) (h1 : i < ws.length) (h2 : i < ws'.length),
          (0 : Rat) < ws'[i] ∧ ws'[i] ≤ ws[i]) ∧
        sumRatList ws' ≤ 1) ∧
    (∀ ws : List Rat,
      exitWeightDustCap ws.length < sumRatList ws →
      snapExitWeightsDown ws = .error .exitWeightOverflow) ∧
    -- (2) Graph-level projection soundness & exact sub-Markov satisfaction
    (∀ {nM nC nV : Nat} (g g' : FlowGraph nM nC nV),
      snapFlowGraphExitWeights g = .ok g' →
      g'.nodes = g.nodes ∧
      g'.edges.length = g.edges.length ∧
      (∀ (i : Nat) (h1 : i < g.edges.length) (h2 : i < g'.edges.length),
        g'.edges[i].fromNode = g.edges[i].fromNode ∧
        g'.edges[i].toNode = g.edges[i].toNode ∧
        g'.edges[i].exit = g.edges[i].exit ∧
        g'.edges[i].bandwidth = g.edges[i].bandwidth ∧
        ((0 : Rat) < g.edges[i].weight →
          (0 : Rat) < g'.edges[i].weight ∧ g'.edges[i].weight ≤ g.edges[i].weight) ∧
        ((0 : Rat) ≤ g.edges[i].weight →
          (0 : Rat) ≤ g'.edges[i].weight ∧ g'.edges[i].weight ≤ g.edges[i].weight)) ∧
      (∀ v : Fin nV, isWorldActionNode g v = true → ∀ ex : ExitKind,
        sumEdgeWeights (exitOutEdges g' v ex) ≤ 1) ∧
      (∀ v : Fin nV, isWorldActionNode g v = false →
        sumEdgeWeights (outEdges g' v) ≤ 1)) ∧
    -- (3) Graph-level overflow rejection beyond 1 + n_pos * 2^-52
    (∀ {nM nC nV : Nat} (g : FlowGraph nM nC nV) (v : Fin nV),
      (isWorldActionNode g v = true → ∀ ex : ExitKind,
        let grp := exitOutEdges g v ex
        let nPos := (grp.filter (fun e => decide (0 < e.weight))).length
        exitWeightDustCap nPos < sumEdgeWeights grp →
        snapFlowGraphExitWeights g = .error .exitWeightOverflow) ∧
      (isWorldActionNode g v = false →
        let grp := outEdges g v
        let nPos := (grp.filter (fun e => decide (0 < e.weight))).length
        exitWeightDustCap nPos < sumEdgeWeights grp →
        snapFlowGraphExitWeights g = .error .exitWeightOverflow)) ∧
    -- (4) Compiled CoreGraph inherits CoreGraphValid & CoreGraphWellTyped
    (∀ {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
       (cg : CoreGraph nM nC (2 * nV)),
      compileFlowGraphWithSnap clex g = some cg →
      CoreGraphValid cg ∧ CoreGraphWellTyped clex cg) := by
  refine ⟨snapExitWeightsDown_ok_of_le, ?_, snapExitWeightsDown_err_of_gt, ?_, ?_, ?_⟩
  · intro ws hpos hgt hcap
    have hnotle : ¬ (sumRatList ws ≤ 1) := fun h =>
      Rat.lt_irrefl (rat_lt_of_lt_of_le hgt h)
    cases hres : snapExitWeightsDown ws with
    | error err =>
      unfold snapExitWeightsDown at hres
      simp only [hnotle, ↓reduceIte, hcap] at hres
      split at hres
      · split at hres <;> cases hres
      · cases hres
    | ok ws' =>
      rcases snapExitWeightsDown_ok_spec ws ws' hpos hres with ⟨hlen, hbd, hsum⟩
      exact ⟨ws', rfl, hlen, hbd, hsum⟩
  · intro nM nC nV g g' hok
    unfold snapFlowGraphExitWeights at hok
    cases hgt : g.edges.any (fun e => decide (1 < e.weight)) with
    | true => simp [hgt] at hok
    | false =>
      simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hok
      cases hsg : snapGroups (groupPreds g) g.edges with
      | error _ => rw [hsg] at hok; cases hok
      | ok es' =>
        rw [hsg] at hok; injection hok with hg'; subst hg'
        rcases snapGroups_ok_spec (groupPreds g) g.edges es' (groupPreds_indep g)
          (groupPreds_pairwise_disjoint g) hsg with ⟨hlen, hget, hsums, _⟩
        refine ⟨rfl, hlen, ?_, ?_, ?_⟩
        · intro i h1 h2
          rcases hget i h1 h2 with ⟨hf, ht, hx, hb, hp, hnn, _⟩
          exact ⟨hf, ht, hx, hb, hp, hnn⟩
        · intro v hva ex
          exact hsums _ (mem_groupPreds_worldAction g v hva ex)
        · intro v hva
          exact hsums _ (mem_groupPreds_internal g v hva)
  · intro nM nC nV g v
    refine ⟨?_, ?_⟩
    · intro hva ex grp nPos hover
      unfold snapFlowGraphExitWeights
      by_cases hgt : g.edges.any (fun e => decide (1 < e.weight)) = true
      · simp [hgt]
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
        let p : EdgeDef nV → Bool := fun e => decide (e.fromNode = v ∧ e.exit = some ex)
        have hcomp : g.edges.filter (fun e => p e && decide (0 < e.weight)) =
            grp.filter (fun e => decide (0 < e.weight)) := by
          unfold grp exitOutEdges p
          rw [List.filter_filter]
          apply List.filter_congr; intro e _; rw [Bool.and_comm]
        have hposGe : sumEdgeWeights grp ≤
            sumRatList ((g.edges.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)) := by
          rw [hcomp]
          exact sumEdgeWeights_le_pos_sum grp
        have hlenEq : ((g.edges.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)).length = nPos := by
          rw [List.length_map, hcomp]
        have hoverPos : exitWeightDustCap ((g.edges.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)).length <
            sumRatList ((g.edges.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)) := by
          rw [hlenEq]
          exact rat_lt_of_lt_of_le hover hposGe
        rw [snapGroups_err_of_mem_overflow (groupPreds g) g.edges (groupPreds_indep g)
              (groupPreds_pairwise_disjoint g) p (mem_groupPreds_worldAction g v hva ex) hoverPos]
    · intro hva grp nPos hover
      unfold snapFlowGraphExitWeights
      by_cases hgt : g.edges.any (fun e => decide (1 < e.weight)) = true
      · simp [hgt]
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
        let p : EdgeDef nV → Bool := fun e => decide (e.fromNode = v)
        have hcomp : g.edges.filter (fun e => p e && decide (0 < e.weight)) =
            grp.filter (fun e => decide (0 < e.weight)) := by
          unfold grp outEdges p
          rw [List.filter_filter]
          apply List.filter_congr; intro e _; rw [Bool.and_comm]
        have hposGe : sumEdgeWeights grp ≤
            sumRatList ((g.edges.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)) := by
          rw [hcomp]
          exact sumEdgeWeights_le_pos_sum grp
        have hlenEq : ((g.edges.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)).length = nPos := by
          rw [List.length_map, hcomp]
        have hoverPos : exitWeightDustCap ((g.edges.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)).length <
            sumRatList ((g.edges.filter (fun e => p e && decide (0 < e.weight))).map (·.weight)) := by
          rw [hlenEq]
          exact rat_lt_of_lt_of_le hover hposGe
        rw [snapGroups_err_of_mem_overflow (groupPreds g) g.edges (groupPreds_indep g)
              (groupPreds_pairwise_disjoint g) p (mem_groupPreds_internal g v hva) hoverPos]
  · intro nM nC nV clex g cg hcomp
    unfold compileFlowGraphWithSnap compileExtension at hcomp
    dsimp only at hcomp
    cases hsnap : (snapFlowGraphExitWeights g).toOption with
    | none => rw [hsnap] at hcomp; cases hcomp
    | some g' =>
      rw [hsnap] at hcomp
      by_cases hv : validateGraph clex g' = true
      · simp only [hv, ↓reduceIte, Option.some.injEq] at hcomp
        subst hcomp
        exact ⟨lowerGraph_preserves_valid clex g' hv, lowerGraph_wellTyped clex g' hv⟩
      · simp [hv] at hcomp

/-- Lifecycle slot tracking the most recent structured static validation error on an authoring
    builder (`LexiconBuilder` or `GraphBuilder`), together with its same-thread allocator callback
    reentrancy guard. -/
structure BuilderErrorSlot where
  lastError : ValidationError := {}
  inCall    : Bool := false
  deriving DecidableEq, Repr

def builderErrorInit : BuilderErrorSlot := {}

def builderErrorClear (s : BuilderErrorSlot) : BuilderErrorSlot :=
  { s with lastError := {} }

def builderErrorRecordSuccess (s : BuilderErrorSlot) : BuilderErrorSlot :=
  { s with lastError := {} }

def builderErrorRecordFailure (s : BuilderErrorSlot) (err : ValidationError) : BuilderErrorSlot :=
  { s with lastError := err }

/-- Models `GetLastError` on `LexiconBuilder` and `GraphBuilder`:
    - Missing output slot (`hasOut = false`) or missing builder (`slot = none`) returns
      `.invalidArgument` (zeroing the output slot whenever present);
    - Reentrant invocation during a same-thread allocator callback returns `.reentrantCall`
      (zeroing the output slot);
    - Otherwise copies `slot.lastError` into the output slot without mutating builder state and
      returns `.ok`. -/
def builderGetLastError (slot : Option BuilderErrorSlot) (hasOut : Bool) :
    ApiStatus × Option ValidationError :=
  if !hasOut then
    (.invalidArgument, none)
  else
    match slot with
    | none => (.invalidArgument, some {})
    | some s =>
      if s.inCall then (.reentrantCall, some {})
      else (.ok, some s.lastError)

/-- Executes any diagnostic builder transition against a `BuilderErrorSlot`:
    clears `lastError` to `{}` on `.ok`, and stores the transition's structured `ValidationError`
    on `.error (_, err)`. -/
def applyBuilderDiag {α : Type} (slot : BuilderErrorSlot)
    (res : Except (ApiStatus × ValidationError) α) :
    Except ApiStatus α × BuilderErrorSlot :=
  match res with
  | .ok a            => (.ok a, builderErrorRecordSuccess slot)
  | .error (st, err) => (.error st, builderErrorRecordFailure slot err)

/-- `LexiconBuilder` and `GraphBuilder` each maintain a structured `ValidationError` diagnostic
slot queryable via `GetLastError`, distinct from the builder's staged authored content:

1. Newly created builders start with an empty error (`NONE`, all IDs and `value` zeroed). Accepted
   mutable builder operations (including `Clear`, `Build`, and `LoadJson`) reset `lastError` to
   empty on entry and record a new structured `ValidationError` in `lastError` when validation
   fails, while preserving prior staged authored content (and ID allocator state on
   `LexiconBuilder`).
2. Read-only queries (`GetLastError` and `GetInstanceNode`) preserve `lastError` without modifying
   staged content: `GetLastError` returns `INVALID_ARGUMENT` if a required argument is absent, and
   otherwise returns a copy of `lastError`. (Native output-slot initialization and custom-allocator
   callback reentry belong to Tier 3.)
3. When `LexiconBuilder.Build` returns `VALIDATION_FAILED`, `lastError` is populated — reporting
   `ARBITRAGE_CYCLE` (with the offending measure IDs) whenever an arbitrage cycle has exact
   rational gain exceeding $1$; because a binary64 diagnostic `value` may round to `1.0` for
   sub-ULP gains, callers must check the error code rather than `value > 1.0`.
4. When `GraphBuilder.Build` returns `VALIDATION_FAILED`, `lastError` is populated: `EMPTY_GRAPH`
   for 0-node graphs, `EXIT_WEIGHT_OVERFLOW` with the offending 1-based `nodeId` and owning
   `instanceId`, `ZERO_LATENCY_CYCLE` with `nodeId`, `instanceId`, and cycle gain `value >= 1`,
   and `UNREACHABLE_CONVERSION` with `nodeId`, `instanceId`, `measureId`, and `toMeasureId`.
5. `AddNode`, `AddInstance`, and `AddChannel` populate `UNRESOLVED_MEASURE`, `UNALLOWED_MEASURE`,
   `UNRESOLVED_CONCEPT`, `INVALID_PARAM_COUNT`, and `INVALID_EXIT_KIND` with the offending symbol
   or node provenance. -/
@[ogmr_prop iface_lexicon_builder 30 "Structured Builder Validation Error Contract"]
theorem builder_lastError_contract_sound :
    -- (1) Slot initialization, clear, success/failure recording, and GetLastError guards
    builderGetLastError (some builderErrorInit) true = (.ok, some {}) ∧
    (∀ s : BuilderErrorSlot,
      (builderErrorClear s).lastError = {} ∧
      (builderErrorRecordSuccess s).lastError = {} ∧
      (∀ err : ValidationError, (builderErrorRecordFailure s err).lastError = err)) ∧
    (∀ slot : Option BuilderErrorSlot,
      builderGetLastError slot false = (.invalidArgument, none)) ∧
    builderGetLastError none true = (.invalidArgument, some {}) ∧
    (∀ s : BuilderErrorSlot, s.inCall = true →
      builderGetLastError (some s) true = (.reentrantCall, some {})) ∧
    (∀ s : BuilderErrorSlot, s.inCall = false →
      builderGetLastError (some s) true = (.ok, some s.lastError)) ∧
    -- (2) `applyBuilderDiag` clears on `.ok` and records structured `ValidationError` on `.error`
    (∀ {α : Type} (s : BuilderErrorSlot) (a : α),
      (applyBuilderDiag s (.ok a)).2.lastError = {}) ∧
    (∀ {α : Type} (s : BuilderErrorSlot) (st : ApiStatus) (err : ValidationError),
      (applyBuilderDiag (α := α) s (.error (st, err))).2.lastError = err) ∧
    -- (3) `lexiconBuilderBuildWithDiag`: never `.none` on `.validationFailed`, populates `.arbitrageCycle`
    (∀ (b : LexiconBuilderState) (err : ValidationError),
      lexiconBuilderBuildWithDiag b = .error (.validationFailed, err) → err.code ≠ .none) ∧
    (∀ (b : LexiconBuilderState),
      let sM := sortById (·.id) b.measures
      let sC := sortById (·.id) b.concepts
      (sM.map (·.id)).Nodup → (sC.map (·.id)).Nodup →
      ∀ (cList : List (ConceptDef sM.length)) (eList : List (ConvEdge sM.length Rat))
        (hrc : resolveRawConcepts (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM) sC = some cList),
        resolveRawConvs (fun mid => findFinIdx (fun m => decide (m.id = mid)) sM) b.converts = some eList →
        allNonEmptyDistinct ((List.finRange sM.length).map (fun i => sM[i.val].name)) = true →
        allNonEmptyDistinct ((List.finRange sC.length).map (fun j => (cList[j.val]'(by rw [resolveRawConcepts_length _ _ _ hrc]; exact j.isLt)).name)) = true →
        (List.finRange sC.length).all (fun j => (cList[j.val]'(by rw [resolveRawConcepts_length _ _ _ hrc]; exact j.isLt)).valid) = true →
        eList.all (fun e => validConvEdgeParams e.rate e.loss) = true →
        validateConversions eList = false →
        ∀ (slot : BuilderErrorSlot),
          let out := applyBuilderDiag slot (lexiconBuilderBuildWithDiag b)
          out.1 = .error .validationFailed ∧
          out.2.lastError.code = .arbitrageCycle ∧
          (1 : Rat) < out.2.lastError.value) ∧
    -- (4) `graphBuilderBuildWithDiag`: never `.none` on `.validationFailed`, exact codes + provenance
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
       (err : ValidationError),
      graphBuilderBuildWithDiag gb mIds cIds = .error (.validationFailed, err) → err.code ≠ .none) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (slot : BuilderErrorSlot),
      gb.nodes = [] →
      (applyBuilderDiag slot (graphBuilderBuildWithDiag gb)).1 = .error .validationFailed ∧
      (applyBuilderDiag slot (graphBuilderBuildWithDiag gb)).2.lastError = { code := .emptyGraph }) ∧
    (∀ {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
       (origins : Fin nV → NodeProvenance) (mIds : Fin nM → Nat) (cIds : Fin nC → Nat),
      0 < nV →
      checkNodesWithDiag clex g origins mIds cIds (List.finRange nV) = .ok () →
      checkEdgesWithDiag clex g origins mIds g.edges = .ok () →
      ∀ (errSnap : ValidationError),
        snapFlowGraphExitWeightsWithDiag g origins = .error errSnap →
        validateFlowGraphWithDiag clex g origins mIds cIds = .error (.validationFailed, errSnap) ∧
        errSnap.code = .exitWeightOverflow ∧
        ∃ v : Fin nV, errSnap.nodeId = v.val + 1 ∧ errSnap.instanceId = (origins v).instanceId) ∧
    (∀ {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g snapped : FlowGraph nM nC nV)
       (origins : Fin nV → NodeProvenance) (mIds : Fin nM → Nat) (cIds : Fin nC → Nat),
      0 < nV →
      checkNodesWithDiag clex g origins mIds cIds (List.finRange nV) = .ok () →
      checkEdgesWithDiag clex g origins mIds g.edges = .ok () →
      snapFlowGraphExitWeightsWithDiag g origins = .ok snapped →
      validateRule4ZeroLatencyCycles clex snapped = false →
      ∃ err : ValidationError,
        validateFlowGraphWithDiag clex g origins mIds cIds = .error (.validationFailed, err) ∧
        err.code = .zeroLatencyCycle ∧
        (1 : Rat) ≤ err.value ∧
        ∃ v : Fin nV, err.nodeId = v.val + 1 ∧ err.instanceId = (origins v).instanceId) ∧
    (∀ {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
       (origins : Fin nV → NodeProvenance) (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
       (e : EdgeDef nV) (esTail : List (EdgeDef nV)),
      0 < nV →
      g.edges = e :: esTail →
      checkNodesWithDiag clex g origins mIds cIds (List.finRange nV) = .ok () →
      validInternalBandwidth e.bandwidth = true →
      validChannelWeight e.weight = true →
      validChannelExit (isWorldActionNode g e.fromNode) e.exit = true →
      clex.routes (g.nodes e.fromNode).measure (g.nodes e.toNode).measure = none →
      validateFlowGraphWithDiag clex g origins mIds cIds =
        .error (.validationFailed,
          { code := .unreachableConversion
          , instanceId := (origins e.fromNode).instanceId
          , nodeId := e.fromNode.val + 1
          , exitKind := e.exit
          , measureId := mIds (g.nodes e.fromNode).measure
          , toMeasureId := mIds (g.nodes e.toNode).measure })) ∧
    -- (5) `graphBuilderAddNodeWithDiag`, `graphBuilderAddInstanceWithDiag`, `graphBuilderAddChannelWithDiag`
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (desc : SparseNodeDesc)
       (lookupM : Nat → Option (Fin nM)) (lookupC : Nat → Option (Fin nC)),
      validNodeBasic desc.threshold desc.leak = true →
      (desc.conceptId ≠ 0 → lookupC desc.conceptId = none →
        graphBuilderAddNodeWithDiag gb desc lookupM lookupC =
          .error (.notFound, { code := .unresolvedConcept, nodeId := gb.nodes.length + 1, conceptId := desc.conceptId })) ∧
      (desc.conceptId = 0 → desc.params = [] → desc.measureId = 0 →
        graphBuilderAddNodeWithDiag gb desc lookupM lookupC =
          .error (.invalidArgument, { code := .unresolvedMeasure, nodeId := gb.nodes.length + 1 })) ∧
      (desc.conceptId = 0 → desc.params = [] → desc.measureId ≠ 0 → lookupM desc.measureId = none →
        graphBuilderAddNodeWithDiag gb desc lookupM lookupC =
          .error (.notFound, { code := .unresolvedMeasure, nodeId := gb.nodes.length + 1, measureId := desc.measureId })) ∧
      (desc.conceptId = 0 → desc.params ≠ [] →
        graphBuilderAddNodeWithDiag gb desc lookupM lookupC =
          .error (.invalidArgument,
            { code := .invalidParamCount, nodeId := gb.nodes.length + 1, conceptId := 0
            , value := (desc.params.length : Rat) })) ∧
      (∀ c : Fin nC, desc.conceptId ≠ 0 → lookupC desc.conceptId = some c →
        desc.params.length ≠ (gb.clex.lexicon.concepts c).params.length →
        graphBuilderAddNodeWithDiag gb desc lookupM lookupC =
          .error (.invalidArgument,
            { code := .invalidParamCount, nodeId := gb.nodes.length + 1, conceptId := desc.conceptId
            , value := (desc.params.length : Rat) })) ∧
      (∀ (c : Fin nC) (m : Fin nM), desc.conceptId ≠ 0 → lookupC desc.conceptId = some c →
        desc.params.length = (gb.clex.lexicon.concepts c).params.length →
        desc.measureId ≠ 0 → lookupM desc.measureId = some m →
        (gb.clex.lexicon.concepts c).acceptsMeasure m = false →
        graphBuilderAddNodeWithDiag gb desc lookupM lookupC =
          .error (.invalidArgument,
            { code := .unallowedMeasure, nodeId := gb.nodes.length + 1
            , measureId := desc.measureId, conceptId := desc.conceptId }))) ∧
    (∀ {nM1 nC1 nM2 nC2 : Nat} (gb : GraphBuilderState nM2 nC2) (child : GraphAsset nM1 nC1)
       (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2))
       (childMIds : Fin nM1 → Nat) (childCIds : Fin nC1 → Nat) (hpos : 0 < child.nV),
      gb.contextId = child.contextId →
      let nd0 := child.authored.nodes ⟨0, hpos⟩
      (embedM nd0.measure = none →
        graphBuilderAddInstanceWithDiag gb child embedM embedC childMIds childCIds =
          .error (.notFound,
            { code := .unresolvedMeasure
            , instanceId := gb.instances.length + 1
            , nodeId := gb.nodes.length + 1
            , measureId := childMIds nd0.measure
            , conceptId := (nd0.conceptId.map childCIds).getD 0 })) ∧
      (∀ (m2 : Fin nM2) (c1 : Fin nC1),
        embedM nd0.measure = some m2 → nd0.conceptId = some c1 → embedC c1 = none →
        graphBuilderAddInstanceWithDiag gb child embedM embedC childMIds childCIds =
          .error (.notFound,
            { code := .unresolvedConcept
            , instanceId := gb.instances.length + 1
            , nodeId := gb.nodes.length + 1
            , measureId := childMIds nd0.measure
            , conceptId := childCIds c1 }))) ∧
    (∀ {nM nC : Nat} (gb : GraphBuilderState nM nC) (ch : RawChannelDesc)
       (hf0 : ch.fromNodeId ≠ 0), ch.toNodeId ≠ 0 →
      validChannelWeight ch.weight = true → validAuthoringBandwidth ch.bandwidth = true →
      (hf : ch.fromNodeId ≤ gb.nodes.length) → ch.toNodeId ≤ gb.nodes.length →
      validChannelExit (gb.nodes[ch.fromNodeId - 1]'(by omega)).def_.conceptId.isSome ch.exitKind = false →
      graphBuilderAddChannelWithDiag gb ch =
        .error (.invalidArgument,
          { code := .invalidExitKind
          , instanceId := (gb.nodes[ch.fromNodeId - 1]'(by omega)).origin.instanceId
          , nodeId := ch.fromNodeId
          , exitKind := ch.exitKind })) := by
  refine ⟨rfl, fun _ => ⟨rfl, rfl, fun _ => rfl⟩, fun _ => rfl, rfl, ?_, ?_,
          fun _ _ => rfl, fun _ _ _ => rfl,
          lexiconBuilderBuildWithDiag_no_none_on_validationFailed, ?_,
          graphBuilderBuildWithDiag_no_none_on_validationFailed, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hc; simp [builderGetLastError, hc]
  · intro s hc; simp [builderGetLastError, hc]
  · intro b; dsimp only
    intro hndM hndC cList eList hrc hre hmDist hcDist hcVal hdom hfail slot
    rcases lexiconBuilderBuildWithDiag_arbitrage b hndM hndC cList eList hrc hre hmDist hcDist hcVal hdom hfail with
      ⟨err, herr, hcode, hgt1, _⟩
    rw [herr]
    exact ⟨rfl, hcode, hgt1⟩
  · intro _ _ gb slot hemp
    have hdiag : graphBuilderBuildWithDiag gb = .error (.validationFailed, { code := .emptyGraph }) := by
      unfold graphBuilderBuildWithDiag; simp [hemp]
    rw [hdiag]; exact ⟨rfl, rfl⟩
  · intro _ _ nV clex g origins mIds cIds hpos hn he errSnap hsnap
    have hne0 : nV ≠ 0 := by omega
    refine ⟨?_, snapFlowGraphExitWeightsWithDiag_err_spec g origins errSnap hsnap⟩
    unfold validateFlowGraphWithDiag
    simp [hne0, hn, he, hsnap]
  · intro _ _ nV clex g snapped origins mIds cIds hpos hn he hsnap hr4False
    have hne0 : nV ≠ 0 := by omega
    cases hr4 : validateRule4ZeroLatencyCyclesWithDiag clex snapped origins with
    | ok u =>
      cases u
      have ht := (validateRule4ZeroLatencyCyclesWithDiag_ok_iff clex snapped origins).mp hr4
      rw [ht] at hr4False; cases hr4False
    | error err =>
      refine ⟨err, ?_, validateRule4ZeroLatencyCyclesWithDiag_err_spec clex snapped origins err hr4⟩
      unfold validateFlowGraphWithDiag
      simp [hne0, hn, he, hsnap, hr4]
  · intro _ _ nV clex g origins mIds cIds e esTail hpos hedges hn hbw hw hex hroute
    have hne0 : nV ≠ 0 := by omega
    unfold validChannelWeight at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    have hnotNeg : ¬ (e.weight < 0) := Rat.not_lt.mpr hw.1
    have hnotGt1 : ¬ (1 < e.weight) := Rat.not_lt.mpr hw.2
    unfold validateFlowGraphWithDiag
    simp only [beq_iff_eq, hne0, ↓reduceIte, hn, hedges, checkEdgesWithDiag,
               hbw, Bool.not_true, decide_eq_false hnotNeg, Bool.or_self, Bool.false_eq_true,
               decide_eq_false hnotGt1, hex, hroute, Option.isNone_none]
  · intro _ _ gb desc lookupM lookupC hbasic
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hc0 hnone
      unfold graphBuilderAddNodeWithDiag
      simp [hbasic, hc0, hnone]
    · intro hc0 hp hm0
      unfold graphBuilderAddNodeWithDiag
      simp [hbasic, hc0, hp, hm0]
    · intro hc0 hp hm0 hnone
      unfold graphBuilderAddNodeWithDiag
      simp [hbasic, hc0, hp, hm0, hnone]
    · intro hc0 hp
      have hne : desc.params.isEmpty = false := by
        cases h : desc.params with
        | nil => exact False.elim (hp h)
        | cons _ _ => rfl
      unfold graphBuilderAddNodeWithDiag
      simp [hbasic, hc0, hne]
    · intro c hc0 hsome hlen
      unfold graphBuilderAddNodeWithDiag
      simp [hbasic, hc0, hsome, hlen]
    · intro c m hc0 hsome hlen hm0 hmSome hacc
      unfold graphBuilderAddNodeWithDiag
      simp [hbasic, hc0, hsome, hlen, hm0, hmSome, hacc]
  · intro _ _ _ _ gb child embedM embedC childMIds childCIds hpos hctx
    have hfrGen : ∀ (n : Nat) (h : 0 < n), ∃ rest, List.finRange n = ⟨0, h⟩ :: rest := by
      intro n h; cases n with
      | zero => omega
      | succ k => exact ⟨(List.finRange k).map Fin.succ, by rw [List.finRange_succ]; rfl⟩
    rcases hfrGen child.nV hpos with ⟨rest, hfr⟩
    refine ⟨?_, ?_⟩
    · intro hmNone
      unfold graphBuilderAddInstanceWithDiag
      simp only [hctx, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hfr]
      unfold checkInstanceSymbolsWithDiag
      simp [hmNone]
    · intro m2 c1 hmSome hcSome hcNone
      unfold graphBuilderAddInstanceWithDiag
      simp only [hctx, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hfr]
      unfold checkInstanceSymbolsWithDiag
      simp [hmSome, hcSome, hcNone]
  · intro _ _ gb ch hf0 ht0 hw hbw hfLe htLe hexFalse
    have hnotOob : ¬ (ch.fromNodeId > gb.nodes.length ∨ ch.toNodeId > gb.nodes.length) := by omega
    unfold graphBuilderAddChannelWithDiag
    simp [hf0, ht0, hw, hbw, hnotOob, hexFalse]

/-! ## 4. Concrete Diamond `LexiconBuilder` Import, Nested `GraphBuilder` DAG & Provenance Verification -/

namespace AuthoringOracle

private def m0 : Fin 1 := ⟨0, by omega⟩
private def c0 : Fin 1 := ⟨0, by omega⟩

private def lex1 : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ => { name := "act", allowedMeasures := [m0] }

private def clex1 : CompiledLexicon 1 1 := compileLexiconChecked lex1

private def lex2Disjoint : Lexicon 2 2 where
  measureNames := fun i => if i.val = 0 then "mana" else "fire"
  converts := []
  concepts := fun j =>
    if j.val = 0 then
      { name := "spark", allowedMeasures := [⟨0, by omega⟩],
        params := [{ name := "power", lo := some 0, hi := some 10 }] }
    else
      { name := "poly", allowedMeasures := [] }

private def clex2Disjoint : CompiledLexicon 2 2 := compileLexiconChecked lex2Disjoint

private def baseLexB : LexiconBuilderState :=
  { contextId := 1
  , measures := [{ id := 1, name := "mana" }]
  , concepts := [{ id := 1, name := "spark", allowedMeasures := [1] }] }

private def branchALexB : LexiconBuilderState :=
  { contextId := 1
  , measures := [{ id := 1, name := "mana" }, { id := 2, name := "fire" }]
  , concepts := [{ id := 1, name := "spark", allowedMeasures := [1] }]
  , converts := [{ fromId := 1, toId := 2, rate := 1, loss := 0 }] }

private def branchBLexB : LexiconBuilderState :=
  { contextId := 1
  , measures := [{ id := 1, name := "mana" }, { id := 2, name := "fire" }]
  , concepts := [{ id := 1, name := "spark", allowedMeasures := [1] },
                 { id := 2, name := "beam", allowedMeasures := [1, 2],
                   params := [{ name := "focus", lo := some 0, hi := some 1 }] }] }

private def arbLexB : LexiconBuilderState :=
  { contextId := 1
  , measures := [{ id := 1, name := "mana" }, { id := 2, name := "fire" }]
  , converts := [{ fromId := 1, toId := 2, rate := 2, loss := 0 },
                 { fromId := 2, toId := 1, rate := 1, loss := 0 }] }

/-- Reusable 0-entry leaf graph (`1` world-action node, `entryCount = 0`, `compiled = none`). -/
private def gbLeafSink : GraphBuilderState 1 1 :=
  { contextId := 1
  , clex := clex1
  , nodes := [{ def_ := { measure := m0, conceptId := some c0 }, origin := {} }] }

private def buildNestedTop : Except ApiStatus (GraphAsset 1 1) := do
  let leaf ← graphBuilderBuild gbLeafSink
  -- Level 1 (`mid`): direct router + instantiated 0-entry `leaf`
  let gbMid0 := graphBuilderCreate 1 clex1
  let (gbMid1, nRouter) ← graphBuilderAddNode gbMid0 { measureId := some m0 }
  let (gbMid2, instLeaf) ← graphBuilderAddInstance gbMid1 leaf some some
  let nLeafSink ← graphBuilderGetInstanceNode gbMid2 instLeaf 1
  let gbMid3 ← graphBuilderAddChannel gbMid2 { fromNodeId := nRouter, toNodeId := nLeafSink, weight := 1 }
  let mid ← graphBuilderBuild gbMid3
  -- Level 2 (`top`): direct entry router + instantiated `mid`
  let gbTop0 := graphBuilderCreate 1 clex1
  let (gbTop1, nEntry) ← graphBuilderAddNode gbTop0 { measureId := some m0 }
  let (gbTop2, instMid) ← graphBuilderAddInstance gbTop1 mid some some
  let nMidRouter ← graphBuilderGetInstanceNode gbTop2 instMid 1
  let gbTop3 ← graphBuilderAddChannel gbTop2 { fromNodeId := nEntry, toNodeId := nMidRouter, weight := 1 }
  graphBuilderBuild gbTop3

private structure CompWorld where
  seenInTag  : Nat := 0
  seenOutTag : Nat := 0
  delivered  : Rat := 0
  deriving DecidableEq, Repr

private def compAdapter : Adapter 1 1 CompWorld String where
  inChannelOpen := fun w info => ({ w with seenInTag := info.sourceTag }, {})
  inChannelStep := fun w _ => (w, { supply := 80, shouldClose := true })
  inChannelClose := fun w _ => w
  outChannelOpen := fun w info => ({ w with seenOutTag := info.sourceTag }, {})
  outChannelPulse := fun w info =>
    match info.conceptId with
    | some _ => ({ w with delivered := w.delivered + info.budget }, { consumed := info.budget })
    | none => (w, {})
  outChannelStream := fun w info =>
    match info.conceptId with
    | some _ => ({ w with delivered := w.delivered + info.budget }, { consumed := info.budget })
    | none => (w, {})
  outChannelClose := fun w _ => w
  mergeLoci := fun w _ => (w, "comp")

private def runNestedResult : Option (CompWorld × RunStatus) :=
  match buildNestedTop with
  | .error _ => none
  | .ok asset =>
    match asset.compiled with
    | none => none
    | some cg =>
      let vr0 := createRunCore cg ({} : CompWorld) "comp" 42 1
      let vr1 := stepRunCore clex1 cg compAdapter {} vr0 1
      some (vr1.world, vr1.run.status)

private structure ProvenanceSummary where
  nV         : Nat
  entryCount : Nat
  orig1      : Option NodeProvenance
  orig3      : Option NodeProvenance
  chOrig0    : Option Nat
  chOrig1    : Option Nat
  deriving DecidableEq, Repr

private def nestedProvenanceSummary : Option ProvenanceSummary :=
  match buildNestedTop with
  | .error _ => none
  | .ok asset =>
    some { nV := asset.nV
         , entryCount := asset.entryCount
         , orig1 := (graphAssetGetNodeOrigin asset 1).toOption
         , orig3 := (graphAssetGetNodeOrigin asset 3).toOption
         , chOrig0 := graphAssetGetChannelOrigin asset 0
         , chOrig1 := graphAssetGetChannelOrigin asset 1 }

private def leafSummary : Option (Nat × Nat × Bool) :=
  match graphBuilderBuild gbLeafSink with
  | .error _ => none
  | .ok leaf => some (leaf.nV, leaf.entryCount, leaf.isExecutable)

private def diagOf {α : Type} : Except (ApiStatus × ValidationError) α → Option (ApiStatus × ValidationErrorCode × Nat × Nat)
  | .error (st, err) => some (st, err.code, err.instanceId, err.nodeId)
  | .ok _ => none

private def emptyGraphDiag : Option (ApiStatus × ValidationErrorCode) :=
  match graphBuilderBuildWithDiag (graphBuilderCreate 1 clex1) with
  | .error (st, err) => some (st, err.code)
  | .ok _ => none

private def diamondMergeBuilt : Bool :=
  match do let m1 ← lexiconBuilderImport branchALexB branchBLexB
           let merged ← lexiconBuilderImport m1 baseLexB
           lexiconBuilderBuild merged with
  | .ok _ => true
  | .error _ => false

private def isBuildLexOk (b : LexiconBuilderState) : Bool :=
  match lexiconBuilderBuild b with
  | .ok _ => true
  | .error _ => false

private def diamondMergeCounts : Nat × Nat × Nat :=
  match do let m1 ← lexiconBuilderImport branchALexB branchBLexB
           lexiconBuilderImport m1 baseLexB with
  | .ok s => (s.measures.length, s.concepts.length, s.converts.length)
  | .error _ => (0, 0, 0)

private def importErrOf (r : Except ApiStatus LexiconBuilderState) : Option ApiStatus :=
  match r with
  | .error e => some e
  | .ok _ => none

private def f64_0_1 : Rat := (3602879701896397 : Rat) / ((2 ^ 55 : Nat) : Rat)
private def f64_0_8 : Rat := (3602879701896397 : Rat) / ((2 ^ 52 : Nat) : Rat)
private def f64_0_9 : Rat := (8106479329266893 : Rat) / ((2 ^ 53 : Nat) : Rat)
private def f64_ulp52 : Rat := (1 : Rat) / ((2 ^ 52 : Nat) : Rat)
private def f64_ulp53 : Rat := (1 : Rat) / ((2 ^ 53 : Nat) : Rat)
private def f64_ulp56 : Rat := (1 : Rat) / ((2 ^ 56 : Nat) : Rat)

private def gbParallelDust : GraphBuilderState 1 1 :=
  { contextId := 1
  , clex := clex1
  , nodes := [{ def_ := { measure := m0, conceptId := none }, origin := {} },
              { def_ := { measure := m0, conceptId := some c0 }, origin := {} }]
  , edges := [{ desc := { fromNodeId := 1, toNodeId := 2, weight := 1, bandwidth := .infinite }, instanceId := 0 },
              { desc := { fromNodeId := 1, toNodeId := 2, weight := f64_ulp52, bandwidth := .infinite }, instanceId := 0 }] }

private def gbSelfLoopDust : GraphBuilderState 1 1 :=
  { contextId := 1
  , clex := clex1
  , nodes := [{ def_ := { measure := m0, conceptId := none }, origin := {} },
              { def_ := { measure := m0, conceptId := none }, origin := {} }]
  , edges := [{ desc := { fromNodeId := 1, toNodeId := 2, weight := 1, bandwidth := .infinite }, instanceId := 0 },
              { desc := { fromNodeId := 2, toNodeId := 2, weight := f64_0_1, bandwidth := .infinite }, instanceId := 0 },
              { desc := { fromNodeId := 2, toNodeId := 2, weight := f64_0_9, bandwidth := .infinite }, instanceId := 0 }] }

private def gbOverflowInst : GraphBuilderState 1 1 :=
  { contextId := 1
  , clex := clex1
  , nodes := [{ def_ := { measure := m0, conceptId := none }, origin := { instanceId := 2, sourceNodeId := 1 } },
              { def_ := { measure := m0, conceptId := none }, origin := {} }]
  , edges := [{ desc := { fromNodeId := 1, toNodeId := 2, weight := 3 / 4, bandwidth := .infinite }, instanceId := 0 },
              { desc := { fromNodeId := 1, toNodeId := 2, weight := 3 / 4, bandwidth := .infinite }, instanceId := 0 }] }

private def gbZeroCycleInst : GraphBuilderState 1 1 :=
  { contextId := 1
  , clex := clex1
  , nodes := [{ def_ := { measure := m0, conceptId := none }, origin := { instanceId := 3, sourceNodeId := 1 } }]
  , edges := [{ desc := { fromNodeId := 1, toNodeId := 1, weight := 1, bandwidth := .infinite }, instanceId := 0 }] }

private def gbUnreachConv : GraphBuilderState 2 2 :=
  { contextId := 1
  , clex := clex2Disjoint
  , nodes := [{ def_ := { measure := ⟨0, by omega⟩, conceptId := none }, origin := { instanceId := 4, sourceNodeId := 1 } },
              { def_ := { measure := ⟨1, by omega⟩, conceptId := none }, origin := {} }]
  , edges := [{ desc := { fromNodeId := 1, toNodeId := 2, weight := 1, bandwidth := .infinite }, instanceId := 0 }] }

private def leafMissingConceptDiag : Option (ApiStatus × ValidationErrorCode × Nat × Nat) :=
  match graphBuilderBuild gbLeafSink with
  | .error _ => none
  | .ok leaf =>
    diagOf (graphBuilderAddInstanceWithDiag (graphBuilderCreate 1 clex1) leaf some (fun _ => none))

private def isExecutableOk {nM nC : Nat} : Except ApiStatus (GraphAsset nM nC) → Bool
  | .ok a => a.isExecutable
  | .error _ => false

theorem modularity_composition_and_diamond_import_verified :
    -- All diamond-import branches and merged lexicon build independently
    isBuildLexOk baseLexB = true ∧
    isBuildLexOk branchALexB = true ∧
    isBuildLexOk branchBLexB = true ∧
    diamondMergeBuilt = true ∧
    diamondMergeCounts = (2, 2, 1) ∧
    importErrOf (lexiconBuilderImport baseLexB { contextId := 1, measures := [{ id := 9, name := "mana" }] }) = some .alreadyExists ∧
    importErrOf (lexiconBuilderImport baseLexB { contextId := 2 }) = some .invalidArgument ∧
    emptyGraphDiag = some (.validationFailed, .emptyGraph) ∧
    -- Real builder transition structured ValidationError diagnostics
    diagOf (lexiconBuilderBuildWithDiag arbLexB) = some (.validationFailed, .arbitrageCycle, 0, 0) ∧
    diagOf (graphBuilderBuildWithDiag gbOverflowInst) = some (.validationFailed, .exitWeightOverflow, 2, 1) ∧
    diagOf (graphBuilderBuildWithDiag gbZeroCycleInst) = some (.validationFailed, .zeroLatencyCycle, 3, 1) ∧
    diagOf (graphBuilderBuildWithDiag gbUnreachConv) = some (.validationFailed, .unreachableConversion, 4, 1) ∧
    diagOf (graphBuilderAddNodeWithDiag (graphBuilderCreate 1 clex2Disjoint) { measureId := 1, conceptId := 99 }) =
      some (.notFound, .unresolvedConcept, 0, 1) ∧
    diagOf (graphBuilderAddNodeWithDiag (graphBuilderCreate 1 clex2Disjoint) { measureId := 2, conceptId := 1, params := [1] }) =
      some (.invalidArgument, .unallowedMeasure, 0, 1) ∧
    diagOf (graphBuilderAddNodeWithDiag (graphBuilderCreate 1 clex2Disjoint) { measureId := 1, conceptId := 1, params := [] }) =
      some (.invalidArgument, .invalidParamCount, 0, 1) ∧
    diagOf (graphBuilderAddNodeWithDiag (graphBuilderCreate 1 clex2Disjoint) { measureId := 0, conceptId := 2 }) =
      some (.invalidArgument, .unresolvedMeasure, 0, 1) ∧
    leafMissingConceptDiag = some (.notFound, .unresolvedConcept, 1, 1) ∧
    diagOf (graphBuilderAddChannelWithDiag gbLeafSink { fromNodeId := 1, toNodeId := 1, exitKind := none, weight := 1 }) =
      some (.invalidArgument, .invalidExitKind, 0, 1) ∧
    leafSummary = some (1, 0, false) ∧
    nestedProvenanceSummary =
      some { nV := 3, entryCount := 1
           , orig1 := some { instanceId := 0, sourceNodeId := 0 }
           , orig3 := some { instanceId := 1, sourceNodeId := 2 }
           , chOrig0 := some 1, chOrig1 := some 0 } ∧
    runNestedResult = some ({ seenInTag := 42, seenOutTag := 42, delivered := 80 }, .finished) ∧
    -- Canonical binary64 1-ULP water-filling bit-for-bit matches native/src/graph.cpp:projectExitGroupWeights
    (snapExitWeightsDown [1, f64_ulp52]).toOption = some [1 - f64_ulp52, f64_ulp52] ∧
    (snapExitWeightsDown [f64_0_1, f64_0_9]).toOption = some [f64_0_1, f64_0_9 - f64_ulp53] ∧
    (snapExitWeightsDown [f64_0_1, f64_0_1, f64_0_8]).toOption = some [f64_0_1, f64_0_1, f64_0_8 - f64_ulp53] ∧
    (snapExitWeightsDown (List.replicate 10 f64_0_1)).toOption =
      some (List.replicate 4 (f64_0_1 - f64_ulp56) ++ List.replicate 6 f64_0_1) ∧
    -- Unified GraphBuilder acceptance on both binary64 dust repros
    isExecutableOk (graphBuilderBuild gbParallelDust) = true ∧
    isExecutableOk (graphBuilderBuild gbSelfLoopDust) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel⟩

end AuthoringOracle

end OGMR
