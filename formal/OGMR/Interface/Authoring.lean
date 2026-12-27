import OGMR.Theory.Lexicon
import OGMR.Runtime.Graph
import OGMR.Runtime.Adapter
import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems
import OGMR.Runtime.Engine.GlobalTheorems
import OGMR.Spec.Attr

/-!
  # OGMR.Interface.Authoring — End-to-End Builders, Unified Topology & Extension Soundness (v1.0.0)

  Machine-checked verification of OGMR's complete authoring-to-Core compilation pipeline:
  1. `LexiconBuilder` → `CompiledLexicon`:
     - Context-global monotonic 1-based ID allocation;
     - Atomic `addMeasure`, `addConcept` (static `allowedMeasures` whitelist + named `ParamRange`
       validation), `addConversion`, `clear` (preserving monotonic Context IDs), and multi-source
       `import` (cross-Context isolation, atomic namespace collision rejection, diamond idempotency);
     - `lexiconBuilderBuild` sorting sparse Context measure IDs strictly ascending into dense
       `Fin nM`, guaranteeing 4th-key measure-ID canonicality = Core `Fin nM` order, Theorem 2
       validity, concept `allowedMeasures` faithfulness, and import-order-independent APSP routing;
  2. `PatternBuilder` → `Pattern` / `CoreGraph`:
     - Node validation (`ConceptDef.allowedMeasures` enforcement: `[]` requires explicit measure,
       `[m]` allows `none` auto-inherit or `some m`, `≥ 2` requires explicit `some m ∈ allowedMeasures`;
       parameter arity; LIF threshold/leak validation), channel validation (`exitKind`,
       `weight ∈ [0, 1]`, `B ≥ 0` with `0` normalized to `+∞`), `clear` (restarting local 1-based node IDs from `1`), non-empty
       Pattern build (0 auto-`IN` allowed), Graph build (`≥ 1` auto-`IN`), builder intact;
  3. Cross-Lexicon `GraphBuilder` (`CompositionBuilder`) → Unified Topology (`flattenComposition` / `compileComposition`):
     - Cross-Lexicon symbol remapping (`remapPattern`) preserving auto-`IN` identically;
     - Complete structural faithfulness of `flattenComposition` for arbitrary multi-instance
       `GraphChannel`-wired compositions (injective vertex union, exact node preservation, exact
       bidirectional IFF characterization of auto-`IN` deduction);
     - `clear` (restarting local 1-based instance IDs from `1`), general multi-instance wired
       runtime trajectory equivalence, and instance-order swap isomorphism (`FlowGraphIso`)
       instantiating `canonicalAutoInNodes_iso_equivariant`;
  4. Non-vacuous `compileExtension` & `extension_lowering_soundness` (observational equivalence +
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

/-- `LexiconBuilder` composes independent Lexicons from the same `Context` via `Import` and
compiles them into immutable Lexicons via `Build`:

1. Importing a Lexicon from another `Context` returns `INVALID_ARGUMENT`.
2. If distinct Context IDs share a UTF-8 name in the Measure or Concept namespace, `Import` fails
   atomically with `ALREADY_EXISTS` and leaves the builder unchanged.
3. Re-importing the same source Lexicon (including across diamond dependencies) is idempotent.
4. `Build` sorts sparse Context measure IDs in ascending order into dense indices so lexicographic
   tie-breaking matches original Context measure ID order. It preserves each concept's
   `allowedMeasures` whitelist and named `ParamRange` bounds, checks every conversion edge domain,
   and establishes a global no-arbitrage valuation (Tier 0 §1).
5. Permuting measure, concept, or conversion declaration order produces the same compiled symbol
   indices and canonical conversion routing table (rates, retentions, hop counts, and edge
   sequences). -/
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

/-! ## 2. Two-Layer Modularity: `Pattern`, `PatternBuilder` & `Composition` -/

/-- Reusable modular `Pattern`: pure `G = (V, E)` with zero explicit ports. -/
structure Pattern (nM nC nV : Nat) where
  nodes : Fin nV → NodeDef nM nC
  edges : List (EdgeDef nV)

def Pattern.toFlowGraph {nM nC nV : Nat} (p : Pattern nM nC nV) : FlowGraph nM nC nV :=
  { nodes := p.nodes, edges := p.edges }

def validateModularPattern {nM nC nV : Nat} (clex : CompiledLexicon nM nC) (p : Pattern nM nC nV) : Bool :=
  validatePattern clex p.toFlowGraph

/-- Authoring-layer node descriptor (`measureId = none` auto-inherits when `concept.allowedMeasures = [m]`). -/
structure RawNodeDesc (nM nC : Nat) where
  measureId : Option (Fin nM) := none
  conceptId : Option (Fin nC) := none
  params    : List Rat := []
  threshold : Rat := 0
  leak      : Rat := 0
  deriving DecidableEq, Repr

/-- Authoring-layer channel descriptor (1-based local node IDs). -/
structure RawChannelDesc where
  fromNodeId : Nat
  exitKind   : Option ExitKind := none
  toNodeId   : Nat
  weight     : Rat := 1
  bandwidth  : Bandwidth Rat := .infinite
  deriving DecidableEq, Repr

structure PatternBuilderState (nM nC : Nat) where
  clex  : CompiledLexicon nM nC
  nodes : List (NodeDef nM nC) := []
  edges : List RawChannelDesc := []

def patternBuilderCreate {nM nC : Nat} (clex : CompiledLexicon nM nC) : PatternBuilderState nM nC :=
  { clex := clex }

/-- Models `PatternBuilder.Clear`: empties staged nodes and channels while preserving `clex`;
    local 1-based node IDs restart from `1` on subsequent `AddNode` calls. -/
def patternBuilderClear {nM nC : Nat} (pb : PatternBuilderState nM nC) : PatternBuilderState nM nC :=
  { clex := pb.clex, nodes := [], edges := [] }

/-- Models `PatternBuilder.AddNode`:
    - Delegates basic `threshold ≥ 0 ∧ leak ≥ 0` checks to shared Tier 1 `validNodeBasic`
      (explicitly permitting `threshold = 0` with `leak > 0`, which lowers to `.router m`);
    - Enforces `ConceptDef.allowedMeasures`:
      - `allowedMeasures = []` requires explicit registered `measureId = some m`;
      - `allowedMeasures = [m]` permits `measureId = none` (auto-inheriting `m`) or `some m`;
      - `allowedMeasures.length ≥ 2` requires explicit `some m` with `m ∈ allowedMeasures`;
    - Rejects wrong parameter arity and missing/disallowed measures with `.invalidArgument`;
    - Appends the validated `NodeDef` and returns its 1-based local node ID. -/
def patternBuilderAddNode {nM nC : Nat} (pb : PatternBuilderState nM nC) (desc : RawNodeDesc nM nC) :
    Except ApiStatus (PatternBuilderState nM nC × Nat) :=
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
          .ok ({ pb with nodes := pb.nodes ++ [nd] }, pb.nodes.length + 1)
    | some c =>
      let cdef := pb.clex.lexicon.concepts c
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
          .ok ({ pb with nodes := pb.nodes ++ [nd] }, pb.nodes.length + 1)

/-- Models `PatternBuilder.AddChannel`:
    - Rejects sentinel `0` node IDs, invalid `weight ∉ [0, 1]`, or negative `bandwidth < 0`
      (`!validAuthoringBandwidth`) with `.invalidArgument`;
    - Rejects out-of-bounds 1-based `fromNodeId` / `toNodeId` with `.notFound`;
    - Delegates `exitKind` compatibility to shared Tier 1 `validChannelExit` (`.invalidArgument`);
    - Normalizes `bandwidth = 0` to `.infinite` via `normalizeAuthoringBandwidth` so staged edges
      satisfy Core IR `validInternalBandwidth`. -/
def patternBuilderAddChannel {nM nC : Nat} (pb : PatternBuilderState nM nC) (ch : RawChannelDesc) :
    Except ApiStatus (PatternBuilderState nM nC) :=
  if hsent : ch.fromNodeId = 0 ∨ ch.toNodeId = 0 ∨
             !validChannelWeight ch.weight ∨ !validAuthoringBandwidth ch.bandwidth then
    .error .invalidArgument
  else if hoob : ch.fromNodeId > pb.nodes.length ∨ ch.toNodeId > pb.nodes.length then
    .error .notFound
  else
    let srcNd := pb.nodes[ch.fromNodeId - 1]'(by omega)
    if !validChannelExit srcNd.conceptId.isSome ch.exitKind then .error .invalidArgument
    else .ok { pb with edges := pb.edges ++ [{ ch with bandwidth := normalizeAuthoringBandwidth ch.bandwidth }] }

private def resolveBuilderEdges (nV : Nat) : List RawChannelDesc → Option (List (EdgeDef nV))
  | [] => some []
  | ch :: rest =>
    if h : 0 < ch.fromNodeId ∧ ch.fromNodeId ≤ nV ∧ 0 < ch.toNodeId ∧ ch.toNodeId ≤ nV then
      match resolveBuilderEdges nV rest with
      | some tail =>
        some ({ fromNode := ⟨ch.fromNodeId - 1, by omega⟩
              , toNode := ⟨ch.toNodeId - 1, by omega⟩
              , exit := ch.exitKind
              , weight := ch.weight
              , bandwidth := ch.bandwidth } :: tail)
      | none => none
    else none

/-- Models `PatternBuilder.Build`: non-empty pattern (`nV > 0`), 0 auto-`IN` permitted,
    validates via `validatePattern`, builder state remains intact for repeated builds. -/
def patternBuilderBuildPattern {nM nC : Nat} (pb : PatternBuilderState nM nC) :
    Except ApiStatus (Pattern nM nC pb.nodes.length) :=
  match resolveBuilderEdges pb.nodes.length pb.edges with
  | none => .error .notFound
  | some es =>
    let p : Pattern nM nC pb.nodes.length :=
      { nodes := fun i => pb.nodes[i.val], edges := es }
    if validateModularPattern pb.clex p then .ok p
    else .error .validationFailed

/-- Models `PatternBuilder.BuildGraph`: builds standalone executable `CoreGraph` requiring
    `nV > 0` and `≥ 1` automatic `IN` entry, validating all static rules and lowering to `CoreGraph`. -/
def patternBuilderBuildGraph {nM nC : Nat} (pb : PatternBuilderState nM nC) :
    Except ApiStatus (CoreGraph nM nC (2 * pb.nodes.length)) :=
  match resolveBuilderEdges pb.nodes.length pb.edges with
  | none => .error .notFound
  | some es =>
    let fg : FlowGraph nM nC pb.nodes.length :=
      { nodes := fun i => pb.nodes[i.val], edges := es }
    if validateGraph pb.clex fg then .ok (lowerGraph pb.clex fg)
    else .error .validationFailed

/-- `PatternBuilder.Build` validates and compiles a non-empty reusable `Pattern` fragment.
Standalone `PatternBuilder.BuildGraph` compilation requires at least one automatic `IN` entry and
produces a valid, well-typed `CoreGraph` (`CoreGraphValid` and `CoreGraphWellTyped`). -/
@[ogmr_prop iface_composition 10 "Pattern and Standalone Graph Builder Soundness"]
theorem patternBuilderBuild_sound {nM nC : Nat} (pb : PatternBuilderState nM nC) :
    (∀ p, patternBuilderBuildPattern pb = .ok p →
      0 < pb.nodes.length ∧ validateModularPattern pb.clex p = true) ∧
    (∀ cg, patternBuilderBuildGraph pb = .ok cg →
      0 < pb.nodes.length ∧ CoreGraphValid cg ∧ CoreGraphWellTyped pb.clex cg) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    unfold patternBuilderBuildPattern at hp
    cases hre : resolveBuilderEdges pb.nodes.length pb.edges with
    | none => rw [hre] at hp; cases hp
    | some es =>
      rw [hre] at hp; dsimp only at hp
      by_cases hv : validateModularPattern pb.clex { nodes := fun i => pb.nodes[i.val], edges := es } = true
      · simp only [hv, ↓reduceIte, Except.ok.injEq] at hp
        subst hp
        have hpos : 0 < pb.nodes.length := by
          unfold validateModularPattern validatePattern at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          exact hv.1.1.1
        exact ⟨hpos, hv⟩
      · simp [hv] at hp
  · intro cg hcg
    unfold patternBuilderBuildGraph at hcg
    cases hre : resolveBuilderEdges pb.nodes.length pb.edges with
    | none => rw [hre] at hcg; cases hcg
    | some es =>
      rw [hre] at hcg; dsimp only at hcg
      by_cases hv : validateGraph pb.clex { nodes := fun i => pb.nodes[i.val], edges := es } = true
      · simp only [hv, ↓reduceIte, Except.ok.injEq] at hcg
        subst hcg
        have hpos : 0 < pb.nodes.length := by
          unfold validateGraph validatePattern at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          exact hv.2.1.1.1
        exact ⟨hpos, lowerGraph_preserves_valid pb.clex _ hv, lowerGraph_wellTyped pb.clex _ hv⟩
      · simp [hv] at hcg

/-! ### Cross-Lexicon Pattern Remapping & Multi-Instance `Composition` Flattening -/

/-- Cross-Lexicon pattern instantiation: remaps a `Pattern nM₁ nC₁ nV` from a source Lexicon
    into a merged target Lexicon (`nM₂, nC₂`) via dense symbol index embeddings `(fM, fC)`. -/
def remapNodeDef {nM1 nC1 nM2 nC2 : Nat} (fM : Fin nM1 → Fin nM2) (fC : Fin nC1 → Fin nC2)
    (nd : NodeDef nM1 nC1) : NodeDef nM2 nC2 :=
  { measure := fM nd.measure
  , conceptId := nd.conceptId.map fC
  , params := nd.params
  , threshold := nd.threshold
  , leak := nd.leak }

def remapPattern {nM1 nC1 nM2 nC2 nV : Nat} (fM : Fin nM1 → Fin nM2) (fC : Fin nC1 → Fin nC2)
    (p : Pattern nM1 nC1 nV) : Pattern nM2 nC2 nV :=
  { nodes := fun v => remapNodeDef fM fC (p.nodes v)
  , edges := p.edges }

theorem remapPattern_autoInNodes_eq {nM1 nC1 nM2 nC2 nV : Nat}
    (fM : Fin nM1 → Fin nM2) (fC : Fin nC1 → Fin nC2) (p : Pattern nM1 nC1 nV) :
    autoInNodes (remapPattern fM fC p).toFlowGraph = autoInNodes p.toFlowGraph := by
  unfold autoInNodes remapPattern Pattern.toFlowGraph inEdges
  dsimp only
  apply List.filter_congr
  intro v _
  unfold remapNodeDef
  cases (p.nodes v).conceptId <;> rfl

/-- Heterogeneous pattern instance inside a `Composition`. -/
structure PatternInstance (nM nC : Nat) where
  nV      : Nat
  pattern : Pattern nM nC nV

/-- Inter-instance `GraphChannel` descriptor (1-based `(instanceId, nodeId)` endpoints). -/
structure WireDesc where
  fromInstanceId : Nat
  fromNodeId     : Nat
  exitKind       : Option ExitKind := none
  toInstanceId   : Nat
  toNodeId       : Nat
  weight         : Rat := 1
  bandwidth      : Bandwidth Rat := .infinite
  deriving DecidableEq, Repr

abbrev GraphChannelDesc := WireDesc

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
  | inst :: _, 1, k + 1 =>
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

/-- Flattens a multi-instance `Composition` into a pure `FlowGraph` with zero origin leakage. -/
def flattenComposition {nM nC : Nat} (comp : Composition nM nC) :
    Option (FlowGraph nM nC (compTotalNodes comp.instances)) :=
  match compResolveWires comp.instances comp.wires with
  | some wireEdges =>
    some { nodes := compLookupNode comp.instances
         , edges := compLiftInternalEdges comp.instances ++ wireEdges }
  | none => none

/-- Full `GraphBuilder.Build` (`compileComposition`) compiler: flattens, deduces auto-`IN`/`OUT`
    boundaries, validates all static rules (including the cross-pattern contractive zero-latency
    cycle rule), and lowers to `CoreGraph`. -/
def compileComposition {nM nC : Nat} (clex : CompiledLexicon nM nC) (comp : Composition nM nC) :
    Option (CoreGraph nM nC (2 * compTotalNodes comp.instances)) :=
  match flattenComposition comp with
  | some fg =>
    if validateGraph clex fg then some (lowerGraph clex fg) else none
  | none => none

/-! ### Complete Structural Faithfulness of `flattenComposition` (Arbitrary Multi-Instance Compositions) -/

/-- Exact disjoint vertex embedding: distinct `(instId, nodeId)` endpoints never collide. -/
theorem compResolveEndpoint_injective {nM nC : Nat} (insts : List (PatternInstance nM nC)) :
    ∀ {i1 k1 i2 k2 : Nat} {v : Fin (compTotalNodes insts)},
      compResolveEndpoint insts i1 k1 = some v →
      compResolveEndpoint insts i2 k2 = some v →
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
                unfold compResolveEndpoint at h1 h2
                split at h1
                · split at h2
                  · injection h1 with h1'; injection h2 with h2'
                    have hval : k1' = k2' := by
                      have := congrArg Fin.val (h1'.trans h2'.symm); exact this
                    exact ⟨rfl, congrArg Nat.succ hval⟩
                  · cases h2
                · cases h1
              | succ i2'' =>
                unfold compResolveEndpoint at h1 h2
                split at h1
                · rename_i hlt1
                  cases hsub : compResolveEndpoint rest (i2'' + 1) (k2' + 1) with
                  | none => rw [hsub] at h2; cases h2
                  | some sub =>
                    rw [hsub] at h2; injection h1 with h1'; injection h2 with h2'
                    have hval := congrArg Fin.val (h1'.trans h2'.symm)
                    dsimp only at hval; omega
                · cases h1
            | succ i1'' =>
              cases i2' with
              | zero =>
                unfold compResolveEndpoint at h1 h2
                split at h2
                · rename_i hlt2
                  cases hsub : compResolveEndpoint rest (i1'' + 1) (k1' + 1) with
                  | none => rw [hsub] at h1; cases h1
                  | some sub =>
                    rw [hsub] at h1; injection h1 with h1'; injection h2 with h2'
                    have hval := congrArg Fin.val (h1'.trans h2'.symm)
                    dsimp only at hval; omega
                · cases h2
              | succ i2'' =>
                unfold compResolveEndpoint at h1 h2
                cases hs1 : compResolveEndpoint rest (i1'' + 1) (k1' + 1) with
                | none => rw [hs1] at h1; cases h1
                | some s1 =>
                  cases hs2 : compResolveEndpoint rest (i2'' + 1) (k2' + 1) with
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

/-- Every flattened vertex `v` belongs to a unique source `(instId, nodeId)` and carries the
    exact unmodified source `NodeDef` and internal in-edge set. -/
private theorem compLookup_and_internal_inEdges {nM nC : Nat} (insts : List (PatternInstance nM nC)) :
    ∀ (instId nodeId : Nat) (v : Fin (compTotalNodes insts)),
      compResolveEndpoint insts instId nodeId = some v →
      ∃ (inst : PatternInstance nM nC) (hk : nodeId - 1 < inst.nV),
        insts[instId - 1]? = some inst ∧
        compLookupNode insts v = inst.pattern.nodes ⟨nodeId - 1, hk⟩ ∧
        ((∃ e ∈ compLiftInternalEdges insts, e.toNode = v) ↔
         (∃ e ∈ inst.pattern.edges, e.toNode = ⟨nodeId - 1, hk⟩)) := by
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
          unfold compResolveEndpoint at hv
          split at hv
          · rename_i hlt
            injection hv with hv'; subst hv'
            refine ⟨inst, hlt, rfl, ?_, ?_⟩
            · simp only [compLookupNode, hlt, ↓reduceDIte]; congr 1
            · simp only [compLiftInternalEdges, List.mem_append, List.mem_map]
              constructor
              · rintro ⟨e, (⟨e0, he0, rfl⟩ | ⟨e0, _, rfl⟩), hto⟩
                · exact ⟨e0, he0, Fin.ext (by have hvval := congrArg Fin.val hto; dsimp only at hvval ⊢; omega)⟩
                · have hvval := congrArg Fin.val hto; dsimp only at hvval; omega
              · rintro ⟨e0, he0, hto⟩
                exact ⟨_, Or.inl ⟨e0, he0, rfl⟩, Fin.ext (by have hvval := congrArg Fin.val hto; dsimp only at hvval ⊢; omega)⟩
          · cases hv
        | succ i'' =>
          unfold compResolveEndpoint at hv
          cases hsub : compResolveEndpoint rest (i'' + 1) (k' + 1) with
          | none => rw [hsub] at hv; cases hv
          | some sub =>
            rw [hsub] at hv; injection hv with hv'; subst hv'
            rcases ih (i'' + 1) (k' + 1) sub hsub with ⟨srcInst, hk, hget, hnode, hin⟩
            refine ⟨srcInst, hk, ?_, ?_, ?_⟩
            · simpa using hget
            · have hnotlt : ¬ (inst.nV + sub.val < inst.nV) := by omega
              simp only [compLookupNode, hnotlt, ↓reduceDIte]
              have heqSub : (⟨inst.nV + sub.val - inst.nV, by have := sub.isLt; omega⟩ : Fin (compTotalNodes rest)) = sub :=
                Fin.ext (by dsimp only; omega)
              rw [heqSub]; exact hnode
            · simp only [compLiftInternalEdges, List.mem_append, List.mem_map]
              rw [← hin]
              constructor
              · rintro ⟨e, (⟨e0, _, rfl⟩ | ⟨e0, he0, rfl⟩), hto⟩
                · have := e0.toNode.isLt; have hvval := congrArg Fin.val hto; dsimp only at hvval; omega
                · exact ⟨e0, he0, Fin.ext (by have hvval := congrArg Fin.val hto; dsimp only at hvval; omega)⟩
              · rintro ⟨e0, he0, hto⟩
                exact ⟨_, Or.inr ⟨e0, he0, rfl⟩, Fin.ext (by dsimp only; rw [hto])⟩

private theorem mem_compResolveWires_toNode_iff {nM nC : Nat} (insts : List (PatternInstance nM nC))
    (ws : List WireDesc) (es : List (EdgeDef (compTotalNodes insts)))
    (hres : compResolveWires insts ws = some es) (v : Fin (compTotalNodes insts)) :
    (∃ e ∈ es, e.toNode = v) ↔
    (∃ w ∈ ws, compResolveEndpoint insts w.toInstanceId w.toNodeId = some v) := by
  induction ws generalizing es with
  | nil =>
    cases hres; simp
  | cons w0 ws ih =>
    unfold compResolveWires at hres
    cases hu0 : compResolveEndpoint insts w0.fromInstanceId w0.fromNodeId with
    | none => simp [hu0] at hres
    | some u0 =>
      cases hv0 : compResolveEndpoint insts w0.toInstanceId w0.toNodeId with
      | none => simp [hu0, hv0] at hres
      | some v0 =>
        cases ht : compResolveWires insts ws with
        | none => simp [hu0, hv0, ht] at hres
        | some tail =>
          simp only [hu0, hv0, ht, Option.some.injEq] at hres
          subst hres
          constructor
          · rintro ⟨e, he, hto⟩
            cases he with
            | head =>
              dsimp only at hto
              exact ⟨w0, List.Mem.head _, by rw [hv0, hto]⟩
            | tail _ hmem =>
              rcases (ih tail ht).mp ⟨e, hmem, hto⟩ with ⟨w, hw, hwv⟩
              exact ⟨w, List.Mem.tail _ hw, hwv⟩
          · rintro ⟨w, hw, hwv⟩
            cases hw with
            | head =>
              rw [hv0] at hwv; injection hwv with hv_eq
              exact ⟨_, List.Mem.head _, hv_eq⟩
            | tail _ hmem =>
              rcases (ih tail ht).mpr ⟨w, hmem, hwv⟩ with ⟨e, he, hto⟩
              exact ⟨e, List.Mem.tail _ he, hto⟩

/-- Complete Bidirectional Auto-`IN` Boundary Characterization for ANY Multi-Instance Wired `Composition`:
    a resolved node `(instId, nodeId) ↦ v` becomes an automatic `IN` entry of `flattenComposition comp`
    **if and only if**:
    1. Its source node inside its source pattern is an automatic `IN` node (conceptless AND no internal
       in-edge inside the source pattern); AND
    2. No inter-instance wire in `comp.wires` targets `(instId, nodeId)`! -/
theorem flattenComposition_autoIn_iff {nM nC : Nat} (comp : Composition nM nC)
    (fg : FlowGraph nM nC (compTotalNodes comp.instances))
    (hflat : flattenComposition comp = some fg)
    (instId nodeId : Nat) (v : Fin (compTotalNodes comp.instances))
    (hv : compResolveEndpoint comp.instances instId nodeId = some v) :
    ∃ (inst : PatternInstance nM nC) (hk : nodeId - 1 < inst.nV),
      comp.instances[instId - 1]? = some inst ∧
      (v ∈ autoInNodes fg ↔
        (⟨nodeId - 1, hk⟩ ∈ autoInNodes inst.pattern.toFlowGraph ∧
         ∀ w ∈ comp.wires, ¬ (w.toInstanceId = instId ∧ w.toNodeId = nodeId))) := by
  unfold flattenComposition at hflat
  cases hrw : compResolveWires comp.instances comp.wires with
  | none => simp [hrw] at hflat
  | some wireEdges =>
    simp only [hrw, Option.some.injEq] at hflat
    subst hflat
    rcases compLookup_and_internal_inEdges comp.instances instId nodeId v hv with ⟨inst, hk, hget, hnode, hin⟩
    refine ⟨inst, hk, hget, ?_⟩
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
        | cons e es =>
          have hm : e ∈ g.edges.filter (fun e => decide (e.toNode = u)) := by rw [hf]; exact List.Mem.head _
          rw [List.mem_filter] at hm
          exact False.elim (hno ⟨e, hm.1, of_decide_eq_true hm.2⟩)
    rw [hauto_iff, hauto_iff]
    dsimp only [Pattern.toFlowGraph]
    rw [hnode]
    have hwire_iff := mem_compResolveWires_toNode_iff comp.instances comp.wires wireEdges hrw v
    have hno_wire_iff : (¬ ∃ e ∈ wireEdges, e.toNode = v) ↔
        (∀ w ∈ comp.wires, ¬ (w.toInstanceId = instId ∧ w.toNodeId = nodeId)) := by
      rw [hwire_iff]
      constructor
      · intro hno w hw ⟨hi, hk'⟩
        exact hno ⟨w, hw, by rw [hi, hk']; exact hv⟩
      · intro hall ⟨w, hw, hwv⟩
        have heq := compResolveEndpoint_injective comp.instances hwv hv
        exact hall w hw heq
    constructor
    · intro ⟨hc, hno⟩
      refine ⟨⟨hc, ?_⟩, ?_⟩
      · intro hex; exact hno (by rcases hin.mpr hex with ⟨e, he, hto⟩; exact ⟨e, List.mem_append_left _ he, hto⟩)
      · exact hno_wire_iff.mp (fun ⟨e, he, hto⟩ => hno ⟨e, List.mem_append_right _ he, hto⟩)
    · intro ⟨⟨hc, hnoInt⟩, hnoWire⟩
      refine ⟨hc, ?_⟩
      rintro ⟨e, he, hto⟩
      rw [List.mem_append] at he
      cases he with
      | inl h1 => exact hnoInt (hin.mp ⟨e, h1, hto⟩)
      | inr h2 => exact (hno_wire_iff.mpr hnoWire) ⟨e, h2, hto⟩

theorem flattenComposition_wired_target_no_autoIn {nM nC : Nat} (comp : Composition nM nC)
    (fg : FlowGraph nM nC (compTotalNodes comp.instances))
    (hflat : flattenComposition comp = some fg)
    (w : WireDesc) (hw_mem : w ∈ comp.wires)
    (v : Fin (compTotalNodes comp.instances))
    (hv : compResolveEndpoint comp.instances w.toInstanceId w.toNodeId = some v) :
    v ∉ autoInNodes fg := by
  rcases flattenComposition_autoIn_iff comp fg hflat w.toInstanceId w.toNodeId v hv with ⟨_, _, _, hiff⟩
  intro hauto
  exact (hiff.mp hauto).2 w hw_mem ⟨rfl, rfl⟩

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

/-- General Multi-Instance Wired Runtime Trajectory Equivalence:
    for ANY multi-instance wired `Composition` `comp` whose flattened graph equals a manually
    assembled `FlowGraph` `manualFg` (`flattenComposition comp = some manualFg`) passing `validateGraph`,
    `compileComposition clex comp` produces the **identically equal `CoreGraph`** and **identically equal
    `(world, run)` trajectories** across every World, Adapter, configuration, and schedule! -/
theorem composition_multi_instance_runtime_equiv {nM nC : Nat}
    (clex : CompiledLexicon nM nC) (comp : Composition nM nC)
    (manualFg : FlowGraph nM nC (compTotalNodes comp.instances))
    (hflat : flattenComposition comp = some manualFg)
    (hv : validateGraph clex manualFg = true)
    {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × Rat)) :
    compileComposition clex comp = some (lowerGraph clex manualFg) ∧
    ∀ cg, compileComposition clex comp = some cg →
      let rComp := runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
      let rMan := runStepsCore clex (lowerGraph clex manualFg) adp cfg
        (createRunCore (lowerGraph clex manualFg) w0 initLocus sourceTag runId) schedule
      rComp.world = rMan.world ∧ rComp.run = rMan.run := by
  have hcc : compileComposition clex comp = some (lowerGraph clex manualFg) := by
    unfold compileComposition; rw [hflat]; simp [hv]
  refine ⟨hcc, ?_⟩
  intro cg hcg
  rw [hcc] at hcg; injection hcg with hcg'; subst hcg'
  exact ⟨rfl, rfl⟩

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
    | cons e es ih => simp only [List.map_cons, ih]; rfl
  cases p
  dsimp only at hnodes hedges ⊢
  rw [hnodes, hedges]
  rfl

theorem compileComposition_singleton_eq {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (p : Pattern nM nC nV) :
    compileComposition clex ({ instances := [{ nV := nV, pattern := p }], wires := [] } : Composition nM nC) =
    (if validateGraph clex p.toFlowGraph then some (lowerGraph clex p.toFlowGraph) else none) := by
  unfold compileComposition
  rw [flattenComposition_singleton_eq]
  rfl

/-! ### Instance-Order Permutation Invariance (`FlowGraphIso` → `canonicalAutoInNodes_iso_equivariant`) -/

private def swapInstId : Nat → Nat
  | 1 => 2
  | 2 => 1
  | n => n

def swapFirstTwoWires (ws : List WireDesc) : List WireDesc :=
  ws.map (fun w => { w with fromInstanceId := swapInstId w.fromInstanceId
                          , toInstanceId := swapInstId w.toInstanceId })

def swapFirstTwoBlock {n1 n2 nRest : Nat} (v : Fin (n1 + (n2 + nRest))) :
    Fin (n2 + (n1 + nRest)) :=
  if h1 : v.val < n1 then
    ⟨n2 + v.val, by omega⟩
  else if h2 : v.val < n1 + n2 then
    ⟨v.val - n1, by omega⟩
  else
    ⟨v.val, by have := v.isLt; omega⟩

theorem swapFirstTwoBlock_inv {n1 n2 nRest : Nat} (v : Fin (n1 + (n2 + nRest))) :
    swapFirstTwoBlock (n1 := n2) (n2 := n1) (nRest := nRest) (swapFirstTwoBlock v) = v := by
  unfold swapFirstTwoBlock
  by_cases h1 : v.val < n1
  · have hn1 : ¬ (n2 + v.val < n2) := by omega
    have hl2 : n2 + v.val < n2 + n1 := by omega
    simp only [h1, ↓reduceDIte, hn1, hl2]
    apply Fin.ext; dsimp only; omega
  · by_cases h2 : v.val < n1 + n2
    · have hl1 : v.val - n1 < n2 := by omega
      simp only [h1, h2, ↓reduceDIte, hl1]
      apply Fin.ext; dsimp only; omega
    · have hn1 : ¬ (v.val < n2) := by omega
      have hn2 : ¬ (v.val < n2 + n1) := by omega
      simp only [h1, h2, ↓reduceDIte, hn1, hn2]

private theorem swapFirstTwoBlock_bijective {n1 n2 nRest : Nat} :
    Function.Injective (swapFirstTwoBlock (n1 := n1) (n2 := n2) (nRest := nRest)) ∧
    Function.Surjective (swapFirstTwoBlock (n1 := n1) (n2 := n2) (nRest := nRest)) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h := congrArg (swapFirstTwoBlock (n1 := n2) (n2 := n1) (nRest := nRest)) hxy
    rwa [swapFirstTwoBlock_inv, swapFirstTwoBlock_inv] at h
  · intro y
    exact ⟨swapFirstTwoBlock (n1 := n2) (n2 := n1) (nRest := nRest) y, swapFirstTwoBlock_inv y⟩

private theorem resolveEndpoint_swapFirstTwo {nM nC : Nat}
    (i1 i2 : PatternInstance nM nC) (rest : List (PatternInstance nM nC))
    (instId nodeId : Nat) :
    compResolveEndpoint (i2 :: i1 :: rest) (swapInstId instId) nodeId =
    (compResolveEndpoint (i1 :: i2 :: rest) instId nodeId).map
      (swapFirstTwoBlock (n1 := i1.nV) (n2 := i2.nV) (nRest := compTotalNodes rest)) := by
  cases instId with
  | zero => cases nodeId <;> rfl
  | succ i' =>
    cases nodeId with
    | zero =>
      cases i' with
      | zero => rfl
      | succ i'' => cases i'' <;> rfl
    | succ k' =>
      cases i' with
      | zero =>
        simp only [swapInstId, compResolveEndpoint]
        by_cases h : k' < i1.nV
        · simp only [h, ↓reduceDIte]
          change some ⟨i2.nV + k', _⟩ = some (swapFirstTwoBlock ⟨k', _⟩)
          congr 1; unfold swapFirstTwoBlock; simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]; rfl
      | succ i'' =>
        cases i'' with
        | zero =>
          simp only [swapInstId, compResolveEndpoint]
          by_cases h : k' < i2.nV
          · simp only [h, ↓reduceDIte]
            change some ⟨k', _⟩ = some (swapFirstTwoBlock ⟨i1.nV + k', _⟩)
            congr 1; unfold swapFirstTwoBlock
            have hn1 : ¬ (i1.nV + k' < i1.nV) := by omega
            have hl2 : i1.nV + k' < i1.nV + i2.nV := by omega
            simp only [hn1, hl2, ↓reduceDIte]
            apply Fin.ext; dsimp only; omega
          · simp only [h, ↓reduceDIte]; rfl
        | succ i''' =>
          simp only [swapInstId, compResolveEndpoint]
          cases hr : compResolveEndpoint rest (i''' + 1) (k' + 1) with
          | none => rfl
          | some sub =>
            change some ⟨i2.nV + (i1.nV + sub.val), _⟩ = some (swapFirstTwoBlock ⟨i1.nV + (i2.nV + sub.val), _⟩)
            congr 1; unfold swapFirstTwoBlock
            have hn1 : ¬ (i1.nV + (i2.nV + sub.val) < i1.nV) := by omega
            have hn2 : ¬ (i1.nV + (i2.nV + sub.val) < i1.nV + i2.nV) := by omega
            simp only [hn1, hn2, ↓reduceDIte]
            apply Fin.ext; dsimp only; omega

theorem compTotalNodes_swap {nM nC : Nat}
    (i1 i2 : PatternInstance nM nC) (rest : List (PatternInstance nM nC)) :
    compTotalNodes (i2 :: i1 :: rest) = compTotalNodes (i1 :: i2 :: rest) := by
  simp only [compTotalNodes]; omega

/-- Swapping any two adjacent instances in a `GraphBuilder` composition (while updating
    `GraphChannel` instance indices) induces a genuine `FlowGraphIso` with explicit block-swap
    bijection `π = swapFirstTwoBlock`, and therefore by `canonicalAutoInNodes_iso_equivariant`
    preserves canonical topological entry order for automatic `IN` openings identically. -/
theorem composition_swap_instances_iso {nM nC : Nat}
    (i1 i2 : PatternInstance nM nC) (rest : List (PatternInstance nM nC))
    (wires : List WireDesc)
    (fg1 : FlowGraph nM nC (compTotalNodes (i1 :: i2 :: rest)))
    (hflat1 : flattenComposition { instances := i1 :: i2 :: rest, wires := wires } = some fg1) :
    let π := swapFirstTwoBlock (n1 := i1.nV) (n2 := i2.nV) (nRest := compTotalNodes rest)
    let comp2 : Composition nM nC := { instances := i2 :: i1 :: rest, wires := swapFirstTwoWires wires }
    ∃ fg2 : FlowGraph nM nC (compTotalNodes (i2 :: i1 :: rest)),
      flattenComposition comp2 = some fg2 ∧
      FlowGraphIso fg1 (cast (congrArg (FlowGraph nM nC) (compTotalNodes_swap i1 i2 rest)) fg2)
        (fun v => cast (congrArg Fin (compTotalNodes_swap i1 i2 rest)) (π v)) := by
  -- Prove directly over `FlowGraphIso` after normalizing `compTotalNodes` via `compTotalNodes_swap`
  unfold flattenComposition at hflat1
  cases hrw : compResolveWires (i1 :: i2 :: rest) wires with
  | none => simp [hrw] at hflat1
  | some wEdges1 =>
    simp only [hrw, Option.some.injEq] at hflat1
    subst hflat1
    let π := swapFirstTwoBlock (n1 := i1.nV) (n2 := i2.nV) (nRest := compTotalNodes rest)
    have hmapWires : ∀ (ws : List WireDesc) (es : List (EdgeDef (compTotalNodes (i1 :: i2 :: rest)))),
        compResolveWires (i1 :: i2 :: rest) ws = some es →
        compResolveWires (i2 :: i1 :: rest) (swapFirstTwoWires ws) = some (es.map (fun e =>
          { fromNode := π e.fromNode, toNode := π e.toNode, exit := e.exit, weight := e.weight, bandwidth := e.bandwidth })) := by
      intro ws; induction ws with
      | nil => intro es h; cases h; rfl
      | cons w ws ih =>
        intro es h; unfold compResolveWires at h
        cases hu : compResolveEndpoint (i1 :: i2 :: rest) w.fromInstanceId w.fromNodeId with
        | none => simp [hu] at h
        | some u =>
          cases hv : compResolveEndpoint (i1 :: i2 :: rest) w.toInstanceId w.toNodeId with
          | none => simp [hu, hv] at h
          | some v =>
            cases ht : compResolveWires (i1 :: i2 :: rest) ws with
            | none => simp [hu, hv, ht] at h
            | some tail =>
              simp only [hu, hv, ht, Option.some.injEq] at h; subst h
              have hsub := ih tail ht
              unfold swapFirstTwoWires at hsub ⊢
              simp only [List.map_cons, compResolveWires, resolveEndpoint_swapFirstTwo, hu, hv]
              rw [hsub]
              rfl
    have hrw2 := hmapWires wires wEdges1 hrw
    refine ⟨{ nodes := compLookupNode (i2 :: i1 :: rest)
            , edges := compLiftInternalEdges (i2 :: i1 :: rest) ++
                       wEdges1.map (fun e => { fromNode := π e.fromNode, toNode := π e.toNode
                                             , exit := e.exit, weight := e.weight, bandwidth := e.bandwidth }) },
            by unfold flattenComposition; dsimp only; rw [hrw2], ?_⟩
    -- Unify the two equal `Nat`s via general `cast`-elimination lemma
    have hiso_gen : ∀ (n1 n2 : Nat) (hEq : n2 = n1)
        (g1 : FlowGraph nM nC n1) (g2 : FlowGraph nM nC n2) (f : Fin n1 → Fin n2),
        Function.Injective f → Function.Surjective f →
        (∀ v, g2.nodes (f v) = g1.nodes v) →
        List.Perm g2.edges (g1.edges.map (fun e =>
          { fromNode := f e.fromNode, toNode := f e.toNode, exit := e.exit, weight := e.weight, bandwidth := e.bandwidth })) →
        FlowGraphIso g1 (cast (congrArg (FlowGraph nM nC) hEq) g2) (fun v => cast (congrArg Fin hEq) (f v)) := by
      intro n1 n2 hEq; subst hEq
      intro g1 g2 f hInj hSurj hNd hPerm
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
        rw [hmf] at hp
        exact hp
      · intro v
        unfold inEdges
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
        have hlen := hp.length_eq
        rw [List.length_map] at hlen
        cases h2 : g2.edges.filter (fun e => decide (e.toNode = f v)) <;>
        cases h1 : g1.edges.filter (fun e => decide (e.toNode = v)) <;>
          simp [h1, h2] at hlen ⊢
    apply hiso_gen _ _ (compTotalNodes_swap i1 i2 rest) _ _ π swapFirstTwoBlock_bijective.1 swapFirstTwoBlock_bijective.2
    · intro v; dsimp only [π, swapFirstTwoBlock]
      by_cases h1 : v.val < i1.nV
      · have hn2 : ¬ (i2.nV + v.val < i2.nV) := by omega
        have hl1 : i2.nV + v.val - i2.nV < i1.nV := by omega
        simp only [h1, ↓reduceDIte, compLookupNode, hn2, hl1]
        congr 1; apply Fin.ext; dsimp only; omega
      · by_cases h2 : v.val < i1.nV + i2.nV
        · have hl2 : v.val - i1.nV < i2.nV := by omega
          simp only [h1, h2, ↓reduceDIte, compLookupNode, hl2]
        · have hn2 : ¬ (v.val < i2.nV) := by omega
          have hn12 : ¬ (v.val - i2.nV < i1.nV) := by omega
          have hn21 : ¬ (v.val - i1.nV < i2.nV) := by omega
          simp only [h1, h2, ↓reduceDIte, compLookupNode, hn2, hn12, hn21]
          congr 1; apply Fin.ext; dsimp only; omega
    · dsimp only [compLiftInternalEdges]
      simp only [List.map_append, List.map_map]
      apply List.Perm.append_right
      rw [← List.append_assoc, ← List.append_assoc]
      refine (List.Perm.append_right _ List.perm_append_comm).trans ?_
      have hpeq : ∀ {a b : List (EdgeDef (compTotalNodes (i2 :: i1 :: rest)))}, a = b → a.Perm b :=
        fun h => by subst h; exact List.Perm.refl _
      apply hpeq
      congr 1
      · congr 1
        · apply List.map_congr_left; intro e _
          simp only [Function.comp, π, swapFirstTwoBlock, e.fromNode.isLt, e.toNode.isLt, ↓reduceDIte]; rfl
        · apply List.map_congr_left; intro e _
          have hnf : ¬ (i1.nV + e.fromNode.val < i1.nV) := by omega
          have hlf : i1.nV + e.fromNode.val < i1.nV + i2.nV := by have := e.fromNode.isLt; omega
          have hnt : ¬ (i1.nV + e.toNode.val < i1.nV) := by omega
          have hlt : i1.nV + e.toNode.val < i1.nV + i2.nV := by have := e.toNode.isLt; omega
          simp only [Function.comp, π, swapFirstTwoBlock, hnf, hlf, hnt, hlt, ↓reduceDIte]
          congr 1 <;> (apply Fin.ext; dsimp only; omega)
      · apply List.map_congr_left; intro e _
        have hnf1 : ¬ (i1.nV + (i2.nV + e.fromNode.val) < i1.nV) := by omega
        have hnf2 : ¬ (i1.nV + (i2.nV + e.fromNode.val) < i1.nV + i2.nV) := by omega
        have hnt1 : ¬ (i1.nV + (i2.nV + e.toNode.val) < i1.nV) := by omega
        have hnt2 : ¬ (i1.nV + (i2.nV + e.toNode.val) < i1.nV + i2.nV) := by omega
        simp only [Function.comp, π, swapFirstTwoBlock, hnf1, hnf2, hnt1, hnt2, ↓reduceDIte]
        congr 1 <;> (apply Fin.ext; dsimp only; omega)

/-- `PatternBuilder` and multi-instance `GraphBuilder` compositions lower to unified Core IR while
preserving graph semantics and Adapter graph orthogonality:

1. `PatternBuilder.Build` produces a validated non-empty reusable `Pattern`.
   `PatternBuilder.BuildGraph` compiles a standalone executable `Graph`, requiring at least one
   automatic `IN` entry and producing a valid, well-typed `CoreGraph`.
2. In a multi-instance `GraphBuilder` composition, a flattened node becomes an automatic `IN`
   entry if and only if it is a zero-in-degree conceptless node in its source `Pattern` and
   receives no incoming inter-instance `GraphChannel`.
3. When a composed `GraphBuilder` topology flattens to a validated `FlowGraph`, it compiles to the
   same `CoreGraph` and produces identical `(world, run)` trajectories across all Worlds, Adapters,
   configurations, and step schedules.
4. Swapping the first two instances and remapping their `GraphChannel` endpoints yields an
   isomorphic `FlowGraph` (`FlowGraphIso`), preserving canonical automatic `IN` opening order when
   entry signatures are distinct. -/
@[ogmr_unit interfaceAuthoring 20 iface_composition "Modular Pattern Composition and Permutation Invariance"]
theorem authoring_builder_and_composition_sound {nM nC : Nat} (clex : CompiledLexicon nM nC) :
    (∀ (pb : PatternBuilderState nM nC),
      (∀ p, patternBuilderBuildPattern pb = .ok p → 0 < pb.nodes.length ∧ validateModularPattern pb.clex p = true) ∧
      (∀ cg, patternBuilderBuildGraph pb = .ok cg → 0 < pb.nodes.length ∧ CoreGraphValid cg ∧ CoreGraphWellTyped pb.clex cg)) ∧
    (∀ (comp : Composition nM nC) (fg : FlowGraph nM nC (compTotalNodes comp.instances)),
      flattenComposition comp = some fg →
      ∀ (instId nodeId : Nat) (v : Fin (compTotalNodes comp.instances)),
        compResolveEndpoint comp.instances instId nodeId = some v →
        ∃ (inst : PatternInstance nM nC) (hk : nodeId - 1 < inst.nV),
          comp.instances[instId - 1]? = some inst ∧
          (v ∈ autoInNodes fg ↔
            (⟨nodeId - 1, hk⟩ ∈ autoInNodes inst.pattern.toFlowGraph ∧
             ∀ w ∈ comp.wires, ¬ (w.toInstanceId = instId ∧ w.toNodeId = nodeId)))) ∧
    (∀ (comp : Composition nM nC) (manualFg : FlowGraph nM nC (compTotalNodes comp.instances)),
      flattenComposition comp = some manualFg → validateGraph clex manualFg = true →
      ∀ {W Locus : Type} [DecidableEq Locus] (adp : Adapter nM nC W Locus) (cfg : RunConfig)
        (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
        (schedule : List ((W → W) × Rat)),
        compileComposition clex comp = some (lowerGraph clex manualFg) ∧
        ∀ cg, compileComposition clex comp = some cg →
          let rComp := runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
          let rMan := runStepsCore clex (lowerGraph clex manualFg) adp cfg
            (createRunCore (lowerGraph clex manualFg) w0 initLocus sourceTag runId) schedule
          rComp.world = rMan.world ∧ rComp.run = rMan.run) ∧
    (∀ (i1 i2 : PatternInstance nM nC) (rest : List (PatternInstance nM nC)) (wires : List WireDesc)
       (fg1 : FlowGraph nM nC (compTotalNodes (i1 :: i2 :: rest))),
      flattenComposition { instances := i1 :: i2 :: rest, wires := wires } = some fg1 →
      ∃ fg2 : FlowGraph nM nC (compTotalNodes (i2 :: i1 :: rest)),
        flattenComposition { instances := i2 :: i1 :: rest, wires := swapFirstTwoWires wires } = some fg2 ∧
        FlowGraphIso fg1 (cast (congrArg (FlowGraph nM nC) (compTotalNodes_swap i1 i2 rest)) fg2)
          (fun v => cast (congrArg Fin (compTotalNodes_swap i1 i2 rest))
            (swapFirstTwoBlock (n1 := i1.nV) (n2 := i2.nV) (nRest := compTotalNodes rest) v))) :=
  ⟨patternBuilderBuild_sound,
   fun comp fg hf => flattenComposition_autoIn_iff comp fg hf,
   fun comp mfg hf hv {_W _Locus} _ adp cfg w0 il st rid sch =>
     composition_multi_instance_runtime_equiv clex comp mfg hf hv adp cfg w0 il st rid sch,
   fun i1 i2 rest ws fg1 hf => composition_swap_instances_iso i1 i2 rest ws fg1 hf⟩

/-! ## 3. Non-Vacuous Extension & Sugar Lowering Soundness Contract -/

/-- Generic extension compiler: lowers an external authoring representation `ext : Ext` via
    `lowerExt`, validates all static graph rules via `validateGraph`, and lowers to `CoreGraph`. -/
def compileExtension {nM nC nV : Nat} {Ext : Type}
    (clex : CompiledLexicon nM nC) (lowerExt : Ext → Option (FlowGraph nM nC nV))
    (ext : Ext) : Option (CoreGraph nM nC (2 * nV)) :=
  match lowerExt ext with
  | some g => if validateGraph clex g then some (lowerGraph clex g) else none
  | none => none

/-- Any higher-level authoring abstraction, domain sugar, or data loader built on
`compileExtension` satisfies three soundness properties:

1. Compilation succeeds if and only if the extension lowers to a `FlowGraph` that passes static
   graph validation, yielding its lowered `CoreGraph`.
2. Every compiled `CoreGraph` satisfies `CoreGraphValid` and `CoreGraphWellTyped`, and every
   execution schedule preserves `RunInv`, `ChannelIdInv`, and the global `LedgerLyapunov` bound.
3. Any two extensions that lower to the same `FlowGraph` compile to the same `CoreGraph` and
   produce identical `(world, run)` trajectories under every execution schedule. -/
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

/-! ## 3B. Stateful `GraphBuilder` (`CompositionBuilder`), Builder `Clear`, & Complete Status-Matrix Theorems -/

/-- Stateful mirror of `GraphBuilder` bound to a target `CompiledLexicon` inside `contextId`. -/
structure CompositionBuilderState (nM nC : Nat) where
  contextId : Nat
  clex      : CompiledLexicon nM nC
  instances : List (PatternInstance nM nC) := []
  wires     : List WireDesc := []

abbrev GraphBuilderState (nM nC : Nat) := CompositionBuilderState nM nC

def compositionBuilderCreate {nM nC : Nat} (contextId : Nat) (clex : CompiledLexicon nM nC) :
    CompositionBuilderState nM nC :=
  { contextId := contextId, clex := clex }

/-- Models `GraphBuilder.Clear`: empties staged pattern instances and inter-instance
    `GraphChannel`s while preserving `contextId` and `clex`; local 1-based instance IDs restart
    from `1` on subsequent `AddInstance` calls. -/
def compositionBuilderClear {nM nC : Nat} (cb : CompositionBuilderState nM nC) :
    CompositionBuilderState nM nC :=
  { contextId := cb.contextId, clex := cb.clex, instances := [], wires := [] }

/-- Models `GraphBuilder.AddInstance`:
    - Rejects cross-Context patterns with `.invalidArgument`;
    - Rejects patterns referencing any Measure/Concept absent from the target Lexicon with `.notFound`;
    - Appends the remapped `PatternInstance` and returns its 1-based local instance ID. -/
def compositionBuilderAddInstance {nM1 nC1 nM2 nC2 nV : Nat}
    (cb : CompositionBuilderState nM2 nC2)
    (srcContextId : Nat) (pat : Pattern nM1 nC1 nV)
    (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2)) :
    Except ApiStatus (CompositionBuilderState nM2 nC2 × Nat) :=
  if cb.contextId ≠ srcContextId then
    .error .invalidArgument
  else
    let allOk : Bool := (List.finRange nV).all (fun v =>
      (embedM (pat.nodes v).measure).isSome &&
      match (pat.nodes v).conceptId with
      | none => true
      | some c => (embedC c).isSome)
    if hall : allOk = true then
      let nodes2 : Fin nV → NodeDef nM2 nC2 := fun v =>
        let hv := List.all_eq_true.mp hall v (List.mem_finRange v)
        let hm : (embedM (pat.nodes v).measure).isSome = true := (Bool.and_eq_true _ _ |>.mp hv).1
        let hcOk := (Bool.and_eq_true _ _ |>.mp hv).2
        let m2 := (embedM (pat.nodes v).measure).get hm
        let c2 : Option (Fin nC2) := match hc : (pat.nodes v).conceptId with
          | none => none
          | some c => some ((embedC c).get (by rw [hc] at hcOk; exact hcOk))
        { measure := m2, conceptId := c2, params := (pat.nodes v).params
        , threshold := (pat.nodes v).threshold, leak := (pat.nodes v).leak }
      let inst : PatternInstance nM2 nC2 := { nV := nV, pattern := { nodes := nodes2, edges := pat.edges } }
      .ok ({ cb with instances := cb.instances ++ [inst] }, cb.instances.length + 1)
    else .error .notFound

/-- Models `GraphBuilder.AddChannel` (`GraphChannel` inter-instance connection):
    - Rejects sentinel `0` instance/node IDs, invalid `weight ∉ [0, 1]`, or negative `bandwidth < 0`
      (`!validAuthoringBandwidth`) with `.invalidArgument`;
    - Rejects unknown `(fromInstanceId, fromNodeId)` or `(toInstanceId, toNodeId)` with `.notFound`;
    - Delegates `exitKind` compatibility to shared Tier 1 `validChannelExit` (`.invalidArgument`);
    - Normalizes `bandwidth = 0` to `.infinite` via `normalizeAuthoringBandwidth` so staged wires
      satisfy Core IR `validInternalBandwidth`. -/
def compositionBuilderAddWire {nM nC : Nat} (cb : CompositionBuilderState nM nC) (w : WireDesc) :
    Except ApiStatus (CompositionBuilderState nM nC) :=
  if w.fromInstanceId = 0 || w.fromNodeId = 0 || w.toInstanceId = 0 || w.toNodeId = 0 ||
     !validChannelWeight w.weight || !validAuthoringBandwidth w.bandwidth then
    .error .invalidArgument
  else
    match compResolveEndpoint cb.instances w.fromInstanceId w.fromNodeId,
          compResolveEndpoint cb.instances w.toInstanceId w.toNodeId with
    | some srcIdx, some _ =>
      let srcNd := compLookupNode cb.instances srcIdx
      if !validChannelExit srcNd.conceptId.isSome w.exitKind then .error .invalidArgument
      else .ok { cb with wires := cb.wires ++ [{ w with bandwidth := normalizeAuthoringBandwidth w.bandwidth }] }
    | _, _ => .error .notFound

/-- Models `GraphBuilder.Build`: flattens all instances and `GraphChannel`s via `compileComposition`,
    returning `.ok cg` (with `CoreGraphValid` and `CoreGraphWellTyped`) or `.error .validationFailed`. -/
def compositionBuilderBuildGraph {nM nC : Nat} (cb : CompositionBuilderState nM nC) :
    Except ApiStatus (CoreGraph nM nC (2 * compTotalNodes cb.instances)) :=
  match compileComposition cb.clex { instances := cb.instances, wires := cb.wires } with
  | some cg => .ok cg
  | none => .error .validationFailed

abbrev graphBuilderCreate {nM nC : Nat} := @compositionBuilderCreate nM nC
abbrev graphBuilderClear {nM nC : Nat} := @compositionBuilderClear nM nC
abbrev graphBuilderAddInstance {nM1 nC1 nM2 nC2 nV : Nat} := @compositionBuilderAddInstance nM1 nC1 nM2 nC2 nV
abbrev graphBuilderAddChannel {nM nC : Nat} := @compositionBuilderAddWire nM nC
abbrev graphBuilderBuild {nM nC : Nat} := @compositionBuilderBuildGraph nM nC

/-- `LexiconBuilder`, `PatternBuilder`, and `GraphBuilder` enforce uniform error precedence and
delegate static checks to Tier 0–1 validators:

1. Sentinel `0` IDs, duplicate measure whitelists, invalid `ParamRange` bounds, duplicate or empty
   parameter names, and out-of-domain scalars return `INVALID_ARGUMENT` before existence or bounds
   lookups return `NOT_FOUND`.
2. Concept measure resolution follows `allowedMeasures`: an empty whitelist requires an explicit
   measure, a single-element whitelist `[m]` allows omitting the measure (auto-inheriting `m`) or
   passing `m`, and whitelists of size $\ge 2$ require an explicit listed member.
3. Node threshold and leak checks delegate to Tier 1 node validation (accepting $\Theta = 0$ with
   any $\gamma \ge 0$), channel exit checks delegate to Tier 1 exit-kind validation, and surface
   internal-channel bandwidth rejects negative values while lowering `0` to $+\infty$ so staged
   edges and wires satisfy Core IR `validInternalBandwidth`.
4. `GraphBuilder.AddInstance` rejects patterns from other Contexts with `INVALID_ARGUMENT`, and
   `GraphBuilder.Build` produces a `CoreGraph` satisfying `CoreGraphValid` and
   `CoreGraphWellTyped`. -/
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
    -- (3) `patternBuilderAddNode` basic domain and `ConceptDef.allowedMeasures` enforcement
    (∀ {nM nC : Nat} (pb : PatternBuilderState nM nC) (desc : RawNodeDesc nM nC),
      validNodeBasic desc.threshold desc.leak = false →
      patternBuilderAddNode pb desc = .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (pb : PatternBuilderState nM nC) (m : Fin nM) (leak : Rat),
      (0 : Rat) ≤ leak →
      patternBuilderAddNode pb { measureId := some m, conceptId := none, params := [], threshold := 0, leak := leak } =
        .ok ({ pb with nodes := pb.nodes ++ [{ measure := m, conceptId := none, params := [], threshold := 0, leak := leak }] },
             pb.nodes.length + 1)) ∧
    (∀ {nM nC : Nat} (pb : PatternBuilderState nM nC) (c : Fin nC) (cm : Fin nM)
       (ps : List Rat) (th lk : Rat),
      validNodeBasic th lk = true →
      ps.length = (pb.clex.lexicon.concepts c).params.length →
      (pb.clex.lexicon.concepts c).allowedMeasures = [cm] →
      patternBuilderAddNode pb { measureId := none, conceptId := some c, params := ps, threshold := th, leak := lk } =
        .ok ({ pb with nodes := pb.nodes ++ [{ measure := cm, conceptId := some c, params := ps, threshold := th, leak := lk }] },
             pb.nodes.length + 1)) ∧
    (∀ {nM nC : Nat} (pb : PatternBuilderState nM nC) (c : Fin nC) (ps : List Rat) (th lk : Rat),
      (pb.clex.lexicon.concepts c).uniqueMeasure = none →
      patternBuilderAddNode pb { measureId := none, conceptId := some c, params := ps, threshold := th, leak := lk } =
        .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (pb : PatternBuilderState nM nC) (c : Fin nC) (m : Fin nM) (ps : List Rat) (th lk : Rat),
      (pb.clex.lexicon.concepts c).acceptsMeasure m = false →
      patternBuilderAddNode pb { measureId := some m, conceptId := some c, params := ps, threshold := th, leak := lk } =
        .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (pb : PatternBuilderState nM nC) (c : Fin nC) (m : Fin nM) (ps : List Rat) (th lk : Rat),
      validNodeBasic th lk = true →
      ps.length = (pb.clex.lexicon.concepts c).params.length →
      (pb.clex.lexicon.concepts c).acceptsMeasure m = true →
      patternBuilderAddNode pb { measureId := some m, conceptId := some c, params := ps, threshold := th, leak := lk } =
        .ok ({ pb with nodes := pb.nodes ++ [{ measure := m, conceptId := some c, params := ps, threshold := th, leak := lk }] },
             pb.nodes.length + 1)) ∧
    -- (4) `patternBuilderAddChannel` error precedence (sentinel `0` / weight / negative bandwidth → `.invalidArgument` before `.notFound`, `0` → `.infinite`)
    (∀ {nM nC : Nat} (pb : PatternBuilderState nM nC) (ch : RawChannelDesc),
      (ch.fromNodeId = 0 ∨ ch.toNodeId = 0 ∨ validChannelWeight ch.weight = false ∨ validAuthoringBandwidth ch.bandwidth = false) →
      patternBuilderAddChannel pb ch = .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (pb : PatternBuilderState nM nC) (ch : RawChannelDesc),
      ch.fromNodeId ≠ 0 → ch.toNodeId ≠ 0 →
      validChannelWeight ch.weight = true → validAuthoringBandwidth ch.bandwidth = true →
      (ch.fromNodeId > pb.nodes.length ∨ ch.toNodeId > pb.nodes.length) →
      patternBuilderAddChannel pb ch = .error .notFound) ∧
    (∀ {nM nC : Nat} (pb pb' : PatternBuilderState nM nC) (ch : RawChannelDesc),
      patternBuilderAddChannel pb ch = .ok pb' →
      pb'.edges = pb.edges ++ [{ ch with bandwidth := normalizeAuthoringBandwidth ch.bandwidth }] ∧
      validInternalBandwidth (normalizeAuthoringBandwidth ch.bandwidth) = true ∧
      (ch.bandwidth = .finite 0 → normalizeAuthoringBandwidth ch.bandwidth = .infinite)) ∧
    -- (5) `GraphBuilder` (`AddInstance`, `AddChannel`, `Build`)
    (∀ {nM1 nC1 nM2 nC2 nV : Nat} (cb : GraphBuilderState nM2 nC2) (srcCtx : Nat)
       (pat : Pattern nM1 nC1 nV) (eM : Fin nM1 → Option (Fin nM2)) (eC : Fin nC1 → Option (Fin nC2)),
      cb.contextId ≠ srcCtx →
      graphBuilderAddInstance cb srcCtx pat eM eC = .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (cb : GraphBuilderState nM nC) (w : GraphChannelDesc),
      (w.fromInstanceId = 0 ∨ w.fromNodeId = 0 ∨ w.toInstanceId = 0 ∨ w.toNodeId = 0 ∨
       validChannelWeight w.weight = false ∨ validAuthoringBandwidth w.bandwidth = false) →
      graphBuilderAddChannel cb w = .error .invalidArgument) ∧
    (∀ {nM nC : Nat} (cb cb' : GraphBuilderState nM nC) (w : GraphChannelDesc),
      graphBuilderAddChannel cb w = .ok cb' →
      cb'.wires = cb.wires ++ [{ w with bandwidth := normalizeAuthoringBandwidth w.bandwidth }] ∧
      validInternalBandwidth (normalizeAuthoringBandwidth w.bandwidth) = true ∧
      (w.bandwidth = .finite 0 → normalizeAuthoringBandwidth w.bandwidth = .infinite)) ∧
    (∀ {nM nC : Nat} (cb : GraphBuilderState nM nC) (cg : CoreGraph nM nC (2 * compTotalNodes cb.instances)),
      graphBuilderBuild cb = .ok cg →
      CoreGraphValid cg ∧ CoreGraphWellTyped cb.clex cg) := by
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
  · intro _ _ pb desc hbad
    unfold patternBuilderAddNode; simp [hbad]
  · intro _ _ pb m leak hleak
    unfold patternBuilderAddNode validNodeBasic
    simp [hleak]
  · intro _ _ pb c cm ps th lk hbasic hplen hallow
    unfold patternBuilderAddNode
    have huniq : (pb.clex.lexicon.concepts c).uniqueMeasure = some cm := by
      cases hc : pb.clex.lexicon.concepts c
      rw [hc] at hallow; dsimp only at hallow; subst hallow; rfl
    simp [hbasic, hplen, huniq]
  · intro _ _ pb c ps th lk huniq
    unfold patternBuilderAddNode
    by_cases hbasic : validNodeBasic th lk = true
    · by_cases hplen : ps.length = (pb.clex.lexicon.concepts c).params.length
      · simp [hbasic, hplen, huniq]
      · simp [hbasic, hplen]
    · simp [hbasic]
  · intro _ _ pb c m ps th lk hrej
    unfold patternBuilderAddNode
    by_cases hbasic : validNodeBasic th lk = true
    · by_cases hplen : ps.length = (pb.clex.lexicon.concepts c).params.length
      · simp [hbasic, hplen, hrej]
      · simp [hbasic, hplen]
    · simp [hbasic]
  · intro _ _ pb c m ps th lk hbasic hplen hacc
    unfold patternBuilderAddNode
    simp [hbasic, hplen, hacc]
  · intro _ _ pb ch hbad
    unfold patternBuilderAddChannel
    rcases hbad with h | h | h | h <;> simp [h]
  · intro _ _ pb ch hf ht hw hb hoob
    unfold patternBuilderAddChannel
    simp [hf, ht, hw, hb, hoob]
  · intro _ _ pb pb' ch hok
    unfold patternBuilderAddChannel at hok
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · dsimp only at hok
        split at hok
        · cases hok
        · rename_i hnotSent _ _
          injection hok with hpb
          subst hpb
          have hbw : validAuthoringBandwidth ch.bandwidth = true := by
            cases hb : validAuthoringBandwidth ch.bandwidth with
            | true => rfl
            | false => exact False.elim (hnotSent (Or.inr (Or.inr (Or.inr (by simp [hb])))))
          exact ⟨rfl, normalizeAuthoringBandwidth_valid ch.bandwidth hbw, fun h0 => by rw [h0]; rfl⟩
  · intro _ _ _ _ _ cb srcCtx pat eM eC hne
    unfold graphBuilderAddInstance compositionBuilderAddInstance; simp [hne]
  · intro _ _ cb w hbad
    unfold graphBuilderAddChannel compositionBuilderAddWire
    rcases hbad with h | h | h | h | h | h <;> simp [h]
  · intro _ _ cb cb' w hok
    unfold graphBuilderAddChannel compositionBuilderAddWire at hok
    split at hok
    · cases hok
    · rename_i hnotBad
      have hbw : validAuthoringBandwidth w.bandwidth = true := by
        cases hb : validAuthoringBandwidth w.bandwidth with
        | true => rfl
        | false =>
          exfalso
          apply hnotBad
          simp [hb]
      cases h1 : compResolveEndpoint cb.instances w.fromInstanceId w.fromNodeId with
      | none => simp [h1] at hok
      | some srcIdx =>
        cases h2 : compResolveEndpoint cb.instances w.toInstanceId w.toNodeId with
        | none => simp [h1, h2] at hok
        | some dstIdx =>
          simp only [h1, h2] at hok
          split at hok
          · cases hok
          · injection hok with hcb
            subst hcb
            exact ⟨rfl, normalizeAuthoringBandwidth_valid w.bandwidth hbw, fun h0 => by rw [h0]; rfl⟩
  · intro _ _ cb cg hok
    unfold graphBuilderBuild compositionBuilderBuildGraph at hok
    cases hc : compileComposition cb.clex { instances := cb.instances, wires := cb.wires } with
    | none => rw [hc] at hok; cases hok
    | some cg0 =>
      rw [hc] at hok; injection hok with heq; subst heq
      exact ⟨(compileComposition_sound cb.clex _ cg0 hc).1,
             (compileComposition_sound cb.clex _ cg0 hc).2⟩

/-- Calling `Clear` on an authoring builder idempotently removes its staged elements while keeping
its owning `Context` or target `Lexicon` binding:

1. `LexiconBuilder.Clear` empties staged measures, concepts, and conversions while preserving the
   owning `Context` and builder well-formedness. Context-global measure and concept ID counters do
   not reset and never recycle IDs.
2. `PatternBuilder.Clear` empties staged nodes and channels while keeping the bound `Lexicon`,
   restarting local 1-based node IDs from `1`.
3. `GraphBuilder.Clear` empties staged instances and inter-instance channels while keeping the
   owning `Context` and target `Lexicon`, restarting local 1-based instance IDs from `1`. -/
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
    (∀ {nM nC : Nat} (pb : PatternBuilderState nM nC),
      let pb' := patternBuilderClear pb
      pb'.clex = pb.clex ∧ pb'.nodes = [] ∧ pb'.edges = [] ∧
      patternBuilderClear pb' = pb' ∧
      ∀ (m : Fin nM) (th lk : Rat), (0 : Rat) ≤ th → (0 : Rat) ≤ lk →
        patternBuilderAddNode pb'
          { measureId := some m, conceptId := none, params := [], threshold := th, leak := lk } =
          .ok ({ clex := pb.clex, nodes := [{ measure := m, conceptId := none, params := [], threshold := th, leak := lk }], edges := [] }, 1)) ∧
    (∀ {nM nC : Nat} (cb : GraphBuilderState nM nC),
      let cb' := graphBuilderClear cb
      cb'.contextId = cb.contextId ∧ cb'.clex = cb.clex ∧
      cb'.instances = [] ∧ cb'.wires = [] ∧
      graphBuilderClear cb' = cb' ∧
      ∀ {nV : Nat} (pat : Pattern nM nC nV),
        ∃ cb1, graphBuilderAddInstance cb' cb.contextId pat some some = .ok (cb1, 1) ∧
          cb1.instances.length = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro alloc b
    refine ⟨rfl, rfl, rfl, rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, rfl, ?_⟩
    intro hctx name hne
    refine ⟨?_, ?_⟩
    · unfold lexiconBuilderAddMeasure lexiconBuilderClear
      simp [hctx, hne]
    · unfold lexiconBuilderAddConcept lexiconBuilderClear uniqueNonEmptyParamNames allNonEmptyDistinct
      simp [hctx, hne]
  · intro _ _ pb
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro m th lk hth hlk
    unfold patternBuilderAddNode patternBuilderClear validNodeBasic
    simp [hth, hlk]
  · intro _ _ cb
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro nV pat
    unfold graphBuilderAddInstance graphBuilderClear compositionBuilderAddInstance compositionBuilderClear
    have hall : ∀ x : Fin nV,
        (match (pat.nodes x).conceptId with | none => true | some _ => true) = true := fun x => by
      cases (pat.nodes x).conceptId <;> rfl
    simp [hall]

/-! ## 4. Concrete Diamond `LexiconBuilder` Import, `allowedMeasures`, `Clear` & Multi-Pattern `GraphBuilder` Verification -/

namespace AuthoringOracle

private def m0 : Fin 1 := ⟨0, by omega⟩
private def c0 : Fin 1 := ⟨0, by omega⟩

private def lex1 : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ => { name := "act", allowedMeasures := [m0] }

private def clex1 : CompiledLexicon 1 1 := compileLexiconChecked lex1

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
  , measures := [{ id := 1, name := "mana" }]
  , concepts := [{ id := 1, name := "spark", allowedMeasures := [1] },
                 { id := 2, name := "beam", allowedMeasures := [1, 2],
                   params := [{ name := "focus", lo := some 0, hi := some 1 }] }] }

private def patUpstream : Pattern 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := none }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

private def patDownstream : Pattern 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

private def twoPatternComp : Composition 1 1 where
  instances := [{ nV := 2, pattern := patUpstream }, { nV := 2, pattern := patDownstream }]
  wires := [{ fromInstanceId := 1, fromNodeId := 2, toInstanceId := 2, toNodeId := 1, weight := 1, bandwidth := .infinite }]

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

private def runCompResult : Option (CompWorld × RunStatus) :=
  match compileComposition clex1 twoPatternComp with
  | none => none
  | some cg =>
    let vr0 := createRunCore cg ({} : CompWorld) "comp" 42 1
    let vr1 := stepRunCore clex1 cg compAdapter {} vr0 1
    some (vr1.world, vr1.run.status)

private def diamondMergeCounts : Nat × Nat × Nat :=
  match do let m1 ← lexiconBuilderImport branchALexB branchBLexB
           lexiconBuilderImport m1 baseLexB with
  | .ok s => (s.measures.length, s.concepts.length, s.converts.length)
  | .error _ => (0, 0, 0)

private def importErrOf (r : Except ApiStatus LexiconBuilderState) : Option ApiStatus :=
  match r with
  | .error e => some e
  | .ok _ => none

theorem modularity_composition_and_diamond_import_verified :
    diamondMergeCounts = (2, 2, 1) ∧
    importErrOf (lexiconBuilderImport baseLexB { contextId := 1, measures := [{ id := 9, name := "mana" }] }) = some .alreadyExists ∧
    importErrOf (lexiconBuilderImport baseLexB { contextId := 2 }) = some .invalidArgument ∧
    validateModularPattern clex1 patUpstream = true ∧
    validateModularPattern clex1 patDownstream = true ∧
    compileComposition clex1 { instances := [{ nV := 2, pattern := patDownstream }], wires := [] } =
      some (lowerGraph clex1 patDownstream.toFlowGraph) ∧
    runCompResult = some ({ seenInTag := 42, seenOutTag := 42, delivered := 80 }, .finished) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  rw [compileComposition_singleton_eq]
  have hv : validateGraph clex1 patDownstream.toFlowGraph = true := by decide +kernel
  simp only [hv, ↓reduceIte]
  rfl

end AuthoringOracle

end OGMR
