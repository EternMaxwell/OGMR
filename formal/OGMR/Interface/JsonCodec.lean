import OGMR.Theory.Lexicon
import OGMR.Runtime.Graph
import OGMR.Interface.Authoring
import OGMR.Spec.Attr

/-!
  # OGMR.Interface.JsonCodec — Tier 2 Unified Typed JSON Interchange Codec & Round-Trip Completeness

  Typed JSON ASTs (`JsonLexicon`, recursive `JsonGraph` for `ogmr-graph/1.0.0`, unnamed
  Lexicons in Core), deterministic lowering into Tier 0–2 representations (`CompiledLexicon`, unified
  `GraphAsset` with lossless authored `FlowGraph` + provenance + optional `CoreGraph`), exact
  canonical exporters, and machine-checked soundness & exact round-trip completeness theorems.

  Architectural TCB boundary: lexical JSON syntax parsing and structural schema checking live in
  the host interchange layer (returning `JsonErrorCode`); every semantic invariant from typed JSON
  AST to Core IR is verified inside Lean's kernel without custom axioms.
-/

namespace OGMR

/-! ## 1. Typed JSON Interchange AST -/

inductive JsonErrorCode where
  | «syntax» | schemaType | missingField | unknownField
  | unresolvedRef | duplicateName | valueOutOfRange | validationFailed
  deriving DecidableEq, Repr

structure JsonParamRange where
  name : String := ""
  lo   : Option Rat := none
  hi   : Option Rat := none
  deriving DecidableEq, Repr

structure JsonConcept where
  name            : String
  allowedMeasures : List String := []
  params          : List JsonParamRange := []
  deriving DecidableEq, Repr

structure JsonConversion where
  fromMeasure : String
  toMeasure   : String
  rate        : Rat
  loss        : Rat := 0
  deriving DecidableEq, Repr

/-- OGMR defines two canonical JSON interchange formats — `ogmr-lexicon/1.0.0` for lexicons and
recursive `ogmr-graph/1.0.0` for graphs — with deterministic lowering, atomic builder loading,
and canonical export:

1. **Parsing, metadata, and parameter naming**: lexical JSON parsing and JSON Schema validation run
   before semantic lowering and report structured error diagnostics. Lexicons remain unnamed in
   Core: `id` and `lexicon` metadata fields are optional on input and omitted on export. In JSON
   encoding, an unnamed positional concept parameter omits `"name"`, whereas an explicitly supplied
   `"name"` must be non-empty (and unique within the concept).
2. **Recursive graph loading**: `ogmr-graph/1.0.0` resolves external pre-compiled `Graph` assets
   (multiple distinct aliases may reference the same `Graph` handle), lexically scoped inline
   `subgraphs` (an acyclic instance dependency DAG capped at depth 64; optional
   `format`/`lexicon`/`id` may be omitted to inherit outer context), direct local `nodes`
   (1-based `1..L`), named or anonymous `instances` (1-based `1..K`, whose flattened parent-node
   IDs begin after local nodes at `L+1..`), and symmetric `channels` connecting any local or
   instance endpoints. Omitted `measure` inherits a concept's unique bound measure; parameters
   accept positional arrays or named objects; omitted, `null`, or `0` internal-channel bandwidth
   lowers to unbounded ($+\infty$), while negative bandwidth is rejected. Empty 0-node graphs and
   cyclic subgraph references fail validation (flow-graph feedback cycles are valid when
   contractive or buffered); 0-entry reusable `Graph` assets load cleanly without executable
   Core IR.
3. **Atomic builder replacement**: accepted `LoadJson` calls on `LexiconBuilder` and `GraphBuilder`
   reset `lastError` on entry and commit staged authored content only when every check succeeds;
   any error preserves prior staged authored content (and ID allocator state on `LexiconBuilder`),
   while semantic validation failures record a new structured validation error in `lastError`
   (read-only queries such as `GetLastError` and `GetInstanceNode` preserve `lastError`).
4. **Canonical export**: `DumpJson` emits measures, conversions, concept whitelists, parameter
   bounds (omitting `"name"` on unnamed positional parameters), 1-based node order, and flat
   local-endpoint channels so every compiled `Lexicon` round-trips losslessly and every valid
   `Graph` asset (including accepted rounding excess in $(1, 1 + n \cdot 2^{-52}]$ and 0-entry
   fragments) exports losslessly with respect to flattened topology, authored weights, node
   definitions, and executable behavior (omitting optional metadata and instance DAG provenance). -/
@[ogmr_def interfaceAuthoring 40 iface_json_codec "Typed JSON Interchange Codec and Exact Round-Trip"]
structure JsonLexicon where
  measures    : List String
  conversions : List JsonConversion
  concepts    : List JsonConcept
  deriving DecidableEq, Repr

inductive JsonRef where
  | index (oneBased : Nat)
  | name  (label : String)
  deriving DecidableEq, Repr

inductive JsonParamValues where
  | positional (vals : List Rat)
  | named      (pairs : List (String × Rat))
  deriving DecidableEq, Repr

structure JsonNode where
  name      : Option String := none
  measure   : Option String := none
  concept   : Option String := none
  threshold : Rat := 0
  leak      : Rat := 0
  params    : Option JsonParamValues := none
  deriving DecidableEq, Repr

/-- Symmetric channel endpoint in `ogmr-graph/1.0.0`: either a direct local node reference or
    a child instance node reference `(inst, node)`. -/
inductive JsonEndpoint where
  | localNode    (node : JsonRef)
  | instanceNode (inst : JsonRef) (node : JsonRef)
  deriving DecidableEq, Repr

/-- Unified channel AST in `ogmr-graph/1.0.0`, connecting any pair of local or instance endpoints. -/
structure JsonChannel where
  fromEnd   : JsonEndpoint
  toEnd     : JsonEndpoint
  exit      : Option ExitKind := none
  weight    : Rat := 1
  bandwidth : Option Rat := none
  deriving DecidableEq, Repr

/-- Child graph instance AST in `ogmr-graph/1.0.0`. -/
structure JsonGraphInstance where
  graph : String
  name  : Option String := none
  deriving DecidableEq, Repr

/-- Unified recursive JSON graph AST (`ogmr-graph/1.0.0`), supporting lexically scoped inline
    `subgraphs`, local `nodes` (1-based `1..L`), child `instances` (1-based `1..K`, contributing
    flattened parent-node IDs starting at `L+1..`), and symmetric `channels`. -/
inductive JsonGraph where
  | mk (subgraphs : List (String × JsonGraph))
       (nodes     : List JsonNode)
       (instances : List JsonGraphInstance)
       (channels  : List JsonChannel)
  deriving Repr

def JsonGraph.subgraphs : JsonGraph → List (String × JsonGraph)
  | .mk s _ _ _ => s

def JsonGraph.nodes : JsonGraph → List JsonNode
  | .mk _ n _ _ => n

def JsonGraph.instances : JsonGraph → List JsonGraphInstance
  | .mk _ _ i _ => i

def JsonGraph.channels : JsonGraph → List JsonChannel
  | .mk _ _ _ c => c

/-- Named validated `GraphAsset` entry for modular `JsonGraph` resolution, carrying its own
    owning `contextId`, source Lexicon dimensions `(srcNM, srcNC)`, source `CompiledLexicon`
    and Context-global sparse `MeasureId`/`ConceptId` maps (`srcMIds`, `srcCIds`),
    `GraphAsset srcNM srcNC`, and optional 1-based local node names (empty `[]` for external
    compiled graphs whose compile-time local names are discarded, and populated for inline
    `subgraphs`). -/
structure NamedCompiledGraph where
  contextId      : Nat
  srcNM          : Nat
  srcNC          : Nat
  srcLex         : CompiledLexicon srcNM srcNC
  srcMIds        : Fin srcNM → Nat := fun i => i.val + 1
  srcCIds        : Fin srcNC → Nat := fun j => j.val + 1
  asset          : GraphAsset srcNM srcNC
  localNodeNames : List (Option String) := []

def NamedCompiledGraph.nV (ng : NamedCompiledGraph) : Nat := ng.asset.nV

/-- Compiled Lexicon import asset for identity-preserving `JsonLexicon` staging, carrying its
    owning `contextId`, dense `CompiledLexicon`, and Context-global sparse `MeasureId`/`ConceptId`
    maps (`mIds`, `cIds`). -/
structure LexiconImportAsset where
  contextId : Nat
  nM        : Nat
  nC        : Nat
  clex      : CompiledLexicon nM nC
  mIds      : Fin nM → Nat
  cIds      : Fin nC → Nat

/-- Constructs a `LexiconImportAsset` from an owning `contextId` and a sealed `BuiltLexicon`. -/
def LexiconImportAsset.ofBuilt (ctxId : Nat) (bl : BuiltLexicon) : LexiconImportAsset :=
  { contextId := ctxId, nM := bl.nM, nC := bl.nC, clex := bl.clex, mIds := bl.mIds, cIds := bl.cIds }

/-- Projects a `LexiconImportAsset` into its identity-preserving `LexiconBuilderState` so imports
    merge through the exact `lexiconBuilderImport` transition. -/
def LexiconImportAsset.toBuilderState (imp : LexiconImportAsset) : LexiconBuilderState :=
  { contextId := imp.contextId
  , measures  := (List.finRange imp.nM).map fun i =>
      { id := imp.mIds i, name := imp.clex.lexicon.measureNames i }
  , concepts  := (List.finRange imp.nC).map fun k =>
      let cd := imp.clex.lexicon.concepts k
      { id := imp.cIds k, name := cd.name
      , allowedMeasures := cd.allowedMeasures.map imp.mIds
      , params := cd.params }
  , converts  := imp.clex.lexicon.converts.map fun e =>
      { fromId := imp.mIds e.u, toId := imp.mIds e.v, rate := e.rate, loss := e.loss } }

/-- Maximum permitted nesting depth for recursive inline `subgraphs` / DAG instantiation. -/
def maxJsonGraphDepth : Nat := 64

/-- Exact canonical JSON exporter for any `CompiledLexicon` (unnamed in Core), emitting all
    measure names, raw conversion edges, and all concept definitions (measure whitelists and
    named `ParamRange`s). -/
def exportJsonLexicon {nM nC : Nat} (clex : CompiledLexicon nM nC) : JsonLexicon :=
  { measures := (List.finRange nM).map clex.lexicon.measureNames
  , conversions := clex.lexicon.converts.map fun e =>
      { fromMeasure := clex.lexicon.measureNames e.u, toMeasure := clex.lexicon.measureNames e.v
      , rate := e.rate, loss := e.loss }
  , concepts := (List.finRange nC).map fun c =>
      let cd := clex.lexicon.concepts c
      { name := cd.name
      , allowedMeasures := cd.allowedMeasures.map clex.lexicon.measureNames
      , params := cd.params.map fun p => { name := p.name, lo := p.lo, hi := p.hi } } }

/-! ## 2. Deterministic Lowering Codec -/

private def mapExcept {α β ε : Type} (f : α → Except ε β) : List α → Except ε (List β)
  | [] => .ok []
  | x :: xs =>
    match f x with
    | .error e => .error e
    | .ok y =>
      match mapExcept f xs with
      | .error e => .error e
      | .ok ys => .ok (y :: ys)

private theorem mapExcept_length {α β ε : Type} (f : α → Except ε β) :
    ∀ (xs : List α) (ys : List β), mapExcept f xs = .ok ys → ys.length = xs.length
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    unfold mapExcept at h
    cases hx : f x <;> simp only [hx] at h
    · cases h
    · cases hxs : mapExcept f xs <;> simp only [hxs] at h
      · cases h
      · cases h; simp [mapExcept_length f xs _ hxs]

private theorem mapExcept_forall_ok {α β ε : Type} (f : α → Except ε β) (P : β → Prop)
    (hP : ∀ x y, f x = .ok y → P y) :
    ∀ (xs : List α) (ys : List β), mapExcept f xs = .ok ys → ∀ y ∈ ys, P y
  | [], _, h => by cases h; intro _ hy; cases hy
  | x :: xs, _, h => by
    unfold mapExcept at h
    cases hx : f x with
    | error _ => simp [hx] at h
    | ok y =>
      cases hxs : mapExcept f xs with
      | error _ => simp [hx, hxs] at h
      | ok ys =>
        simp only [hx, hxs, Except.ok.injEq] at h
        subst h
        intro z hz
        cases hz with
        | head => exact hP x y hx
        | tail _ hmem => exact mapExcept_forall_ok f P hP xs ys hxs z hmem

private def findFinBy {α : Type} (p : α → Bool) : (xs : List α) → Option (Fin xs.length)
  | [] => none
  | x :: xs =>
    if p x then some ⟨0, Nat.zero_lt_succ _⟩
    else (findFinBy p xs).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private def resolveMeasureId (allMeasures : List RawMeasureDef) (mName : String) :
    Except JsonErrorCode Nat :=
  match allMeasures.find? (fun m => decide (m.name = mName)) with
  | some m => .ok m.id
  | none   => .error .unresolvedRef

private def lowerJsonConversionToRaw (allMeasures : List RawMeasureDef) (jc : JsonConversion) :
    Except JsonErrorCode RawConvDef :=
  match resolveMeasureId allMeasures jc.fromMeasure, resolveMeasureId allMeasures jc.toMeasure with
  | .ok uId, .ok vId =>
    if validConvEdgeParams jc.rate jc.loss then
      .ok { fromId := uId, toId := vId, rate := jc.rate, loss := jc.loss }
    else .error .valueOutOfRange
  | .error e, _ => .error e
  | .ok _, .error e => .error e

private def lowerJsonConceptToRaw (allMeasures : List RawMeasureDef)
    (cid : Nat) (jc : JsonConcept) : Except JsonErrorCode RawConceptDef :=
  if jc.name.isEmpty then .error .valueOutOfRange
  else match mapExcept (resolveMeasureId allMeasures) jc.allowedMeasures with
  | .error e => .error e
  | .ok allowedIds =>
    if allowedIds.eraseDups.length != allowedIds.length then .error .duplicateName
    else
      let ps : List ParamRange := jc.params.map (fun p => { name := p.name, lo := p.lo, hi := p.hi })
      if !ps.all ParamRange.valid then .error .valueOutOfRange
      else if !uniqueNonEmptyParamNames ps then .error .duplicateName
      else .ok { id := cid, name := jc.name, allowedMeasures := allowedIds, params := ps }

private def hasMeasureIdMismatch (dst src : List RawMeasureDef) : Bool :=
  src.any (fun sm => dst.any (fun dm => decide (dm.id = sm.id ∧ dm.name ≠ sm.name)))

private def hasConceptIdMismatch (dst src : List RawConceptDef) : Bool :=
  src.any (fun sc => dst.any (fun dc => decide (dc.id = sc.id ∧ dc ≠ sc)))

private def validImportIds (imp : LexiconImportAsset) : Bool :=
  let mIdList := (List.finRange imp.nM).map imp.mIds
  let cIdList := (List.finRange imp.nC).map imp.cIds
  !mIdList.contains 0 && decide mIdList.Nodup &&
  !cIdList.contains 0 && decide cIdList.Nodup

private def mergeOneImportedLexicon (acc : LexiconBuilderState) (imp : LexiconImportAsset) :
    Except JsonErrorCode LexiconBuilderState :=
  if imp.contextId ≠ acc.contextId then
    .error .validationFailed
  else if !validImportIds imp then
    .error .validationFailed
  else
    let src := imp.toBuilderState
    if hasMeasureIdMismatch acc.measures src.measures ||
       hasConceptIdMismatch acc.concepts src.concepts then
      .error .validationFailed
    else
      match lexiconBuilderImport acc src with
      | .ok acc' => .ok acc'
      | .error .alreadyExists => .error .duplicateName
      | .error _ => .error .validationFailed

private def mergeImportedLexiconsAux (acc : LexiconBuilderState) :
    List LexiconImportAsset → Except JsonErrorCode LexiconBuilderState
  | [] => .ok acc
  | imp :: rest =>
    match mergeOneImportedLexicon acc imp with
    | .error e => .error e
    | .ok acc' => mergeImportedLexiconsAux acc' rest

private def prepareStagedLexicon (alloc : ContextIdAlloc) (ctxId : Nat)
    (j : JsonLexicon) (imports : List LexiconImportAsset) :
    Except JsonErrorCode (ContextIdAlloc × LexiconBuilderState) :=
  match mergeImportedLexiconsAux (lexiconBuilderCreate ctxId) imports with
  | .error e => .error e
  | .ok impState =>
    if alloc.contextId ≠ ctxId || alloc.nextMeasureId = 0 || alloc.nextConceptId = 0 then
      .error .validationFailed
    else if impState.measures.any (fun m => decide (alloc.nextMeasureId ≤ m.id)) ||
            impState.concepts.any (fun c => decide (alloc.nextConceptId ≤ c.id)) then
      .error .validationFailed
    else if j.measures.any String.isEmpty || (j.concepts.map (·.name)).any String.isEmpty then
      .error .valueOutOfRange
    else if !allNonEmptyDistinct j.measures || !allNonEmptyDistinct (j.concepts.map (·.name)) then
      .error .duplicateName
    else if j.measures.any (fun m => impState.measures.any (fun im => decide (im.name = m))) ||
            j.concepts.any (fun c => impState.concepts.any (fun ic => decide (ic.name = c.name))) then
      .error .duplicateName
    else
      let newMeasures : List RawMeasureDef :=
        (List.finRange j.measures.length).map fun i =>
          { id := alloc.nextMeasureId + i.val, name := j.measures[i.val] }
      let allMeasures : List RawMeasureDef := impState.measures ++ newMeasures
      match mapExcept (lowerJsonConversionToRaw allMeasures) j.conversions with
      | .error e => .error e
      | .ok newConvs =>
        match mapExcept (fun k : Fin j.concepts.length =>
            lowerJsonConceptToRaw allMeasures (alloc.nextConceptId + k.val) j.concepts[k.val])
            (List.finRange j.concepts.length) with
        | .error e => .error e
        | .ok newConcepts =>
          let alloc' : ContextIdAlloc :=
            { alloc with
              nextMeasureId := alloc.nextMeasureId + j.measures.length
              nextConceptId := alloc.nextConceptId + j.concepts.length }
          let bCand : LexiconBuilderState :=
            { contextId := ctxId
            , measures  := allMeasures
            , concepts  := impState.concepts ++ newConcepts
            , converts  := impState.converts ++ newConvs }
          .ok (alloc', bCand)

private def compileStagedLexiconSorted (sMeasures : List RawMeasureDef)
    (sConcepts : List RawConceptDef) (converts : List RawConvDef) :
    Except JsonErrorCode BuiltLexicon :=
  if !(sMeasures.map (·.id)).Nodup || !(sConcepts.map (·.id)).Nodup then
    .error .validationFailed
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
    | _, _ => .error .validationFailed

private def compileStagedLexicon (b : LexiconBuilderState) : Except JsonErrorCode BuiltLexicon :=
  compileStagedLexiconSorted (sortById (·.id) b.measures) (sortById (·.id) b.concepts) b.converts

/-- Deterministically lowers a typed `JsonLexicon` together with optional pre-compiled
    `LexiconImportAsset` `imports` into a full `LexiconImportAsset`, enforcing same-`Context`
    import ownership, identity-sensitive `lexiconBuilderImport` merging (idempotent on diamond
    re-imports of identical `(id, name)`, rejecting distinct-ID name collisions with
    `.duplicateName`), unique non-empty Measure/Concept namespaces, `allowedMeasures`,
    `ParamRange` domains and unique non-empty parameter names, conversion edges (resolving both
    imported and newly declared measures), and Theorem 2 no-arbitrage via `compileLexicon`,
    while preserving `ctxId` and the exact sparse Context-global `MeasureId`/`ConceptId` maps
    (`mIds`, `cIds`) for both imported and newly allocated symbols. -/
def lowerJsonLexiconAsset (j : JsonLexicon)
    (imports : List LexiconImportAsset := [])
    (ctxId : Nat := 0) :
    Except JsonErrorCode LexiconImportAsset :=
  let nextM := imports.foldl (fun acc imp =>
    max acc ((List.finRange imp.nM).foldl (fun a i => max a (imp.mIds i)) 0)) 0 + 1
  let nextC := imports.foldl (fun acc imp =>
    max acc ((List.finRange imp.nC).foldl (fun a k => max a (imp.cIds k)) 0)) 0 + 1
  let alloc : ContextIdAlloc := { contextId := ctxId, nextMeasureId := nextM, nextConceptId := nextC }
  match prepareStagedLexicon alloc ctxId j imports with
  | .error e => .error e
  | .ok (_, bCand) =>
    match compileStagedLexicon bCand with
    | .error e => .error e
    | .ok bl => .ok (LexiconImportAsset.ofBuilt ctxId bl)

/-- Deterministically lowers a typed `JsonLexicon` together with optional pre-compiled
    `LexiconImportAsset` `imports` into a sealed `CompiledLexicon` (projecting the dense
    compiled lexicon from `lowerJsonLexiconAsset`). Callers that subsequently compose graphs
    against sparse Context-global IDs should retain the full `LexiconImportAsset` returned by
    `lowerJsonLexiconAsset` and lower graphs via `lowerJsonGraphForAsset`. -/
def lowerJsonLexicon (j : JsonLexicon)
    (imports : List LexiconImportAsset := [])
    (ctxId : Nat := 0) :
    Except JsonErrorCode (Σ (nM nC : Nat), CompiledLexicon nM nC) :=
  (lowerJsonLexiconAsset j imports ctxId).map (fun a => ⟨a.nM, a.nC, a.clex⟩)

private def lookupMeasureByName {nM nC : Nat} (clex : CompiledLexicon nM nC) (name : String) :
    Option (Fin nM) :=
  (List.finRange nM).find? (fun m => decide (clex.lexicon.measureNames m = name))

private def lookupConceptByName {nM nC : Nat} (clex : CompiledLexicon nM nC) (name : String) :
    Option (Fin nC) :=
  (List.finRange nC).find? (fun c => decide ((clex.lexicon.concepts c).name = name))

/-- Resolves optional `JsonNode.params` matching native `json.cpp` 1:1:
    - Omitted `params = none` succeeds with `[]` iff expected param count is `0`, and returns
      `.error .missingField` when `conceptId = some c` requires `paramCount > 0`;
    - Explicit positional array `some (.positional vals)` checks exact arity and returns
      `.error .validationFailed` on mismatch (including `some (.positional [])` when `paramCount > 0`);
    - Explicit named map `some (.named pairs)` validates non-empty distinct known parameter names
      and rejects missing required parameters with `.error .missingField`. -/
private def resolveJsonParams {nM nC : Nat} (clex : CompiledLexicon nM nC)
    (conceptId : Option (Fin nC)) (pvOpt : Option JsonParamValues) : Except JsonErrorCode (List Rat) :=
  match conceptId, pvOpt with
  | none, none => .ok []
  | none, some (.positional []) => .ok []
  | none, some (.named []) => .ok []
  | none, some (.positional (_ :: _)) => .error .validationFailed
  | none, some (.named pairs) =>
    if pairs.any (fun kv => kv.1.isEmpty) then .error .valueOutOfRange
    else .error .unknownField
  | some c, none =>
    if (clex.lexicon.concepts c).params.isEmpty then .ok []
    else .error .missingField
  | some c, some (.positional vals) =>
    if vals.length == (clex.lexicon.concepts c).params.length then .ok vals
    else .error .validationFailed
  | some c, some (.named pairs) =>
    let pDefs := (clex.lexicon.concepts c).params
    if pairs.any (fun kv => kv.1.isEmpty) then .error .valueOutOfRange
    else if !allNonEmptyDistinct (pairs.map Prod.fst) then .error .duplicateName
    else if !pairs.all (fun kv => pDefs.any (fun p => decide (p.name = kv.1))) then .error .unknownField
    else
      mapExcept (fun p =>
        if p.name.isEmpty then .error .missingField
        else match pairs.find? (fun kv => decide (kv.1 = p.name)) with
          | some (_, v) => .ok v
          | none        => .error .missingField) pDefs

private def lowerJsonNode {nM nC : Nat} (clex : CompiledLexicon nM nC) (jn : JsonNode) :
    Except JsonErrorCode (NodeDef nM nC) :=
  if !validNodeBasic jn.threshold jn.leak then .error .valueOutOfRange
  else
    let resConcept : Except JsonErrorCode (Option (Fin nC)) :=
      match jn.concept with
      | none => .ok none
      | some cName => match lookupConceptByName clex cName with | some c => .ok (some c) | none => .error .unresolvedRef
    match resConcept with
    | .error e => .error e
    | .ok cOpt =>
      let resMeasure : Except JsonErrorCode (Fin nM) :=
        match jn.measure with
        | some mName =>
          match lookupMeasureByName clex mName with
          | none => .error .unresolvedRef
          | some m =>
            match cOpt with
            | some c =>
              if (clex.lexicon.concepts c).acceptsMeasure m then .ok m
              else .error .validationFailed
            | none => .ok m
        | none => match cOpt with
          | some c => match (clex.lexicon.concepts c).uniqueMeasure with | some m => .ok m | none => .error .missingField
          | none => .error .missingField
      match resMeasure with
      | .error e => .error e
      | .ok m =>
        match resolveJsonParams clex cOpt jn.params with
        | .error e => .error e
        | .ok ps => .ok { measure := m, threshold := jn.threshold, leak := jn.leak, conceptId := cOpt, params := ps }

private def resolveNodeRef (nodes : List JsonNode) : JsonRef → Except JsonErrorCode (Fin nodes.length)
  | .index oneBased =>
    if h : 1 ≤ oneBased ∧ oneBased ≤ nodes.length then .ok ⟨oneBased - 1, by omega⟩
    else .error .unresolvedRef
  | .name label =>
    if label.isEmpty then .error .valueOutOfRange
    else match findFinBy (fun nd => decide (nd.name = some label)) nodes with
      | some idx => .ok idx
      | none     => .error .unresolvedRef

private def resolveInstanceRef (instances : List JsonGraphInstance) :
    JsonRef → Except JsonErrorCode (Fin instances.length)
  | .index oneBased =>
    if h : 1 ≤ oneBased ∧ oneBased ≤ instances.length then .ok ⟨oneBased - 1, by omega⟩
    else .error .unresolvedRef
  | .name label =>
    if label.isEmpty then .error .valueOutOfRange
    else match findFinBy (fun inst => decide (inst.name = some label)) instances with
      | some idx => .ok idx
      | none     => .error .unresolvedRef

private def resolveGraphNodeRef (ng : NamedCompiledGraph) :
    JsonRef → Except JsonErrorCode (Fin ng.asset.nV)
  | .index oneBased =>
    if h : 1 ≤ oneBased ∧ oneBased ≤ ng.asset.nV then .ok ⟨oneBased - 1, by omega⟩
    else .error .unresolvedRef
  | .name label =>
    if label.isEmpty then .error .valueOutOfRange
    else match findFinBy (fun optName => decide (optName = some label)) ng.localNodeNames with
      | some idx =>
        if h : idx.val < ng.asset.nV then .ok ⟨idx.val, h⟩
        else .error .unresolvedRef
      | none => .error .unresolvedRef

private def resolveJsonEndpoint
    (localNodes : List JsonNode)
    (instances : List JsonGraphInstance)
    (resolvedInsts : List NamedCompiledGraph)
    (instRecords : List GraphInstanceRecord)
    (hInstLen : resolvedInsts.length = instances.length)
    (hRecLen : instRecords.length = instances.length) :
    JsonEndpoint → Except JsonErrorCode Nat
  | .localNode ref =>
    match resolveNodeRef localNodes ref with
    | .ok idx => .ok (idx.val + 1)
    | .error e => .error e
  | .instanceNode instRef nodeRef =>
    match resolveInstanceRef instances instRef with
    | .error e => .error e
    | .ok fi =>
      let child := resolvedInsts[fi.val]'(by rw [hInstLen]; exact fi.isLt)
      let rec_  := instRecords[fi.val]'(by rw [hRecLen]; exact fi.isLt)
      match resolveGraphNodeRef child nodeRef with
      | .error e => .error e
      | .ok childIdx => .ok (rec_.firstNodeId + childIdx.val)

private def lowerJsonChannel {nM nC : Nat}
    (localNodes : List JsonNode)
    (instances : List JsonGraphInstance)
    (resolvedInsts : List NamedCompiledGraph)
    (instRecords : List GraphInstanceRecord)
    (stagedNodes : List (StagedNode nM nC))
    (hInstLen : resolvedInsts.length = instances.length)
    (hRecLen : instRecords.length = instances.length)
    (jc : JsonChannel) : Except JsonErrorCode StagedChannel :=
  match resolveJsonEndpoint localNodes instances resolvedInsts instRecords hInstLen hRecLen jc.fromEnd,
        resolveJsonEndpoint localNodes instances resolvedInsts instRecords hInstLen hRecLen jc.toEnd with
  | .error e, _ => .error e
  | .ok _, .error e => .error e
  | .ok uId, .ok vId =>
    let bw : Bandwidth Rat := match jc.bandwidth with | none => .infinite | some b => .finite b
    if !validChannelWeight jc.weight || !validAuthoringBandwidth bw then
      .error .valueOutOfRange
    else if hu : 1 ≤ uId ∧ uId ≤ stagedNodes.length ∧ 1 ≤ vId ∧ vId ≤ stagedNodes.length then
      if !validChannelExit stagedNodes[uId - 1].def_.conceptId.isSome jc.exit then
        .error .validationFailed
      else
        .ok { desc := { fromNodeId := uId
                      , exitKind   := jc.exit
                      , toNodeId   := vId
                      , weight     := jc.weight
                      , bandwidth  := normalizeAuthoringBandwidth bw }
            , instanceId := 0 }
    else
      .error .unresolvedRef

/-- Explicit cross-Lexicon measure embedding by Context-global `MeasureId` and symbol name,
    rejecting distinct symbols that happen to occupy the same dense index across Lexicons. -/
def embedMeasureById {nM1 nC1 nM2 nC2 : Nat}
    (srcLex : CompiledLexicon nM1 nC1) (srcMIds : Fin nM1 → Nat)
    (dstLex : CompiledLexicon nM2 nC2) (dstMIds : Fin nM2 → Nat)
    (m1 : Fin nM1) : Option (Fin nM2) :=
  (List.finRange nM2).find? (fun m2 =>
    decide (dstMIds m2 = srcMIds m1 ∧
            dstLex.lexicon.measureNames m2 = srcLex.lexicon.measureNames m1))

/-- Explicit cross-Lexicon concept embedding by Context-global `ConceptId` and symbol name. -/
def embedConceptById {nM1 nC1 nM2 nC2 : Nat}
    (srcLex : CompiledLexicon nM1 nC1) (srcCIds : Fin nC1 → Nat)
    (dstLex : CompiledLexicon nM2 nC2) (dstCIds : Fin nC2 → Nat)
    (c1 : Fin nC1) : Option (Fin nC2) :=
  (List.finRange nC2).find? (fun c2 =>
    decide (dstCIds c2 = srcCIds c1 ∧
            (dstLex.lexicon.concepts c2).name = (srcLex.lexicon.concepts c1).name))

/-- Pre-staging Context and asset validity gate for every registered external `NamedCompiledGraph`. -/
def validExtGraphEntry (ctxId : Nat) (ng : NamedCompiledGraph) : Bool :=
  decide (ng.contextId = ctxId ∧ ng.asset.contextId = ctxId) &&
  (List.finRange ng.srcNM).all (fun i =>
    decide (ng.srcLex.lexicon.measureNames i = ng.asset.clex.lexicon.measureNames i)) &&
  (List.finRange ng.srcNC).all (fun j =>
    decide ((ng.srcLex.lexicon.concepts j).name = (ng.asset.clex.lexicon.concepts j).name)) &&
  validateAuthoringGraph ng.asset.clex ng.asset.authored

/-- Stages resolved child `NamedCompiledGraph` instances through the checked
    `graphBuilderAddInstance` transition, enforcing Context agreement and explicit
    Context-global measure/concept embedding (mapping `.notFound` to `.unresolvedRef`). -/
def stageResolvedInstances {nM nC : Nat}
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (gb : GraphBuilderState nM nC) :
    List NamedCompiledGraph → Except JsonErrorCode (GraphBuilderState nM nC)
  | [] => .ok gb
  | ng :: rest =>
    match graphBuilderAddInstance gb ng.asset
        (embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds)
        (embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds) with
    | .ok (gb', _) => stageResolvedInstances mIds cIds gb' rest
    | .error .notFound => .error .unresolvedRef
    | .error _ => .error .validationFailed

private theorem graphBuilderAddInstance_shape {nM1 nC1 nM2 nC2 : Nat}
    (gb gb' : GraphBuilderState nM2 nC2) (child : GraphAsset nM1 nC1)
    (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2)) (instId : Nat)
    (hok : graphBuilderAddInstance gb child embedM embedC = .ok (gb', instId)) :
    gb'.contextId = gb.contextId ∧
    gb'.clex = gb.clex ∧
    gb.contextId = child.contextId ∧
    gb'.instances.length = gb.instances.length + 1 ∧
    gb'.nodes.length = gb.nodes.length + child.nV := by
  unfold graphBuilderAddInstance at hok
  split at hok
  · cases hok
  · rename_i hctx
    dsimp only at hok
    split at hok
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, _⟩
      exact ⟨rfl, rfl, Classical.byContradiction hctx, by simp, by simp⟩
    · cases hok

/-- Symbol-preservation theorem for cross-Lexicon `graphBuilderAddInstance` using
    `embedMeasureById` and `embedConceptById`: every instantiated child node preserves its
    Context-global `MeasureId`, measure name, and (when concept-bearing) Context-global
    `ConceptId` and concept name. -/
theorem graphBuilderAddInstance_embedById_symbol_preserving {nM nC : Nat}
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (gb gb' : GraphBuilderState nM nC) (ng : NamedCompiledGraph) (instId : Nat)
    (hok : graphBuilderAddInstance gb ng.asset
        (embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds)
        (embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds) = .ok (gb', instId)) :
    gb.contextId = ng.asset.contextId ∧
    ∀ (v : Fin ng.asset.nV),
      ∃ hpos : gb.nodes.length + v.val < gb'.nodes.length,
        let nd := ng.asset.authored.nodes v
        let nd' := gb'.nodes[gb.nodes.length + v.val].def_
        mIds nd'.measure = ng.srcMIds nd.measure ∧
        gb.clex.lexicon.measureNames nd'.measure = ng.asset.clex.lexicon.measureNames nd.measure ∧
        (nd.conceptId = none → nd'.conceptId = none) ∧
        (∀ c1, nd.conceptId = some c1 →
          ∃ c2, nd'.conceptId = some c2 ∧
            cIds c2 = ng.srcCIds c1 ∧
            (gb.clex.lexicon.concepts c2).name = (ng.asset.clex.lexicon.concepts c1).name) := by
  unfold graphBuilderAddInstance at hok
  split at hok
  · cases hok
  · rename_i hctx
    dsimp only at hok
    split at hok
    · rename_i hall
      simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, _⟩
      refine ⟨Classical.byContradiction hctx, ?_⟩
      intro v
      refine ⟨by simp, ?_⟩
      have hfin : (List.finRange ng.asset.nV)[v.val]'(by simp) = v := Fin.ext (by simp)
      dsimp only
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                 List.getElem_map, hfin]
      have hv := List.all_eq_true.mp hall v (List.mem_finRange v)
      have hm : (embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds (ng.asset.authored.nodes v).measure).isSome = true :=
        (Bool.and_eq_true _ _ |>.mp hv).1
      have hEqM : embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds (ng.asset.authored.nodes v).measure =
          some ((embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds (ng.asset.authored.nodes v).measure).get hm) :=
        (Option.some_get hm).symm
      have hSpecM : decide (mIds ((embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds (ng.asset.authored.nodes v).measure).get hm) =
            ng.srcMIds (ng.asset.authored.nodes v).measure ∧
          gb.clex.lexicon.measureNames ((embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds (ng.asset.authored.nodes v).measure).get hm) =
            ng.asset.clex.lexicon.measureNames (ng.asset.authored.nodes v).measure) = true :=
        List.find?_some (p := fun m2 => decide (mIds m2 = ng.srcMIds (ng.asset.authored.nodes v).measure ∧
          gb.clex.lexicon.measureNames m2 = ng.asset.clex.lexicon.measureNames (ng.asset.authored.nodes v).measure)) hEqM
      rcases of_decide_eq_true hSpecM with ⟨hMId, hMName⟩
      refine ⟨hMId, hMName, ?_, ?_⟩
      · intro hnone; split
        · rfl
        · rename_i c hc; rw [hfin, hnone] at hc; cases hc
      · intro c1 hc1
        have hcOk := (Bool.and_eq_true _ _ |>.mp hv).2
        have hcSome : (embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds c1).isSome = true := by
          rw [hc1] at hcOk; exact hcOk
        let c2 := (embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds c1).get hcSome
        have hEqC : embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds c1 = some c2 :=
          (Option.some_get hcSome).symm
        have hSpecC : decide (cIds c2 = ng.srcCIds c1 ∧
            (gb.clex.lexicon.concepts c2).name = (ng.asset.clex.lexicon.concepts c1).name) = true :=
          List.find?_some (p := fun x => decide (cIds x = ng.srcCIds c1 ∧
            (gb.clex.lexicon.concepts x).name = (ng.asset.clex.lexicon.concepts c1).name)) hEqC
        rcases of_decide_eq_true hSpecC with ⟨hCId, hCName⟩
        refine ⟨c2, ?_, hCId, hCName⟩
        split
        · rename_i hnone; rw [hfin, hc1] at hnone; cases hnone
        · rename_i c1' hc1'; rw [hfin, hc1] at hc1'; injection hc1' with he; subst he; rfl
    · cases hok

private theorem stageResolvedInstances_instances_length {nM nC : Nat}
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (xs : List NamedCompiledGraph) (gb gb' : GraphBuilderState nM nC)
    (hok : stageResolvedInstances mIds cIds gb xs = .ok gb') :
    gb'.instances.length = gb.instances.length + xs.length := by
  induction xs generalizing gb with
  | nil => cases hok; simp
  | cons ng rest ih =>
    unfold stageResolvedInstances at hok
    cases hadd : graphBuilderAddInstance gb ng.asset
        (embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds)
        (embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds) with
    | error err =>
      rw [hadd] at hok; cases err <;> cases hok
    | ok p =>
      rcases p with ⟨gb1, instId⟩
      rw [hadd] at hok
      have hsh := graphBuilderAddInstance_shape gb gb1 ng.asset _ _ instId hadd
      have hrec := ih gb1 hok
      simp only [List.length_cons]
      omega

private theorem stageResolvedInstances_context_clex {nM nC : Nat}
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (xs : List NamedCompiledGraph) (gb gb' : GraphBuilderState nM nC)
    (hok : stageResolvedInstances mIds cIds gb xs = .ok gb') :
    gb'.contextId = gb.contextId ∧ gb'.clex = gb.clex := by
  induction xs generalizing gb with
  | nil => cases hok; exact ⟨rfl, rfl⟩
  | cons ng rest ih =>
    unfold stageResolvedInstances at hok
    cases hadd : graphBuilderAddInstance gb ng.asset
        (embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds)
        (embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds) with
    | error err =>
      rw [hadd] at hok; cases err <;> cases hok
    | ok p =>
      rcases p with ⟨gb1, instId⟩
      rw [hadd] at hok
      have hsh := graphBuilderAddInstance_shape gb gb1 ng.asset _ _ instId hadd
      have hrec := ih gb1 hok
      exact ⟨hrec.1.trans hsh.1, hrec.2.trans hsh.2.1⟩

private theorem stageResolvedInstances_inv {nM nC : Nat}
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (xs : List NamedCompiledGraph) (gb gb' : GraphBuilderState nM nC)
    (hinv : GraphBuilderInv gb)
    (hval : ∀ ng ∈ xs, validateAuthoringGraph ng.asset.clex ng.asset.authored = true)
    (hok : stageResolvedInstances mIds cIds gb xs = .ok gb') :
    GraphBuilderInv gb' := by
  induction xs generalizing gb with
  | nil => cases hok; exact hinv
  | cons ng rest ih =>
    unfold stageResolvedInstances at hok
    cases hadd : graphBuilderAddInstance gb ng.asset
        (embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds)
        (embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds) with
    | error err =>
      rw [hadd] at hok; cases err <;> cases hok
    | ok p =>
      rcases p with ⟨gb1, instId⟩
      rw [hadd] at hok
      have hinv1 := (graphBuilderAddInstance_inv gb gb1 ng.asset _ _ instId hinv (hval ng (List.Mem.head _)) hadd).1
      exact ih gb1 hinv1 (fun y hy => hval y (List.Mem.tail _ hy)) hok

private def lookupLexicalSubgraph (name : String) :
    List (List String × List (String × JsonGraph)) →
    Option ((List String × String) × JsonGraph × List (List String × List (String × JsonGraph)))
  | [] => none
  | (sPath, entries) :: outer =>
    match entries.find? (fun p => decide (p.1 = name)) with
    | some (_, subG) => some ((sPath, name), subG, (sPath, entries) :: outer)
    | none           => lookupLexicalSubgraph name outer

/-- Recursive lexical-scope + acyclic DAG lowering for unified `JsonGraph`:
    - Enforces nesting depth cap (`fuel = maxJsonGraphDepth + 1` → depth `≤ 64`);
    - Detects direct, mutual, and nested cycles via active `visiting` keys (`.validationFailed`);
    - Enforces distinct non-empty subgraph, local node, and instance names (`.duplicateName`);
    - Stages local `nodes` first (1-based `1..L`), followed by `instances` (1-based `1..K`,
      contributing flattened parent-node IDs starting at `L+1..`) routed through the
      checked `graphBuilderAddInstance` transition (enforcing Context agreement and explicit
      Context-global measure/concept embedding, mapping missing symbols to `.unresolvedRef`),
      resolving symmetric `JsonEndpoint.localNode` and `JsonEndpoint.instanceNode` endpoints;
    - Rejects 0-node empty graphs (`.validationFailed`), accepts 0-entry reusable graphs
      (`compiled = none`), and compiles `≥ 1`-entry graphs via `graphBuilderBuild`. -/
private def lowerJsonGraphAux {nM nC : Nat}
    (ctxId : Nat) (clex : CompiledLexicon nM nC)
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (extGraphs : List (String × NamedCompiledGraph)) :
    Nat →
    List (List String × List (String × JsonGraph)) →
    List String →
    List (List String × String) →
    JsonGraph →
    Except JsonErrorCode (GraphBuilderState nM nC × GraphAsset nM nC)
  | 0, _, _, _, _ => .error .validationFailed
  | fuel + 1, enclosingScopes, myPath, visiting, .mk subgraphs nodes instances channels =>
    let subNames := subgraphs.map Prod.fst
    if subNames.any String.isEmpty then .error .valueOutOfRange
    else if !allNonEmptyDistinct subNames then .error .duplicateName
    else
      let curScopes := (myPath, subgraphs) :: enclosingScopes
      let lowerSub (entry : String × JsonGraph) : Except JsonErrorCode (String × NamedCompiledGraph) :=
        let key := (myPath, entry.1)
        if visiting.contains key then .error .validationFailed
        else
          match lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel curScopes (entry.1 :: myPath) (key :: visiting) entry.2 with
          | .error e => .error e
          | .ok (_, subAsset) =>
            .ok (entry.1,
              { contextId := ctxId, srcNM := nM, srcNC := nC, srcLex := clex
              , srcMIds := mIds, srcCIds := cIds, asset := subAsset
              , localNodeNames := entry.2.nodes.map (·.name) })
      match mapExcept lowerSub subgraphs with
      | .error e => .error e
      | .ok localCompiled =>
        let localNames := nodes.filterMap (·.name)
        if localNames.any String.isEmpty then .error .valueOutOfRange
        else if !allNonEmptyDistinct localNames then .error .duplicateName
        else match mapExcept (lowerJsonNode clex) nodes with
        | .error e => .error e
        | .ok localNodeDefs =>
          let instNames := instances.filterMap (·.name)
          if instNames.any String.isEmpty then .error .valueOutOfRange
          else if !allNonEmptyDistinct instNames then .error .duplicateName
          else
            let resolveInst (inst : JsonGraphInstance) : Except JsonErrorCode NamedCompiledGraph :=
              if inst.graph.isEmpty then .error .valueOutOfRange
              else match localCompiled.find? (fun p => decide (p.1 = inst.graph)) with
                | some (_, ng) => .ok ng
                | none =>
                  match lookupLexicalSubgraph inst.graph enclosingScopes with
                  | some (key, subG, ownerScopes) =>
                    if visiting.contains key then .error .validationFailed
                    else
                      match lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel ownerScopes (key.2 :: key.1) (key :: visiting) subG with
                      | .error e => .error e
                      | .ok (_, subAsset) =>
                        .ok { contextId := ctxId, srcNM := nM, srcNC := nC, srcLex := clex
                            , srcMIds := mIds, srcCIds := cIds, asset := subAsset
                            , localNodeNames := subG.nodes.map (·.name) }
                  | none =>
                    match extGraphs.find? (fun p => decide (p.1 = inst.graph)) with
                    | some (_, ng) => .ok ng
                    | none => .error .unresolvedRef
            match hr : mapExcept resolveInst instances with
            | .error e => .error e
            | .ok resolvedInsts =>
              have hInstLen : resolvedInsts.length = instances.length :=
                mapExcept_length resolveInst instances resolvedInsts hr
              let gbLoc : GraphBuilderState nM nC :=
                { contextId := ctxId, clex := clex
                , nodes := localNodeDefs.map fun nd => { def_ := nd, origin := {} }
                , edges := [], instances := [] }
              match hst : stageResolvedInstances mIds cIds gbLoc resolvedInsts with
              | .error e => .error e
              | .ok gbInst =>
                have hRecLen : gbInst.instances.length = instances.length := by
                  have h := stageResolvedInstances_instances_length mIds cIds resolvedInsts gbLoc gbInst hst
                  simpa [gbLoc, hInstLen] using h
                match mapExcept (lowerJsonChannel nodes instances resolvedInsts gbInst.instances gbInst.nodes hInstLen hRecLen) channels with
                | .error e => .error e
                | .ok stagedChs =>
                  let gbFinal : GraphBuilderState nM nC :=
                    { gbInst with edges := gbInst.edges ++ stagedChs }
                  match graphBuilderBuild gbFinal with
                  | .ok asset => .ok (gbFinal, asset)
                  | .error _  => .error .validationFailed

/-- Lowers a recursive `JsonGraph` into both its staged `GraphBuilderState` (preserving local
    nodes, direct child instance records, and provenance) and its built `GraphAsset`, validating
    every registered external `NamedCompiledGraph` against `ctxId` and its source Lexicon before
    staging. -/
def lowerJsonGraphToBuilder {nM nC : Nat}
    (ctxId : Nat) (clex : CompiledLexicon nM nC)
    (extGraphs : List (String × NamedCompiledGraph))
    (jg : JsonGraph)
    (mIds : Fin nM → Nat := fun i => i.val + 1)
    (cIds : Fin nC → Nat := fun j => j.val + 1) :
    Except JsonErrorCode (GraphBuilderState nM nC × GraphAsset nM nC) :=
  let rootNames := extGraphs.map Prod.fst ++ jg.subgraphs.map Prod.fst
  if rootNames.any String.isEmpty then .error .valueOutOfRange
  else if !allNonEmptyDistinct rootNames then .error .duplicateName
  else if !extGraphs.all (fun p => validExtGraphEntry ctxId p.2) then .error .validationFailed
  else lowerJsonGraphAux ctxId clex mIds cIds extGraphs (maxJsonGraphDepth + 1) [] [] [] jg

/-- Deterministically lowers a unified recursive `JsonGraph` (`ogmr-graph/1.0.0`) against an
    optional external graph registry into a validated `GraphAsset` (enforcing same-Context
    registration and explicit cross-Lexicon symbol embedding, accepting `entryCount ≥ 0`,
    rejecting 0-node empty graphs, cyclic subgraph references, and depth `> 64`). -/
def lowerJsonGraph {nM nC : Nat}
    (clex : CompiledLexicon nM nC)
    (extGraphs : List (String × NamedCompiledGraph))
    (jg : JsonGraph)
    (ctxId : Nat := 0)
    (mIds : Fin nM → Nat := fun i => i.val + 1)
    (cIds : Fin nC → Nat := fun j => j.val + 1) :
    Except JsonErrorCode (GraphAsset nM nC) :=
  match lowerJsonGraphToBuilder ctxId clex extGraphs jg mIds cIds with
  | .error e => .error e
  | .ok (_, asset) => .ok asset

/-- Deterministically lowers a unified recursive `JsonGraph` (`ogmr-graph/1.0.0`) against a
    `LexiconImportAsset` (e.g., returned by `lowerJsonLexiconAsset` or
    `LexiconImportAsset.ofBuilt`), forwarding `target.contextId`, `target.clex`, `target.mIds`,
    and `target.cIds` directly so sparse Context-global Measure/Concept IDs are preserved
    end-to-end without falling back to dense `i.val + 1` defaults. -/
def lowerJsonGraphForAsset
    (target : LexiconImportAsset)
    (extGraphs : List (String × NamedCompiledGraph))
    (jg : JsonGraph) :
    Except JsonErrorCode (GraphAsset target.nM target.nC) :=
  lowerJsonGraph target.clex extGraphs jg target.contextId target.mIds target.cIds

/-! ## 2B. Pure Atomic Builder JSON Replacement & Failure Rollback Transitions -/

/-- Pure atomic-replace staging combinator: computes candidate replacement state `next` and
    validation witness `R` outside `cur`, committing `next` strictly on `.ok (next, witness)`
    and identically preserving `cur` on any `.error e`. -/
def atomicLoadStage {S R : Type} (load : Except JsonErrorCode (S × R)) (cur : S) :
    Except JsonErrorCode R × S :=
  match load with
  | .ok (next, witness) => (.ok witness, next)
  | .error e            => (.error e, cur)

/-- Atomic-replace `LexiconBuilder.LoadJson` staging transition: merges pre-compiled
    `LexiconImportAsset` `imports` via identity-sensitive `lexiconBuilderImport` (preserving
    exact original Context-global IDs for all imported measures and concepts), allocates fresh
    monotonic Context IDs exclusively for newly declared symbols in `j`, and validates full
    lexicon compilation via `lexiconBuilderBuild` before replacing `(alloc, cur)`; on any error
    both `alloc` and `cur` are identically preserved. -/
def lexiconBuilderLoadJsonStage (alloc : ContextIdAlloc) (cur : LexiconBuilderState)
    (j : JsonLexicon) (imports : List LexiconImportAsset := []) :
    Except JsonErrorCode Unit × (ContextIdAlloc × LexiconBuilderState) :=
  atomicLoadStage
    (match prepareStagedLexicon alloc cur.contextId j imports with
     | .error e => .error e
     | .ok (alloc', bCand) =>
       match lexiconBuilderBuild bCand with
       | .ok _ => .ok ((alloc', bCand), ())
       | .error _ => .error .validationFailed)
    (alloc, cur)

/-- Atomic-replace `GraphBuilder.LoadJson` staging transition: lowers and validates recursive
    `jg` (against `cur.clex` and optional external graphs `extGraphs`) via `lowerJsonGraphToBuilder`
    before replacing `cur`; on any error `cur` is identically preserved. -/
def graphBuilderLoadJsonStage {nM nC : Nat} (cur : GraphBuilderState nM nC)
    (extGraphs : List (String × NamedCompiledGraph))
    (jg : JsonGraph)
    (mIds : Fin nM → Nat := fun i => i.val + 1)
    (cIds : Fin nC → Nat := fun j => j.val + 1) :
    Except JsonErrorCode Unit × GraphBuilderState nM nC :=
  atomicLoadStage
    (match lowerJsonGraphToBuilder cur.contextId cur.clex extGraphs jg mIds cIds with
     | .error e => .error e
     | .ok (gb, _) => .ok (gb, ()))
    cur

/-! ## 3. Exact Canonical Exporters -/

/-- Exact canonical flat JSON exporter for any `FlowGraph`, emitting `subgraphs := []`,
    `instances := []`, `nodes` in exact `1..nV` order with resolved measure/concept names and
    explicit positional parameters, and `channels` with `.localNode (.index ...)` endpoints and
    `Option Rat` bandwidth (`none` for $+\infty$). -/
def exportJsonFlowGraph {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) : JsonGraph :=
  .mk
    (subgraphs := [])
    (nodes := (List.finRange nV).map fun v =>
      let nd := g.nodes v
      { name := none
      , measure := some (clex.lexicon.measureNames nd.measure)
      , concept := nd.conceptId.map (fun c => (clex.lexicon.concepts c).name)
      , threshold := nd.threshold, leak := nd.leak, params := some (.positional nd.params) })
    (instances := [])
    (channels := g.edges.map fun e =>
      { fromEnd := .localNode (.index (e.fromNode.val + 1))
      , toEnd   := .localNode (.index (e.toNode.val + 1))
      , exit := e.exit, weight := e.weight
      , bandwidth := match e.bandwidth with | .infinite => none | .finite b => some b })

/-- Exact canonical flat JSON exporter for any unified `GraphAsset` (omitting synthetic
    `lexicon` metadata, flat `nodes` + `channels`, lossless authored weights). -/
def exportJsonGraph {nM nC : Nat} (asset : GraphAsset nM nC) : JsonGraph :=
  exportJsonFlowGraph asset.clex asset.authored

/-! ## 4. Soundness & Exact Round-Trip Completeness Theorems -/

private theorem mapExcept_map {α β γ ε : Type} (f : β → Except ε γ) (g : α → β) :
    ∀ (xs : List α), mapExcept f (xs.map g) = mapExcept (fun x => f (g x)) xs
  | [] => rfl
  | _ :: xs => by simp only [List.map_cons, mapExcept, mapExcept_map f g xs]

private theorem mapExcept_eq_ok_map {α β ε : Type} (f : α → Except ε β) (g : α → β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = .ok (g x)) → mapExcept f xs = .ok (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [mapExcept, h x (List.Mem.head _),
               mapExcept_eq_ok_map f g xs (fun y hy => h y (List.Mem.tail _ hy)), List.map_cons]

private theorem list_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ {l1 l2 : List α}, l1.map f = l2.map f → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, h => by simp only [List.map_cons, List.cons.injEq] at h; rw [hf h.1, list_map_inj hf h.2]

private theorem fin_cast_val {m n : Nat} (h : m = n) (i : Fin m) : (h ▸ i : Fin n).val = i.val := by
  subst h; rfl

private theorem any_isEmpty_false {n : Nat} (f : Fin n → String) (hne : ∀ i, f i ≠ "") :
    ((List.finRange n).map f).any String.isEmpty = false := by
  cases h : ((List.finRange n).map f).any String.isEmpty with
  | false => rfl
  | true =>
    rcases List.any_eq_true.mp h with ⟨_, hs, hemp⟩
    rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
    exact False.elim (hne i (String.isEmpty_iff.mp hemp))

private theorem findFinBy_eq_self {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Fin xs.length),
      findFinBy (fun x => decide (x = xs[i.val])) xs = some i
  | [], _, i => False.elim (Nat.not_lt_zero _ i.isLt)
  | _ :: _, _, ⟨0, _⟩ => by simp [findFinBy]
  | x :: xs, hnd, ⟨k + 1, hk⟩ => by
    rw [List.nodup_cons] at hnd
    have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
    have hne : x ≠ xs[k]'hk' := fun h => hnd.1 (h ▸ List.getElem_mem hk')
    simp only [findFinBy, List.getElem_cons_succ, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
    rw [findFinBy_eq_self xs hnd.2 ⟨k, hk'⟩]; rfl

private theorem finRange_find?_inj {n : Nat} {f : Fin n → String} (hf : Function.Injective f) (a : Fin n) :
    (List.finRange n).find? (fun x => decide (f x = f a)) = some a := by
  have go : ∀ (l : List (Fin n)), a ∈ l → l.find? (fun x => decide (f x = f a)) = some a := by
    intro l; induction l with
    | nil => intro ha; cases ha
    | cons x xs ih =>
      intro ha; simp only [List.find?]
      cases hpx : decide (f x = f a) with
      | true => rw [hf (of_decide_eq_true hpx)]
      | false =>
        have hne : x ≠ a := fun h => by subst h; simp at hpx
        exact ih (by cases ha with | head => exact False.elim (hne rfl) | tail _ h => exact h)
  exact go (List.finRange n) (List.mem_finRange a)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.Pairwise.nil
  | _ :: _, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨_, hy, hxy⟩ => hnd.1 (hf hxy ▸ hy), nodup_map_inj hf hnd.2⟩

private theorem eraseDups_length_eq_of_nodup {α : Type} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) : xs.eraseDups.length = xs.length := by
  have loop : ∀ (as bs : List α), as.Nodup → (∀ a ∈ as, a ∉ bs) →
      List.eraseDupsBy.loop (· == ·) as bs = bs.reverse ++ as := by
    intro as; induction as with
    | nil => intro _ _ _; simp [List.eraseDupsBy.loop]
    | cons a as ih =>
      intro bs hnd hdisj; rw [List.nodup_cons] at hnd
      have hnot : bs.any (fun b => a == b) = false := by
        cases h : bs.any (fun b => a == b) with
        | false => rfl
        | true =>
          rcases List.any_eq_true.mp h with ⟨b, hb, hab⟩
          exact False.elim (hdisj a (List.Mem.head _) ((eq_of_beq hab) ▸ hb))
      simp only [List.eraseDupsBy.loop, hnot]
      rw [ih (a :: bs) hnd.2 (fun x hx hm => by cases hm with | head => exact hnd.1 hx | tail _ h => exact hdisj x (List.Mem.tail _ hx) h)]
      simp [List.reverse_cons, List.append_assoc]
  have h : xs.eraseDups = xs := by
    simpa [List.eraseDups, List.eraseDupsBy] using loop xs [] hnd (fun _ _ hm => by cases hm)
  rw [h]

private theorem lexicon_cast_roundtrip {nM' nM nC' nC : Nat}
    (hM : nM' = nM) (hC : nC' = nC) (l' : Lexicon nM' nC') (clex : CompiledLexicon nM nC)
    (hm : ∀ i : Fin nM, l'.measureNames (hM.symm ▸ i) = clex.lexicon.measureNames i)
    (hc : ∀ j : Fin nC,
      (l'.concepts (hC.symm ▸ j)).name = (clex.lexicon.concepts j).name ∧
      (l'.concepts (hC.symm ▸ j)).allowedMeasures.map Fin.val = (clex.lexicon.concepts j).allowedMeasures.map Fin.val ∧
      (l'.concepts (hC.symm ▸ j)).params = (clex.lexicon.concepts j).params)
    (he : l'.converts.map (fun e => (e.u.val, e.v.val, e.rate, e.loss)) =
          clex.lexicon.converts.map (fun e => (e.u.val, e.v.val, e.rate, e.loss))) :
    ∃ (clex' : CompiledLexicon nM' nC') (clexOut : CompiledLexicon nM nC),
      compileLexicon l' = some clex' ∧
      (⟨nM', nC', clex'⟩ : Σ a b, CompiledLexicon a b) = ⟨nM, nC, clexOut⟩ ∧
      clexOut.lexicon.measureNames = clex.lexicon.measureNames ∧
      clexOut.lexicon.concepts = clex.lexicon.concepts ∧
      clexOut.lexicon.converts = clex.lexicon.converts ∧
      clexOut.routes = clex.routes := by
  subst hM; subst hC
  have hConvs : l'.converts = clex.lexicon.converts :=
    list_map_inj (fun e1 e2 h => by
      cases e1; cases e2; simp only [Prod.mk.injEq] at h; rcases h with ⟨hu, hv, hr, hl⟩
      rw [Fin.ext hu, Fin.ext hv, hr, hl]) he
  have hConcepts : l'.concepts = clex.lexicon.concepts := by
    funext j; rcases hc j with ⟨hn, ha, hp⟩
    have haEq := list_map_inj (fun _ _ h => Fin.ext h) ha
    cases h1 : l'.concepts j; cases h2 : clex.lexicon.concepts j
    rw [h1, h2] at hn haEq hp; dsimp only at hn haEq hp; rw [hn, haEq, hp]
  have hlEq : l' = clex.lexicon := by
    cases l'; cases hlex : clex.lexicon; rw [hlex] at hm hConcepts hConvs
    simp only [Lexicon.mk.injEq]; exact ⟨funext hm, hConvs, hConcepts⟩
  let clexOut := compileLexiconChecked clex.lexicon clex.valid
  refine ⟨clexOut, clexOut, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · rw [hlEq]; unfold compileLexicon; simp only [clex.valid, ↓reduceDIte]; rfl
  · rw [CompiledLexicon.routes_eq, CompiledLexicon.routes_eq]; rfl

private theorem list_map_find?_eq_some {α β : Type} (g : α → β) (p : β → Bool) (xs : List α) (a : α)
    (h : xs.find? (fun x => p (g x)) = some a) :
    (xs.map g).find? p = some (g a) := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [List.find?] at h
    simp only [List.map_cons, List.find?]
    cases hp : p (g x) with
    | true => simp [hp] at h; subst h; rfl
    | false => simp [hp] at h; exact ih h

private theorem findFinIdx_eq_self {α β : Type} [DecidableEq β] (key : α → β) :
    ∀ (xs : List α), (xs.map key).Nodup → ∀ (i : Fin xs.length),
      findFinIdx (fun x => decide (key x = key xs[i.val])) xs = some i
  | [], _, i => False.elim (Nat.not_lt_zero _ i.isLt)
  | _ :: _, _, ⟨0, _⟩ => by simp [findFinIdx]
  | x :: xs, hnd, ⟨k + 1, hk⟩ => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
    have hne : key x ≠ key (xs[k]'hk') := fun h => hnd.1 ⟨xs[k]'hk', List.getElem_mem hk', h.symm⟩
    simp only [findFinIdx, List.getElem_cons_succ, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
    rw [findFinIdx_eq_self key xs hnd.2 ⟨k, hk'⟩]; rfl

private theorem insertById_of_le {α : Type} (idOf : α → Nat) (x : α) :
    ∀ (ys : List α), (∀ y ∈ ys, idOf x ≤ idOf y) → insertById idOf x ys = x :: ys
  | [], _ => rfl
  | y :: ys, h => by
    have hxy : idOf x ≤ idOf y := h y (List.Mem.head _)
    simp [insertById, hxy]

private theorem sortById_of_sorted {α : Type} (idOf : α → Nat) :
    ∀ (xs : List α), xs.Pairwise (fun a b => idOf a ≤ idOf b) → sortById idOf xs = xs
  | [], _ => rfl
  | x :: xs, hp => by
    rw [List.pairwise_cons] at hp
    simp only [sortById, sortById_of_sorted idOf xs hp.2]
    exact insertById_of_le idOf x xs hp.1

private theorem pairwise_map_finRange_le {α : Type} (n base : Nat) (f : Fin n → α) (idOf : α → Nat)
    (hid : ∀ i : Fin n, idOf (f i) = base + i.val) :
    ((List.finRange n).map f).Pairwise (fun a b => idOf a ≤ idOf b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_map, List.getElem_finRange]
  rw [hid, hid]
  simp only [Fin.val_cast]
  omega

private theorem nodup_map_finRange_base {α : Type} (n base : Nat) (f : Fin n → α) (idOf : α → Nat)
    (hid : ∀ i : Fin n, idOf (f i) = base + i.val) :
    (((List.finRange n).map f).map idOf).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_map, List.getElem_finRange]
  rw [hid, hid]
  simp only [Fin.val_cast]
  omega

private theorem resolveRawMeasureIds_map_eq {nM : Nat} (lookupM : Nat → Option (Fin nM))
    {α : Type} (f : α → Nat) (g : α → Fin nM)
    (h : ∀ x, lookupM (f x) = some (g x)) :
    ∀ xs : List α, resolveRawMeasureIds lookupM (xs.map f) = some (xs.map g)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, resolveRawMeasureIds, h x, resolveRawMeasureIds_map_eq lookupM f g h xs]

private theorem resolveRawConvs_map_eq {nM : Nat} (lookupM : Nat → Option (Fin nM))
    {α : Type} (f : α → RawConvDef) (g : α → ConvEdge nM Rat)
    (h : ∀ x, lookupM (f x).fromId = some (g x).u ∧ lookupM (f x).toId = some (g x).v ∧
              (f x).rate = (g x).rate ∧ (f x).loss = (g x).loss) :
    ∀ xs : List α, resolveRawConvs lookupM (xs.map f) = some (xs.map g)
  | [] => rfl
  | x :: xs => by
    rcases h x with ⟨hu, hv, hr, hl⟩
    simp only [List.map_cons, resolveRawConvs, hu, hv, hr, hl, resolveRawConvs_map_eq lookupM f g h xs]

private theorem resolveRawConcepts_map_eq {nM : Nat} (lookupM : Nat → Option (Fin nM))
    {α : Type} (f : α → RawConceptDef) (g : α → ConceptDef nM)
    (h : ∀ x, (f x).name = (g x).name ∧
              resolveRawMeasureIds lookupM (f x).allowedMeasures = some (g x).allowedMeasures ∧
              (f x).params = (g x).params) :
    ∀ xs : List α, resolveRawConcepts lookupM (xs.map f) = some (xs.map g)
  | [] => rfl
  | x :: xs => by
    rcases h x with ⟨hn, ha, hp⟩
    simp only [List.map_cons, resolveRawConcepts, hn, ha, hp, resolveRawConcepts_map_eq lookupM f g h xs]

/-- Exporting any compiled `Lexicon` with `DumpJson` and loading it back with `LoadJson` always
succeeds as an exact round-trip, preserving all measure and concept names, `allowedMeasures`
whitelists, parameter bounds (with optional non-empty names), conversion edges, and optimal
conversion routes. -/
@[ogmr_prop iface_json_codec 20 "Lexicon JSON Exact Round-Trip"]
theorem lexicon_json_roundtrip_complete {nM nC : Nat} (clex : CompiledLexicon nM nC) :
    ∃ clex' : CompiledLexicon nM nC,
      lowerJsonLexicon (exportJsonLexicon clex) = .ok ⟨nM, nC, clex'⟩ ∧
      clex'.lexicon.measureNames = clex.lexicon.measureNames ∧
      clex'.lexicon.concepts = clex.lexicon.concepts ∧
      clex'.lexicon.converts = clex.lexicon.converts ∧
      clex'.routes = clex.routes := by
  let j := exportJsonLexicon clex
  have hv := clex.valid; unfold validateLexicon at hv; simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨hmDist, hcDist⟩, _⟩, hconceptsOk⟩
  rcases validateLexicon_sound clex.lexicon clex.valid with ⟨hmNe, hmInj, hcNe, _, _, hAllowedNd, _, _, hValidE, _⟩
  have hmLen : j.measures.length = nM := by simp [j, exportJsonLexicon]
  have hcLen : j.concepts.length = nC := by simp [j, exportJsonLexicon]
  have hcNamesEq : j.concepts.map (·.name) = (List.finRange nC).map (fun c => (clex.lexicon.concepts c).name) := by
    simp [j, exportJsonLexicon, List.map_map, Function.comp]
  let castM (m : Fin nM) : Fin j.measures.length := ⟨m.val, by rw [hmLen]; exact m.isLt⟩
  let newMeasures : List RawMeasureDef :=
    (List.finRange j.measures.length).map fun i => { id := 1 + i.val, name := j.measures[i.val] }
  have hNewMLen : newMeasures.length = j.measures.length := by simp [newMeasures]
  have hNewMLenN : newMeasures.length = nM := hNewMLen.trans hmLen
  let castNM (m : Fin nM) : Fin newMeasures.length := ⟨m.val, by rw [hNewMLenN]; exact m.isLt⟩
  have hNewMSorted : sortById (fun x : RawMeasureDef => x.id) newMeasures = newMeasures :=
    sortById_of_sorted RawMeasureDef.id newMeasures (pairwise_map_finRange_le _ 1 _ RawMeasureDef.id (fun _ => rfl))
  have hNewMNodup : (newMeasures.map (fun x : RawMeasureDef => x.id)).Nodup :=
    nodup_map_finRange_base _ 1 _ RawMeasureDef.id (fun _ => rfl)
  have hJMName : ∀ (i : Fin j.measures.length),
      j.measures[i.val] = clex.lexicon.measureNames ⟨i.val, by rw [← hmLen]; exact i.isLt⟩ := fun i => by
    simp [j, exportJsonLexicon]
  have hJMInj : Function.Injective (fun i : Fin j.measures.length => j.measures[i.val]) := by
    intro a b hab
    dsimp only at hab
    rw [hJMName a, hJMName b] at hab
    have hfin := hmInj hab
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hResMId : ∀ m : Fin nM, resolveMeasureId newMeasures (clex.lexicon.measureNames m) = .ok (1 + m.val) := by
    intro m
    unfold resolveMeasureId
    have hfind0 := finRange_find?_inj hJMInj (castM m)
    have hnameEq : j.measures[(castM m).val] = clex.lexicon.measureNames m := by
      simp [castM, j, exportJsonLexicon]
    rw [hnameEq] at hfind0
    have hfind := list_map_find?_eq_some
      (fun i : Fin j.measures.length => ({ id := 1 + i.val, name := j.measures[i.val] } : RawMeasureDef))
      (fun x => decide (x.name = clex.lexicon.measureNames m))
      (List.finRange j.measures.length) (castM m) hfind0
    change (match newMeasures.find? (fun x => decide (x.name = clex.lexicon.measureNames m)) with
            | some x => Except.ok x.id | none => Except.error JsonErrorCode.unresolvedRef) = _
    rw [hfind]
  let rawConvs : List RawConvDef :=
    clex.lexicon.converts.map fun e => { fromId := 1 + e.u.val, toId := 1 + e.v.val, rate := e.rate, loss := e.loss }
  have hRawConvOk : mapExcept (lowerJsonConversionToRaw newMeasures) j.conversions = .ok rawConvs := by
    change mapExcept (lowerJsonConversionToRaw newMeasures) (clex.lexicon.converts.map _) = .ok rawConvs
    rw [mapExcept_map]; apply mapExcept_eq_ok_map; intro e he
    have hvp : validConvEdgeParams e.rate e.loss = true := (validConvEdgeParams_iff e).mpr (hValidE e he)
    simp only [lowerJsonConversionToRaw, hResMId e.u, hResMId e.v, hvp, ↓reduceIte]
  let rawConcepts : List RawConceptDef :=
    (List.finRange j.concepts.length).map fun k =>
      let cd := clex.lexicon.concepts ⟨k.val, by rw [← hcLen]; exact k.isLt⟩
      { id := 1 + k.val, name := cd.name, allowedMeasures := cd.allowedMeasures.map (fun m => 1 + m.val), params := cd.params }
  have hRawConceptsSorted : sortById (fun x : RawConceptDef => x.id) rawConcepts = rawConcepts :=
    sortById_of_sorted RawConceptDef.id rawConcepts (pairwise_map_finRange_le _ 1 _ RawConceptDef.id (fun _ => rfl))
  have hRawConceptsNodup : (rawConcepts.map (fun x : RawConceptDef => x.id)).Nodup :=
    nodup_map_finRange_base _ 1 _ RawConceptDef.id (fun _ => rfl)
  have hRawConceptOk : mapExcept (fun k : Fin j.concepts.length =>
      lowerJsonConceptToRaw newMeasures (1 + k.val) j.concepts[k.val])
      (List.finRange j.concepts.length) = .ok rawConcepts := by
    apply mapExcept_eq_ok_map; intro k _
    let c : Fin nC := ⟨k.val, by rw [← hcLen]; exact k.isLt⟩
    have hgetJC : j.concepts[k.val] =
        let cd := clex.lexicon.concepts c
        { name := cd.name
        , allowedMeasures := cd.allowedMeasures.map clex.lexicon.measureNames
        , params := cd.params.map fun p => { name := p.name, lo := p.lo, hi := p.hi } } := by
      simp [j, exportJsonLexicon, c]
    rw [hgetJC]
    dsimp only [lowerJsonConceptToRaw]
    have hne : (clex.lexicon.concepts c).name.isEmpty = false := by
      cases h : (clex.lexicon.concepts c).name.isEmpty with
      | false => rfl | true => exact False.elim (hcNe c (String.isEmpty_iff.mp h))
    have hAllowMap : mapExcept (resolveMeasureId newMeasures)
        ((clex.lexicon.concepts c).allowedMeasures.map clex.lexicon.measureNames) =
        .ok ((clex.lexicon.concepts c).allowedMeasures.map (fun m => 1 + m.val)) := by
      rw [mapExcept_map]; exact mapExcept_eq_ok_map _ (fun m => 1 + m.val) _ (fun m _ => hResMId m)
    have hInjId : Function.Injective (fun m : Fin nM => 1 + m.val) :=
      fun _ _ h => Fin.ext (by dsimp only at h; omega)
    have hAllowLen := eraseDups_length_eq_of_nodup (nodup_map_inj hInjId (hAllowedNd c))
    have hPsEq : ((clex.lexicon.concepts c).params.map fun p =>
        ({ name := p.name, lo := p.lo, hi := p.hi } : JsonParamRange)).map
        (fun p => ({ name := p.name, lo := p.lo, hi := p.hi } : ParamRange)) = (clex.lexicon.concepts c).params := by
      rw [List.map_map]
      induction (clex.lexicon.concepts c).params with
      | nil => rfl | cons p _ ih => cases p; simp only [List.map_cons, Function.comp, ih]
    have hcdValid := List.all_eq_true.mp hconceptsOk c (List.mem_finRange c)
    unfold ConceptDef.valid at hcdValid; simp only [Bool.and_eq_true] at hcdValid
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hAllowMap, hAllowLen, bne_self_eq_false,
               hPsEq, hcdValid.1.2, hcdValid.2, Bool.not_true]
    rfl
  let lookupM (mid : Nat) : Option (Fin newMeasures.length) :=
    findFinIdx (fun m => decide (m.id = mid)) newMeasures
  have hLookupM : ∀ m : Fin nM, lookupM (1 + m.val) = some (castNM m) := by
    intro m
    have hf := findFinIdx_eq_self (·.id) newMeasures hNewMNodup (castNM m)
    have hidEq : newMeasures[(castNM m).val].id = 1 + m.val := by
      simp [newMeasures, castNM]
    rw [hidEq] at hf
    exact hf
  let convs : List (ConvEdge newMeasures.length Rat) :=
    clex.lexicon.converts.map fun e => { u := castNM e.u, v := castNM e.v, rate := e.rate, loss := e.loss }
  have hResConvs : resolveRawConvs lookupM rawConvs = some convs :=
    resolveRawConvs_map_eq lookupM _ _ (fun e => ⟨hLookupM e.u, hLookupM e.v, rfl, rfl⟩) clex.lexicon.converts
  let cDefs : List (ConceptDef newMeasures.length) :=
    (List.finRange j.concepts.length).map fun k =>
      let cd := clex.lexicon.concepts ⟨k.val, by rw [← hcLen]; exact k.isLt⟩
      { name := cd.name, allowedMeasures := cd.allowedMeasures.map castNM, params := cd.params }
  have hResConcepts : resolveRawConcepts lookupM rawConcepts = some cDefs :=
    resolveRawConcepts_map_eq lookupM _ _
      (fun k => ⟨rfl, resolveRawMeasureIds_map_eq lookupM (fun m => 1 + m.val) castNM hLookupM _, rfl⟩)
      (List.finRange j.concepts.length)
  have hRawCLen : rawConcepts.length = nC := by simp [rawConcepts, hcLen]
  let lex' : Lexicon newMeasures.length rawConcepts.length :=
    { measureNames := fun i => newMeasures[i.val].name
    , converts     := convs
    , concepts     := fun k => cDefs[k.val]'(by
        have hk := k.isLt
        simp only [cDefs, rawConcepts, List.length_map, List.length_finRange] at hk ⊢
        exact hk) }
  rcases lexicon_cast_roundtrip hNewMLenN hRawCLen lex' clex
    (fun i => by
      have hi' := fin_cast_val hNewMLenN.symm i
      simp only [lex', newMeasures, j, exportJsonLexicon, List.getElem_map, List.getElem_finRange]
      exact congrArg clex.lexicon.measureNames (Fin.ext (by simp only [Fin.val_cast]; exact hi')))
    (fun k => by
      have hk' := fin_cast_val hRawCLen.symm k
      simp only [lex', cDefs, hk', List.getElem_map, List.getElem_finRange]
      refine ⟨rfl, ?_, rfl⟩
      rw [List.map_map]; rfl)
    (by simp only [lex', convs, List.map_map]; rfl)
    with ⟨clexRaw, clexOut, hComp, hSig, hmOut, hcOut, heOut, hrOut⟩
  refine ⟨clexOut, ?_, hmOut, hcOut, heOut, hrOut⟩
  have hmNoEmpty : j.measures.any String.isEmpty = false := any_isEmpty_false _ hmNe
  have hcNoEmpty : (j.concepts.map (·.name)).any String.isEmpty = false := by
    rw [hcNamesEq]; exact any_isEmpty_false _ hcNe
  have hmDist' : allNonEmptyDistinct j.measures = true := hmDist
  have hcDist' : allNonEmptyDistinct (j.concepts.map (·.name)) = true := by
    rw [hcNamesEq]; exact hcDist
  have hImpM : j.measures.any (fun m => ([] : List RawMeasureDef).any (fun im => decide (im.name = m))) = false :=
    List.any_eq_false.mpr (fun _ _ => by simp)
  have hImpC : j.concepts.any (fun c => ([] : List RawConceptDef).any (fun ic => decide (ic.name = c.name))) = false :=
    List.any_eq_false.mpr (fun _ _ => by simp)
  let bCand : LexiconBuilderState :=
    { contextId := 0, measures := newMeasures, concepts := rawConcepts, converts := rawConvs }
  have hPrep : prepareStagedLexicon { contextId := 0, nextMeasureId := 1, nextConceptId := 1 } 0 j [] =
      .ok ({ contextId := 0, nextMeasureId := 1 + j.measures.length, nextConceptId := 1 + j.concepts.length }, bCand) := by
    unfold prepareStagedLexicon
    dsimp only [mergeImportedLexiconsAux, lexiconBuilderCreate]
    rw [hmNoEmpty, hcNoEmpty, hmDist', hcDist', hImpM, hImpC]
    simp only [ne_eq, not_true_eq_false, Nat.one_ne_zero, List.any_nil, Bool.or_self,
               Bool.false_eq_true, ↓reduceIte, Bool.not_true, List.nil_append]
    rw [hRawConvOk, hRawConceptOk]
    rfl
  have hCompile : compileStagedLexicon bCand =
      .ok { nM := newMeasures.length, nC := rawConcepts.length, clex := clexRaw
          , mIds := fun i => newMeasures[i.val].id
          , cIds := fun j => rawConcepts[j.val].id } := by
    unfold compileStagedLexicon
    dsimp only [bCand]
    rw [hNewMSorted, hRawConceptsSorted]
    unfold compileStagedLexiconSorted
    dsimp only
    have hNdFalse : (!(decide (newMeasures.map (·.id)).Nodup) ||
                     !(decide (rawConcepts.map (·.id)).Nodup)) = false := by
      simp [hNewMNodup, hRawConceptsNodup]
    simp only [hNdFalse, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i cList eList hrc hre
      have hrcEq : cList = cDefs := by
        have h1 : resolveRawConcepts lookupM rawConcepts = some cList := hrc
        rw [hResConcepts] at h1; exact Option.some.inj h1.symm
      have hreEq : eList = convs := by
        have h1 : resolveRawConvs lookupM rawConvs = some eList := hre
        rw [hResConvs] at h1; exact Option.some.inj h1.symm
      subst hrcEq; subst hreEq
      have hComp' : compileLexicon
          ({ measureNames := fun i => newMeasures[i.val].name
           , converts := convs
           , concepts := fun k => cDefs[k.val]'(by rw [resolveRawConcepts_length _ _ _ hrc]; exact k.isLt) } :
           Lexicon newMeasures.length rawConcepts.length) = some clexRaw := hComp
      rw [hComp']
    · rename_i hfail
      exact False.elim (hfail cDefs convs hResConcepts hResConvs)
  change lowerJsonLexicon j [] 0 = .ok ⟨nM, nC, clexOut⟩
  unfold lowerJsonLexicon lowerJsonLexiconAsset
  dsimp only [List.foldl_nil]
  rw [hPrep]
  dsimp only
  rw [hCompile]
  dsimp only [LexiconImportAsset.ofBuilt, Except.map]
  rw [hSig]

private theorem lowerJsonChannel_ok_bounds {nM nC : Nat}
    (localNodes : List JsonNode)
    (instances : List JsonGraphInstance)
    (resolvedInsts : List NamedCompiledGraph)
    (instRecords : List GraphInstanceRecord)
    (stagedNodes : List (StagedNode nM nC))
    (hInstLen : resolvedInsts.length = instances.length)
    (hRecLen : instRecords.length = instances.length)
    (jc : JsonChannel) (sc : StagedChannel)
    (hok : lowerJsonChannel localNodes instances resolvedInsts instRecords stagedNodes hInstLen hRecLen jc = .ok sc) :
    1 ≤ sc.desc.fromNodeId ∧ sc.desc.fromNodeId ≤ stagedNodes.length ∧
    1 ≤ sc.desc.toNodeId ∧ sc.desc.toNodeId ≤ stagedNodes.length ∧
    validInternalBandwidth sc.desc.bandwidth = true ∧
    sc.instanceId = 0 := by
  unfold lowerJsonChannel at hok
  cases h1 : resolveJsonEndpoint localNodes instances resolvedInsts instRecords hInstLen hRecLen jc.fromEnd with
  | error _ => simp [h1] at hok
  | ok uId =>
    cases h2 : resolveJsonEndpoint localNodes instances resolvedInsts instRecords hInstLen hRecLen jc.toEnd with
    | error _ => simp [h1, h2] at hok
    | ok vId =>
      simp only [h1, h2] at hok
      let bw : Bandwidth Rat := match jc.bandwidth with | none => .infinite | some b => .finite b
      change (if (!validChannelWeight jc.weight || !validAuthoringBandwidth bw) = true
              then Except.error JsonErrorCode.valueOutOfRange
              else if hu : 1 ≤ uId ∧ uId ≤ stagedNodes.length ∧ 1 ≤ vId ∧ vId ≤ stagedNodes.length then
                if !validChannelExit stagedNodes[uId - 1].def_.conceptId.isSome jc.exit then
                  Except.error JsonErrorCode.validationFailed
                else
                  Except.ok { desc := { fromNodeId := uId, exitKind := jc.exit, toNodeId := vId
                                      , weight := jc.weight, bandwidth := normalizeAuthoringBandwidth bw }
                            , instanceId := 0 }
              else Except.error JsonErrorCode.unresolvedRef) = Except.ok sc at hok
      cases hbad : (!validChannelWeight jc.weight || !validAuthoringBandwidth bw) with
      | true => simp [hbad] at hok
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
        split at hok
        · rename_i hu
          split at hok
          · cases hok
          · injection hok with hsc; subst hsc
            have hbw : validAuthoringBandwidth bw = true := by
              cases hvb : validAuthoringBandwidth bw with
              | true => rfl
              | false => simp [hvb] at hbad
            exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, normalizeAuthoringBandwidth_valid bw hbw, rfl⟩
        · cases hok

private theorem graphBuilderAddInstance_append_shape {nM1 nC1 nM2 nC2 : Nat}
    (gb gb' : GraphBuilderState nM2 nC2) (child : GraphAsset nM1 nC1)
    (embedM : Fin nM1 → Option (Fin nM2)) (embedC : Fin nC1 → Option (Fin nC2)) (instId : Nat)
    (hok : graphBuilderAddInstance gb child embedM embedC = .ok (gb', instId)) :
    (∃ newNodes, gb'.nodes = gb.nodes ++ newNodes ∧ newNodes.length = child.nV) ∧
    gb'.instances = gb.instances ++ [{ id := gb.instances.length + 1
                                     , firstNodeId := gb.nodes.length + 1
                                     , nodeCount := child.nV
                                     , graph := child.toAny }] := by
  unfold graphBuilderAddInstance at hok
  split at hok
  · cases hok
  · dsimp only at hok
    split at hok
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, _⟩
      exact ⟨⟨_, rfl, by simp⟩, rfl⟩
    · cases hok

private theorem stageResolvedInstances_prefix {nM nC : Nat}
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (xs : List NamedCompiledGraph) (gb gb' : GraphBuilderState nM nC)
    (hok : stageResolvedInstances mIds cIds gb xs = .ok gb') :
    (∃ tailN, gb'.nodes = gb.nodes ++ tailN) ∧
    (∃ tailI, gb'.instances = gb.instances ++ tailI) := by
  induction xs generalizing gb with
  | nil => cases hok; exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | cons ng rest ih =>
    unfold stageResolvedInstances at hok
    cases hadd : graphBuilderAddInstance gb ng.asset
        (embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds)
        (embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds) with
    | error err => rw [hadd] at hok; cases err <;> cases hok
    | ok p =>
      rcases p with ⟨gb1, instId⟩
      rw [hadd] at hok
      rcases graphBuilderAddInstance_append_shape gb gb1 ng.asset _ _ instId hadd with ⟨⟨ns1, hN1, _⟩, hI1⟩
      rcases ih gb1 hok with ⟨⟨ns2, hN2⟩, ⟨is2, hI2⟩⟩
      exact ⟨⟨ns1 ++ ns2, by rw [hN2, hN1, List.append_assoc]⟩,
             ⟨_ :: is2, by rw [hI2, hI1, List.append_assoc]; rfl⟩⟩

/-- End-to-end symbol preservation across every child instance staged by
    `stageResolvedInstances`: each child `ng` matches `gb.contextId`, receives a contiguous
    `GraphInstanceRecord` with `nodeCount = ng.asset.nV`, and every instantiated vertex preserves
    its Context-global `MeasureId`, measure name, and (when concept-bearing) Context-global
    `ConceptId` and concept name in `gb'.nodes`. -/
theorem stageResolvedInstances_symbol_preserving {nM nC : Nat}
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (xs : List NamedCompiledGraph) (gb gb' : GraphBuilderState nM nC)
    (hok : stageResolvedInstances mIds cIds gb xs = .ok gb') :
    ∀ (k : Fin xs.length),
      ∃ hkRec : gb.instances.length + k.val < gb'.instances.length,
        let ng := xs[k.val]
        let rec_ := gb'.instances[gb.instances.length + k.val]'hkRec
        ng.asset.contextId = gb.contextId ∧
        rec_.nodeCount = ng.asset.nV ∧
        ∀ (v : Fin ng.asset.nV),
          ∃ hlt : rec_.firstNodeId - 1 + v.val < gb'.nodes.length,
            let nd := ng.asset.authored.nodes v
            let nd' := (gb'.nodes[rec_.firstNodeId - 1 + v.val]'hlt).def_
            mIds nd'.measure = ng.srcMIds nd.measure ∧
            gb.clex.lexicon.measureNames nd'.measure = ng.asset.clex.lexicon.measureNames nd.measure ∧
            (nd.conceptId = none → nd'.conceptId = none) ∧
            (∀ c1, nd.conceptId = some c1 →
              ∃ c2, nd'.conceptId = some c2 ∧
                cIds c2 = ng.srcCIds c1 ∧
                (gb.clex.lexicon.concepts c2).name = (ng.asset.clex.lexicon.concepts c1).name) := by
  induction xs generalizing gb with
  | nil => intro k; exact False.elim (Nat.not_lt_zero _ k.isLt)
  | cons ng rest ih =>
    unfold stageResolvedInstances at hok
    cases hadd : graphBuilderAddInstance gb ng.asset
        (embedMeasureById ng.asset.clex ng.srcMIds gb.clex mIds)
        (embedConceptById ng.asset.clex ng.srcCIds gb.clex cIds) with
    | error err => rw [hadd] at hok; cases err <;> cases hok
    | ok p =>
      rcases p with ⟨gb1, instId⟩
      rw [hadd] at hok
      have hsh := graphBuilderAddInstance_shape gb gb1 ng.asset _ _ instId hadd
      have hsym := graphBuilderAddInstance_embedById_symbol_preserving mIds cIds gb gb1 ng instId hadd
      rcases graphBuilderAddInstance_append_shape gb gb1 ng.asset _ _ instId hadd with ⟨⟨ns1, hN1, hNs1Len⟩, hI1⟩
      rcases stageResolvedInstances_prefix mIds cIds rest gb1 gb' hok with ⟨⟨tailN, hNTail⟩, ⟨tailI, hITail⟩⟩
      intro k
      cases k with
      | mk kv hkv =>
        cases kv with
        | zero =>
          have hkRec : gb.instances.length + 0 < gb'.instances.length := by
            rw [hITail, hI1]; simp
          refine ⟨hkRec, ?_⟩
          let expectedRec : GraphInstanceRecord :=
            { id := gb.instances.length + 1
            , firstNodeId := gb.nodes.length + 1
            , nodeCount := ng.asset.nV
            , graph := ng.asset.toAny }
          have hRecEq : gb'.instances[gb.instances.length + 0]'hkRec = expectedRec := by
            have hi1Lt : gb.instances.length < gb1.instances.length := by rw [hI1]; simp
            have h1a : gb'.instances[gb.instances.length + 0]'hkRec =
                (gb1.instances ++ tailI)[gb.instances.length]'(by rw [← hITail]; simpa using hkRec) := by
              simp only [Nat.add_zero]
              exact List.getElem_of_eq hITail _
            have h1 : gb'.instances[gb.instances.length + 0]'hkRec = gb1.instances[gb.instances.length]'hi1Lt := by
              rw [h1a]; exact List.getElem_append_left hi1Lt
            have h2 : gb1.instances[gb.instances.length]'hi1Lt =
                (gb.instances ++ [expectedRec])[gb.instances.length]'(by rw [← hI1]; exact hi1Lt) :=
              List.getElem_of_eq hI1 _
            rw [h1, h2, List.getElem_append_right (Nat.le_refl _)]
            simp
          dsimp only
          rw [hRecEq]
          refine ⟨hsym.1.symm, rfl, ?_⟩
          intro v
          rcases hsym.2 v with ⟨hpos1, hvSym⟩
          have hlt : expectedRec.firstNodeId - 1 + v.val < gb'.nodes.length := by
            dsimp only [expectedRec]; rw [Nat.add_sub_cancel, hNTail]; simp; omega
          refine ⟨hlt, ?_⟩
          have hNodeEq : gb'.nodes[expectedRec.firstNodeId - 1 + v.val]'hlt = gb1.nodes[gb.nodes.length + v.val]'hpos1 := by
            have hidx : expectedRec.firstNodeId - 1 + v.val = gb.nodes.length + v.val := by
              dsimp only [expectedRec]; exact congrArg (· + v.val) (Nat.add_sub_cancel _ _)
            have ha : gb'.nodes[expectedRec.firstNodeId - 1 + v.val]'hlt =
                (gb1.nodes ++ tailN)[gb.nodes.length + v.val]'(by rw [← hNTail, ← hidx]; exact hlt) := by
              have hcongr : gb'.nodes[expectedRec.firstNodeId - 1 + v.val]'hlt =
                  gb'.nodes[gb.nodes.length + v.val]'(by rw [← hidx]; exact hlt) := by
                simp only [hidx]
              rw [hcongr]
              exact List.getElem_of_eq hNTail _
            rw [ha]
            exact List.getElem_append_left hpos1
          rw [hNodeEq]
          exact hvSym
        | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hkv
          rcases ih gb1 hok ⟨k', hk'⟩ with ⟨hkRec1, hrest⟩
          have hkRec : gb.instances.length + (k' + 1) < gb'.instances.length := by
            have := hsh.2.2.2.1; dsimp only at hkRec1; omega
          refine ⟨hkRec, ?_⟩
          have hIdxEq : gb.instances.length + (k' + 1) = gb1.instances.length + k' := by
            have := hsh.2.2.2.1; omega
          have hRecEq : gb'.instances[gb.instances.length + (k' + 1)]'hkRec =
              gb'.instances[gb1.instances.length + k']'hkRec1 := by
            congr 1
          dsimp only
          rw [hRecEq, ← hsh.1, ← hsh.2.1]
          exact hrest

private theorem graphBuilderBuild_authored_nodes_and_instances {nM nC : Nat}
    (gb : GraphBuilderState nM nC) (asset : GraphAsset nM nC)
    (hbuild : graphBuilderBuild gb = .ok asset) :
    asset.nV = gb.nodes.length ∧
    asset.instances = gb.instances ∧
    ∀ (idx : Nat) (h1 : idx < asset.nV) (h2 : idx < gb.nodes.length),
      asset.authored.nodes ⟨idx, h1⟩ = (gb.nodes[idx]'h2).def_ := by
  unfold graphBuilderBuild at hbuild
  cases hdiag : graphBuilderBuildWithDiag gb with
  | error _ => rw [hdiag] at hbuild; cases hbuild
  | ok a0 =>
    rw [hdiag] at hbuild; injection hbuild with ha; subst ha
    unfold graphBuilderBuildWithDiag at hdiag
    cases hemp : gb.nodes.isEmpty with
    | true => simp [hemp] at hdiag
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hdiag
      cases hre : resolveStagedChannels gb.nodes.length gb.edges with
      | none => simp [hre] at hdiag
      | some es =>
        simp only [hre] at hdiag
        cases hv : validateFlowGraphWithDiag gb.clex
            { nodes := fun i => gb.nodes[i.val].def_, edges := es }
            (fun i => gb.nodes[i.val].origin)
            (fun i => i.val + 1) (fun j => j.val + 1) with
        | error _ => simp [hv] at hdiag
        | ok snapped =>
          simp only [hv, Except.ok.injEq] at hdiag; subst hdiag
          exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

private theorem lowerJsonGraphAux_sound {nM nC : Nat}
    (ctxId : Nat) (clex : CompiledLexicon nM nC)
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (extGraphs : List (String × NamedCompiledGraph))
    (hextValid : ∀ p ∈ extGraphs, validateAuthoringGraph p.2.asset.clex p.2.asset.authored = true) :
    ∀ (fuel : Nat)
      (enclosingScopes : List (List String × List (String × JsonGraph)))
      (myPath : List String)
      (visiting : List (List String × String))
      (jg : JsonGraph)
      (gb : GraphBuilderState nM nC) (asset : GraphAsset nM nC),
      lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel enclosingScopes myPath visiting jg = .ok (gb, asset) →
      gb.contextId = ctxId ∧ gb.clex = clex ∧
      GraphBuilderInv gb ∧
      graphBuilderBuild gb = .ok asset ∧
      GraphAssetInv asset ∧
      asset.contextId = ctxId ∧
      asset.clex = clex ∧
      0 < asset.nV ∧
      validateAuthoringGraph clex asset.authored = true ∧
      asset.compiled = compileCoreGraphOption clex asset.authored ∧
      (asset.compiled = none ↔ asset.entryCount = 0) ∧
      (∀ cg, asset.compiled = some cg → 0 < asset.entryCount ∧ CoreGraphValid cg ∧ CoreGraphWellTyped clex cg) ∧
      (∃ resolvedInsts : List NamedCompiledGraph,
        ∃ hLen : resolvedInsts.length = asset.instances.length,
          ∀ (k : Fin asset.instances.length),
            let ng := resolvedInsts[k.val]'(by rw [hLen]; exact k.isLt)
            let rec_ := asset.instances[k.val]
            ng.asset.contextId = ctxId ∧
            rec_.nodeCount = ng.asset.nV ∧
            ∀ (v : Fin ng.asset.nV),
              ∃ hlt : rec_.firstNodeId - 1 + v.val < asset.nV,
                let nd := ng.asset.authored.nodes v
                let nd' := asset.authored.nodes ⟨rec_.firstNodeId - 1 + v.val, hlt⟩
                mIds nd'.measure = ng.srcMIds nd.measure ∧
                clex.lexicon.measureNames nd'.measure = ng.asset.clex.lexicon.measureNames nd.measure ∧
                (nd.conceptId = none → nd'.conceptId = none) ∧
                (∀ c1, nd.conceptId = some c1 →
                  ∃ c2, nd'.conceptId = some c2 ∧
                    cIds c2 = ng.srcCIds c1 ∧
                    (clex.lexicon.concepts c2).name = (ng.asset.clex.lexicon.concepts c1).name)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro enclosingScopes myPath visiting jg gb asset hok
    cases jg with
    | mk subgraphs nodes instances channels =>
      unfold lowerJsonGraphAux at hok
      dsimp only at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i localCompiled hSubs
            have hLocalCompiledValid : ∀ p ∈ localCompiled,
                validateAuthoringGraph p.2.asset.clex p.2.asset.authored = true := by
              intro p hp
              exact mapExcept_forall_ok _
                (fun pair : String × NamedCompiledGraph =>
                  validateAuthoringGraph pair.2.asset.clex pair.2.asset.authored = true)
                (fun entry pair hsub => by
                  split at hsub
                  · cases hsub
                  · cases hrec : lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel
                        ((myPath, subgraphs) :: enclosingScopes)
                        (entry.1 :: myPath) ((myPath, entry.1) :: visiting) entry.2 with
                    | error _ => simp [hrec] at hsub
                    | ok r =>
                      rcases r with ⟨gbS, aS⟩
                      simp only [hrec, Except.ok.injEq] at hsub; subst hsub
                      have hs := ih _ _ _ _ gbS aS hrec
                      rw [hs.2.2.2.2.2.2.1]
                      exact hs.2.2.2.2.2.2.2.2.1)
                subgraphs localCompiled hSubs p hp
            split at hok
            · cases hok
            · split at hok
              · cases hok
              · split at hok
                · cases hok
                · rename_i localNodeDefs _
                  split at hok
                  · cases hok
                  · split at hok
                    · cases hok
                    · split at hok
                      · cases hok
                      · rename_i resolvedInsts hr
                        have hResolvedValid : ∀ ng ∈ resolvedInsts,
                            validateAuthoringGraph ng.asset.clex ng.asset.authored = true := by
                          intro ng hng
                          exact mapExcept_forall_ok _
                            (fun x : NamedCompiledGraph =>
                              validateAuthoringGraph x.asset.clex x.asset.authored = true)
                            (fun inst x hri => by
                              split at hri
                              · cases hri
                              · cases hloc : localCompiled.find? (fun p => decide (p.1 = inst.graph)) with
                                | some pair =>
                                  simp only [hloc, Except.ok.injEq] at hri; subst hri
                                  exact hLocalCompiledValid pair (List.mem_of_find?_eq_some hloc)
                                | none =>
                                  simp only [hloc] at hri
                                  cases hlex : lookupLexicalSubgraph inst.graph enclosingScopes with
                                  | some triple =>
                                    rcases triple with ⟨key, subG, ownerScopes⟩
                                    simp only [hlex] at hri
                                    split at hri
                                    · cases hri
                                    · cases hrec : lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel ownerScopes
                                          (key.2 :: key.1) (key :: visiting) subG with
                                      | error _ => simp [hrec] at hri
                                      | ok r =>
                                        rcases r with ⟨gbS, aS⟩
                                        simp only [hrec, Except.ok.injEq] at hri; subst hri
                                        have hs := ih _ _ _ _ gbS aS hrec
                                        rw [hs.2.2.2.2.2.2.1]
                                        exact hs.2.2.2.2.2.2.2.2.1
                                  | none =>
                                    simp only [hlex] at hri
                                    cases hext : extGraphs.find? (fun p => decide (p.1 = inst.graph)) with
                                    | none => simp [hext] at hri
                                    | some pair =>
                                      simp only [hext, Except.ok.injEq] at hri; subst hri
                                      exact hextValid pair (List.mem_of_find?_eq_some hext))
                            instances resolvedInsts hr ng hng
                        let gbLoc : GraphBuilderState nM nC :=
                          { contextId := ctxId, clex := clex
                          , nodes := localNodeDefs.map fun nd => { def_ := nd, origin := {} }
                          , edges := [], instances := [] }
                        split at hok
                        · cases hok
                        · rename_i gbInst hst
                          split at hok
                          · cases hok
                          · rename_i stagedChs hChs
                            split at hok
                            · rename_i a0 hBuild
                              injection hok with hPair
                              rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
                              have hLocInv : GraphBuilderInv gbLoc := by
                                refine ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi),
                                        fun _ h => (by cases h),
                                        fun _ _ hi => False.elim (Nat.not_lt_zero _ hi),
                                        fun _ hi => False.elim (Nat.not_lt_zero _ hi),
                                        ?_,
                                        fun _ h => (by cases h)⟩
                                intro v hv
                                left
                                refine ⟨?_, fun _ h => (by cases h)⟩
                                simp only [gbLoc, List.getElem_map]
                              have hInstInv : GraphBuilderInv gbInst :=
                                stageResolvedInstances_inv mIds cIds resolvedInsts gbLoc gbInst hLocInv hResolvedValid hst
                              have hCtxClex := stageResolvedInstances_context_clex mIds cIds resolvedInsts gbLoc gbInst hst
                              have hFinalInv : GraphBuilderInv { gbInst with edges := gbInst.edges ++ stagedChs } := by
                                rcases hInstInv with ⟨hIds, hBounds, hDisj, hFwd, hBwd, hEdges⟩
                                refine ⟨hIds, hBounds, hDisj, hFwd, hBwd, ?_⟩
                                intro ch hch
                                rw [List.mem_append] at hch
                                rcases hch with hOld | hNew
                                · exact hEdges ch hOld
                                · have hbd := mapExcept_forall_ok _
                                    (fun sc : StagedChannel =>
                                      1 ≤ sc.desc.fromNodeId ∧ sc.desc.fromNodeId ≤ gbInst.nodes.length ∧
                                      1 ≤ sc.desc.toNodeId ∧ sc.desc.toNodeId ≤ gbInst.nodes.length ∧
                                      validInternalBandwidth sc.desc.bandwidth = true ∧
                                      sc.instanceId = 0)
                                    (fun jc sc hsc => lowerJsonChannel_ok_bounds nodes instances resolvedInsts
                                      gbInst.instances gbInst.nodes _ _ jc sc hsc)
                                    channels stagedChs hChs ch hNew
                                  exact ⟨hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2.1, Or.inl hbd.2.2.2.2.2⟩
                              have hBuildSound := (graphBuilderBuild_sound { gbInst with edges := gbInst.edges ++ stagedChs }).2 a0 hBuild
                              have hAssetInv := (graphBuilderBuild_inv { gbInst with edges := gbInst.edges ++ stagedChs } a0 hFinalInv hBuild).1
                              have hBuildNI := graphBuilderBuild_authored_nodes_and_instances { gbInst with edges := gbInst.edges ++ stagedChs } a0 hBuild
                              have hSymInst := stageResolvedInstances_symbol_preserving mIds cIds resolvedInsts gbLoc gbInst hst
                              have hInstLenEq : resolvedInsts.length = a0.instances.length := by
                                have h1 := stageResolvedInstances_instances_length mIds cIds resolvedInsts gbLoc gbInst hst
                                have h2 : a0.instances = gbInst.instances := hBuildNI.2.1
                                simp only [gbLoc, List.length_nil, Nat.zero_add] at h1
                                rw [h2, h1]
                              have hclexEq : gbInst.clex = clex := hCtxClex.2
                              have hctxEq : gbInst.contextId = ctxId := hCtxClex.1
                              refine ⟨hctxEq, hclexEq, hFinalInv, hBuild, hAssetInv,
                                      by rw [hBuildSound.2.2.1]; exact hctxEq,
                                      by rw [hBuildSound.2.2.2.1]; exact hclexEq,
                                      hBuildSound.1,
                                      by rw [← hclexEq]; exact hBuildSound.2.2.2.2.1,
                                      by rw [← hclexEq]; exact hBuildSound.2.2.2.2.2.1,
                                      hBuildSound.2.2.2.2.2.2.1,
                                      fun cg hcg => by rw [← hclexEq]; exact hBuildSound.2.2.2.2.2.2.2 cg hcg,
                                      ⟨resolvedInsts, hInstLenEq, ?_⟩⟩
                              intro k
                              have hkRes : k.val < resolvedInsts.length := by rw [hInstLenEq]; exact k.isLt
                              rcases hSymInst ⟨k.val, hkRes⟩ with ⟨hkRec, hCtxNG, hNC, hVerts⟩
                              have hInstEq : a0.instances = gbInst.instances := hBuildNI.2.1
                              have hRecEq : a0.instances[k.val] = gbInst.instances[gbLoc.instances.length + k.val]'hkRec := by
                                simp only [gbLoc, List.length_nil, Nat.zero_add]
                                exact List.getElem_of_eq hInstEq k.isLt
                              dsimp only
                              rw [hRecEq]
                              refine ⟨hCtxNG, hNC, ?_⟩
                              intro v
                              rcases hVerts v with ⟨hltGb, hvSym⟩
                              let nodeIdx : Nat := (gbInst.instances[gbLoc.instances.length + k.val]'hkRec).firstNodeId - 1 + v.val
                              have hltA : nodeIdx < a0.nV := by
                                rw [hBuildNI.1]; exact hltGb
                              refine ⟨hltA, ?_⟩
                              have hNodeEq : a0.authored.nodes ⟨nodeIdx, hltA⟩ = (gbInst.nodes[nodeIdx]'hltGb).def_ :=
                                hBuildNI.2.2 nodeIdx hltA hltGb
                              rw [hNodeEq]
                              exact hvSym
                            · cases hok

/-- Whenever loading an `ogmr-graph/1.0.0` payload succeeds:

1. Every external pre-compiled `Graph` asset supplied to the loader belongs to the same `Context`
   and matches its source `Lexicon` symbols consistently.
2. Every instantiated child graph (whether an inline subgraph or an external cross-Lexicon `Graph`
   asset) embeds into the parent's `Context`-global measure and concept IDs while preserving symbol
   identity on every vertex.
3. The resulting `Graph` asset is non-empty, records its acyclic child instance DAG and
   bidirectional provenance, passes authoring validation, and compiles valid, well-typed executable
   Core IR if and only if `entryCount >= 1`. -/
@[ogmr_prop iface_json_codec 40 "Graph JSON Lowering Soundness"]
theorem json_graph_lowering_sound {nM nC : Nat}
    (clex : CompiledLexicon nM nC)
    (extGraphs : List (String × NamedCompiledGraph))
    (jg : JsonGraph) (asset : GraphAsset nM nC)
    (ctxId : Nat := 0)
    (mIds : Fin nM → Nat := fun i => i.val + 1)
    (cIds : Fin nC → Nat := fun j => j.val + 1)
    (h : lowerJsonGraph clex extGraphs jg ctxId mIds cIds = .ok asset) :
    (∀ p ∈ extGraphs,
      p.2.contextId = ctxId ∧
      p.2.asset.contextId = ctxId ∧
      (∀ i : Fin p.2.srcNM, p.2.srcLex.lexicon.measureNames i = p.2.asset.clex.lexicon.measureNames i) ∧
      (∀ j : Fin p.2.srcNC, (p.2.srcLex.lexicon.concepts j).name = (p.2.asset.clex.lexicon.concepts j).name)) ∧
    asset.contextId = ctxId ∧
    asset.clex = clex ∧
    GraphAssetInv asset ∧
    0 < asset.nV ∧
    validateAuthoringGraph clex asset.authored = true ∧
    asset.compiled = compileCoreGraphOption clex asset.authored ∧
    (asset.compiled = none ↔ asset.entryCount = 0) ∧
    (∀ cg, asset.compiled = some cg →
      0 < asset.entryCount ∧ CoreGraphValid cg ∧ CoreGraphWellTyped clex cg) ∧
    (∃ resolvedInsts : List NamedCompiledGraph,
      ∃ hLen : resolvedInsts.length = asset.instances.length,
        ∀ (k : Fin asset.instances.length),
          let ng := resolvedInsts[k.val]'(by rw [hLen]; exact k.isLt)
          let rec_ := asset.instances[k.val]
          ng.asset.contextId = ctxId ∧
          rec_.nodeCount = ng.asset.nV ∧
          ∀ (v : Fin ng.asset.nV),
            ∃ hlt : rec_.firstNodeId - 1 + v.val < asset.nV,
              let nd := ng.asset.authored.nodes v
              let nd' := asset.authored.nodes ⟨rec_.firstNodeId - 1 + v.val, hlt⟩
              mIds nd'.measure = ng.srcMIds nd.measure ∧
              clex.lexicon.measureNames nd'.measure = ng.asset.clex.lexicon.measureNames nd.measure ∧
              (nd.conceptId = none → nd'.conceptId = none) ∧
              (∀ c1, nd.conceptId = some c1 →
                ∃ c2, nd'.conceptId = some c2 ∧
                  cIds c2 = ng.srcCIds c1 ∧
                  (clex.lexicon.concepts c2).name = (ng.asset.clex.lexicon.concepts c1).name)) := by
  unfold lowerJsonGraph at h
  cases htb : lowerJsonGraphToBuilder ctxId clex extGraphs jg mIds cIds with
  | error _ => simp [htb] at h
  | ok p =>
    rcases p with ⟨gb, a0⟩
    simp only [htb, Except.ok.injEq] at h; subst h
    unfold lowerJsonGraphToBuilder at htb
    dsimp only at htb
    split at htb
    · cases htb
    · split at htb
      · cases htb
      · cases hext : extGraphs.all (fun p => validExtGraphEntry ctxId p.2) with
        | false => simp [hext] at htb
        | true =>
          simp only [hext, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htb
          have hextSpec : ∀ p ∈ extGraphs,
              (p.2.contextId = ctxId ∧ p.2.asset.contextId = ctxId) ∧
              (∀ i : Fin p.2.srcNM, p.2.srcLex.lexicon.measureNames i = p.2.asset.clex.lexicon.measureNames i) ∧
              (∀ j : Fin p.2.srcNC, (p.2.srcLex.lexicon.concepts j).name = (p.2.asset.clex.lexicon.concepts j).name) ∧
              validateAuthoringGraph p.2.asset.clex p.2.asset.authored = true := by
            intro p hp
            have hall := List.all_eq_true.mp hext p hp
            unfold validExtGraphEntry at hall
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
            exact ⟨hall.1.1.1,
                   fun i => of_decide_eq_true (List.all_eq_true.mp hall.1.1.2 i (List.mem_finRange i)),
                   fun j => of_decide_eq_true (List.all_eq_true.mp hall.1.2 j (List.mem_finRange j)),
                   hall.2⟩
          have hs := lowerJsonGraphAux_sound ctxId clex mIds cIds extGraphs
            (fun p hp => (hextSpec p hp).2.2.2) (maxJsonGraphDepth + 1) [] [] [] jg gb a0 htb
          exact ⟨fun p hp => ⟨(hextSpec p hp).1.1, (hextSpec p hp).1.2, (hextSpec p hp).2.1, (hextSpec p hp).2.2.1⟩,
                 hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.1,
                 hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
                 hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Soundness and end-to-end sparse Context-global ID preservation for `lowerJsonGraphForAsset`:
    inherits the full `json_graph_lowering_sound` contract with `target.contextId`,
    `target.clex`, `target.mIds`, and `target.cIds` forwarded directly. -/
theorem lowerJsonGraphForAsset_sound
    (target : LexiconImportAsset)
    (extGraphs : List (String × NamedCompiledGraph))
    (jg : JsonGraph) (asset : GraphAsset target.nM target.nC)
    (h : lowerJsonGraphForAsset target extGraphs jg = .ok asset) :
    (∀ p ∈ extGraphs,
      p.2.contextId = target.contextId ∧
      p.2.asset.contextId = target.contextId ∧
      (∀ i : Fin p.2.srcNM, p.2.srcLex.lexicon.measureNames i = p.2.asset.clex.lexicon.measureNames i) ∧
      (∀ j : Fin p.2.srcNC, (p.2.srcLex.lexicon.concepts j).name = (p.2.asset.clex.lexicon.concepts j).name)) ∧
    asset.contextId = target.contextId ∧
    asset.clex = target.clex ∧
    GraphAssetInv asset ∧
    0 < asset.nV ∧
    validateAuthoringGraph target.clex asset.authored = true ∧
    asset.compiled = compileCoreGraphOption target.clex asset.authored ∧
    (asset.compiled = none ↔ asset.entryCount = 0) ∧
    (∀ cg, asset.compiled = some cg →
      0 < asset.entryCount ∧ CoreGraphValid cg ∧ CoreGraphWellTyped target.clex cg) ∧
    (∃ resolvedInsts : List NamedCompiledGraph,
      ∃ hLen : resolvedInsts.length = asset.instances.length,
        ∀ (k : Fin asset.instances.length),
          let ng := resolvedInsts[k.val]'(by rw [hLen]; exact k.isLt)
          let rec_ := asset.instances[k.val]
          ng.asset.contextId = target.contextId ∧
          rec_.nodeCount = ng.asset.nV ∧
          ∀ (v : Fin ng.asset.nV),
            ∃ hlt : rec_.firstNodeId - 1 + v.val < asset.nV,
              let nd := ng.asset.authored.nodes v
              let nd' := asset.authored.nodes ⟨rec_.firstNodeId - 1 + v.val, hlt⟩
              target.mIds nd'.measure = ng.srcMIds nd.measure ∧
              target.clex.lexicon.measureNames nd'.measure = ng.asset.clex.lexicon.measureNames nd.measure ∧
              (nd.conceptId = none → nd'.conceptId = none) ∧
              (∀ c1, nd.conceptId = some c1 →
                ∃ c2, nd'.conceptId = some c2 ∧
                  target.cIds c2 = ng.srcCIds c1 ∧
                  (target.clex.lexicon.concepts c2).name = (ng.asset.clex.lexicon.concepts c1).name)) :=
  json_graph_lowering_sound target.clex extGraphs jg asset target.contextId target.mIds target.cIds h

private theorem flowGraph_cast_eq {nM nC nV' nV : Nat}
    (hV : nV' = nV) (g' : FlowGraph nM nC nV') (g : FlowGraph nM nC nV)
    (hn : ∀ v : Fin nV, g'.nodes (hV.symm ▸ v) = g.nodes v)
    (he : g'.edges.map (fun e => (e.fromNode.val, e.toNode.val, e.exit, e.weight, e.bandwidth)) =
          g.edges.map (fun e => (e.fromNode.val, e.toNode.val, e.exit, e.weight, e.bandwidth))) :
    (hV ▸ g') = g := by
  subst hV
  have hEdges : g'.edges = g.edges :=
    list_map_inj (fun e1 e2 h => by
      cases e1; cases e2; simp only [Prod.mk.injEq] at h; rcases h with ⟨hf, ht, hx, hw, hb⟩
      rw [Fin.ext hf, Fin.ext ht, hx, hw, hb]) he
  cases g'; cases g; simp only [FlowGraph.mk.injEq]; exact ⟨funext hn, hEdges⟩

private theorem resolveStagedChannels_of_edges {nV' nV : Nat} (hV : nV' = nV) :
    ∀ (es : List (EdgeDef nV)),
      resolveStagedChannels nV'
        (es.map fun e =>
          { desc := { fromNodeId := e.fromNode.val + 1, exitKind := e.exit
                    , toNodeId := e.toNode.val + 1, weight := e.weight, bandwidth := e.bandwidth }
          , instanceId := 0 }) =
      some (es.map fun e =>
        { fromNode := ⟨e.fromNode.val, by rw [hV]; exact e.fromNode.isLt⟩
        , toNode   := ⟨e.toNode.val, by rw [hV]; exact e.toNode.isLt⟩
        , exit := e.exit, weight := e.weight, bandwidth := e.bandwidth })
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, resolveStagedChannels]
    have hcond : 0 < e.fromNode.val + 1 ∧ e.fromNode.val + 1 ≤ nV' ∧
                 0 < e.toNode.val + 1 ∧ e.toNode.val + 1 ≤ nV' :=
      ⟨by omega, by rw [hV]; exact e.fromNode.isLt, by omega, by rw [hV]; exact e.toNode.isLt⟩
    simp [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, resolveStagedChannels_of_edges hV rest]

private theorem graphAsset_cast_fields {nM nC nV' nV : Nat}
    (clex : CompiledLexicon nM nC) (hV : nV' = nV)
    (g' : FlowGraph nM nC nV') (g : FlowGraph nM nC nV)
    (hg : (hV ▸ g') = g) :
    validateAuthoringGraph clex g' = validateAuthoringGraph clex g ∧
    (autoInNodes g').length = (autoInNodes g).length ∧
    (compileCoreGraphOption clex g').isSome = (compileCoreGraphOption clex g).isSome ∧
    (hV ▸ compileCoreGraphOption clex g') = compileCoreGraphOption clex g := by
  subst hV; subst hg; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exporting any valid `Graph` asset with `DumpJson` and loading it back with `LoadJson` is
lossless with respect to flattened topology, authored weights, node definitions, and executable
behavior (omitting optional metadata and instance DAG provenance) — including graphs with binary64
rounding excess in $(1, 1 + n \cdot 2^{-52}]$, 0-entry reusable fragments, and composed graphs.
Vertex count, 1-based node order, node definitions, authored weights, `entryCount`, and (when
`entryCount >= 1`) compiled executable Core IR all round-trip identically, while `subgraphs`,
`instances`, optional metadata, and child instance DAG provenance are flattened on export. -/
@[ogmr_prop iface_json_codec 30 "Graph JSON Exact Round-Trip"]
theorem graph_json_roundtrip_complete {nM nC : Nat}
    (asset : GraphAsset nM nC)
    (hv : validateAuthoringGraph asset.clex asset.authored = true) :
    ∃ asset' : GraphAsset nM nC,
      lowerJsonGraph asset.clex [] (exportJsonGraph asset) = .ok asset' ∧
      ∃ hV : asset'.nV = asset.nV,
        (hV ▸ asset'.authored) = asset.authored ∧
        asset'.entryCount = asset.entryCount ∧
        (asset'.compiled.isSome ↔ 0 < asset.entryCount) ∧
        (asset.compiled = compileCoreGraphOption asset.clex asset.authored →
          (hV ▸ asset'.compiled) = asset.compiled) := by
  let clex := asset.clex
  let g := asset.authored
  let nV := asset.nV
  have hSnapVal : ∃ gSnap, snapFlowGraphExitWeights g = .ok gSnap ∧ validatePattern clex gSnap = true := by
    unfold validateAuthoringGraph at hv
    cases hs : snapFlowGraphExitWeights g with
    | error _ => rw [hs] at hv; cases hv
    | ok gSnap => rw [hs] at hv; exact ⟨gSnap, rfl, hv⟩
  rcases hSnapVal with ⟨gSnap, hSnap, hvSnap⟩
  rcases snapFlowGraphExitWeights_preserves_shape g gSnap hSnap with ⟨hNodesEq, hLenEq, hLe1, hGetEq⟩
  have hPos : 0 < nV := validateAuthoringGraph_nonempty clex g hv
  rcases validateLexicon_sound clex.lexicon clex.valid with ⟨_, hmInj, _, hcInj, _⟩
  have hLookupM : ∀ m : Fin nM, lookupMeasureByName clex (clex.lexicon.measureNames m) = some m :=
    finRange_find?_inj hmInj
  have hLookupC : ∀ c : Fin nC, lookupConceptByName clex (clex.lexicon.concepts c).name = some c :=
    finRange_find?_inj hcInj
  let jNodes : List JsonNode := (List.finRange nV).map fun v =>
    let nd := g.nodes v
    { name := none
    , measure := some (clex.lexicon.measureNames nd.measure)
    , concept := nd.conceptId.map (fun c => (clex.lexicon.concepts c).name)
    , threshold := nd.threshold, leak := nd.leak, params := some (.positional nd.params) }
  let jChans : List JsonChannel := g.edges.map fun e =>
    { fromEnd := .localNode (.index (e.fromNode.val + 1))
    , toEnd   := .localNode (.index (e.toNode.val + 1))
    , exit := e.exit, weight := e.weight
    , bandwidth := match e.bandwidth with | .infinite => none | .finite b => some b }
  have hVLen : jNodes.length = nV := by simp [jNodes]
  have hNoNames : jNodes.filterMap (·.name) = [] := by simp [jNodes, List.filterMap_map]
  have hNodesOk : mapExcept (lowerJsonNode clex) jNodes = .ok ((List.finRange nV).map g.nodes) := by
    change mapExcept (lowerJsonNode clex) ((List.finRange nV).map _) = _
    rw [mapExcept_map]; apply mapExcept_eq_ok_map; intro v _
    have hnc := validatePattern_node_contracts_sound clex gSnap hvSnap v
    rw [hNodesEq] at hnc
    have hbasic : validNodeBasic (g.nodes v).threshold (g.nodes v).leak = true := by
      simp [validNodeBasic, hnc.1, hnc.2.1]
    unfold lowerJsonNode; simp only [hbasic, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hc : (g.nodes v).conceptId with
    | none =>
      have hpNil := hnc.2.2.1 hc
      simp only [Option.map_none, hLookupM, resolveJsonParams, hpNil]
      cases hnd : g.nodes v; rw [hnd] at hc hpNil; dsimp only at hc hpNil; simp [hc, hpNil]
    | some c =>
      have hpLen := (hnc.2.2.2 c hc).1
      have hAcc := (hnc.2.2.2 c hc).2
      simp only [Option.map_some, hLookupC c, hLookupM, hAcc, ↓reduceIte, resolveJsonParams, hpLen, beq_self_eq_true]
      cases hnd : g.nodes v; rw [hnd] at hc; dsimp only at hc; simp [hc]
  have hEdgesValid : ∀ e ∈ g.edges,
      validChannelWeight e.weight = true ∧
      validInternalBandwidth e.bandwidth = true ∧
      validChannelExit (g.nodes e.fromNode).conceptId.isSome e.exit = true := by
    have hv' := hvSnap; unfold validatePattern at hv'; simp only [Bool.and_eq_true] at hv'
    intro e he
    rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
    have hiSnap : i < gSnap.edges.length := by rw [hLenEq]; exact hi
    have hSnapE := List.all_eq_true.mp hv'.1.2 gSnap.edges[i] (List.getElem_mem hiSnap)
    simp only [Bool.and_eq_true] at hSnapE
    rcases hGetEq i hi hiSnap with ⟨hFromEq, _, hExitEq, hbwEq, _, _, hnpEq⟩
    have hbwOk : validInternalBandwidth g.edges[i].bandwidth = true := by
      rw [← hbwEq]; exact hSnapE.1.1.1
    have hnonneg : (0 : Rat) ≤ g.edges[i].weight := by
      by_cases hpos : (0 : Rat) < g.edges[i].weight
      · exact Rat.le_of_lt hpos
      · have heq := hnpEq hpos
        have hwSnap := hSnapE.1.1.2
        unfold validChannelWeight at hwSnap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwSnap
        rw [← heq]; exact hwSnap.1
    have hwOk : validChannelWeight g.edges[i].weight = true := by
      unfold validChannelWeight
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hnonneg, hLe1 g.edges[i] (List.getElem_mem hi)⟩
    have hExitOk : validChannelExit (g.nodes g.edges[i].fromNode).conceptId.isSome g.edges[i].exit = true := by
      have hSE := hSnapE.1.2
      unfold isWorldActionNode at hSE
      rw [hNodesEq, hFromEq, hExitEq] at hSE
      exact hSE
    exact ⟨hwOk, hbwOk, hExitOk⟩
  let stagedNodes : List (StagedNode nM nC) :=
    ((List.finRange nV).map g.nodes).map fun nd => { def_ := nd, origin := {} }
  have hStagedLen : stagedNodes.length = nV := by simp [stagedNodes]
  let stagedChs : List StagedChannel :=
    g.edges.map fun e =>
      { desc := { fromNodeId := e.fromNode.val + 1, exitKind := e.exit
                , toNodeId := e.toNode.val + 1, weight := e.weight, bandwidth := e.bandwidth }
      , instanceId := 0 }
  have hChansOk : mapExcept (lowerJsonChannel jNodes [] [] [] stagedNodes rfl rfl) jChans = .ok stagedChs := by
    change mapExcept (lowerJsonChannel jNodes [] [] [] stagedNodes rfl rfl) (g.edges.map _) = .ok stagedChs
    rw [mapExcept_map]; apply mapExcept_eq_ok_map; intro e he
    rcases hEdgesValid e he with ⟨hwOk, hbwOk, hExitOk⟩
    have hRef : ∀ v : Fin nV,
        resolveJsonEndpoint jNodes [] [] [] rfl rfl (.localNode (.index (v.val + 1))) = .ok (v.val + 1) := fun v => by
      have hbd : 1 ≤ v.val + 1 ∧ v.val + 1 ≤ jNodes.length := ⟨by omega, by rw [hVLen]; exact v.isLt⟩
      simp only [resolveJsonEndpoint, resolveNodeRef, hbd, and_self, ↓reduceDIte, Nat.add_sub_cancel]
    have hBw : (match (match e.bandwidth with | .infinite => none | .finite b => some b) with
        | none => Bandwidth.infinite | some b => Bandwidth.finite b) = e.bandwidth := by cases e.bandwidth <;> rfl
    have hAuthBw : validAuthoringBandwidth e.bandwidth = true := by
      cases hb : e.bandwidth with
      | infinite => rfl
      | finite b =>
        have hpos : (0 : Rat) < b := by simpa [hb, validInternalBandwidth] using hbwOk
        simp [validAuthoringBandwidth, Rat.le_of_lt hpos]
    have hNormBw : normalizeAuthoringBandwidth e.bandwidth = e.bandwidth := by
      cases hb : e.bandwidth with
      | infinite => rfl
      | finite b =>
        have hpos : (0 : Rat) < b := by simpa [hb, validInternalBandwidth] using hbwOk
        have hne : b ≠ 0 := fun h0 => by subst h0; exact Rat.lt_irrefl hpos
        simp [normalizeAuthoringBandwidth, hne]
    have huBd : 1 ≤ e.fromNode.val + 1 ∧ e.fromNode.val + 1 ≤ stagedNodes.length ∧
                1 ≤ e.toNode.val + 1 ∧ e.toNode.val + 1 ≤ stagedNodes.length :=
      ⟨by omega, by rw [hStagedLen]; exact e.fromNode.isLt, by omega, by rw [hStagedLen]; exact e.toNode.isLt⟩
    have hSrcEq : stagedNodes[e.fromNode.val + 1 - 1]'(by omega) = { def_ := g.nodes e.fromNode, origin := {} } := by
      simp [stagedNodes]
    unfold lowerJsonChannel
    rw [hRef e.fromNode, hRef e.toNode]
    simp only [hBw, hwOk, hAuthBw, hNormBw, Bool.not_true, Bool.or_self, Bool.false_eq_true,
               ↓reduceIte, huBd.1, huBd.2.1, huBd.2.2.1, huBd.2.2.2, and_self, ↓reduceDIte]
    rw [hSrcEq]
    simp only [hExitOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let gbFinal : GraphBuilderState nM nC :=
    { contextId := 0, clex := clex, nodes := stagedNodes, edges := stagedChs, instances := [] }
  have hgbNotEmpty : gbFinal.nodes.isEmpty = false := by
    cases h : gbFinal.nodes.isEmpty with
    | false => rfl
    | true =>
      have hl0 := List.isEmpty_iff.mp h
      have : gbFinal.nodes.length = 0 := by simp [hl0]
      simp [gbFinal, hStagedLen] at this; omega
  have hResStaged := resolveStagedChannels_of_edges hStagedLen g.edges
  let authored' : FlowGraph nM nC stagedNodes.length :=
    { nodes := fun i => stagedNodes[i.val].def_
    , edges := g.edges.map fun e =>
        { fromNode := ⟨e.fromNode.val, by rw [hStagedLen]; exact e.fromNode.isLt⟩
        , toNode   := ⟨e.toNode.val, by rw [hStagedLen]; exact e.toNode.isLt⟩
        , exit := e.exit, weight := e.weight, bandwidth := e.bandwidth } }
  have hAuthCast :=
    flowGraph_cast_eq hStagedLen authored' g
      (fun v => by
        have hv' := fin_cast_val hStagedLen.symm v
        simp only [authored', stagedNodes, hv', List.getElem_map, List.getElem_finRange]
        exact congrArg g.nodes (Fin.ext rfl))
      (by simp only [authored', List.map_map]; rfl)
  have hFields := graphAsset_cast_fields clex hStagedLen authored' g hAuthCast
  have hValid' : validateAuthoringGraph clex authored' = true := by
    rw [hFields.1]; exact hv
  have hValidSnap' : ∃ snapped', snapFlowGraphExitWeights authored' = .ok snapped' ∧ validatePattern clex snapped' = true := by
    unfold validateAuthoringGraph at hValid'
    cases hsn : snapFlowGraphExitWeights authored' with
    | error _ => rw [hsn] at hValid'; cases hValid'
    | ok snapped' => rw [hsn] at hValid'; exact ⟨snapped', rfl, hValid'⟩
  rcases hValidSnap' with ⟨snapped', hsn, hvSnapped'⟩
  let asset' : GraphAsset nM nC :=
    { contextId := 0, clex := clex, nV := stagedNodes.length, authored := authored'
    , nodeOrigins := fun i => stagedNodes[i.val].origin
    , edgeOrigins := stagedChs.map (·.instanceId)
    , instances := []
    , compiled := if (autoInNodes snapped').isEmpty then none else some (lowerGraph clex snapped') }
  have hDiag' : graphBuilderBuildWithDiag gbFinal = Except.ok asset' := by
    unfold graphBuilderBuildWithDiag
    simp only [hgbNotEmpty, Bool.false_eq_true, ↓reduceIte]
    dsimp only [gbFinal]
    rw [hResStaged]
    dsimp only
    have hValDiag : validateFlowGraphWithDiag clex authored' (fun i => stagedNodes[i.val].origin)
        (fun i => i.val + 1) (fun j => j.val + 1) = .ok snapped' :=
      (validateFlowGraphWithDiag_ok_iff clex authored' snapped'
        (fun i => stagedNodes[i.val].origin) (fun i => i.val + 1) (fun j => j.val + 1)).mpr
        ⟨hsn, hvSnapped'⟩
    dsimp only [authored'] at hValDiag
    rw [hValDiag]
  have hBuild' : graphBuilderBuild gbFinal = .ok asset' := by
    unfold graphBuilderBuild; rw [hDiag']
  have hComp' : asset'.compiled = compileCoreGraphOption clex authored' := by
    unfold compileCoreGraphOption; rw [hsn]; simp [hvSnapped', asset']
  have hLowerEq : lowerJsonGraph clex [] (exportJsonGraph asset) = .ok asset' := by
    unfold lowerJsonGraph lowerJsonGraphToBuilder exportJsonGraph exportJsonFlowGraph
    simp only [JsonGraph.subgraphs, List.map_nil, List.append_nil, List.any_nil, Bool.false_eq_true,
               ↓reduceIte, allNonEmptyDistinct, Bool.not_true, List.all_nil]
    have hAux : lowerJsonGraphAux 0 clex (fun i => i.val + 1) (fun j => j.val + 1) []
        (maxJsonGraphDepth + 1) [] [] []
        (.mk [] jNodes [] jChans) = Except.ok (gbFinal, asset') := by
      unfold maxJsonGraphDepth lowerJsonGraphAux
      simp only [List.map_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte, allNonEmptyDistinct,
                 Bool.not_true]
      split
      · rename_i h; cases h
      · simp only [hNoNames, List.any_nil, Bool.false_eq_true, ↓reduceIte, allNonEmptyDistinct,
                   Bool.not_true]
        rw [hNodesOk]; dsimp only
        simp only [List.filterMap_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte,
                   allNonEmptyDistinct, Bool.not_true]
        split
        · rename_i h; cases h
        · rename_i resolvedInsts hr
          have hInstNil : resolvedInsts = [] := by cases hr; rfl
          subst hInstNil
          dsimp only [stageResolvedInstances]
          have hChansOk' : mapExcept (lowerJsonChannel jNodes [] [] [] stagedNodes (by rfl) (by rfl)) jChans =
              Except.ok stagedChs := hChansOk
          rw [hChansOk']; dsimp only
          simp only [List.nil_append]
          change (match graphBuilderBuild gbFinal with
                  | .ok a => Except.ok (gbFinal, a)
                  | .error _ => Except.error JsonErrorCode.validationFailed) = Except.ok (gbFinal, asset')
          rw [hBuild']
    change (match lowerJsonGraphAux 0 clex (fun i => i.val + 1) (fun j => j.val + 1) []
              (maxJsonGraphDepth + 1) [] [] []
              (.mk [] jNodes [] jChans) with
            | .error e => Except.error e
            | .ok (_, a) => Except.ok a) = Except.ok asset'
    rw [hAux]
  refine ⟨asset', hLowerEq, hStagedLen, hAuthCast, hFields.2.1, ?_, ?_⟩
  · have hSpec := compileCoreGraphOption_spec clex g hv
    rw [hComp', hFields.2.2.1]
    unfold GraphAsset.entryCount
    cases hc : compileCoreGraphOption clex g with
    | none =>
      have hnil := hSpec.1.mp hc
      change (false = true) ↔ 0 < (autoInNodes g).length
      rw [hnil]; simp
    | some cg =>
      have hne := (hSpec.2 cg hc).1
      change (true = true) ↔ 0 < (autoInNodes g).length
      cases ha : autoInNodes g with
      | nil => exact False.elim (hne ha)
      | cons _ _ => simp
  · intro hCan
    rw [hCan, hComp']
    exact hFields.2.2.2

private theorem wellFormed_of_lexiconBuilderBuild (b : LexiconBuilderState) (bl : BuiltLexicon)
    (hbuild : lexiconBuilderBuild b = .ok bl) : WellFormedBuilder b := by
  rcases lexiconBuilderBuild_sound b bl hbuild with ⟨_, hM, hC, _, _⟩
  rcases validateLexicon_sound bl.clex.lexicon bl.clex.valid with ⟨_, hmInj, _, hcInj, _⟩
  constructor
  · intro m1 hm1 m2 hm2 hname
    rcases hM m1 hm1 with ⟨i1, hid1, hnm1⟩
    rcases hM m2 hm2 with ⟨i2, hid2, hnm2⟩
    have hi : i1 = i2 := hmInj (by rw [hnm1, hnm2, hname])
    rw [← hid1, ← hid2, hi]
  · intro c1 hc1 c2 hc2 hname
    rcases hC c1 hc1 with ⟨k1, hid1, hnm1, _⟩
    rcases hC c2 hc2 with ⟨k2, hid2, hnm2, _⟩
    have hk : k1 = k2 := hcInj (by dsimp only; rw [hnm1, hnm2, hname])
    rw [← hid1, ← hid2, hk]

private theorem foldl_dedup_by_id_subset {α : Type} (idOf : α → Nat) :
    ∀ (src acc : List α),
      ∀ x ∈ acc, x ∈ src.foldl (fun a s => if a.any (fun y => decide (idOf y = idOf s)) then a else a ++ [s]) acc
  | [], _, _, hx => hx
  | s :: rest, acc, x, hx => by
    simp only [List.foldl_cons]
    apply foldl_dedup_by_id_subset idOf rest
    split
    · exact hx
    · exact List.mem_append_left _ hx

private theorem foldl_dedup_by_id_mem_src {α : Type} (idOf : α → Nat) :
    ∀ (src acc : List α),
      (∀ s ∈ src, ∀ d ∈ acc, idOf d = idOf s → d = s) →
      (∀ s1 ∈ src, ∀ s2 ∈ src, idOf s1 = idOf s2 → s1 = s2) →
      ∀ s ∈ src, s ∈ src.foldl (fun a x => if a.any (fun y => decide (idOf y = idOf x)) then a else a ++ [x]) acc
  | [], _, _, _, _, hs => by cases hs
  | x :: rest, acc, hNoMismatch, hSrcInj, s, hs => by
    simp only [List.foldl_cons]
    let acc1 := if acc.any (fun y => decide (idOf y = idOf x)) then acc else acc ++ [x]
    have hxMem : x ∈ acc1 := by
      dsimp only [acc1]
      cases hAny : acc.any (fun y => decide (idOf y = idOf x)) with
      | true =>
        simp only [↓reduceIte]
        rcases List.any_eq_true.mp hAny with ⟨d, hd, hid⟩
        rw [← hNoMismatch x (List.Mem.head _) d hd (of_decide_eq_true hid)]
        exact hd
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_right _ (List.Mem.head _)
    have hNoMis1 : ∀ s' ∈ rest, ∀ d ∈ acc1, idOf d = idOf s' → d = s' := by
      intro s' hs' d hd hid
      dsimp only [acc1] at hd
      split at hd
      · exact hNoMismatch s' (List.Mem.tail _ hs') d hd hid
      · rcases List.mem_append.mp hd with hd0 | hdx
        · exact hNoMismatch s' (List.Mem.tail _ hs') d hd0 hid
        · simp only [List.mem_singleton] at hdx; rw [hdx] at hid ⊢
          exact hSrcInj x (List.Mem.head _) s' (List.Mem.tail _ hs') hid
    cases hs with
    | head => exact foldl_dedup_by_id_subset idOf rest acc1 x hxMem
    | tail _ hrest =>
      exact foldl_dedup_by_id_mem_src idOf rest acc1 hNoMis1
        (fun s1 h1 s2 h2 => hSrcInj s1 (List.Mem.tail _ h1) s2 (List.Mem.tail _ h2)) s hrest

private theorem finRange_map_nodup_inj {n : Nat} {f : Fin n → Nat}
    (hnd : ((List.finRange n).map f).Nodup) : Function.Injective f := by
  intro a b hab
  rw [List.Nodup, List.pairwise_iff_getElem] at hnd
  apply Classical.byContradiction
  intro hne
  have hvalNe : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hvalNe with hlt | hgt
  · have h := hnd a.val b.val (by simp) (by simp) hlt
    simp only [List.getElem_map, List.getElem_finRange] at h
    exact h hab
  · have h := hnd b.val a.val (by simp) (by simp) hgt
    simp only [List.getElem_map, List.getElem_finRange] at h
    exact h hab.symm

private theorem mergeOneImportedLexicon_spec (acc acc' : LexiconBuilderState) (imp : LexiconImportAsset)
    (hok : mergeOneImportedLexicon acc imp = .ok acc') :
    acc'.contextId = acc.contextId ∧
    imp.contextId = acc.contextId ∧
    (∀ m ∈ acc.measures, m ∈ acc'.measures) ∧
    (∀ c ∈ acc.concepts, c ∈ acc'.concepts) ∧
    (∀ i : Fin imp.nM, { id := imp.mIds i, name := imp.clex.lexicon.measureNames i } ∈ acc'.measures) ∧
    (∀ k : Fin imp.nC,
      let cd := imp.clex.lexicon.concepts k
      { id := imp.cIds k, name := cd.name
      , allowedMeasures := cd.allowedMeasures.map imp.mIds
      , params := cd.params } ∈ acc'.concepts) := by
  unfold mergeOneImportedLexicon at hok
  split at hok
  · cases hok
  · rename_i hctxNe
    have hctx : imp.contextId = acc.contextId := Classical.byContradiction hctxNe
    cases hvid : validImportIds imp with
    | false => simp [hvid] at hok
    | true =>
      simp only [hvid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hmis : (hasMeasureIdMismatch acc.measures imp.toBuilderState.measures ||
                    hasConceptIdMismatch acc.concepts imp.toBuilderState.concepts) with
      | true => simp [hmis] at hok
      | false =>
        simp only [hmis, Bool.false_eq_true, ↓reduceIte] at hok
        cases himp : lexiconBuilderImport acc imp.toBuilderState with
        | error e => rw [himp] at hok; cases e <;> cases hok
        | ok res =>
          rw [himp] at hok; injection hok with hEq; subst hEq
          unfold validImportIds at hvid
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hvid
          have hmInj : Function.Injective imp.mIds := finRange_map_nodup_inj hvid.1.1.2
          have hcInj : Function.Injective imp.cIds := finRange_map_nodup_inj hvid.2
          have hmMis : hasMeasureIdMismatch acc.measures imp.toBuilderState.measures = false :=
            (Bool.or_eq_false_iff.mp hmis).1
          have hcMis : hasConceptIdMismatch acc.concepts imp.toBuilderState.concepts = false :=
            (Bool.or_eq_false_iff.mp hmis).2
          have hNoMisM : ∀ s ∈ imp.toBuilderState.measures, ∀ d ∈ acc.measures, d.id = s.id → d = s := by
            intro s hs d hd hid
            have hnm : d.name = s.name := Classical.byContradiction fun hne => by
              have ht : hasMeasureIdMismatch acc.measures imp.toBuilderState.measures = true := by
                unfold hasMeasureIdMismatch
                exact List.any_eq_true.mpr ⟨s, hs, List.any_eq_true.mpr ⟨d, hd, decide_eq_true ⟨hid, hne⟩⟩⟩
              rw [hmMis] at ht; cases ht
            cases d; cases s; simp only [RawMeasureDef.mk.injEq] at hid hnm ⊢; exact ⟨hid, hnm⟩
          have hNoMisC : ∀ s ∈ imp.toBuilderState.concepts, ∀ d ∈ acc.concepts, d.id = s.id → d = s := by
            intro s hs d hd hid
            exact Classical.byContradiction fun hne => by
              have ht : hasConceptIdMismatch acc.concepts imp.toBuilderState.concepts = true := by
                unfold hasConceptIdMismatch
                exact List.any_eq_true.mpr ⟨s, hs, List.any_eq_true.mpr ⟨d, hd, decide_eq_true ⟨hid, hne⟩⟩⟩
              rw [hcMis] at ht; cases ht
          have hSrcInjM : ∀ s1 ∈ imp.toBuilderState.measures, ∀ s2 ∈ imp.toBuilderState.measures, s1.id = s2.id → s1 = s2 := by
            intro s1 h1 s2 h2 hid
            simp only [LexiconImportAsset.toBuilderState, List.mem_map] at h1 h2
            rcases h1 with ⟨i1, _, rfl⟩; rcases h2 with ⟨i2, _, rfl⟩
            have hi : i1 = i2 := hmInj hid; subst hi; rfl
          have hSrcInjC : ∀ s1 ∈ imp.toBuilderState.concepts, ∀ s2 ∈ imp.toBuilderState.concepts, s1.id = s2.id → s1 = s2 := by
            intro s1 h1 s2 h2 hid
            simp only [LexiconImportAsset.toBuilderState, List.mem_map] at h1 h2
            rcases h1 with ⟨k1, _, rfl⟩; rcases h2 with ⟨k2, _, rfl⟩
            have hk : k1 = k2 := hcInj hid; subst hk; rfl
          unfold lexiconBuilderImport at himp
          simp only [LexiconImportAsset.toBuilderState, hctx, ne_eq, not_true_eq_false, ↓reduceIte] at himp
          split at himp
          · cases himp
          · injection himp with hres; subst hres
            refine ⟨rfl, hctx,
              foldl_dedup_by_id_subset RawMeasureDef.id _ _,
              foldl_dedup_by_id_subset RawConceptDef.id _ _, ?_, ?_⟩
            · intro i
              exact foldl_dedup_by_id_mem_src RawMeasureDef.id imp.toBuilderState.measures acc.measures
                hNoMisM hSrcInjM _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
            · intro k
              exact foldl_dedup_by_id_mem_src RawConceptDef.id imp.toBuilderState.concepts acc.concepts
                hNoMisC hSrcInjC _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

private theorem mergeImportedLexiconsAux_spec :
    ∀ (imports : List LexiconImportAsset) (acc impState : LexiconBuilderState),
      mergeImportedLexiconsAux acc imports = .ok impState →
      impState.contextId = acc.contextId ∧
      (∀ m ∈ acc.measures, m ∈ impState.measures) ∧
      (∀ c ∈ acc.concepts, c ∈ impState.concepts) ∧
      (∀ imp ∈ imports,
        imp.contextId = acc.contextId ∧
        (∀ i : Fin imp.nM, { id := imp.mIds i, name := imp.clex.lexicon.measureNames i } ∈ impState.measures) ∧
        (∀ k : Fin imp.nC,
          let cd := imp.clex.lexicon.concepts k
          { id := imp.cIds k, name := cd.name
          , allowedMeasures := cd.allowedMeasures.map imp.mIds
          , params := cd.params } ∈ impState.concepts))
  | [], acc, impState, h => by
    cases h; exact ⟨rfl, fun _ hm => hm, fun _ hc => hc, fun _ hi => by cases hi⟩
  | imp :: rest, acc, impState, h => by
    unfold mergeImportedLexiconsAux at h
    cases h1 : mergeOneImportedLexicon acc imp with
    | error _ => rw [h1] at h; cases h
    | ok acc1 =>
      rw [h1] at h
      rcases mergeOneImportedLexicon_spec acc acc1 imp h1 with ⟨hCtx1, hImpCtx, hSubM1, hSubC1, hMemM1, hMemC1⟩
      rcases mergeImportedLexiconsAux_spec rest acc1 impState h with ⟨hCtx2, hSubM2, hSubC2, hRest⟩
      refine ⟨hCtx2.trans hCtx1,
              fun m hm => hSubM2 m (hSubM1 m hm),
              fun c hc => hSubC2 c (hSubC1 c hc), ?_⟩
      intro x hx
      cases hx with
      | head =>
        exact ⟨hImpCtx, fun i => hSubM2 _ (hMemM1 i), fun k => hSubC2 _ (hMemC1 k)⟩
      | tail _ htail =>
        rcases hRest x htail with ⟨hxCtx, hxM, hxC⟩
        exact ⟨hxCtx.trans hCtx1, hxM, hxC⟩

private theorem findFinIdx_spec_local {α : Type} (p : α → Bool) :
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
        exact findFinIdx_spec_local p xs j hf

private theorem resolveRawMeasureIds_map_ids_local (sM : List RawMeasureDef) :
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
        have hi : sM[i.val].id = mid :=
          of_decide_eq_true (findFinIdx_spec_local (fun m => decide (m.id = mid)) sM i hf)
        simp only [List.map_cons, hi, resolveRawMeasureIds_map_ids_local sM mids tail ht]

private theorem resolveRawConcepts_getElem_local (sM : List RawMeasureDef) :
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
        | zero => exact ⟨rfl, resolveRawMeasureIds_map_ids_local sM c.allowedMeasures ms hm, rfl⟩
        | succ k' =>
          exact resolveRawConcepts_getElem_local sM cs tail ht k'
            (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ ho)

private theorem compileStagedLexicon_sound (b : LexiconBuilderState) (res : BuiltLexicon)
    (hcomp : compileStagedLexicon b = .ok res) :
    (∀ i j : Fin res.nM, i.val < j.val → res.mIds i < res.mIds j) ∧
    (∀ i j : Fin res.nC, i.val < j.val → res.cIds i < res.cIds j) ∧
    (∀ i : Fin res.nM, ∃ m ∈ b.measures, res.mIds i = m.id ∧ res.clex.lexicon.measureNames i = m.name) ∧
    (∀ m ∈ b.measures, ∃ i : Fin res.nM, res.mIds i = m.id ∧ res.clex.lexicon.measureNames i = m.name) ∧
    (∀ k : Fin res.nC, ∃ c ∈ b.concepts, res.cIds k = c.id ∧ (res.clex.lexicon.concepts k).name = c.name) ∧
    (∀ c ∈ b.concepts, ∃ k : Fin res.nC,
      res.cIds k = c.id ∧
      (res.clex.lexicon.concepts k).name = c.name ∧
      (res.clex.lexicon.concepts k).allowedMeasures.map res.mIds = c.allowedMeasures ∧
      (res.clex.lexicon.concepts k).params = c.params ∧
      (res.clex.lexicon.concepts k).valid = true) ∧
    (∀ e ∈ res.clex.lexicon.converts, ValidEdge e) ∧
    IsValidValuation res.clex.lexicon.converts (bf res.clex.lexicon.converts res.nM) := by
  unfold compileStagedLexicon compileStagedLexiconSorted at hcomp
  dsimp only at hcomp
  let sM := sortById (·.id) b.measures
  let sC := sortById (·.id) b.concepts
  by_cases hnd : (!(decide (sM.map (·.id)).Nodup) || !(decide (sC.map (·.id)).Nodup)) = true
  · simp [sM, sC, hnd] at hcomp
  · simp only [sM, sC, hnd, Bool.false_eq_true, ↓reduceIte] at hcomp
    have hndM : (sM.map (·.id)).Nodup := by
      cases h : decide (sM.map (·.id)).Nodup
      · simp [h] at hnd
      · exact of_decide_eq_true h
    have hndC : (sC.map (·.id)).Nodup := by
      cases h : decide (sC.map (·.id)).Nodup
      · simp [h] at hnd
      · exact of_decide_eq_true h
    split at hcomp
    · rename_i cList eList hrc hre
      cases hc : compileLexicon _ with
      | none => rw [hc] at hcomp; cases hcomp
      | some clex =>
        rw [hc] at hcomp
        injection hcomp with hres
        subst hres
        rcases validateLexicon_sound clex.lexicon clex.valid with
          ⟨_, _, _, _, hConceptValid, _, _, _, hValidEdges, hVal⟩
        have hlenC : cList.length = sC.length := resolveRawConcepts_length _ sC cList hrc
        have hlex_eq : clex.lexicon =
            { measureNames := fun i => sM[i.val].name
            , converts := eList
            , concepts := fun j => cList[j.val]'(by rw [hlenC]; exact j.isLt) } := by
          unfold compileLexicon at hc
          split at hc
          · injection hc with hcl; subst hcl; rfl
          · cases hc
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hValidEdges, hVal⟩
        · exact sorted_distinct_strict_lt (·.id) sM (sortById_sorted (·.id) b.measures) hndM
        · exact sorted_distinct_strict_lt (·.id) sC (sortById_sorted (·.id) b.concepts) hndC
        · intro i
          refine ⟨sM[i.val], (sortById_perm (·.id) b.measures).mem_iff.mp (List.getElem_mem i.isLt), rfl, ?_⟩
          rw [hlex_eq]
        · intro m hm
          have hmem_sM : m ∈ sM := (sortById_perm (·.id) b.measures).mem_iff.mpr hm
          rcases List.getElem_of_mem hmem_sM with ⟨k, hk, hget⟩
          refine ⟨⟨k, hk⟩, ?_, ?_⟩
          · dsimp only; rw [hget]
          · rw [hlex_eq]; dsimp only; rw [hget]
        · intro k
          have hko : k.val < cList.length := by rw [hlenC]; exact k.isLt
          have hge := resolveRawConcepts_getElem_local sM sC cList hrc k.val k.isLt hko
          refine ⟨sC[k.val], (sortById_perm (·.id) b.concepts).mem_iff.mp (List.getElem_mem k.isLt), rfl, ?_⟩
          rw [hlex_eq]; exact hge.1
        · intro c hcMem
          have hmem_sC : c ∈ sC := (sortById_perm (·.id) b.concepts).mem_iff.mpr hcMem
          rcases List.getElem_of_mem hmem_sC with ⟨k, hk, hget⟩
          have hko : k < cList.length := by rw [hlenC]; exact hk
          have hge := resolveRawConcepts_getElem_local sM sC cList hrc k hk hko
          refine ⟨⟨k, hk⟩, ?_, ?_, ?_, ?_, hConceptValid ⟨k, hk⟩⟩
          · dsimp only; rw [hget]
          · rw [hlex_eq]; dsimp only; rw [hge.1, hget]
          · rw [hlex_eq]; dsimp only; rw [← hget]; exact hge.2.1
          · rw [hlex_eq]; dsimp only; rw [hge.2.2, hget]
    · cases hcomp

private theorem foldl_dedup_by_id_mem_either {α : Type} (idOf : α → Nat) :
    ∀ (src acc : List α) (x : α),
      x ∈ src.foldl (fun a s => if a.any (fun y => decide (idOf y = idOf s)) then a else a ++ [s]) acc →
      x ∈ acc ∨ x ∈ src
  | [], _, _, hx => Or.inl hx
  | s :: rest, acc, x, hx => by
    simp only [List.foldl_cons] at hx
    rcases foldl_dedup_by_id_mem_either idOf rest _ x hx with hacc1 | hrest
    · split at hacc1
      · exact Or.inl hacc1
      · rcases List.mem_append.mp hacc1 with h0 | hs
        · exact Or.inl h0
        · simp only [List.mem_singleton] at hs; subst hs; exact Or.inr (List.Mem.head _)
    · exact Or.inr (List.Mem.tail _ hrest)

private theorem mergeOneImportedLexicon_ids_nonzero (acc acc' : LexiconBuilderState) (imp : LexiconImportAsset)
    (hok : mergeOneImportedLexicon acc imp = .ok acc')
    (hAccM : ∀ m ∈ acc.measures, m.id ≠ 0)
    (hAccC : ∀ c ∈ acc.concepts, c.id ≠ 0) :
    (∀ m ∈ acc'.measures, m.id ≠ 0) ∧ (∀ c ∈ acc'.concepts, c.id ≠ 0) := by
  unfold mergeOneImportedLexicon at hok
  split at hok
  · cases hok
  · cases hvid : validImportIds imp with
    | false => simp [hvid] at hok
    | true =>
      simp only [hvid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hmis : (hasMeasureIdMismatch acc.measures imp.toBuilderState.measures ||
                    hasConceptIdMismatch acc.concepts imp.toBuilderState.concepts) with
      | true => simp [hmis] at hok
      | false =>
        simp only [hmis, Bool.false_eq_true, ↓reduceIte] at hok
        cases himp : lexiconBuilderImport acc imp.toBuilderState with
        | error e => rw [himp] at hok; cases e <;> cases hok
        | ok res =>
          rw [himp] at hok; injection hok with hEq; subst hEq
          unfold validImportIds at hvid
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvid
          have hmNz : ∀ i : Fin imp.nM, imp.mIds i ≠ 0 := by
            intro i h0
            have hmem : (0 : Nat) ∈ (List.finRange imp.nM).map imp.mIds :=
              List.mem_map.mpr ⟨i, List.mem_finRange i, h0⟩
            have hcont : ((List.finRange imp.nM).map imp.mIds).contains 0 = true :=
              List.contains_iff_mem.mpr hmem
            rw [hcont] at hvid
            cases hvid.1.1.1
          have hcNz : ∀ k : Fin imp.nC, imp.cIds k ≠ 0 := by
            intro k h0
            have hmem : (0 : Nat) ∈ (List.finRange imp.nC).map imp.cIds :=
              List.mem_map.mpr ⟨k, List.mem_finRange k, h0⟩
            have hcont : ((List.finRange imp.nC).map imp.cIds).contains 0 = true :=
              List.contains_iff_mem.mpr hmem
            rw [hcont] at hvid
            cases hvid.1.2
          unfold lexiconBuilderImport at himp
          split at himp
          · cases himp
          · split at himp
            · cases himp
            · injection himp with hres; subst hres
              refine ⟨?_, ?_⟩
              · intro m hm
                rcases foldl_dedup_by_id_mem_either RawMeasureDef.id imp.toBuilderState.measures acc.measures m hm with h0 | hsrc
                · exact hAccM m h0
                · simp only [LexiconImportAsset.toBuilderState, List.mem_map] at hsrc
                  rcases hsrc with ⟨i, _, rfl⟩
                  exact hmNz i
              · intro c hc
                rcases foldl_dedup_by_id_mem_either RawConceptDef.id imp.toBuilderState.concepts acc.concepts c hc with h0 | hsrc
                · exact hAccC c h0
                · simp only [LexiconImportAsset.toBuilderState, List.mem_map] at hsrc
                  rcases hsrc with ⟨k, _, rfl⟩
                  exact hcNz k

private theorem mergeImportedLexiconsAux_ids_nonzero :
    ∀ (imports : List LexiconImportAsset) (acc impState : LexiconBuilderState),
      mergeImportedLexiconsAux acc imports = .ok impState →
      (∀ m ∈ acc.measures, m.id ≠ 0) →
      (∀ c ∈ acc.concepts, c.id ≠ 0) →
      (∀ m ∈ impState.measures, m.id ≠ 0) ∧ (∀ c ∈ impState.concepts, c.id ≠ 0)
  | [], _, _, h, hM, hC => by cases h; exact ⟨hM, hC⟩
  | imp :: rest, acc, impState, h, hM, hC => by
    unfold mergeImportedLexiconsAux at h
    cases h1 : mergeOneImportedLexicon acc imp with
    | error _ => rw [h1] at h; cases h
    | ok acc1 =>
      rw [h1] at h
      rcases mergeOneImportedLexicon_ids_nonzero acc acc1 imp h1 hM hC with ⟨hM1, hC1⟩
      exact mergeImportedLexiconsAux_ids_nonzero rest acc1 impState h hM1 hC1

/-- Identity-preservation and soundness of standalone `lowerJsonLexiconAsset`:
    whenever `lowerJsonLexiconAsset j imports ctxId = .ok res`,
    1. `res.contextId = ctxId`, and its sparse Context-global ID tables (`res.mIds`, `res.cIds`)
       are strictly ascending and non-zero;
    2. Every imported `LexiconImportAsset` `imp ∈ imports` satisfies same-`Context` ownership
       (`imp.contextId = ctxId`), every imported measure retains its exact Context-global
       `MeasureId` and name in `res`, and every imported concept retains its exact Context-global
       `ConceptId`, name, mapped `allowedMeasures` whitelist, `params`, and validity in `res`;
    3. Every newly declared JSON measure in `j` receives a fresh Context-global `MeasureId`
       strictly greater than every imported `MeasureId`;
    4. Every conversion edge satisfies `ValidEdge` and `res.clex` satisfies Theorem 2
       no-arbitrage (`IsValidValuation`). -/
theorem lowerJsonLexiconAsset_identity_preserving
    (j : JsonLexicon) (imports : List LexiconImportAsset) (ctxId : Nat)
    (res : LexiconImportAsset)
    (hok : lowerJsonLexiconAsset j imports ctxId = .ok res) :
    res.contextId = ctxId ∧
    (∀ i j : Fin res.nM, i.val < j.val → res.mIds i < res.mIds j) ∧
    (∀ i j : Fin res.nC, i.val < j.val → res.cIds i < res.cIds j) ∧
    (∀ i : Fin res.nM, res.mIds i ≠ 0) ∧
    (∀ k : Fin res.nC, res.cIds k ≠ 0) ∧
    (∀ imp ∈ imports,
      imp.contextId = ctxId ∧
      (∀ i : Fin imp.nM, ∃ i' : Fin res.nM,
        res.mIds i' = imp.mIds i ∧
        res.clex.lexicon.measureNames i' = imp.clex.lexicon.measureNames i) ∧
      (∀ k : Fin imp.nC, ∃ k' : Fin res.nC,
        res.cIds k' = imp.cIds k ∧
        (res.clex.lexicon.concepts k').name = (imp.clex.lexicon.concepts k).name ∧
        (res.clex.lexicon.concepts k').allowedMeasures.map res.mIds =
          (imp.clex.lexicon.concepts k).allowedMeasures.map imp.mIds ∧
        (res.clex.lexicon.concepts k').params = (imp.clex.lexicon.concepts k).params ∧
        (res.clex.lexicon.concepts k').valid = true)) ∧
    (∀ k : Fin j.measures.length, ∃ i' : Fin res.nM,
      res.clex.lexicon.measureNames i' = j.measures[k.val] ∧
      ∀ imp ∈ imports, ∀ i : Fin imp.nM, imp.mIds i < res.mIds i') ∧
    (∀ e ∈ res.clex.lexicon.converts, ValidEdge e) ∧
    IsValidValuation res.clex.lexicon.converts (bf res.clex.lexicon.converts res.nM) := by
  unfold lowerJsonLexiconAsset at hok
  dsimp only at hok
  let nextM := imports.foldl (fun acc imp =>
    max acc ((List.finRange imp.nM).foldl (fun a i => max a (imp.mIds i)) 0)) 0 + 1
  let nextC := imports.foldl (fun acc imp =>
    max acc ((List.finRange imp.nC).foldl (fun a k => max a (imp.cIds k)) 0)) 0 + 1
  let alloc : ContextIdAlloc := { contextId := ctxId, nextMeasureId := nextM, nextConceptId := nextC }
  cases hp : prepareStagedLexicon alloc ctxId j imports with
  | error _ => rw [hp] at hok; cases hok
  | ok st =>
    rcases st with ⟨alloc', bCand⟩
    rw [hp] at hok
    dsimp only at hok
    cases hc : compileStagedLexicon bCand with
    | error _ => rw [hc] at hok; cases hok
    | ok bl =>
      rw [hc] at hok
      dsimp only at hok
      injection hok with hres
      subst hres
      rcases compileStagedLexicon_sound bCand bl hc with
        ⟨hMonoM, hMonoC, hRevM, hFwdM, hRevC, hFwdC, hValidE, hVal⟩
      unfold prepareStagedLexicon at hp
      cases hm : mergeImportedLexiconsAux (lexiconBuilderCreate ctxId) imports with
      | error _ => simp [hm] at hp
      | ok impState =>
        simp only [hm] at hp
        split at hp
        · cases hp
        · split at hp
          · cases hp
          · rename_i hBoundFalse
            split at hp
            · cases hp
            · split at hp
              · cases hp
              · split at hp
                · cases hp
                · split at hp
                  · cases hp
                  · rename_i newConvs _
                    split at hp
                    · cases hp
                    · rename_i newConcepts hNewC
                      simp only [Except.ok.injEq, Prod.mk.injEq] at hp
                      rcases hp with ⟨_, rfl⟩
                      rcases mergeImportedLexiconsAux_spec imports (lexiconBuilderCreate ctxId) impState hm with
                        ⟨_, _, _, hImps⟩
                      rcases mergeImportedLexiconsAux_ids_nonzero imports (lexiconBuilderCreate ctxId) impState hm
                        (fun _ h => by cases h) (fun _ h => by cases h) with ⟨hImpMNz, hImpCNz⟩
                      have hImpMBound : ∀ m ∈ impState.measures, m.id < alloc.nextMeasureId := by
                        intro m hmMem
                        have hnot : impState.measures.any (fun x => decide (alloc.nextMeasureId ≤ x.id)) = false := by
                          cases h : impState.measures.any (fun x => decide (alloc.nextMeasureId ≤ x.id))
                          · rfl
                          · simp [h] at hBoundFalse
                        have hf := List.any_eq_false.mp hnot m hmMem
                        have hle : ¬ (alloc.nextMeasureId ≤ m.id) := fun h => hf (decide_eq_true h)
                        omega
                      have hNewCNz : ∀ c ∈ newConcepts, c.id ≠ 0 := by
                        intro c hcMem
                        exact mapExcept_forall_ok
                          (fun k : Fin j.concepts.length =>
                            lowerJsonConceptToRaw _ (alloc.nextConceptId + k.val) j.concepts[k.val])
                          (fun r : RawConceptDef => r.id ≠ 0)
                          (fun k r hr => by
                            unfold lowerJsonConceptToRaw at hr
                            split at hr
                            · cases hr
                            · split at hr
                              · cases hr
                              · split at hr
                                · cases hr
                                · dsimp only at hr
                                  split at hr
                                  · cases hr
                                  · split at hr
                                    · cases hr
                                    · injection hr with hrEq; subst hrEq
                                      dsimp only [alloc, nextC]; omega)
                          (List.finRange j.concepts.length) newConcepts hNewC c hcMem
                      refine ⟨rfl, hMonoM, hMonoC, ?_, ?_, ?_, ?_, hValidE, hVal⟩
                      · intro i
                        rcases hRevM i with ⟨m, hmMem, hid, _⟩
                        dsimp only [LexiconImportAsset.ofBuilt] at hid ⊢
                        rw [hid]
                        rcases List.mem_append.mp hmMem with hOld | hNew
                        · exact hImpMNz m hOld
                        · rcases List.mem_map.mp hNew with ⟨k, _, rfl⟩
                          dsimp only [alloc, nextM]; omega
                      · intro k
                        rcases hRevC k with ⟨c, hcMem, hid, _⟩
                        dsimp only [LexiconImportAsset.ofBuilt] at hid ⊢
                        rw [hid]
                        rcases List.mem_append.mp hcMem with hOld | hNew
                        · exact hImpCNz c hOld
                        · exact hNewCNz c hNew
                      · intro imp himp
                        rcases hImps imp himp with ⟨hCtxI, hMI, hCI⟩
                        refine ⟨hCtxI, ?_, ?_⟩
                        · intro i
                          exact hFwdM _ (List.mem_append_left _ (hMI i))
                        · intro k
                          exact hFwdC _ (List.mem_append_left _ (hCI k))
                      · intro k
                        have hkMem : ({ id := alloc.nextMeasureId + k.val, name := j.measures[k.val] } : RawMeasureDef) ∈
                            impState.measures ++
                              (List.finRange j.measures.length).map (fun i =>
                                { id := alloc.nextMeasureId + i.val, name := j.measures[i.val] }) :=
                          List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
                        rcases hFwdM _ hkMem with ⟨i', hid', hname'⟩
                        refine ⟨i', hname', ?_⟩
                        intro imp himp i
                        rcases hImps imp himp with ⟨_, hMI, _⟩
                        have hlt := hImpMBound _ (hMI i)
                        dsimp only [LexiconImportAsset.ofBuilt] at hlt hid' ⊢
                        rw [hid']
                        omega

/-- `LoadJson` on both `LexiconBuilder` and `GraphBuilder` replaces staged authored content
atomically and rolls back on failure:

1. Accepted `LoadJson` calls reset `lastError` on entry and commit candidate staged content only
   after full validation succeeds; any syntax, schema, or semantic failure preserves prior staged
   authored content (and ID allocator state on `LexiconBuilder`) while recording a new structured
   validation error in `lastError` when validation fails. Read-only queries (`GetLastError` and
   `GetInstanceNode`) preserve `lastError`.
2. `LexiconBuilder.LoadJson` (with optional pre-compiled `imports`) enforces same-`Context`
   ownership, merges imports while preserving Context-global symbol IDs (idempotent on diamond
   re-imports, rejecting distinct-ID name collisions), accepts unnamed positional parameters that
   omit `"name"` (requiring any explicitly supplied `"name"` to be non-empty), allocates fresh
   monotonic IDs only for newly declared JSON symbols, and preserves both the ID allocator state
   and prior staged lexicon content on any error.
3. `GraphBuilder.LoadJson` preserves the owning `Context` and target `Lexicon`, enforces `Context`
   ownership on all external `Graph` assets, and stages a buildable graph on success while
   preserving prior staged graph content on any error. -/
@[ogmr_prop iface_json_codec 50 "Atomic Builder LoadJson Replacement"]
theorem json_builder_load_atomic_sound :
    (∀ {S R : Type} (load : Except JsonErrorCode (S × R)) (cur : S),
      (∀ w s', atomicLoadStage load cur = (.ok w, s') → load = .ok (s', w)) ∧
      (∀ e s', atomicLoadStage load cur = (.error e, s') → s' = cur)) ∧
    (∀ (alloc : ContextIdAlloc) (cur : LexiconBuilderState) (j : JsonLexicon)
       (imports : List LexiconImportAsset),
      (∀ alloc' b', lexiconBuilderLoadJsonStage alloc cur j imports = (.ok (), (alloc', b')) →
        b'.contextId = cur.contextId ∧
        WellFormedBuilder b' ∧
        alloc'.contextId = alloc.contextId ∧
        alloc'.nextMeasureId = alloc.nextMeasureId + j.measures.length ∧
        alloc'.nextConceptId = alloc.nextConceptId + j.concepts.length ∧
        (∀ imp ∈ imports,
          imp.contextId = cur.contextId ∧
          (∀ i : Fin imp.nM, { id := imp.mIds i, name := imp.clex.lexicon.measureNames i } ∈ b'.measures) ∧
          (∀ k : Fin imp.nC,
            let cd := imp.clex.lexicon.concepts k
            { id := imp.cIds k, name := cd.name
            , allowedMeasures := cd.allowedMeasures.map imp.mIds
            , params := cd.params } ∈ b'.concepts)) ∧
        ∃ bl : BuiltLexicon, lexiconBuilderBuild b' = .ok bl) ∧
      (∀ e st', lexiconBuilderLoadJsonStage alloc cur j imports = (.error e, st') → st' = (alloc, cur))) ∧
    (∀ {nM nC : Nat} (cur : GraphBuilderState nM nC)
       (extGraphs : List (String × NamedCompiledGraph)) (jg : JsonGraph)
       (mIds : Fin nM → Nat) (cIds : Fin nC → Nat),
      (∀ gb', graphBuilderLoadJsonStage cur extGraphs jg mIds cIds = (.ok (), gb') →
        gb'.contextId = cur.contextId ∧ gb'.clex = cur.clex ∧
        GraphBuilderInv gb' ∧
        (∀ p ∈ extGraphs, p.2.contextId = cur.contextId ∧ p.2.asset.contextId = cur.contextId) ∧
        ∃ asset : GraphAsset nM nC,
          graphBuilderBuild gb' = .ok asset ∧
          GraphAssetInv asset ∧
          validateAuthoringGraph gb'.clex asset.authored = true ∧
          (∀ cg, asset.compiled = some cg → CoreGraphValid cg ∧ CoreGraphWellTyped gb'.clex cg)) ∧
      (∀ e gb', graphBuilderLoadJsonStage cur extGraphs jg mIds cIds = (.error e, gb') → gb' = cur)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ load cur
    refine ⟨?_, ?_⟩
    · intro w s' h; cases load with
      | error _ => simp [atomicLoadStage] at h
      | ok p => cases p; simp only [atomicLoadStage, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro e s' h; cases load with
      | ok p => cases p; simp [atomicLoadStage] at h
      | error _ => simp only [atomicLoadStage, Prod.mk.injEq, Except.error.injEq] at h; exact h.2.symm
  · intro alloc cur j imports
    refine ⟨?_, ?_⟩
    · intro alloc' b' h
      unfold lexiconBuilderLoadJsonStage at h
      cases hp : prepareStagedLexicon alloc cur.contextId j imports with
      | error _ => simp [hp, atomicLoadStage] at h
      | ok st =>
        rcases st with ⟨alloc0, b0⟩
        simp only [hp] at h
        cases hb : lexiconBuilderBuild b0 with
        | error _ => simp [hb, atomicLoadStage] at h
        | ok bl =>
          simp only [hb, atomicLoadStage, Prod.mk.injEq, true_and] at h
          rcases h with ⟨rfl, rfl⟩
          have hwf : WellFormedBuilder b0 := wellFormed_of_lexiconBuilderBuild b0 bl hb
          unfold prepareStagedLexicon at hp
          cases hm : mergeImportedLexiconsAux (lexiconBuilderCreate cur.contextId) imports with
          | error _ => simp [hm] at hp
          | ok impState =>
            simp only [hm] at hp
            split at hp
            · cases hp
            · split at hp
              · cases hp
              · split at hp
                · cases hp
                · split at hp
                  · cases hp
                  · split at hp
                    · cases hp
                    · split at hp
                      · cases hp
                      · rename_i newConvs _
                        split at hp
                        · cases hp
                        · rename_i newConcepts _
                          simp only [Except.ok.injEq, Prod.mk.injEq] at hp
                          rcases hp with ⟨rfl, rfl⟩
                          rcases mergeImportedLexiconsAux_spec imports (lexiconBuilderCreate cur.contextId) impState hm with
                            ⟨_, _, _, hImps⟩
                          refine ⟨rfl, hwf, rfl, rfl, rfl, ?_, ⟨bl, hb⟩⟩
                          intro imp himp
                          rcases hImps imp himp with ⟨hCtxI, hMI, hCI⟩
                          exact ⟨hCtxI,
                            fun i => List.mem_append_left _ (hMI i),
                            fun k => List.mem_append_left _ (hCI k)⟩
    · intro e st' h
      unfold lexiconBuilderLoadJsonStage at h
      cases hp : prepareStagedLexicon alloc cur.contextId j imports with
      | error _ => simp only [hp, atomicLoadStage, Prod.mk.injEq] at h; exact h.2.symm
      | ok st =>
        rcases st with ⟨_, b0⟩
        simp only [hp] at h
        cases hb : lexiconBuilderBuild b0 with
        | error _ => simp only [hb, atomicLoadStage, Prod.mk.injEq] at h; exact h.2.symm
        | ok _ => simp [hb, atomicLoadStage] at h
  · intro _ _ cur extGraphs jg mIds cIds
    refine ⟨?_, ?_⟩
    · intro gb' h
      unfold graphBuilderLoadJsonStage at h
      cases htb : lowerJsonGraphToBuilder cur.contextId cur.clex extGraphs jg mIds cIds with
      | error _ => simp [htb, atomicLoadStage] at h
      | ok p =>
        rcases p with ⟨gb0, a0⟩
        simp only [htb, atomicLoadStage, Prod.mk.injEq, true_and] at h
        subst h
        unfold lowerJsonGraphToBuilder at htb
        dsimp only at htb
        split at htb
        · cases htb
        · split at htb
          · cases htb
          · cases hext : extGraphs.all (fun p => validExtGraphEntry cur.contextId p.2) with
            | false => simp [hext] at htb
            | true =>
              simp only [hext, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htb
              have hextCtx : ∀ p ∈ extGraphs, p.2.contextId = cur.contextId ∧ p.2.asset.contextId = cur.contextId := by
                intro p hp
                have hall := List.all_eq_true.mp hext p hp
                unfold validExtGraphEntry at hall
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
                exact hall.1.1.1
              have hextVal : ∀ p ∈ extGraphs, validateAuthoringGraph p.2.asset.clex p.2.asset.authored = true := by
                intro p hp
                have hall := List.all_eq_true.mp hext p hp
                unfold validExtGraphEntry at hall
                simp only [Bool.and_eq_true] at hall
                exact hall.2
              have hs := lowerJsonGraphAux_sound cur.contextId cur.clex mIds cIds extGraphs hextVal
                (maxJsonGraphDepth + 1) [] [] [] jg gb0 a0 htb
              refine ⟨hs.1, hs.2.1, hs.2.2.1, hextCtx, a0, hs.2.2.2.1, hs.2.2.2.2.1, ?_, ?_⟩
              · rw [hs.2.1]; exact hs.2.2.2.2.2.2.2.2.1
              · intro cg hcg; rw [hs.2.1]
                have hcore := hs.2.2.2.2.2.2.2.2.2.2.2.1 cg hcg
                exact ⟨hcore.2.1, hcore.2.2⟩
    · intro e gb' h
      unfold graphBuilderLoadJsonStage at h
      cases htb : lowerJsonGraphToBuilder cur.contextId cur.clex extGraphs jg mIds cIds with
      | error _ => simp only [htb, atomicLoadStage, Prod.mk.injEq] at h; exact h.2.symm
      | ok p => rcases p with ⟨_, _⟩; simp [htb, atomicLoadStage] at h

private def normJsonBwOpt : Option Rat → Option Rat
  | some b => if b = 0 then none else some b
  | none   => none

mutual
/-- Recursively normalizes every channel bandwidth `some 0` to `none` (`+∞`) across both top-level
    channels and all arbitrarily nested inline `subgraphs`. -/
private def normJsonGraphBw : JsonGraph → JsonGraph
  | .mk subgraphs nodes instances channels =>
    .mk (normJsonSubgraphsBw subgraphs) nodes instances
      (channels.map fun c => { c with bandwidth := normJsonBwOpt c.bandwidth })

private def normJsonSubgraphsBw : List (String × JsonGraph) → List (String × JsonGraph)
  | [] => []
  | (name, g) :: rest => (name, normJsonGraphBw g) :: normJsonSubgraphsBw rest
end

private def normEnclosingScopesBw
    (scopes : List (List String × List (String × JsonGraph))) :
    List (List String × List (String × JsonGraph)) :=
  scopes.map (fun p => (p.1, normJsonSubgraphsBw p.2))

private theorem normJsonGraphBw_nodes (jg : JsonGraph) :
    (normJsonGraphBw jg).nodes = jg.nodes := by
  cases jg; rfl

private theorem normJsonSubgraphsBw_map_fst :
    ∀ (subs : List (String × JsonGraph)),
      (normJsonSubgraphsBw subs).map Prod.fst = subs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => by
    simp only [normJsonSubgraphsBw, List.map_cons, normJsonSubgraphsBw_map_fst rest]

private theorem find?_normJsonSubgraphsBw (name : String) :
    ∀ (entries : List (String × JsonGraph)),
      (normJsonSubgraphsBw entries).find? (fun p => decide (p.1 = name)) =
      (entries.find? (fun p => decide (p.1 = name))).map (fun p => (p.1, normJsonGraphBw p.2))
  | [] => rfl
  | (k, g) :: rest => by
    simp only [normJsonSubgraphsBw, List.find?]
    cases decide (k = name) with
    | true  => rfl
    | false => exact find?_normJsonSubgraphsBw name rest

private theorem lookupLexicalSubgraph_normBw (name : String) :
    ∀ (scopes : List (List String × List (String × JsonGraph))),
      lookupLexicalSubgraph name (normEnclosingScopesBw scopes) =
      (lookupLexicalSubgraph name scopes).map (fun r =>
        (r.1, normJsonGraphBw r.2.1, normEnclosingScopesBw r.2.2))
  | [] => rfl
  | (sPath, entries) :: outer => by
    simp only [normEnclosingScopesBw, List.map_cons, lookupLexicalSubgraph,
               find?_normJsonSubgraphsBw name entries]
    cases entries.find? (fun p => decide (p.1 = name)) with
    | some pair => rfl
    | none => exact lookupLexicalSubgraph_normBw name outer

private theorem lowerJsonChannel_bandwidth_sound {nM nC : Nat}
    (localNodes : List JsonNode)
    (instances : List JsonGraphInstance)
    (resolvedInsts : List NamedCompiledGraph)
    (instRecords : List GraphInstanceRecord)
    (stagedNodes : List (StagedNode nM nC))
    (hInstLen : resolvedInsts.length = instances.length)
    (hRecLen : instRecords.length = instances.length)
    (jc : JsonChannel) :
    lowerJsonChannel localNodes instances resolvedInsts instRecords stagedNodes hInstLen hRecLen
      { jc with bandwidth := normJsonBwOpt jc.bandwidth } =
    lowerJsonChannel localNodes instances resolvedInsts instRecords stagedNodes hInstLen hRecLen jc ∧
    (∀ sc, lowerJsonChannel localNodes instances resolvedInsts instRecords stagedNodes hInstLen hRecLen jc = .ok sc →
      validInternalBandwidth sc.desc.bandwidth = true) ∧
    (∀ uId vId b,
      resolveJsonEndpoint localNodes instances resolvedInsts instRecords hInstLen hRecLen jc.fromEnd = .ok uId →
      resolveJsonEndpoint localNodes instances resolvedInsts instRecords hInstLen hRecLen jc.toEnd = .ok vId →
      jc.bandwidth = some b → b < 0 →
      lowerJsonChannel localNodes instances resolvedInsts instRecords stagedNodes hInstLen hRecLen jc = .error .valueOutOfRange) := by
  refine ⟨?_, fun sc hok => (lowerJsonChannel_ok_bounds _ _ _ _ _ _ _ jc sc hok).2.2.2.2.1, ?_⟩
  · unfold lowerJsonChannel
    cases resolveJsonEndpoint localNodes instances resolvedInsts instRecords hInstLen hRecLen jc.fromEnd with
    | error _ => rfl
    | ok uId =>
      cases resolveJsonEndpoint localNodes instances resolvedInsts instRecords hInstLen hRecLen jc.toEnd with
      | error _ => rfl
      | ok vId =>
        cases hb : jc.bandwidth with
        | none => rfl
        | some b =>
          by_cases hz : b = 0
          · subst hz
            simp [normJsonBwOpt, validAuthoringBandwidth, normalizeAuthoringBandwidth]
          · simp [normJsonBwOpt, hz]
  · intro uId vId b h1 h2 hbw hneg
    unfold lowerJsonChannel
    have hnotle : ¬ ((0 : Rat) ≤ b) := Rat.not_le.mpr hneg
    simp [h1, h2, hbw, validAuthoringBandwidth, hnotle]

private theorem mapExcept_eq_of_pointwise {α β ε : Type} (f1 f2 : α → Except ε β)
    (h : ∀ x, f1 x = f2 x) : ∀ xs : List α, mapExcept f1 xs = mapExcept f2 xs
  | [] => rfl
  | x :: xs => by simp only [mapExcept, h x, mapExcept_eq_of_pointwise f1 f2 h xs]

private theorem mapExcept_normJsonSubgraphsBw {β ε : Type}
    (f1 f2 : String × JsonGraph → Except ε β)
    (h : ∀ name g, f1 (name, normJsonGraphBw g) = f2 (name, g)) :
    ∀ subs : List (String × JsonGraph),
      mapExcept f1 (normJsonSubgraphsBw subs) = mapExcept f2 subs
  | [] => rfl
  | (name, g) :: rest => by
    simp only [normJsonSubgraphsBw, mapExcept, h name g, mapExcept_normJsonSubgraphsBw f1 f2 h rest]

private theorem lowerJsonGraphAux_normBw {nM nC : Nat}
    (ctxId : Nat) (clex : CompiledLexicon nM nC)
    (mIds : Fin nM → Nat) (cIds : Fin nC → Nat)
    (extGraphs : List (String × NamedCompiledGraph)) :
    ∀ (fuel : Nat)
      (enclosingScopes : List (List String × List (String × JsonGraph)))
      (myPath : List String)
      (visiting : List (List String × String))
      (jg : JsonGraph),
      lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel
        (normEnclosingScopesBw enclosingScopes) myPath visiting (normJsonGraphBw jg) =
      lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel
        enclosingScopes myPath visiting jg := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel ih =>
    intro enclosingScopes myPath visiting jg
    cases jg with
    | mk subgraphs nodes instances channels =>
      unfold normJsonGraphBw lowerJsonGraphAux
      dsimp only
      rw [normJsonSubgraphsBw_map_fst subgraphs]
      split
      · rfl
      · split
        · rfl
        · have hSubsEq :
              mapExcept
                (fun entry : String × JsonGraph =>
                  if visiting.contains (myPath, entry.1) then Except.error JsonErrorCode.validationFailed
                  else match lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel
                        ((myPath, normJsonSubgraphsBw subgraphs) :: normEnclosingScopesBw enclosingScopes)
                        (entry.1 :: myPath) ((myPath, entry.1) :: visiting) entry.2 with
                    | .error e => .error e
                    | .ok (_, subAsset) =>
                      .ok (entry.1,
                        ({ contextId := ctxId, srcNM := nM, srcNC := nC, srcLex := clex
                         , srcMIds := mIds, srcCIds := cIds, asset := subAsset
                         , localNodeNames := entry.2.nodes.map (·.name) } : NamedCompiledGraph)))
                (normJsonSubgraphsBw subgraphs) =
              mapExcept
                (fun entry : String × JsonGraph =>
                  if visiting.contains (myPath, entry.1) then Except.error JsonErrorCode.validationFailed
                  else match lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel
                        ((myPath, subgraphs) :: enclosingScopes)
                        (entry.1 :: myPath) ((myPath, entry.1) :: visiting) entry.2 with
                    | .error e => .error e
                    | .ok (_, subAsset) =>
                      .ok (entry.1,
                        ({ contextId := ctxId, srcNM := nM, srcNC := nC, srcLex := clex
                         , srcMIds := mIds, srcCIds := cIds, asset := subAsset
                         , localNodeNames := entry.2.nodes.map (·.name) } : NamedCompiledGraph)))
                subgraphs := by
            apply mapExcept_normJsonSubgraphsBw
            intro sName subG
            dsimp only
            split
            · rfl
            · have hrec := ih ((myPath, subgraphs) :: enclosingScopes)
                (sName :: myPath) ((myPath, sName) :: visiting) subG
              change (match lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel
                        (normEnclosingScopesBw ((myPath, subgraphs) :: enclosingScopes))
                        (sName :: myPath) ((myPath, sName) :: visiting) (normJsonGraphBw subG) with
                | Except.error e => Except.error e
                | Except.ok (_, subAsset) =>
                  Except.ok (sName,
                    ({ contextId := ctxId, srcNM := nM, srcNC := nC, srcLex := clex
                     , srcMIds := mIds, srcCIds := cIds, asset := subAsset
                     , localNodeNames := (normJsonGraphBw subG).nodes.map JsonNode.name } : NamedCompiledGraph))) = _
              rw [hrec, normJsonGraphBw_nodes]
          rw [hSubsEq]
          cases hlc : mapExcept _ subgraphs with
          | error _ => rfl
          | ok localCompiled =>
            dsimp only
            split
            · rfl
            · split
              · rfl
              · cases mapExcept (lowerJsonNode clex) nodes with
                | error _ => rfl
                | ok localNodeDefs =>
                  dsimp only
                  split
                  · rfl
                  · split
                    · rfl
                    · have hInstFnEq :
                          (fun inst : JsonGraphInstance =>
                            if inst.graph.isEmpty then Except.error JsonErrorCode.valueOutOfRange
                            else match localCompiled.find? (fun p => decide (p.1 = inst.graph)) with
                              | some (_, ng) => Except.ok ng
                              | none =>
                                match lookupLexicalSubgraph inst.graph (normEnclosingScopesBw enclosingScopes) with
                                | some (key, subG, ownerScopes) =>
                                  if visiting.contains key then Except.error JsonErrorCode.validationFailed
                                  else match lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel
                                        ownerScopes (key.2 :: key.1) (key :: visiting) subG with
                                    | Except.error e => Except.error e
                                    | Except.ok (_, subAsset) =>
                                      Except.ok ({ contextId := ctxId, srcNM := nM, srcNC := nC, srcLex := clex
                                                 , srcMIds := mIds, srcCIds := cIds, asset := subAsset
                                                 , localNodeNames := subG.nodes.map (·.name) } : NamedCompiledGraph)
                                | none =>
                                  match extGraphs.find? (fun p => decide (p.1 = inst.graph)) with
                                  | some (_, ng) => Except.ok ng
                                  | none => Except.error JsonErrorCode.unresolvedRef) =
                          (fun inst : JsonGraphInstance =>
                            if inst.graph.isEmpty then Except.error JsonErrorCode.valueOutOfRange
                            else match localCompiled.find? (fun p => decide (p.1 = inst.graph)) with
                              | some (_, ng) => Except.ok ng
                              | none =>
                                match lookupLexicalSubgraph inst.graph enclosingScopes with
                                | some (key, subG, ownerScopes) =>
                                  if visiting.contains key then Except.error JsonErrorCode.validationFailed
                                  else match lowerJsonGraphAux ctxId clex mIds cIds extGraphs fuel
                                        ownerScopes (key.2 :: key.1) (key :: visiting) subG with
                                    | Except.error e => Except.error e
                                    | Except.ok (_, subAsset) =>
                                      Except.ok ({ contextId := ctxId, srcNM := nM, srcNC := nC, srcLex := clex
                                                 , srcMIds := mIds, srcCIds := cIds, asset := subAsset
                                                 , localNodeNames := subG.nodes.map (·.name) } : NamedCompiledGraph)
                                | none =>
                                  match extGraphs.find? (fun p => decide (p.1 = inst.graph)) with
                                  | some (_, ng) => Except.ok ng
                                  | none => Except.error JsonErrorCode.unresolvedRef) := by
                        funext inst
                        split
                        · rfl
                        · cases localCompiled.find? (fun p => decide (p.1 = inst.graph)) with
                          | some _ => rfl
                          | none =>
                            rw [lookupLexicalSubgraph_normBw inst.graph enclosingScopes]
                            cases lookupLexicalSubgraph inst.graph enclosingScopes with
                            | none => rfl
                            | some triple =>
                              rcases triple with ⟨key, subG, ownerScopes⟩
                              dsimp only [Option.map_some]
                              split
                              · rfl
                              · rw [ih ownerScopes (key.2 :: key.1) (key :: visiting) subG, normJsonGraphBw_nodes]
                      rw [hInstFnEq]
                      split
                      · rfl
                      · rename_i resolvedInsts hr
                        split
                        · rfl
                        · rename_i gbInst hst
                          have hChEq :
                              mapExcept (lowerJsonChannel nodes instances resolvedInsts gbInst.instances gbInst.nodes
                                (mapExcept_length _ _ _ hr)
                                (by have h := stageResolvedInstances_instances_length mIds cIds resolvedInsts _ gbInst hst
                                    simpa [mapExcept_length _ _ _ hr] using h))
                                (channels.map fun c => { c with bandwidth := normJsonBwOpt c.bandwidth }) =
                              mapExcept (lowerJsonChannel nodes instances resolvedInsts gbInst.instances gbInst.nodes
                                (mapExcept_length _ _ _ hr)
                                (by have h := stageResolvedInstances_instances_length mIds cIds resolvedInsts _ gbInst hst
                                    simpa [mapExcept_length _ _ _ hr] using h))
                                channels := by
                            rw [mapExcept_map]
                            exact mapExcept_eq_of_pointwise _ _
                              (fun c => (lowerJsonChannel_bandwidth_sound nodes instances resolvedInsts _ _ _ _ c).1)
                              channels
                          rw [hChEq]

/-- Surface JSON bandwidth lowering invariants over arbitrarily nested recursive `JsonGraph`s:
    1. Recursively normalizing `bandwidth = some 0` to `bandwidth = none` (`Bandwidth.infinite`)
       on any top-level or nested-subgraph channel lowers identically to the original `JsonGraph`.
    2. Every edge produced by `lowerJsonGraph` satisfies Core IR `validInternalBandwidth`. -/
theorem json_bandwidth_lowering_sound {nM nC : Nat} (clex : CompiledLexicon nM nC) :
    (∀ (extGraphs : List (String × NamedCompiledGraph)) (jg : JsonGraph)
       (ctxId : Nat) (mIds : Fin nM → Nat) (cIds : Fin nC → Nat),
      lowerJsonGraph clex extGraphs (normJsonGraphBw jg) ctxId mIds cIds =
      lowerJsonGraph clex extGraphs jg ctxId mIds cIds) ∧
    (∀ (extGraphs : List (String × NamedCompiledGraph)) (jg : JsonGraph) (asset : GraphAsset nM nC)
       (ctxId : Nat) (mIds : Fin nM → Nat) (cIds : Fin nC → Nat),
      lowerJsonGraph clex extGraphs jg ctxId mIds cIds = .ok asset →
      ∀ e ∈ asset.authored.edges, validInternalBandwidth e.bandwidth = true) := by
  refine ⟨?_, ?_⟩
  · intro extGraphs jg ctxId mIds cIds
    have hSubFst : (normJsonGraphBw jg).subgraphs.map Prod.fst = jg.subgraphs.map Prod.fst := by
      cases jg; exact normJsonSubgraphsBw_map_fst _
    have hTbEq : lowerJsonGraphToBuilder ctxId clex extGraphs (normJsonGraphBw jg) mIds cIds =
        lowerJsonGraphToBuilder ctxId clex extGraphs jg mIds cIds := by
      unfold lowerJsonGraphToBuilder
      dsimp only
      rw [hSubFst]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact lowerJsonGraphAux_normBw ctxId clex mIds cIds extGraphs
              (maxJsonGraphDepth + 1) [] [] [] jg
    unfold lowerJsonGraph
    rw [hTbEq]
  · intro extGraphs jg asset ctxId mIds cIds hok
    have hs := json_graph_lowering_sound clex extGraphs jg asset ctxId mIds cIds hok
    exact validateAuthoringGraph_edges_validInternalBandwidth clex asset.authored hs.2.2.2.2.2.1

/-! ## 5. Concrete Recursive Subgraph DAG, Cycle, Depth-Cap, Cross-Lexicon, & Import Oracle -/

namespace JsonCodecOracle

private def m0 : Fin 1 := ⟨0, by omega⟩
private def c0 : Fin 1 := ⟨0, by omega⟩

private def lex1 : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ => { name := "act", allowedMeasures := [m0] }

private def clex1 : CompiledLexicon 1 1 := compileLexiconChecked lex1

private def lexMana : Lexicon 1 0 where
  measureNames := fun _ => "mana"
  converts := []
  concepts := fun c => Fin.elim0 c

private def clexMana : CompiledLexicon 1 0 := compileLexiconChecked lexMana

private def lexHeat : Lexicon 1 0 where
  measureNames := fun _ => "heat"
  converts := []
  concepts := fun c => Fin.elim0 c

private def clexHeat : CompiledLexicon 1 0 := compileLexiconChecked lexHeat

private def lexHeatMana : Lexicon 2 0 where
  measureNames := fun i => if i.val = 0 then "heat" else "mana"
  converts := []
  concepts := fun c => Fin.elim0 c

private def clexHeatMana : CompiledLexicon 2 0 := compileLexiconChecked lexHeatMana

private def lexParam : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ =>
    { name := "gain", allowedMeasures := [m0], params := [{ name := "k", lo := some 0, hi := some 10 }] }

private def clexParam : CompiledLexicon 1 1 := compileLexiconChecked lexParam

private def lexTwoParam : Lexicon 2 1 where
  measureNames := fun i => if i.val = 0 then "a" else "b"
  converts := []
  concepts := fun _ =>
    { name := "gain", allowedMeasures := [⟨0, by omega⟩], params := [{ name := "k", lo := some 0, hi := some 10 }] }

private def clexTwoParam : CompiledLexicon 2 1 := compileLexiconChecked lexTwoParam

private def impManaCtx0 : LexiconImportAsset :=
  { contextId := 0, nM := 1, nC := 0, clex := clexMana, mIds := fun _ => 1, cIds := fun c => Fin.elim0 c }

private def impManaCtx10Id1 : LexiconImportAsset :=
  { contextId := 10, nM := 1, nC := 0, clex := clexMana, mIds := fun _ => 1, cIds := fun c => Fin.elim0 c }

private def impManaCtx10Id2 : LexiconImportAsset :=
  { contextId := 10, nM := 1, nC := 0, clex := clexMana, mIds := fun _ => 2, cIds := fun c => Fin.elim0 c }

private def impManaCtx10Id7 : LexiconImportAsset :=
  { contextId := 10, nM := 1, nC := 0, clex := clexMana, mIds := fun _ => 7, cIds := fun c => Fin.elim0 c }

private def impManaCtx99Id1 : LexiconImportAsset :=
  { contextId := 99, nM := 1, nC := 0, clex := clexMana, mIds := fun _ => 1, cIds := fun c => Fin.elim0 c }

private def allocCtx10Next2 : ContextIdAlloc :=
  { contextId := 10, nextMeasureId := 2, nextConceptId := 1 }

private def allocCtx10Next3 : ContextIdAlloc :=
  { contextId := 10, nextMeasureId := 3, nextConceptId := 1 }

private def emptyJsonLex : JsonLexicon :=
  { measures := [], conversions := [], concepts := [] }

private def manaLeafAsset : GraphAsset 1 0 :=
  { contextId := 10
  , clex := clexMana
  , nV := 1
  , authored := { nodes := fun _ => { measure := m0, threshold := 0, leak := 0 }, edges := [] }
  , nodeOrigins := fun _ => {}
  , edgeOrigins := []
  , instances := []
  , compiled := some (lowerGraph clexMana { nodes := fun _ => { measure := m0, threshold := 0, leak := 0 }, edges := [] }) }

private def ngManaCtx10 : NamedCompiledGraph :=
  { contextId := 10
  , srcNM := 1
  , srcNC := 0
  , srcLex := clexMana
  , srcMIds := fun _ => 1
  , srcCIds := fun c => Fin.elim0 c
  , asset := manaLeafAsset
  , localNodeNames := [] }

private def ngManaCtx10Id7 : NamedCompiledGraph :=
  { contextId := 10
  , srcNM := 1
  , srcNC := 0
  , srcLex := clexMana
  , srcMIds := fun _ => 7
  , srcCIds := fun c => Fin.elim0 c
  , asset := manaLeafAsset
  , localNodeNames := [] }

private def parentRefChildJson : JsonGraph :=
  .mk [] [] [{ graph := "child" }] []

private def lowerLexAssetAndComposeChild (j : JsonLexicon) (imports : List LexiconImportAsset)
    (ctxId : Nat) (child : NamedCompiledGraph) :
    Except JsonErrorCode (List (Nat × String) × Nat × Option Nat) :=
  match lowerJsonLexiconAsset j imports ctxId with
  | .error e => .error e
  | .ok target =>
    match lowerJsonGraphForAsset target [("child", child)] parentRefChildJson with
    | .error e => .error e
    | .ok asset =>
      let mTable := (List.finRange target.nM).map fun i =>
        (target.mIds i, target.clex.lexicon.measureNames i)
      let firstMId :=
        if h : 0 < asset.nV then some (target.mIds (asset.authored.nodes ⟨0, h⟩).measure)
        else none
      .ok (mTable, asset.nV, firstMId)

private def okOf {α : Type} : Except JsonErrorCode α → Option α
  | .ok a    => some a
  | .error _ => none

private def stageImportAndComposeChild (j : JsonLexicon) (imports : List LexiconImportAsset)
    (alloc : ContextIdAlloc) : Option (Nat × List (Nat × String) × Nat) :=
  match lexiconBuilderLoadJsonStage alloc (lexiconBuilderCreate 10) j imports with
  | (.ok (), (alloc', b')) =>
    match lexiconBuilderBuild b' with
    | .ok bl =>
      match lowerJsonGraph bl.clex [("child", ngManaCtx10)] parentRefChildJson 10 bl.mIds bl.cIds with
      | .ok asset =>
        some (alloc'.nextMeasureId, b'.measures.map (fun m => (m.id, m.name)), asset.nV)
      | .error _ => none
    | .error _ => none
  | (.error _, _) => none

private def leafZeroEntryJson : JsonGraph :=
  .mk [] [{ name := some "sink", concept := some "act" }] [] []

private def siblingDagJson : JsonGraph :=
  -- `mid` references sibling `leaf` declared AFTER `mid` (acyclic DAG in arbitrary order)
  let midJson : JsonGraph :=
    .mk []
      [{ name := some "r", measure := some "energy" }]
      [{ graph := "leaf", name := some "l" }]
      [{ fromEnd := .localNode (.name "r")
       , toEnd   := .instanceNode (.name "l") (.name "sink")
       , weight  := 1 }]
  .mk
    [("mid", midJson), ("leaf", leafZeroEntryJson)]
    [{ name := some "in", measure := some "energy" }]
    [{ graph := "mid", name := some "m" }, { graph := "leaf", name := some "l2" }]
    [{ fromEnd := .localNode (.name "in")
     , toEnd   := .instanceNode (.name "m") (.name "r")
     , weight  := 1 / 2 }
    ,{ fromEnd := .localNode (.name "in")
     , toEnd   := .instanceNode (.name "l2") (.name "sink")
     , weight  := 1 / 2 }]

private def mutualCycleJson : JsonGraph :=
  let gA : JsonGraph := .mk [] [] [{ graph := "B" }] []
  let gB : JsonGraph := .mk [] [] [{ graph := "A" }] []
  .mk [("A", gA), ("B", gB)] [] [{ graph := "A" }] []

private def mkDepthChain : Nat → JsonGraph
  | 0 => leafZeroEntryJson
  | k + 1 => .mk [("s", mkDepthChain k)] [] [{ graph := "s" }] []

private def errCodeOf {α : Type} : Except JsonErrorCode α → Option JsonErrorCode
  | .error e => some e
  | .ok _    => none

private def summaryOf {nM nC : Nat} : Except JsonErrorCode (GraphAsset nM nC) → Option (Nat × Nat × Bool)
  | .error _ => none
  | .ok a    => some (a.nV, a.entryCount, a.isExecutable)

private def firstNodeMeasureIdxOf {nM nC : Nat} : Except JsonErrorCode (GraphAsset nM nC) → Option Nat
  | .error _ => none
  | .ok a    => if h : 0 < a.nV then some (a.authored.nodes ⟨0, h⟩).measure.val else none

private def lexDimsOf : Except JsonErrorCode (Σ nM nC, CompiledLexicon nM nC) → Option (Nat × Nat)
  | .error _ => none
  | .ok ⟨nM, nC, _⟩ => some (nM, nC)

theorem recursive_dag_cycle_depth_and_zero_entry_verified :
    -- 0-node empty graph rejected with `.validationFailed`
    errCodeOf (lowerJsonGraph clex1 [] (.mk [] [] [] [])) = some .validationFailed ∧
    -- 0-entry reusable graph accepted with `nV = 1, entryCount = 0, isExecutable = false`
    summaryOf (lowerJsonGraph clex1 [] leafZeroEntryJson) = some (1, 0, false) ∧
    -- Sibling forward-ref + diamond DAG + mixed local/instance channels accepted
    summaryOf (lowerJsonGraph clex1 [] siblingDagJson) = some (4, 1, true) ∧
    -- Mutual cycle rejected with `.validationFailed`
    errCodeOf (lowerJsonGraph clex1 [] mutualCycleJson) = some .validationFailed ∧
    -- Duplicate subgraph name rejected with `.duplicateName`
    errCodeOf (lowerJsonGraph clex1 [] (.mk [("x", leafZeroEntryJson), ("x", leafZeroEntryJson)] [] [{ graph := "x" }] [])) =
      some .duplicateName ∧
    -- Depth 64 succeeds; depth 65 exceeds cap and returns `.validationFailed`
    summaryOf (lowerJsonGraph clex1 [] (mkDepthChain 64)) = some (1, 0, false) ∧
    errCodeOf (lowerJsonGraph clex1 [] (mkDepthChain 65)) = some .validationFailed ∧
    -- M-01: Foreign-Context external graph is REJECTED (`.validationFailed`)
    errCodeOf (lowerJsonGraph clexMana [("child", ngManaCtx10)] parentRefChildJson 99 (fun _ => 1) (fun c => Fin.elim0 c)) =
      some .validationFailed ∧
    -- M-01: Same-Context different-Lexicon external graph (`mana` at index 0 vs `heat` at index 0)
    -- is REJECTED (`.unresolvedRef`) rather than silently reinterpreted as `heat`
    errCodeOf (lowerJsonGraph clexHeat [("child", ngManaCtx10)] parentRefChildJson 10 (fun _ => 2) (fun c => Fin.elim0 c)) =
      some .unresolvedRef ∧
    -- M-01: Same-Context compatible cross-Lexicon external graph (`mana` Context ID 1 at child index 0
    -- -> parent `["heat", "mana"]` with Context IDs `[2, 1]`) SUCCEEDS and remaps node 1 to index 1 (`mana`)
    firstNodeMeasureIdxOf (lowerJsonGraph clexHeatMana [("child", ngManaCtx10)] parentRefChildJson 10
        (fun i => if i.val = 0 then 2 else 1) (fun c => Fin.elim0 c)) =
      some 1 ∧
    -- M-05: Missing `params` (`none`) on concept with `paramCount > 0` returns `.missingField`,
    -- whereas explicit empty positional array (`some (.positional [])`) returns `.validationFailed`
    errCodeOf (lowerJsonGraph clexParam [] (.mk [] [{ measure := some "energy", concept := some "gain", params := none }] [] [])) =
      some .missingField ∧
    errCodeOf (lowerJsonGraph clexParam [] (.mk [] [{ measure := some "energy", concept := some "gain", params := some (.positional []) }] [] [])) =
      some .validationFailed ∧
    summaryOf (lowerJsonGraph clexParam [] (.mk [] [{ measure := some "energy", concept := some "gain", params := some (.positional [5]) }] [] [])) =
      some (1, 0, false) ∧
    -- M-05 combined-error precedence: concept `gain` requiring 1 param and permitting only measure `a`,
    -- given disallowed measure `b` AND `params = none`, returns `.validationFailed` (NOT `.missingField`),
    -- matching `native/src/json.cpp` 1:1
    errCodeOf (lowerJsonGraph clexTwoParam [] (.mk [] [{ measure := some "b", concept := some "gain", params := none }] [] [])) =
      some .validationFailed ∧
    errCodeOf (lowerJsonGraph clexTwoParam [] (.mk [] [{ measure := some "a", concept := some "gain", params := none }] [] [])) =
      some .missingField ∧
    summaryOf (lowerJsonGraph clexTwoParam [] (.mk [] [{ measure := some "a", concept := some "gain", params := some (.positional [5]) }] [] [])) =
      some (1, 0, false) ∧
    -- N-05: `lowerJsonLexicon` with pre-compiled `LexiconImportAsset` `imports` resolves imported measures,
    -- rejects duplicate re-declaration (`.duplicateName`), and detects cross-import arbitrage (`.validationFailed`)
    lexDimsOf (lowerJsonLexicon
        { measures := ["fire"], conversions := [{ fromMeasure := "mana", toMeasure := "fire", rate := 2, loss := 0 }], concepts := [] }
        [impManaCtx0]) = some (2, 0) ∧
    errCodeOf (lowerJsonLexicon { measures := ["mana"], conversions := [], concepts := [] } [impManaCtx0]) =
      some .duplicateName ∧
    errCodeOf (lowerJsonLexicon
        { measures := ["fire"]
        , conversions := [{ fromMeasure := "mana", toMeasure := "fire", rate := 2, loss := 0 }
                         ,{ fromMeasure := "fire", toMeasure := "mana", rate := 1, loss := 0 }]
        , concepts := [] }
        [impManaCtx0]) = some .validationFailed ∧
    -- M-01 / N-05 Codex repro (a): importing `mana` at global ID 1 (`nextMId = 2`) into an empty
    -- JSON lexicon keeps `mana` at global ID 1 and `nextMId = 2` (NOT 2 and 3), and composing child
    -- graph `ngManaCtx10` referencing global ID 1 succeeds!
    stageImportAndComposeChild emptyJsonLex [impManaCtx10Id1] allocCtx10Next2 =
      some (2, [(1, "mana")], 1) ∧
    -- Diamond re-import of identical `(1, "mana")` is idempotent and preserves ID 1 and `nextMId = 2`
    stageImportAndComposeChild emptyJsonLex [impManaCtx10Id1, impManaCtx10Id1] allocCtx10Next2 =
      some (2, [(1, "mana")], 1) ∧
    -- Fresh global ID is allocated EXCLUSIVELY for newly declared `"fire"` (ID 2, `nextMId = 3`),
    -- while imported `"mana"` stays at global ID 1 and child graph `ngManaCtx10` composes cleanly
    stageImportAndComposeChild
        { measures := ["fire"], conversions := [{ fromMeasure := "mana", toMeasure := "fire", rate := 2, loss := 0 }], concepts := [] }
        [impManaCtx10Id1] allocCtx10Next2 =
      some (3, [(1, "mana"), (2, "fire")], 1) ∧
    -- M-01 / N-05 Codex repro (b): importing two lexicons with distinct global IDs for `"mana"`
    -- (ID 1 vs ID 2) fails with `.duplicateName` and preserves `(alloc, cur)` atomically
    errCodeOf (lexiconBuilderLoadJsonStage allocCtx10Next3 (lexiconBuilderCreate 10) emptyJsonLex
        [impManaCtx10Id1, impManaCtx10Id2]).1 = some .duplicateName ∧
    (lexiconBuilderLoadJsonStage allocCtx10Next3 (lexiconBuilderCreate 10) emptyJsonLex
        [impManaCtx10Id1, impManaCtx10Id2]).2 = (allocCtx10Next3, lexiconBuilderCreate 10) ∧
    errCodeOf (lowerJsonLexicon emptyJsonLex [impManaCtx10Id1, impManaCtx10Id2] 10) =
      some .duplicateName ∧
    -- M-01 / N-05 Codex repro (c): importing a foreign-Context lexicon fails with `.validationFailed`
    -- and preserves `(alloc, cur)` atomically
    errCodeOf (lexiconBuilderLoadJsonStage allocCtx10Next2 (lexiconBuilderCreate 10) emptyJsonLex
        [impManaCtx99Id1]).1 = some .validationFailed ∧
    (lexiconBuilderLoadJsonStage allocCtx10Next2 (lexiconBuilderCreate 10) emptyJsonLex
        [impManaCtx99Id1]).2 = (allocCtx10Next2, lexiconBuilderCreate 10) ∧
    errCodeOf (lowerJsonLexicon emptyJsonLex [impManaCtx99Id1] 10) =
      some .validationFailed ∧
    -- MAJOR-02 Codex sparse-ID repros through standalone `lowerJsonLexiconAsset` -> `lowerJsonGraphForAsset`:
    -- (1) Imported `mana` with sparse global ID `7` + child referencing `mana` ID `7` -> Accepted
    okOf (lowerLexAssetAndComposeChild emptyJsonLex [impManaCtx10Id7] 10 ngManaCtx10Id7) =
      some ([(7, "mana")], 1, some 7) ∧
    -- (2) Imported `mana` with sparse global ID `7` + child referencing `mana` ID `1`
    -- (same name `"mana"`, wrong Context-global ID) -> Rejected `.unresolvedRef`
    errCodeOf (lowerLexAssetAndComposeChild emptyJsonLex [impManaCtx10Id7] 10 ngManaCtx10) =
      some .unresolvedRef ∧
    -- (3) Imported `mana` with sparse global ID `7` + newly declared `"fire"` (allocated ID `8`)
    -- preserves sparse ID `7` for `"mana"`: child ID `7` Accepted, child ID `1` Rejected `.unresolvedRef`
    okOf (lowerLexAssetAndComposeChild
        { measures := ["fire"], conversions := [{ fromMeasure := "mana", toMeasure := "fire", rate := 2, loss := 0 }], concepts := [] }
        [impManaCtx10Id7] 10 ngManaCtx10Id7) =
      some ([(7, "mana"), (8, "fire")], 1, some 7) ∧
    errCodeOf (lowerLexAssetAndComposeChild
        { measures := ["fire"], conversions := [{ fromMeasure := "mana", toMeasure := "fire", rate := 2, loss := 0 }], concepts := [] }
        [impManaCtx10Id7] 10 ngManaCtx10) =
      some .unresolvedRef := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JsonCodecOracle

end OGMR
