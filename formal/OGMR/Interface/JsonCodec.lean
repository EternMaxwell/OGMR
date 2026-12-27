import OGMR.Theory.Lexicon
import OGMR.Runtime.Graph
import OGMR.Interface.Authoring
import OGMR.Spec.Attr

/-!
  # OGMR.Interface.JsonCodec — Tier 2 Typed JSON Interchange Codec & Round-Trip Completeness

  Typed JSON ASTs, deterministic lowering into Tier 0–1 Core representations (`CompiledLexicon`,
  validated `FlowGraph`, lowered `CoreGraph`), exact canonical exporters, and machine-checked
  soundness & exact round-trip completeness theorems.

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

/-- The typed JSON interchange model (`JsonLexicon`, `JsonPattern`, `JsonGraph`) defines
deterministic lowering to Core representations, atomic builder replacement, and canonical export:

1. Lexical JSON parsing and schema validation run before typed AST lowering, returning either a
   typed AST or a structured `JsonErrorCode` diagnostic.
2. Lowering (`lowerJsonLexicon`, `lowerJsonPattern`, `lowerJsonPatternGraph`, and `lowerJsonGraph`)
   resolves symbolic references across external and inline patterns, named instances, and
   inter-instance channels. It inherits unique bound measures when `measure` is omitted, decodes
   positional or named parameters, maps omitted, `null`, or `0` bandwidth to $+\infty$ (rejecting
   negative bandwidth with `valueOutOfRange`), and delegates static
   validation to Tier 0–1 Core validators.
3. Builder `LoadJson` operations replace staged state only when semantic validation succeeds; any
   error leaves prior builder state unchanged.
4. Canonical exporters (`exportJsonLexicon` and `exportJsonPattern`) emit measures, conversion
   edges, concept whitelists, named parameter ranges, 1-based node order, and channels so every
   compiled Lexicon and validated Pattern achieves an exact round-trip. -/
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
  params    : JsonParamValues := .positional []
  deriving DecidableEq, Repr

structure JsonChannel where
  fromNode  : JsonRef
  toNode    : JsonRef
  exit      : Option ExitKind := none
  weight    : Rat := 1
  bandwidth : Option Rat := none
  deriving DecidableEq, Repr

structure JsonPattern where
  nodes    : List JsonNode
  channels : List JsonChannel
  deriving DecidableEq, Repr

structure JsonGraphInstance where
  pattern : String
  name    : Option String := none
  deriving DecidableEq, Repr

structure JsonGraphChannel where
  fromInstance : JsonRef
  fromNode     : JsonRef
  exit         : Option ExitKind := none
  toInstance   : JsonRef
  toNode       : JsonRef
  weight       : Rat := 1
  bandwidth    : Option Rat := none
  deriving DecidableEq, Repr

structure JsonGraph where
  inlinePatterns : List (String × JsonPattern) := []
  instances      : List JsonGraphInstance
  channels       : List JsonGraphChannel
  deriving DecidableEq, Repr

/-- Named validated Pattern entry for modular `JsonGraph` resolution, carrying a compiled
    `FlowGraph` together with optional 1-based local node names (empty `[]` for external
    compiled Patterns whose compile-time local names are discarded). -/
structure NamedCompiledPattern (nM nC : Nat) where
  nV             : Nat
  graph          : FlowGraph nM nC nV
  localNodeNames : List (Option String) := []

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

private def findFinBy {α : Type} (p : α → Bool) : (xs : List α) → Option (Fin xs.length)
  | [] => none
  | x :: xs =>
    if p x then some ⟨0, Nat.zero_lt_succ _⟩
    else (findFinBy p xs).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private def resolveMeasureName (measures : List String) (mName : String) :
    Except JsonErrorCode (Fin measures.length) :=
  match findFinBy (fun m => decide (m = mName)) measures with
  | some m => .ok m
  | none   => .error .unresolvedRef

private def lowerJsonConversion (measures : List String) (jc : JsonConversion) :
    Except JsonErrorCode (ConvEdge measures.length Rat) :=
  match resolveMeasureName measures jc.fromMeasure, resolveMeasureName measures jc.toMeasure with
  | .ok u, .ok v =>
    if validConvEdgeParams jc.rate jc.loss then .ok { u := u, v := v, rate := jc.rate, loss := jc.loss }
    else .error .valueOutOfRange
  | .error e, _ => .error e
  | .ok _, .error e => .error e

private def lowerJsonConcept (measures : List String) (jc : JsonConcept) :
    Except JsonErrorCode (ConceptDef measures.length) :=
  if jc.name.isEmpty then .error .valueOutOfRange
  else match mapExcept (resolveMeasureName measures) jc.allowedMeasures with
  | .error e => .error e
  | .ok allowed =>
    if allowed.eraseDups.length != allowed.length then .error .duplicateName
    else
      let ps : List ParamRange := jc.params.map (fun p => { name := p.name, lo := p.lo, hi := p.hi })
      if !ps.all ParamRange.valid then .error .valueOutOfRange
      else if !uniqueNonEmptyParamNames ps then .error .duplicateName
      else .ok { name := jc.name, allowedMeasures := allowed, params := ps }

/-- Deterministically lowers a typed `JsonLexicon` into a sealed `CompiledLexicon`, validating
    unique non-empty Measure/Concept namespaces, `allowedMeasures`, `ParamRange` domains and
    unique non-empty parameter names, conversion edges, and Theorem 2 no-arbitrage via `compileLexicon`. -/
def lowerJsonLexicon (j : JsonLexicon) :
    Except JsonErrorCode (Σ (nM nC : Nat), CompiledLexicon nM nC) :=
  if j.measures.any String.isEmpty || (j.concepts.map (·.name)).any String.isEmpty then .error .valueOutOfRange
  else if !allNonEmptyDistinct j.measures || !allNonEmptyDistinct (j.concepts.map (·.name)) then .error .duplicateName
  else match mapExcept (lowerJsonConversion j.measures) j.conversions with
  | .error e => .error e
  | .ok convs =>
    match hc : mapExcept (lowerJsonConcept j.measures) j.concepts with
    | .error e => .error e
    | .ok cDefs =>
      let nM := j.measures.length
      let nC := j.concepts.length
      have hlen : cDefs.length = nC := mapExcept_length (lowerJsonConcept j.measures) j.concepts cDefs hc
      let lex : Lexicon nM nC :=
        { measureNames := fun i => j.measures[i.val]
        , converts     := convs
        , concepts     := fun k => cDefs[k.val]'(by rw [hlen]; exact k.isLt) }
      match compileLexicon lex with
      | some clex => .ok ⟨nM, nC, clex⟩
      | none      => .error .validationFailed

private def lookupMeasureByName {nM nC : Nat} (clex : CompiledLexicon nM nC) (name : String) :
    Option (Fin nM) :=
  (List.finRange nM).find? (fun m => decide (clex.lexicon.measureNames m = name))

private def lookupConceptByName {nM nC : Nat} (clex : CompiledLexicon nM nC) (name : String) :
    Option (Fin nC) :=
  (List.finRange nC).find? (fun c => decide ((clex.lexicon.concepts c).name = name))

private def resolveJsonParams {nM nC : Nat} (clex : CompiledLexicon nM nC)
    (conceptId : Option (Fin nC)) (pv : JsonParamValues) : Except JsonErrorCode (List Rat) :=
  match conceptId, pv with
  | none, .positional [] => .ok []
  | none, .named [] => .ok []
  | none, .positional (_ :: _) => .error .validationFailed
  | none, .named (_ :: _) => .error .unknownField
  | some c, .positional vals =>
    if vals.length == (clex.lexicon.concepts c).params.length then .ok vals else .error .validationFailed
  | some c, .named pairs =>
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
        | some mName => match lookupMeasureByName clex mName with | some m => .ok m | none => .error .unresolvedRef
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

private def lowerJsonChannel (nodes : List JsonNode) (jc : JsonChannel) :
    Except JsonErrorCode (EdgeDef nodes.length) :=
  match resolveNodeRef nodes jc.fromNode, resolveNodeRef nodes jc.toNode with
  | .error e, _ => .error e
  | .ok _, .error e => .error e
  | .ok u, .ok v =>
    let bw : Bandwidth Rat := match jc.bandwidth with | none => .infinite | some b => .finite b
    if !validChannelWeight jc.weight || !validAuthoringBandwidth bw then .error .valueOutOfRange
    else .ok { fromNode := u, toNode := v, exit := jc.exit, weight := jc.weight
             , bandwidth := normalizeAuthoringBandwidth bw }

private def lowerJsonPatternRaw {nM nC : Nat} (clex : CompiledLexicon nM nC) (j : JsonPattern) :
    Except JsonErrorCode (Σ nV : Nat, FlowGraph nM nC nV) :=
  let localNames := j.nodes.filterMap (·.name)
  if localNames.any String.isEmpty then .error .valueOutOfRange
  else if !allNonEmptyDistinct localNames then .error .duplicateName
  else match hn : mapExcept (lowerJsonNode clex) j.nodes with
  | .error e => .error e
  | .ok nDefs =>
    match mapExcept (lowerJsonChannel j.nodes) j.channels with
    | .error e => .error e
    | .ok eDefs =>
      let nV := j.nodes.length
      have hlen : nDefs.length = nV := mapExcept_length (lowerJsonNode clex) j.nodes nDefs hn
      .ok ⟨nV, { nodes := fun v => nDefs[v.val]'(by rw [hlen]; exact v.isLt), edges := eDefs }⟩

/-- Deterministically lowers a typed `JsonPattern` into a validated `FlowGraph`, resolving measure
    and concept names, auto-inheriting unique bound measures when `measure = none`, resolving
    positional or named parameters, resolving 1-based index or local node-name endpoints, decoding
    `bandwidth = none` or `some 0` to $+\infty$ (rejecting negative values), and validating via `validatePattern`. -/
def lowerJsonPattern {nM nC : Nat} (clex : CompiledLexicon nM nC) (j : JsonPattern) :
    Except JsonErrorCode (Σ nV : Nat, { g : FlowGraph nM nC nV // validatePattern clex g = true }) :=
  match lowerJsonPatternRaw clex j with
  | .error e => .error e
  | .ok ⟨nV, g⟩ =>
    if h : validatePattern clex g = true then .ok ⟨nV, ⟨g, h⟩⟩ else .error .validationFailed

/-- Deterministically lowers a direct runnable `JsonPattern` into a Core IR `CoreGraph`, enforcing
    full `validateGraph` (including $\ge 1$ automatic `IN` entry) before invoking `lowerGraph`. -/
def lowerJsonPatternGraph {nM nC : Nat} (clex : CompiledLexicon nM nC) (j : JsonPattern) :
    Except JsonErrorCode (Σ nV : Nat, CoreGraph nM nC (2 * nV)) :=
  match lowerJsonPatternRaw clex j with
  | .error e => .error e
  | .ok ⟨nV, g⟩ =>
    if validateGraph clex g then .ok ⟨nV, lowerGraph clex g⟩ else .error .validationFailed

private def lowerInlinePattern {nM nC : Nat} (clex : CompiledLexicon nM nC)
    (entry : String × JsonPattern) : Except JsonErrorCode (String × NamedCompiledPattern nM nC) :=
  match lowerJsonPattern clex entry.2 with
  | .error e => .error e
  | .ok ⟨nV, ⟨g, _⟩⟩ =>
    .ok (entry.1, { nV := nV, graph := g, localNodeNames := entry.2.nodes.map (·.name) })

private def resolveGraphInstance {nM nC : Nat}
    (registry : List (String × NamedCompiledPattern nM nC))
    (inst : JsonGraphInstance) : Except JsonErrorCode (NamedCompiledPattern nM nC) :=
  if inst.pattern.isEmpty then .error .valueOutOfRange
  else match registry.find? (fun p => decide (p.1 = inst.pattern)) with
    | some (_, pat) => .ok pat
    | none          => .error .unresolvedRef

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

private def resolvePatternNodeRef {nM nC : Nat} (pat : NamedCompiledPattern nM nC) :
    JsonRef → Except JsonErrorCode (Fin pat.nV)
  | .index oneBased =>
    if h : 1 ≤ oneBased ∧ oneBased ≤ pat.nV then .ok ⟨oneBased - 1, by omega⟩
    else .error .unresolvedRef
  | .name label =>
    if label.isEmpty then .error .valueOutOfRange
    else match findFinBy (fun optName => decide (optName = some label)) pat.localNodeNames with
      | some idx =>
        if h : idx.val < pat.nV then .ok ⟨idx.val, h⟩
        else .error .unresolvedRef
      | none => .error .unresolvedRef

private def lowerJsonGraphChannel {nM nC : Nat}
    (instances : List JsonGraphInstance)
    (resolvedPats : List (NamedCompiledPattern nM nC))
    (hlen : resolvedPats.length = instances.length)
    (jc : JsonGraphChannel) : Except JsonErrorCode WireDesc :=
  match resolveInstanceRef instances jc.fromInstance, resolveInstanceRef instances jc.toInstance with
  | .error e, _ => .error e
  | .ok _, .error e => .error e
  | .ok fi, .ok ti =>
    let fromPat := resolvedPats[fi.val]'(by rw [hlen]; exact fi.isLt)
    let toPat   := resolvedPats[ti.val]'(by rw [hlen]; exact ti.isLt)
    match resolvePatternNodeRef fromPat jc.fromNode, resolvePatternNodeRef toPat jc.toNode with
    | .error e, _ => .error e
    | .ok _, .error e => .error e
    | .ok fn, .ok tn =>
      let bw : Bandwidth Rat := match jc.bandwidth with | none => .infinite | some b => .finite b
      if !validChannelWeight jc.weight || !validAuthoringBandwidth bw then
        .error .valueOutOfRange
      else if !validChannelExit (fromPat.graph.nodes fn).conceptId.isSome jc.exit then
        .error .validationFailed
      else
        .ok { fromInstanceId := fi.val + 1
            , fromNodeId     := fn.val + 1
            , exitKind       := jc.exit
            , toInstanceId   := ti.val + 1
            , toNodeId       := tn.val + 1
            , weight         := jc.weight
            , bandwidth      := normalizeAuthoringBandwidth bw }

/-- Deterministically lowers a modular `JsonGraph` (combining an external registry of named
    validated patterns and optional `inlinePatterns`) into a `Composition nM nC`, rejecting
    empty/duplicate pattern names, empty `instances`, duplicate non-empty instance names,
    unresolved pattern/instance/node references, out-of-range weights/bandwidths, and
    incompatible `exit` disciplines. -/
def lowerJsonGraphComposition {nM nC : Nat}
    (clex : CompiledLexicon nM nC)
    (extPats : List (String × NamedCompiledPattern nM nC))
    (jg : JsonGraph) : Except JsonErrorCode (Composition nM nC) :=
  let allPatNames := extPats.map Prod.fst ++ jg.inlinePatterns.map Prod.fst
  if allPatNames.any String.isEmpty then .error .valueOutOfRange
  else if !allNonEmptyDistinct allPatNames then .error .duplicateName
  else if !extPats.all (fun p => validatePattern clex p.2.graph) then .error .validationFailed
  else match mapExcept (lowerInlinePattern clex) jg.inlinePatterns with
  | .error e => .error e
  | .ok inlPats =>
    let registry := extPats ++ inlPats
    if jg.instances.isEmpty then .error .valueOutOfRange
    else
      let instNames := jg.instances.filterMap (·.name)
      if instNames.any String.isEmpty then .error .valueOutOfRange
      else if !allNonEmptyDistinct instNames then .error .duplicateName
      else match hr : mapExcept (resolveGraphInstance registry) jg.instances with
      | .error e => .error e
      | .ok resolvedPats =>
        have hlen : resolvedPats.length = jg.instances.length :=
          mapExcept_length (resolveGraphInstance registry) jg.instances resolvedPats hr
        match mapExcept (lowerJsonGraphChannel jg.instances resolvedPats hlen) jg.channels with
        | .error e => .error e
        | .ok wires =>
          let compInsts : List (PatternInstance nM nC) :=
            resolvedPats.map fun pat =>
              { nV := pat.nV, pattern := { nodes := pat.graph.nodes, edges := pat.graph.edges } }
          .ok { instances := compInsts, wires := wires }

/-- Deterministically resolves, flattens, validates, and lowers a modular `JsonGraph` into a
    Core IR `CoreGraph` by delegating the resolved `Composition` to `compileComposition`. -/
def lowerJsonGraph {nM nC : Nat}
    (clex : CompiledLexicon nM nC)
    (extPats : List (String × NamedCompiledPattern nM nC))
    (jg : JsonGraph) : Except JsonErrorCode (Σ nV : Nat, CoreGraph nM nC (2 * nV)) :=
  match lowerJsonGraphComposition clex extPats jg with
  | .error e => .error e
  | .ok comp =>
    match compileComposition clex comp with
    | some cg => .ok ⟨compTotalNodes comp.instances, cg⟩
    | none    => .error .validationFailed

/-! ## 2B. Pure Atomic Builder JSON Replacement & Failure Rollback Transitions -/

/-- Pure atomic-replace staging combinator: computes candidate replacement state `next` and
    validation witness `R` outside `cur`, committing `next` strictly on `.ok (next, witness)`
    and identically preserving `cur` on any `.error e`. -/
def atomicLoadStage {S R : Type} (load : Except JsonErrorCode (S × R)) (cur : S) :
    Except JsonErrorCode R × S :=
  match load with
  | .ok (next, witness) => (.ok witness, next)
  | .error e            => (.error e, cur)

/-- Constructs a fresh staged `LexiconBuilderState` and updated monotonic `ContextIdAlloc` from a
    validated `Lexicon`. -/
def buildStagedLexicon {nM nC : Nat} (ctxId : Nat) (alloc : ContextIdAlloc)
    (lex : Lexicon nM nC) : ContextIdAlloc × LexiconBuilderState :=
  let mIds (i : Fin nM) : Nat := alloc.nextMeasureId + i.val
  let cIds (k : Fin nC) : Nat := alloc.nextConceptId + k.val
  let ms : List RawMeasureDef :=
    (List.finRange nM).map fun i => { id := mIds i, name := lex.measureNames i }
  let cs : List RawConceptDef :=
    (List.finRange nC).map fun k =>
      let cd := lex.concepts k
      { id := cIds k, name := cd.name, allowedMeasures := cd.allowedMeasures.map mIds, params := cd.params }
  let es : List RawConvDef :=
    lex.converts.map fun e =>
      { fromId := mIds e.u, toId := mIds e.v, rate := e.rate, loss := e.loss }
  let alloc' : ContextIdAlloc :=
    { alloc with nextMeasureId := alloc.nextMeasureId + nM, nextConceptId := alloc.nextConceptId + nC }
  (alloc', { contextId := ctxId, measures := ms, concepts := cs, converts := es })

/-- Constructs a fresh staged `PatternBuilderState` from a validated `FlowGraph`. -/
def buildStagedPattern {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) : PatternBuilderState nM nC :=
  { clex := clex
  , nodes := (List.finRange nV).map g.nodes
  , edges := g.edges.map fun e =>
      { fromNodeId := e.fromNode.val + 1
      , exitKind   := e.exit
      , toNodeId   := e.toNode.val + 1
      , weight     := e.weight
      , bandwidth  := e.bandwidth } }

/-- Atomic-replace `LexiconBuilder.LoadJson` staging transition: lowers and validates `j` via
    `lowerJsonLexicon` before allocating monotonic Context IDs or replacing `cur`; on any error
    both `alloc` and `cur` are identically preserved. -/
def lexiconBuilderLoadJsonStage (alloc : ContextIdAlloc) (cur : LexiconBuilderState)
    (j : JsonLexicon) : Except JsonErrorCode Unit × (ContextIdAlloc × LexiconBuilderState) :=
  atomicLoadStage
    (match lowerJsonLexicon j with
     | .error e => .error e
     | .ok ⟨_, _, clex⟩ => .ok (buildStagedLexicon cur.contextId alloc clex.lexicon, ()))
    (alloc, cur)

/-- Atomic-replace `PatternBuilder.LoadJson` staging transition: lowers and validates `j` against
    `cur.clex` via `lowerJsonPattern` before replacing `cur`; on any error `cur` is identically
    preserved. -/
def patternBuilderLoadJsonStage {nM nC : Nat} (cur : PatternBuilderState nM nC)
    (j : JsonPattern) : Except JsonErrorCode Unit × PatternBuilderState nM nC :=
  atomicLoadStage
    (match lowerJsonPattern cur.clex j with
     | .error e => .error e
     | .ok ⟨_, ⟨g, _⟩⟩ => .ok (buildStagedPattern cur.clex g, ()))
    cur

/-- Atomic-replace `GraphBuilder.LoadJson` staging transition: resolves external and inline
    patterns, instances, and inter-instance channels via `lowerJsonGraphComposition` and validates
    full flattening via `compileComposition` before replacing `cur`; on any error `cur` is
    identically preserved. -/
def graphBuilderLoadJsonStage {nM nC : Nat} (cur : GraphBuilderState nM nC)
    (extPats : List (String × NamedCompiledPattern nM nC))
    (jg : JsonGraph) : Except JsonErrorCode Unit × GraphBuilderState nM nC :=
  atomicLoadStage
    (match lowerJsonGraphComposition cur.clex extPats jg with
     | .error e => .error e
     | .ok comp =>
       match compileComposition cur.clex comp with
       | some _ =>
         .ok ({ contextId := cur.contextId, clex := cur.clex
              , instances := comp.instances, wires := comp.wires }, ())
       | none => .error .validationFailed)
    cur

/-! ## 3. Exact Canonical Exporters -/

/-- Exact canonical JSON exporter for any `CompiledLexicon`, emitting all measure names, raw
    conversion edges, and all concept definitions (measure whitelists and named `ParamRange`s). -/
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

/-- Exact canonical JSON exporter for any `FlowGraph`, emitting nodes in exact `1..nV` order
    with resolved measure/concept names and positional parameters, and channels with 1-based node
    indices and `Option Rat` bandwidth (`none` for $+\infty$). -/
def exportJsonPattern {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g : FlowGraph nM nC nV) : JsonPattern :=
  { nodes := (List.finRange nV).map fun v =>
      let nd := g.nodes v
      { name := none
      , measure := some (clex.lexicon.measureNames nd.measure)
      , concept := nd.conceptId.map (fun c => (clex.lexicon.concepts c).name)
      , threshold := nd.threshold, leak := nd.leak, params := .positional nd.params }
  , channels := g.edges.map fun e =>
      { fromNode := .index (e.fromNode.val + 1), toNode := .index (e.toNode.val + 1)
      , exit := e.exit, weight := e.weight
      , bandwidth := match e.bandwidth with | .infinite => none | .finite b => some b } }

/-! ## 4. Soundness & Exact Round-Trip Completeness Theorems -/

/-- Whenever `lowerJsonPatternGraph` succeeds, the resulting `CoreGraph` satisfies
`CoreGraphValid` and `CoreGraphWellTyped`, preserving all Tier 0–1 static invariants. -/
@[ogmr_prop iface_json_codec 10 "Pattern JSON to CoreGraph Soundness"]
theorem json_pattern_graph_lowering_sound {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (j : JsonPattern) (cg : CoreGraph nM nC (2 * nV))
    (h : lowerJsonPatternGraph clex j = .ok ⟨nV, cg⟩) :
    CoreGraphValid cg ∧ CoreGraphWellTyped clex cg := by
  unfold lowerJsonPatternGraph at h
  cases hraw : lowerJsonPatternRaw clex j with
  | error _ => simp [hraw] at h
  | ok p =>
    rcases p with ⟨nV', g⟩; simp only [hraw] at h
    cases hv : validateGraph clex g with
    | false => simp [hv] at h
    | true =>
      simp only [hv, ↓reduceIte, Except.ok.injEq, Sigma.mk.injEq] at h
      rcases h with ⟨rfl, hcg⟩; rw [← eq_of_heq hcg]
      exact ⟨lowerGraph_preserves_valid clex g hv, lowerGraph_wellTyped clex g hv⟩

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

/-- Exporting any `CompiledLexicon` via `exportJsonLexicon` and lowering it back via
`lowerJsonLexicon` succeeds as an exact round-trip. Measure and concept counts, names,
`allowedMeasures` whitelists, named `ParamRange` intervals, conversion edges, and compiled
canonical conversion routes are preserved. -/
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
  rcases validateLexicon_sound clex.lexicon clex.valid with ⟨hmNe, _, hcNe, _, _, hAllowedNd, _, _, hValidE, _⟩
  have hmLen : j.measures.length = nM := by simp [j, exportJsonLexicon]
  have hcLen : j.concepts.length = nC := by simp [j, exportJsonLexicon]
  have hmNamesEq : j.measures = (List.finRange nM).map clex.lexicon.measureNames := rfl
  have hcNamesEq : j.concepts.map (·.name) = (List.finRange nC).map (fun c => (clex.lexicon.concepts c).name) := by
    simp [j, exportJsonLexicon, List.map_map, Function.comp]
  let castM (m : Fin nM) : Fin j.measures.length := ⟨m.val, by rw [hmLen]; exact m.isLt⟩
  have hCastMInj : Function.Injective castM := fun _ _ h => Fin.ext (by simpa [castM] using congrArg Fin.val h)
  have hFindM : ∀ m : Fin nM, resolveMeasureName j.measures (clex.lexicon.measureNames m) = .ok (castM m) := by
    intro m; unfold resolveMeasureName
    have hget : j.measures[m.val]'(by rw [hmLen]; exact m.isLt) = clex.lexicon.measureNames m := by
      simp [j, exportJsonLexicon]
    have hf := findFinBy_eq_self j.measures (allNonEmptyDistinct_sound _ hmDist).2 (castM m)
    simp only [hget, castM] at hf; simp only [hf, castM]
  let convs : List (ConvEdge j.measures.length Rat) :=
    clex.lexicon.converts.map fun e => { u := castM e.u, v := castM e.v, rate := e.rate, loss := e.loss }
  have hConvOk : mapExcept (lowerJsonConversion j.measures) j.conversions = .ok convs := by
    change mapExcept (lowerJsonConversion j.measures) (clex.lexicon.converts.map _) = .ok convs
    rw [mapExcept_map]; apply mapExcept_eq_ok_map; intro e he
    have hvp : validConvEdgeParams e.rate e.loss = true := (validConvEdgeParams_iff e).mpr (hValidE e he)
    simp only [lowerJsonConversion, hFindM e.u, hFindM e.v, hvp, ↓reduceIte]
  let cDefs : List (ConceptDef j.measures.length) :=
    (List.finRange nC).map fun c =>
      let cd := clex.lexicon.concepts c
      { name := cd.name, allowedMeasures := cd.allowedMeasures.map castM, params := cd.params }
  have hConceptOk : mapExcept (lowerJsonConcept j.measures) j.concepts = .ok cDefs := by
    change mapExcept (lowerJsonConcept j.measures) ((List.finRange nC).map _) = .ok cDefs
    rw [mapExcept_map]; apply mapExcept_eq_ok_map; intro c _
    dsimp only [lowerJsonConcept]
    have hne : (clex.lexicon.concepts c).name.isEmpty = false := by
      cases h : (clex.lexicon.concepts c).name.isEmpty with
      | false => rfl | true => exact False.elim (hcNe c (String.isEmpty_iff.mp h))
    have hAllowMap : mapExcept (resolveMeasureName j.measures)
        ((clex.lexicon.concepts c).allowedMeasures.map clex.lexicon.measureNames) =
        .ok ((clex.lexicon.concepts c).allowedMeasures.map castM) := by
      rw [mapExcept_map]; exact mapExcept_eq_ok_map _ castM _ (fun m _ => hFindM m)
    have hAllowLen := eraseDups_length_eq_of_nodup (nodup_map_inj hCastMInj (hAllowedNd c))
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
  let lex' : Lexicon j.measures.length j.concepts.length :=
    { measureNames := fun i => j.measures[i.val]
    , converts     := convs
    , concepts     := fun k => cDefs[k.val]'(by simp [cDefs, ← hcLen]) }
  rcases lexicon_cast_roundtrip hmLen hcLen lex' clex
    (fun i => by
      have hi' := fin_cast_val hmLen.symm i
      simp only [lex', j, exportJsonLexicon, List.getElem_map, List.getElem_finRange]
      exact congrArg clex.lexicon.measureNames (Fin.ext (by simp only [Fin.val_cast]; exact hi')))
    (fun k => by
      have hk' := fin_cast_val hcLen.symm k
      simp only [lex', cDefs, hk', List.getElem_map, List.getElem_finRange]
      exact ⟨rfl, by rw [List.map_map]; rfl, rfl⟩)
    (by simp only [lex', convs, List.map_map]; rfl)
    with ⟨clexRaw, clexOut, hComp, hSig, hmOut, hcOut, heOut, hrOut⟩
  refine ⟨clexOut, ?_, hmOut, hcOut, heOut, hrOut⟩
  have hmNoEmpty : j.measures.any String.isEmpty = false := any_isEmpty_false _ hmNe
  have hcNoEmpty : (j.concepts.map (·.name)).any String.isEmpty = false := by
    rw [hcNamesEq]; exact any_isEmpty_false _ hcNe
  have hmDist' : allNonEmptyDistinct j.measures = true := hmDist
  have hcDist' : allNonEmptyDistinct (j.concepts.map (·.name)) = true := by
    rw [hcNamesEq]; exact hcDist
  change lowerJsonLexicon j = .ok ⟨nM, nC, clexOut⟩
  unfold lowerJsonLexicon
  rw [hmNoEmpty, hcNoEmpty, hmDist', hcDist']
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true, hConvOk]
  split
  · rename_i _ he; rw [hConceptOk] at he; cases he
  · rename_i _ hc0
    rw [hConceptOk] at hc0; injection hc0 with hcEq; subst hcEq
    have hComp' : compileLexicon
        ({ measureNames := fun i => j.measures[i.val]
         , converts := convs
         , concepts := fun k => cDefs[k.val]'(by rw [mapExcept_length _ _ _ hc0]; exact k.isLt) } :
         Lexicon j.measures.length j.concepts.length) = some clexRaw := hComp
    rw [hComp']; dsimp only; rw [hSig]

private theorem pattern_cast_roundtrip {nM nC nV' nV : Nat}
    (clex : CompiledLexicon nM nC) (hV : nV' = nV) (g' : FlowGraph nM nC nV') (g : FlowGraph nM nC nV)
    (hv : validatePattern clex g = true) (hn : ∀ v : Fin nV, g'.nodes (hV.symm ▸ v) = g.nodes v)
    (he : g'.edges.map (fun e => (e.fromNode.val, e.toNode.val, e.exit, e.weight, e.bandwidth)) =
          g.edges.map (fun e => (e.fromNode.val, e.toNode.val, e.exit, e.weight, e.bandwidth))) :
    ∃ hv' : validatePattern clex g' = true,
      (⟨nV', ⟨g', hv'⟩⟩ : Σ n, { fg : FlowGraph nM nC n // validatePattern clex fg = true }) =
      ⟨nV, ⟨g, hv⟩⟩ := by
  subst hV
  have hEdges : g'.edges = g.edges :=
    list_map_inj (fun e1 e2 h => by
      cases e1; cases e2; simp only [Prod.mk.injEq] at h; rcases h with ⟨hf, ht, hx, hw, hb⟩
      rw [Fin.ext hf, Fin.ext ht, hx, hw, hb]) he
  have hgEq : g' = g := by
    cases g'; cases g; simp only [FlowGraph.mk.injEq]; exact ⟨funext hn, hEdges⟩
  subst hgEq; exact ⟨hv, rfl⟩

/-- Exporting any validated `Pattern` via `exportJsonPattern` and lowering it back via
`lowerJsonPattern` succeeds as an exact round-trip, preserving the vertex count, 1-based node
order and definitions, and channel list. -/
@[ogmr_prop iface_json_codec 30 "Pattern JSON Exact Round-Trip"]
theorem pattern_json_roundtrip_complete {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC nV)
    (hv : validatePattern clex g = true) :
    lowerJsonPattern clex (exportJsonPattern clex g) = .ok ⟨nV, ⟨g, hv⟩⟩ := by
  let j := exportJsonPattern clex g
  rcases validateLexicon_sound clex.lexicon clex.valid with ⟨_, hmInj, _, hcInj, _⟩
  have hLookupM : ∀ m : Fin nM, lookupMeasureByName clex (clex.lexicon.measureNames m) = some m :=
    finRange_find?_inj hmInj
  have hLookupC : ∀ c : Fin nC, lookupConceptByName clex (clex.lexicon.concepts c).name = some c :=
    finRange_find?_inj hcInj
  have hVLen : j.nodes.length = nV := by simp [j, exportJsonPattern]
  have hNoNames : j.nodes.filterMap (·.name) = [] := by
    simp [j, exportJsonPattern, List.filterMap_map]
  have hNodesOk : mapExcept (lowerJsonNode clex) j.nodes = .ok ((List.finRange nV).map g.nodes) := by
    change mapExcept (lowerJsonNode clex) ((List.finRange nV).map _) = _
    rw [mapExcept_map]; apply mapExcept_eq_ok_map; intro v _
    have hnc := validatePattern_node_contracts_sound clex g hv v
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
      simp only [Option.map_some, hLookupC c, hLookupM, resolveJsonParams, hpLen, beq_self_eq_true, ↓reduceIte]
      cases hnd : g.nodes v; rw [hnd] at hc; dsimp only at hc; simp [hc]
  have hEdgesValid : ∀ e ∈ g.edges,
      validChannelWeight e.weight = true ∧ validInternalBandwidth e.bandwidth = true := by
    have hv' := hv; unfold validatePattern at hv'; simp only [Bool.and_eq_true] at hv'
    intro e he; have h := List.all_eq_true.mp hv'.1.2 e he; simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1.2, h.1.1.1⟩
  let castV (v : Fin nV) : Fin j.nodes.length := ⟨v.val, by rw [hVLen]; exact v.isLt⟩
  let eDefs : List (EdgeDef j.nodes.length) :=
    g.edges.map fun e =>
      { fromNode := castV e.fromNode, toNode := castV e.toNode,
        exit := e.exit, weight := e.weight, bandwidth := e.bandwidth }
  have hChansOk : mapExcept (lowerJsonChannel j.nodes) j.channels = .ok eDefs := by
    change mapExcept (lowerJsonChannel j.nodes) (g.edges.map _) = .ok eDefs
    rw [mapExcept_map]; apply mapExcept_eq_ok_map; intro e he
    have hev := hEdgesValid e he
    have hRef : ∀ v : Fin nV, resolveNodeRef j.nodes (.index (v.val + 1)) = .ok (castV v) := fun v => by
      have hbd : 1 ≤ v.val + 1 ∧ v.val + 1 ≤ j.nodes.length := ⟨by omega, by rw [hVLen]; exact v.isLt⟩
      simp only [resolveNodeRef, hbd, and_self, ↓reduceDIte, castV, Nat.add_sub_cancel]
    have hBw : (match (match e.bandwidth with | .infinite => none | .finite b => some b) with
        | none => Bandwidth.infinite | some b => Bandwidth.finite b) = e.bandwidth := by cases e.bandwidth <;> rfl
    have hAuthBw : validAuthoringBandwidth e.bandwidth = true := by
      cases hb : e.bandwidth with
      | infinite => rfl
      | finite b =>
        have hpos : (0 : Rat) < b := by simpa [hb, validInternalBandwidth] using hev.2
        simp [validAuthoringBandwidth, Rat.le_of_lt hpos]
    have hNormBw : normalizeAuthoringBandwidth e.bandwidth = e.bandwidth := by
      cases hb : e.bandwidth with
      | infinite => rfl
      | finite b =>
        have hpos : (0 : Rat) < b := by simpa [hb, validInternalBandwidth] using hev.2
        have hne : b ≠ 0 := fun h0 => by subst h0; exact Rat.lt_irrefl hpos
        simp [normalizeAuthoringBandwidth, hne]
    simp only [lowerJsonChannel, hRef e.fromNode, hRef e.toNode, hBw, hev.1, hAuthBw, hNormBw,
               Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  let g' : FlowGraph nM nC j.nodes.length :=
    { nodes := fun v => ((List.finRange nV).map g.nodes)[v.val]'(by simp [← hVLen]), edges := eDefs }
  have hRaw : lowerJsonPatternRaw clex j = .ok ⟨j.nodes.length, g'⟩ := by
    unfold lowerJsonPatternRaw
    simp only [hNoNames, List.any_nil, Bool.false_eq_true, ↓reduceIte, allNonEmptyDistinct, Bool.not_true]
    split
    · rename_i _ he; rw [hNodesOk] at he; cases he
    · rename_i _ hn0; rw [hNodesOk] at hn0; injection hn0 with hnEq; subst hnEq
      simp only [hChansOk]; rfl
  rcases pattern_cast_roundtrip clex hVLen g' g hv
    (fun v => by
      simp only [g', fin_cast_val hVLen.symm v, List.getElem_map, List.getElem_finRange]
      exact congrArg g.nodes (Fin.ext rfl))
    (by simp only [g', eDefs, List.map_map]; rfl) with ⟨hv', hSig⟩
  unfold lowerJsonPattern; rw [hRaw]; simp only [hv', ↓reduceDIte, hSig]

/-- Whenever `lowerJsonGraph` succeeds, the flattened `CoreGraph` satisfies `CoreGraphValid` and
`CoreGraphWellTyped`. Modular JSON composition across external and inline patterns, named
instances, and inter-instance channels preserves all Tier 0–1 static invariants. -/
@[ogmr_prop iface_json_codec 40 "Graph JSON Lowering Soundness"]
theorem json_graph_lowering_sound {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC)
    (extPats : List (String × NamedCompiledPattern nM nC))
    (jg : JsonGraph) (cg : CoreGraph nM nC (2 * nV))
    (h : lowerJsonGraph clex extPats jg = .ok ⟨nV, cg⟩) :
    CoreGraphValid cg ∧ CoreGraphWellTyped clex cg := by
  unfold lowerJsonGraph at h
  cases hc : lowerJsonGraphComposition clex extPats jg with
  | error _ => simp [hc] at h
  | ok comp =>
    simp only [hc] at h
    cases hcc : compileComposition clex comp with
    | none => simp [hcc] at h
    | some cg0 =>
      simp only [hcc, Except.ok.injEq, Sigma.mk.injEq] at h
      rcases h with ⟨rfl, hcg⟩
      rw [← eq_of_heq hcg]
      exact compileComposition_sound clex comp cg0 hcc

private theorem buildStagedLexicon_wellFormed {nM nC : Nat} (ctxId : Nat) (alloc : ContextIdAlloc)
    (clex : CompiledLexicon nM nC) :
    WellFormedBuilder (buildStagedLexicon ctxId alloc clex.lexicon).2 := by
  rcases validateLexicon_sound clex.lexicon clex.valid with ⟨_, hmInj, _, hcInj, _⟩
  constructor
  · intro m1 hm1 m2 hm2 hname
    simp only [buildStagedLexicon, List.mem_map] at hm1 hm2
    rcases hm1 with ⟨i1, _, rfl⟩
    rcases hm2 with ⟨i2, _, rfl⟩
    have hi : i1 = i2 := hmInj hname
    subst hi; rfl
  · intro c1 hc1 c2 hc2 hname
    simp only [buildStagedLexicon, List.mem_map] at hc1 hc2
    rcases hc1 with ⟨k1, _, rfl⟩
    rcases hc2 with ⟨k2, _, rfl⟩
    have hk : k1 = k2 := hcInj hname
    subst hk; rfl

/-- Builder `LoadJson` operations replace staged state atomically and roll back on failure:

1. The staging combinator (`atomicLoadStage`) commits the candidate state only on success and
   leaves the prior state unchanged on any error.
2. `LexiconBuilder.LoadJson` preserves the owning `Context` and builder well-formedness, advances
   monotonic Context ID counters, and stages a compilable lexicon on success; on error, both the
   ID allocator and builder remain unchanged.
3. `PatternBuilder.LoadJson` preserves the bound `Lexicon` and stages a validated `FlowGraph` on
   success; on error, the builder remains unchanged.
4. `GraphBuilder.LoadJson` preserves the owning `Context` and target `Lexicon` and stages a
   composition that compiles to a valid, well-typed `CoreGraph` on success; on error, the builder
   remains unchanged. -/
@[ogmr_prop iface_json_codec 50 "Atomic Builder LoadJson Replacement"]
theorem json_builder_load_atomic_sound :
    (∀ {S R : Type} (load : Except JsonErrorCode (S × R)) (cur : S),
      (∀ w s', atomicLoadStage load cur = (.ok w, s') → load = .ok (s', w)) ∧
      (∀ e s', atomicLoadStage load cur = (.error e, s') → s' = cur)) ∧
    (∀ (alloc : ContextIdAlloc) (cur : LexiconBuilderState) (j : JsonLexicon),
      (∀ alloc' b', lexiconBuilderLoadJsonStage alloc cur j = (.ok (), (alloc', b')) →
        b'.contextId = cur.contextId ∧
        WellFormedBuilder b' ∧
        alloc'.contextId = alloc.contextId ∧
        alloc.nextMeasureId ≤ alloc'.nextMeasureId ∧
        alloc.nextConceptId ≤ alloc'.nextConceptId ∧
        ∃ (nM nC : Nat) (lex : Lexicon nM nC) (clex : CompiledLexicon nM nC),
          compileLexicon lex = some clex ∧
          (alloc', b') = buildStagedLexicon cur.contextId alloc lex) ∧
      (∀ e st', lexiconBuilderLoadJsonStage alloc cur j = (.error e, st') → st' = (alloc, cur))) ∧
    (∀ {nM nC : Nat} (cur : PatternBuilderState nM nC) (j : JsonPattern),
      (∀ pb', patternBuilderLoadJsonStage cur j = (.ok (), pb') →
        pb'.clex = cur.clex ∧
        ∃ (nV : Nat) (g : FlowGraph nM nC nV),
          validatePattern pb'.clex g = true ∧
          pb' = buildStagedPattern cur.clex g) ∧
      (∀ e pb', patternBuilderLoadJsonStage cur j = (.error e, pb') → pb' = cur)) ∧
    (∀ {nM nC : Nat} (cur : GraphBuilderState nM nC)
       (extPats : List (String × NamedCompiledPattern nM nC)) (jg : JsonGraph),
      (∀ gb', graphBuilderLoadJsonStage cur extPats jg = (.ok (), gb') →
        gb'.contextId = cur.contextId ∧ gb'.clex = cur.clex ∧
        ∃ cg : CoreGraph nM nC (2 * compTotalNodes gb'.instances),
          compileComposition gb'.clex { instances := gb'.instances, wires := gb'.wires } = some cg ∧
          graphBuilderBuild gb' = .ok cg ∧
          CoreGraphValid cg ∧ CoreGraphWellTyped gb'.clex cg) ∧
      (∀ e gb', graphBuilderLoadJsonStage cur extPats jg = (.error e, gb') → gb' = cur)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ load cur
    refine ⟨?_, ?_⟩
    · intro w s' h; cases load with
      | error _ => simp [atomicLoadStage] at h
      | ok p => cases p; simp only [atomicLoadStage, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro e s' h; cases load with
      | ok p => cases p; simp [atomicLoadStage] at h
      | error _ => simp only [atomicLoadStage, Prod.mk.injEq, Except.error.injEq] at h; exact h.2.symm
  · intro alloc cur j
    refine ⟨?_, ?_⟩
    · intro alloc' b' h
      unfold lexiconBuilderLoadJsonStage at h
      cases hl : lowerJsonLexicon j with
      | error _ => simp [hl, atomicLoadStage] at h
      | ok p =>
        rcases p with ⟨nM, nC, clex⟩
        simp only [hl, atomicLoadStage, Prod.mk.injEq, true_and] at h
        have hEq : (alloc', b') = buildStagedLexicon cur.contextId alloc clex.lexicon := h.symm
        have hwf : WellFormedBuilder b' := by
          have := buildStagedLexicon_wellFormed cur.contextId alloc clex
          rw [← hEq] at this; exact this
        have hComp : compileLexicon clex.lexicon = some (compileLexiconChecked clex.lexicon clex.valid) := by
          unfold compileLexicon; simp only [clex.valid, ↓reduceDIte]; rfl
        have hFields : alloc' = (buildStagedLexicon cur.contextId alloc clex.lexicon).1 ∧
                       b' = (buildStagedLexicon cur.contextId alloc clex.lexicon).2 :=
          Prod.mk.inj hEq
        refine ⟨by rw [hFields.2]; rfl, hwf, by rw [hFields.1]; rfl,
                by rw [hFields.1]; dsimp [buildStagedLexicon]; omega,
                by rw [hFields.1]; dsimp [buildStagedLexicon]; omega,
                nM, nC, clex.lexicon, compileLexiconChecked clex.lexicon clex.valid, hComp, hEq⟩
    · intro e st' h
      unfold lexiconBuilderLoadJsonStage at h
      cases hl : lowerJsonLexicon j with
      | error _ => simp only [hl, atomicLoadStage, Prod.mk.injEq] at h; exact h.2.symm
      | ok p => rcases p with ⟨_, _, _⟩; simp [hl, atomicLoadStage] at h
  · intro _ _ cur j
    refine ⟨?_, ?_⟩
    · intro pb' h
      unfold patternBuilderLoadJsonStage at h
      cases hp : lowerJsonPattern cur.clex j with
      | error _ => simp [hp, atomicLoadStage] at h
      | ok p =>
        rcases p with ⟨nV, ⟨g, hv⟩⟩
        simp only [hp, atomicLoadStage, Prod.mk.injEq, true_and] at h
        subst h
        exact ⟨rfl, nV, g, hv, rfl⟩
    · intro e pb' h
      unfold patternBuilderLoadJsonStage at h
      cases hp : lowerJsonPattern cur.clex j with
      | error _ => simp only [hp, atomicLoadStage, Prod.mk.injEq] at h; exact h.2.symm
      | ok p => rcases p with ⟨_, ⟨_, _⟩⟩; simp [hp, atomicLoadStage] at h
  · intro _ _ cur extPats jg
    refine ⟨?_, ?_⟩
    · intro gb' h
      unfold graphBuilderLoadJsonStage at h
      cases hc : lowerJsonGraphComposition cur.clex extPats jg with
      | error _ => simp [hc, atomicLoadStage] at h
      | ok comp =>
        simp only [hc] at h
        cases hcc : compileComposition cur.clex comp with
        | none => simp [hcc, atomicLoadStage] at h
        | some cg =>
          simp only [hcc, atomicLoadStage, Prod.mk.injEq, true_and] at h
          subst h
          have hSound := compileComposition_sound cur.clex comp cg hcc
          refine ⟨rfl, rfl, cg, hcc, ?_, hSound.1, hSound.2⟩
          unfold graphBuilderBuild compositionBuilderBuildGraph
          simp [hcc]
    · intro e gb' h
      unfold graphBuilderLoadJsonStage at h
      cases hc : lowerJsonGraphComposition cur.clex extPats jg with
      | error _ => simp only [hc, atomicLoadStage, Prod.mk.injEq] at h; exact h.2.symm
      | ok comp =>
        simp only [hc] at h
        cases hcc : compileComposition cur.clex comp with
        | none => simp only [hcc, atomicLoadStage, Prod.mk.injEq] at h; exact h.2.symm
        | some _ => simp [hcc, atomicLoadStage] at h

private def normJsonBwOpt : Option Rat → Option Rat
  | some b => if b = 0 then none else some b
  | none   => none

private theorem lowerJsonChannel_bandwidth_sound (nodes : List JsonNode) (jc : JsonChannel) :
    lowerJsonChannel nodes { jc with bandwidth := normJsonBwOpt jc.bandwidth } = lowerJsonChannel nodes jc ∧
    (∀ e, lowerJsonChannel nodes jc = .ok e → validInternalBandwidth e.bandwidth = true) ∧
    (∀ u v b, resolveNodeRef nodes jc.fromNode = .ok u → resolveNodeRef nodes jc.toNode = .ok v →
      jc.bandwidth = some b → b < 0 → lowerJsonChannel nodes jc = .error .valueOutOfRange) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lowerJsonChannel
    cases resolveNodeRef nodes jc.fromNode with
    | error _ => rfl
    | ok u =>
      cases resolveNodeRef nodes jc.toNode with
      | error _ => rfl
      | ok v =>
        cases hb : jc.bandwidth with
        | none => rfl
        | some b =>
          by_cases hz : b = 0
          · subst hz
            simp [normJsonBwOpt, validAuthoringBandwidth, normalizeAuthoringBandwidth]
          · simp [normJsonBwOpt, hz]
  · intro e he
    unfold lowerJsonChannel at he
    cases h1 : resolveNodeRef nodes jc.fromNode with
    | error _ => simp [h1] at he
    | ok u =>
      cases h2 : resolveNodeRef nodes jc.toNode with
      | error _ => simp [h1, h2] at he
      | ok v =>
        simp only [h1, h2] at he
        let bw : Bandwidth Rat := match jc.bandwidth with | none => .infinite | some b => .finite b
        change (if (!validChannelWeight jc.weight || !validAuthoringBandwidth bw) = true
                then Except.error JsonErrorCode.valueOutOfRange
                else Except.ok { fromNode := u, toNode := v, exit := jc.exit, weight := jc.weight
                               , bandwidth := normalizeAuthoringBandwidth bw }) = Except.ok e at he
        cases hbad : (!validChannelWeight jc.weight || !validAuthoringBandwidth bw) with
        | true => simp [hbad] at he
        | false =>
          simp only [hbad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at he
          subst he
          have hbw : validAuthoringBandwidth bw = true := by
            cases hvb : validAuthoringBandwidth bw with
            | true => rfl
            | false => simp [hvb] at hbad
          exact normalizeAuthoringBandwidth_valid bw hbw
  · intro u v b h1 h2 hbw hneg
    unfold lowerJsonChannel
    have hnotle : ¬ ((0 : Rat) ≤ b) := Rat.not_le.mpr hneg
    simp [h1, h2, hbw, validAuthoringBandwidth, hnotle]

private theorem lowerJsonGraphChannel_bandwidth_sound {nM nC : Nat}
    (instances : List JsonGraphInstance)
    (resolvedPats : List (NamedCompiledPattern nM nC))
    (hlen : resolvedPats.length = instances.length)
    (jc : JsonGraphChannel) :
    lowerJsonGraphChannel instances resolvedPats hlen { jc with bandwidth := normJsonBwOpt jc.bandwidth } =
      lowerJsonGraphChannel instances resolvedPats hlen jc ∧
    (∀ w, lowerJsonGraphChannel instances resolvedPats hlen jc = .ok w → validInternalBandwidth w.bandwidth = true) ∧
    (∀ fi ti fn tn b,
      resolveInstanceRef instances jc.fromInstance = .ok fi →
      resolveInstanceRef instances jc.toInstance = .ok ti →
      resolvePatternNodeRef (resolvedPats[fi.val]'(by rw [hlen]; exact fi.isLt)) jc.fromNode = .ok fn →
      resolvePatternNodeRef (resolvedPats[ti.val]'(by rw [hlen]; exact ti.isLt)) jc.toNode = .ok tn →
      jc.bandwidth = some b → b < 0 →
      lowerJsonGraphChannel instances resolvedPats hlen jc = .error .valueOutOfRange) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lowerJsonGraphChannel
    cases hfi : resolveInstanceRef instances jc.fromInstance with
    | error _ => rfl
    | ok fi =>
      cases hti : resolveInstanceRef instances jc.toInstance with
      | error _ => rfl
      | ok ti =>
        dsimp only
        cases hfn : resolvePatternNodeRef (resolvedPats[fi.val]'(by rw [hlen]; exact fi.isLt)) jc.fromNode with
        | error _ => rfl
        | ok fn =>
          cases htn : resolvePatternNodeRef (resolvedPats[ti.val]'(by rw [hlen]; exact ti.isLt)) jc.toNode with
          | error _ => rfl
          | ok tn =>
            cases hb : jc.bandwidth with
            | none => rfl
            | some b =>
              by_cases hz : b = 0
              · subst hz
                simp [normJsonBwOpt, validAuthoringBandwidth, normalizeAuthoringBandwidth]
              · simp [normJsonBwOpt, hz]
  · intro w hw
    unfold lowerJsonGraphChannel at hw
    cases hfi : resolveInstanceRef instances jc.fromInstance with
    | error _ => simp [hfi] at hw
    | ok fi =>
      cases hti : resolveInstanceRef instances jc.toInstance with
      | error _ => simp [hfi, hti] at hw
      | ok ti =>
        simp only [hfi, hti] at hw
        cases hfn : resolvePatternNodeRef (resolvedPats[fi.val]'(by rw [hlen]; exact fi.isLt)) jc.fromNode with
        | error _ => simp [hfn] at hw
        | ok fn =>
          cases htn : resolvePatternNodeRef (resolvedPats[ti.val]'(by rw [hlen]; exact ti.isLt)) jc.toNode with
          | error _ => simp [hfn, htn] at hw
          | ok tn =>
            simp only [hfn, htn] at hw
            let bw : Bandwidth Rat := match jc.bandwidth with | none => .infinite | some b => .finite b
            change (if (!validChannelWeight jc.weight || !validAuthoringBandwidth bw) = true
                    then Except.error JsonErrorCode.valueOutOfRange
                    else if (!validChannelExit ((resolvedPats[fi.val]'(by rw [hlen]; exact fi.isLt)).graph.nodes fn).conceptId.isSome jc.exit) = true
                    then Except.error JsonErrorCode.validationFailed
                    else Except.ok { fromInstanceId := fi.val + 1, fromNodeId := fn.val + 1, exitKind := jc.exit
                                   , toInstanceId := ti.val + 1, toNodeId := tn.val + 1, weight := jc.weight
                                   , bandwidth := normalizeAuthoringBandwidth bw }) = Except.ok w at hw
            cases hbad : (!validChannelWeight jc.weight || !validAuthoringBandwidth bw) with
            | true => simp [hbad] at hw
            | false =>
              simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hw
              cases hexit : (!validChannelExit ((resolvedPats[fi.val]'(by rw [hlen]; exact fi.isLt)).graph.nodes fn).conceptId.isSome jc.exit) with
              | true => simp [hexit] at hw
              | false =>
                simp only [hexit, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hw
                subst hw
                have hbw : validAuthoringBandwidth bw = true := by
                  cases hvb : validAuthoringBandwidth bw with
                  | true => rfl
                  | false => simp [hvb] at hbad
                exact normalizeAuthoringBandwidth_valid bw hbw
  · intro fi ti fn tn b hfi hti hfn htn hbw hneg
    unfold lowerJsonGraphChannel
    have hnotle : ¬ ((0 : Rat) ≤ b) := Rat.not_le.mpr hneg
    simp [hfi, hti, hfn, htn, hbw, validAuthoringBandwidth, hnotle]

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

/-- Surface JSON bandwidth lowering invariants:
    1. Setting `bandwidth = some 0` on any channel in a `JsonPattern` or `JsonGraph` lowers
       identically to `bandwidth = none` (`Bandwidth.infinite`).
    2. Every edge or wire produced by `lowerJsonPattern` or `lowerJsonGraphComposition` satisfies
       Core IR `validInternalBandwidth`. -/
theorem json_bandwidth_lowering_sound {nM nC : Nat} (clex : CompiledLexicon nM nC) :
    (∀ j : JsonPattern,
      let j' : JsonPattern :=
        { j with channels := j.channels.map fun c => { c with bandwidth := normJsonBwOpt c.bandwidth } }
      lowerJsonPattern clex j' = lowerJsonPattern clex j ∧
      lowerJsonPatternGraph clex j' = lowerJsonPatternGraph clex j) ∧
    (∀ (extPats : List (String × NamedCompiledPattern nM nC)) (jg : JsonGraph),
      let jg' : JsonGraph :=
        { jg with channels := jg.channels.map fun c => { c with bandwidth := normJsonBwOpt c.bandwidth } }
      lowerJsonGraphComposition clex extPats jg' = lowerJsonGraphComposition clex extPats jg ∧
      lowerJsonGraph clex extPats jg' = lowerJsonGraph clex extPats jg) ∧
    (∀ (extPats : List (String × NamedCompiledPattern nM nC)) (jg : JsonGraph) (comp : Composition nM nC),
      lowerJsonGraphComposition clex extPats jg = .ok comp →
      ∀ w ∈ comp.wires, validInternalBandwidth w.bandwidth = true) := by
  have hMapEq : ∀ {α β ε : Type} (f : α → Except ε β) (g : α → α),
      (∀ x, f (g x) = f x) → ∀ xs : List α, mapExcept f (xs.map g) = mapExcept f xs := by
    intro _ _ _ f g hfg xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, mapExcept, hfg, ih]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hRawEq : lowerJsonPatternRaw clex
        { j with channels := j.channels.map fun c => { c with bandwidth := normJsonBwOpt c.bandwidth } } =
        lowerJsonPatternRaw clex j := by
      unfold lowerJsonPatternRaw
      dsimp only
      cases (j.nodes.filterMap (·.name)).any String.isEmpty with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases !allNonEmptyDistinct (j.nodes.filterMap (·.name)) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · rw [hMapEq (lowerJsonChannel j.nodes) (fun c => { c with bandwidth := normJsonBwOpt c.bandwidth })
                (fun c => (lowerJsonChannel_bandwidth_sound j.nodes c).1) j.channels]
            cases mapExcept (lowerJsonChannel j.nodes) j.channels <;> rfl
    constructor
    · unfold lowerJsonPattern; rw [hRawEq]
    · unfold lowerJsonPatternGraph; rw [hRawEq]
  · intro extPats jg
    have hCompEq : lowerJsonGraphComposition clex extPats
        { jg with channels := jg.channels.map fun c => { c with bandwidth := normJsonBwOpt c.bandwidth } } =
        lowerJsonGraphComposition clex extPats jg := by
      unfold lowerJsonGraphComposition
      dsimp only
      cases (extPats.map Prod.fst ++ jg.inlinePatterns.map Prod.fst).any String.isEmpty with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases !allNonEmptyDistinct (extPats.map Prod.fst ++ jg.inlinePatterns.map Prod.fst) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases !extPats.all (fun p => validatePattern clex p.2.graph) with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases mapExcept (lowerInlinePattern clex) jg.inlinePatterns with
            | error _ => rfl
            | ok inlPats =>
              dsimp only
              cases jg.instances.isEmpty with
              | true => simp
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases (jg.instances.filterMap (·.name)).any String.isEmpty with
                | true => simp
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases !allNonEmptyDistinct (jg.instances.filterMap (·.name)) with
                  | true => simp
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    split
                    · rfl
                    · rename_i resolvedPats hr
                      have hlen : resolvedPats.length = jg.instances.length :=
                        mapExcept_length _ jg.instances resolvedPats hr
                      rw [hMapEq (lowerJsonGraphChannel jg.instances resolvedPats hlen)
                          (fun c => { c with bandwidth := normJsonBwOpt c.bandwidth })
                          (fun c => (lowerJsonGraphChannel_bandwidth_sound jg.instances resolvedPats hlen c).1)
                          jg.channels]
    exact ⟨hCompEq, by unfold lowerJsonGraph; rw [hCompEq]⟩
  · intro extPats jg comp hok
    unfold lowerJsonGraphComposition at hok
    dsimp only at hok
    cases h1 : (extPats.map Prod.fst ++ jg.inlinePatterns.map Prod.fst).any String.isEmpty with
    | true => simp [h1] at hok
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
      cases h2 : !allNonEmptyDistinct (extPats.map Prod.fst ++ jg.inlinePatterns.map Prod.fst) with
      | true => simp [h2] at hok
      | false =>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
        cases h3 : !extPats.all (fun p => validatePattern clex p.2.graph) with
        | true => simp [h3] at hok
        | false =>
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
          cases hinl : mapExcept (lowerInlinePattern clex) jg.inlinePatterns with
          | error _ => simp [hinl] at hok
          | ok inlPats =>
            simp only [hinl] at hok
            cases h4 : jg.instances.isEmpty with
            | true => simp [h4] at hok
            | false =>
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok
              cases h5 : (jg.instances.filterMap (·.name)).any String.isEmpty with
              | true => simp [h5] at hok
              | false =>
                simp only [h5, Bool.false_eq_true, ↓reduceIte] at hok
                cases h6 : !allNonEmptyDistinct (jg.instances.filterMap (·.name)) with
                | true => simp [h6] at hok
                | false =>
                  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hok
                  split at hok
                  · cases hok
                  · rename_i resolvedPats hr
                    have hlen : resolvedPats.length = jg.instances.length :=
                      mapExcept_length _ jg.instances resolvedPats hr
                    cases hws : mapExcept (lowerJsonGraphChannel jg.instances resolvedPats hlen) jg.channels with
                    | error _ => simp [hws] at hok
                    | ok wires =>
                      simp only [hws, Except.ok.injEq] at hok
                      subst hok
                      exact mapExcept_forall_ok _ (fun w => validInternalBandwidth w.bandwidth = true)
                        (fun c w hw => (lowerJsonGraphChannel_bandwidth_sound jg.instances resolvedPats hlen c).2.1 w hw)
                        jg.channels wires hws

end OGMR
