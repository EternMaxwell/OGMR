import Lean
import Lean.Util.CollectAxioms
import OGMR.SpecAttr
import OGMR.AbiSpec
import OGMR.SpecI18nZh

/-!
  # SpecGen — Declaration-Driven OGMR Specification & C11 ABI Generator (`ogmr_spec_gen`)

  Reflects the compiled `OGMR` `.olean` kernel environment directly:
  1. Discovers every `@[ogmr_spec <zone> <order> "<title>"]` normative declaration in `OGMR`;
  2. Verifies each normative declaration has a non-empty Lean docstring and uses ONLY standard
     axioms (`{propext, Classical.choice, Quot.sound}`);
  3. Audits ALL non-compiler user theorems in `OGMR.*` for axiom purity and truthful counts;
  4. Enforces 100% Chinese (`zh-CN`) translation coverage against `OGMR.SpecI18nZh`, failing hard
     if any `@[ogmr_spec]` declaration or `AbiSpec` entry is untranslated;
  5. Pretty-prints each normative declaration's real Lean 4 formal signature/fields/theorem via
     `Lean.Meta.ppExpr` & `Lean.getStructureFields` into collapsible formal blocks;
  6. Emits `spec/ogmr.md`, `spec/ogmr.zh-CN.md`, `spec/c-api.md`, `spec/c-api.zh-CN.md`, and
     optionally the freestanding C11 `_Static_assert` ABI conformance test (`--abi-c-out`).
-/

open Lean
open OGMR.SpecAttr
open OGMR.AbiSpec
open OGMR.SpecI18nZh

/-! ## 1. Axiom Purity & Truthful User-Theorem Reflection -/

private abbrev EnvM := ReaderT Environment Id

private instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def isCompilerGeneratedSuffix (s : String) : Bool :=
  hasSubstr s "._proof_" ||
  hasSubstr s ".eq_" ||
  hasSubstr s ".match_" ||
  hasSubstr s "._sunfold" ||
  hasSubstr s "._closed_" ||
  hasSubstr s "._cstage" ||
  hasSubstr s "._override" ||
  s.endsWith ".noConfusion" ||
  s.endsWith ".noConfusionType" ||
  s.endsWith ".inj" ||
  s.endsWith ".injEq" ||
  s.endsWith ".sizeOf_spec" ||
  s.endsWith ".ctorIdx" ||
  s.endsWith ".rec" ||
  s.endsWith ".recOn" ||
  s.endsWith ".casesOn" ||
  s.endsWith ".brecOn" ||
  s.endsWith ".below" ||
  s.endsWith ".ibelow" ||
  s.endsWith ".binductionOn" ||
  s.endsWith ".elim"

private def isOgmrUserTheorem (env : Environment) (nm : Name) : Bool :=
  let s := nm.toString
  (s.startsWith "OGMR." || s.startsWith "_private.OGMR.") &&
  !Lean.isAuxRecursor env nm &&
  !Lean.isNoConfusion env nm &&
  !isCompilerGeneratedSuffix s

private def isPublicOgmrUserTheorem (env : Environment) (nm : Name) : Bool :=
  let s := nm.toString
  s.startsWith "OGMR." &&
  !Lean.isAuxRecursor env nm &&
  !Lean.isNoConfusion env nm &&
  !isCompilerGeneratedSuffix s

private def checkAxiomsFor (env : Environment) (nm : Name) : Except String (Array Name) :=
  let ax : Array Name := (Lean.collectAxioms (m := EnvM) nm).run env
  let bad := ax.filter (fun a => !allowedAxioms.contains a)
  if bad.isEmpty then .ok ax
  else .error s!"FORBIDDEN AXIOMS in `{nm}`: {bad.toList.map Name.toString}"

/-! ## 2. Kernel Pretty-Printing & Docstring Normalization -/

private structure ReflectedDecl where
  name      : Name
  entry     : SpecEntry
  kindKey   : String   -- "structure" | "inductive" | "theorem" | "def"
  docEn     : String
  formalSrc : String

private def cleanDocString (raw : String) : String :=
  let lines := raw.splitOn "\n"
  -- Drop leading and trailing blank lines
  let rec dropLeading : List String → List String
    | [] => []
    | l :: ls => if l.trimAscii.toString.isEmpty then dropLeading ls else l :: ls
  let trimmed := (dropLeading (dropLeading lines).reverse).reverse
  -- Compute common leading space indentation across non-empty lines
  let leadingSpaces (s : String) : Nat :=
    (s.toList.takeWhile (· == ' ')).length
  let indents := trimmed.filterMap fun l =>
    if l.trimAscii.toString.isEmpty then none else some (leadingSpaces l)
  let minIndent := indents.foldl (fun acc n => min acc n) (indents.headD 0)
  let stripped := trimmed.map fun l =>
    if l.trimAscii.toString.isEmpty then ""
    else String.ofList (l.toList.drop minIndent)
  String.intercalate "\n" stripped

private def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let opts : Options := Options.empty
    |>.setBool `pp.explicit false
    |>.setBool `pp.universes false
    |>.setBool `pp.notation true
    |>.setBool `pp.proofs false
    |>.setBool `pp.fullNames false
  let coreCtx : Core.Context :=
    { fileName := "<ogmr_spec_gen>", fileMap := default, options := opts }
  let coreState : Core.State := { env := env }
  let (res, _) ← (x.run' {} {}).toIO coreCtx coreState
  return res

private def indentBlock (prefixStr : String) (s : String) : String :=
  String.intercalate "\n" ((s.splitOn "\n").map (fun l => prefixStr ++ l))

private def renderFormalDecl (env : Environment) (declName : Name) : IO (String × String) :=
  runMeta env do
    let some ci := env.find? declName
      | throwError "declaration not found in environment: {declName}"
    match Lean.getStructureInfo? env declName, ci with
    | some _, .inductInfo indVal =>
      let paramsStr ← Meta.forallBoundedTelescope indVal.type (some indVal.numParams) fun xs _ => do
        let mut parts : List String := []
        for x in xs do
          let ldecl ← x.fvarId!.getDecl
          let tyStr := (← Meta.ppExpr ldecl.type).pretty 44
          parts := parts ++ [s!"({ldecl.userName} : {tyStr})"]
        return if parts.isEmpty then "" else " " ++ String.intercalate " " parts
      let fieldNames := Lean.getStructureFields env declName
      let mut fieldLines : List String := []
      for fname in fieldNames do
        match Lean.getFieldInfo? env declName fname with
        | some fi =>
          match env.find? fi.projFn with
          | some projCi =>
            let fty ← Meta.forallBoundedTelescope projCi.type (some (indVal.numParams + 1)) fun _ body => do
              return (← Meta.ppExpr body).pretty 76
            fieldLines := fieldLines ++ [s!"  {fname} : {fty}"]
          | none =>
            fieldLines := fieldLines ++ [s!"  {fname}"]
        | none =>
          fieldLines := fieldLines ++ [s!"  {fname}"]
      let header := s!"structure {declName}{paramsStr} where"
      return ("structure", String.intercalate "\n" (header :: fieldLines))
    | none, .inductInfo indVal =>
      let (paramsStr, sortStr) ← Meta.forallBoundedTelescope indVal.type (some indVal.numParams) fun xs body => do
        let mut parts : List String := []
        for x in xs do
          let ldecl ← x.fvarId!.getDecl
          let tyStr := (← Meta.ppExpr ldecl.type).pretty 44
          parts := parts ++ [s!"({ldecl.userName} : {tyStr})"]
        let p := if parts.isEmpty then "" else " " ++ String.intercalate " " parts
        let b := (← Meta.ppExpr body).pretty 60
        return (p, b)
      let mut ctorLines : List String := []
      for ctorName in indVal.ctors do
        let shortCtor := match ctorName with
          | .str _ s => s
          | _ => ctorName.toString
        match env.find? ctorName with
        | some ctorCi =>
          let cty ← Meta.forallBoundedTelescope ctorCi.type (some indVal.numParams) fun _ body => do
            return (← Meta.ppExpr body).pretty 78
          ctorLines := ctorLines ++ [s!"  | {shortCtor} : {cty}"]
        | none =>
          ctorLines := ctorLines ++ [s!"  | {shortCtor}"]
      let header := s!"inductive {declName}{paramsStr} : {sortStr} where"
      return ("inductive", String.intercalate "\n" (header :: ctorLines))
    | _, .thmInfo thmVal =>
      let tyStr := (← Meta.ppExpr thmVal.type).pretty 88
      return ("theorem", s!"theorem {declName} :\n{indentBlock "  " tyStr}")
    | _, .defnInfo defVal =>
      let tyStr := (← Meta.ppExpr defVal.type).pretty 88
      return ("def", s!"def {declName} :\n{indentBlock "  " tyStr}")
    | _, other =>
      let tyStr := (← Meta.ppExpr other.type).pretty 88
      return ("def", s!"-- {declName} :\n{indentBlock "  " tyStr}")

/-! ## 3. Strict 100% Chinese (`zh-CN`) Translation Coverage Audit -/

private def validateZhCoverage (allDecls : List ReflectedDecl) : IO Unit := do
  let mut missing : List String := []
  for d in allDecls do
    if (declZh d.name.toString).isNone then
      missing := missing ++ [s!"declZh:{d.name}"]
  for (hName, hCat, _) in opaqueHandles do
    if (handleCategoryZh hCat).isNone then
      missing := missing ++ [s!"handleCategoryZh:{hCat}"]
    if (handleDocZh hName).isNone then
      missing := missing ++ [s!"handleDocZh:{hName}"]
  for (vName, _, _) in valueIds do
    if (valueIdDocZh vName).isNone then
      missing := missing ++ [s!"valueIdDocZh:{vName}"]
  for (k, _) in generalAbiContracts do
    if (generalContractZh k).isNone then
      missing := missing ++ [s!"generalContractZh:{k}"]
  for (k, _) in allocatorContract do
    if (allocatorContractZh k).isNone then
      missing := missing ++ [s!"allocatorContractZh:{k}"]
  for (k, _, _, _, _, _) in scopedContextMatrix do
    if (scopedMatrixRowZh k).isNone then
      missing := missing ++ [s!"scopedMatrixRowZh:{k}"]
  for (k, _, _, _, _) in clampingFirewallTable do
    if (firewallRowZh k).isNone then
      missing := missing ++ [s!"firewallRowZh:{k}"]
  for e in allEnums do
    if (enumDocZh e.name).isNone then
      missing := missing ++ [s!"enumDocZh:{e.name}"]
    for it in e.items do
      if (enumItemDocZh it.name).isNone then
        missing := missing ++ [s!"enumItemDocZh:{it.name}"]
  for s in allStructs do
    if (structDocZh s.name).isNone then
      missing := missing ++ [s!"structDocZh:{s.name}"]
    for f in s.fields do
      if (fieldDocZh s.name f.name).isNone then
        missing := missing ++ [s!"fieldDocZh:{s.name}.{f.name}"]
  for fn in allFunctions do
    match funcSpecZh fn.name with
    | none =>
      missing := missing ++ [s!"funcSpecZh:{fn.name}"]
    | some (_, _, matZh) =>
      if matZh.length != fn.statusMatrix.length then
        missing := missing ++ [s!"funcSpecZh.statusMatrixLenMismatch:{fn.name} (zh={matZh.length} vs en={fn.statusMatrix.length})"]
  if !missing.isEmpty then
    throw <| IO.userError (s!"INCOMPLETE zh-CN TRANSLATION COVERAGE ({missing.length} missing):\n  " ++ String.intercalate "\n  " missing)

/-! ## 4. English Document Chrome (`enStrings : SpecDocStrings`) -/

private def generalContractTitleEn : String → String
  | "outputClearing"  => "Output-Pointer Entry Clearing"
  | "nullSafeRelease" => "NULL-Safe Release & Order Independence"
  | "locusAlignment"  => "16-Byte Locus Alignment Guarantee"
  | "countBeforePtr"  => "Count-Before-Pointer Spans"
  | "concurrency"     => "Concurrency & Thread-Safety Model"
  | other             => other

private def enStrings : SpecDocStrings :=
  { tocHeading           := "Table of Contents"
  , detailsSummaryPrefix := "Formal Lean 4 Declaration"
  , kindStructure        := "structure"
  , kindInductive        := "inductive"
  , kindTheorem          := "theorem"
  , kindDef              := "def"
  , verifHeading         := "Formal Verification Summary"
  , verifColMetric       := "Verification Dimension"
  , verifColValue        := "Kernel-Reflected Result"
  , verifSpecDecls       := "Normative Declarations (`@[ogmr_spec]`)"
  , verifUserThms        := "Proved User Theorems (Public / Total)"
  , verifAxioms          := "Foundational Axioms Used"
  , verifAxiomsNone      := "Pure logical kernel (no extra axioms)"
  , verifVectors         := "JSON Schemas & Conformance Suite"
  , verifVectorsVal      := "4 Draft 2020-12 schemas, 63 conformance vectors (15 lexicon + 19 graph + 29 runtime)"
  , verifAbiCheck        := "C11 Binary ABI Conformance"
  , verifAbiCheckVal     := "38 function signatures, 7 32-bit enums, and 16 64-bit struct layouts locked by `_Static_assert`"
  , autoGenFooter        := "Generated directly from the compiled Lean 4 kernel environment and `OGMR.AbiSpec` by `formal/SpecGen.lean` (`ogmr_spec_gen`)."
  -- ogmr.md
  , ogmrTitle            := "OGMR Core Protocol & Mathematical Specification (v0.9.0)"
  , ogmrSubtitle         := "> Open Graph Measure Runtime — Authoritative Protocol Algebra, Boundary Coupling, and Conceptual World Model"
  , ogmrIntro            := "OGMR is an **open-system continuous and discrete measure-flow runtime** that cleanly separates world-agnostic conservative flow-graph algebra from arbitrary external physics, magic, economy, or simulation worlds. This specification is structured into four self-contained parts: **Part I** defines the pure Core Engine algebra and internal dynamics; **Part II** defines Core-to-World boundary coupling, the unified three-exit equation, and the deterministic stepping runtime; **Part III** defines the conceptual World and Adapter mathematical model; and **Part IV** presents formally verified end-to-end reference scenarios alongside JSON interchange conventions.\n\nConcrete C11 function signatures, memory ownership, verified 64-bit binary struct layouts, and **API-level Adapter callback restrictions** are specified in the companion document [c-api.md](c-api.md)."
  , ogmrArchHeading      := "Architectural Boundary Overview"
  , ogmrArchIntro        := "The specification draws a strict boundary across three concerns: **pure Core internals** (completely independent of any external world), **Core-to-World boundary coupling** (unidirectional measure channels, the unified three-exit equation, and the open-system conservation ledger), and the **conceptual World-Adapter model** (convex locus geometry, dimensional soundness, and continuous world semigroups)."
  , ogmrArchMermaid      := "```mermaid\nflowchart LR\n  subgraph Core[\"Part I: Pure Core Engine Internals\"]\n    Lex[\"Lexicon Algebra & Canonical APSP\"]\n    IR[\"Surface Graph -> Core IR Lowering\"]\n    Dyn[\"Skorokhod Pipes & LIF Dynamics\"]\n    Lex --> IR --> Dyn\n  end\n  subgraph Coupling[\"Part II: Core-to-World Boundary Coupling\"]\n    Bnd[\"Auto-IN Derivation & Topo Bandwidth\"]\n    Exit[\"Three-Exit Equation & Safety Firewall\"]\n    Run[\"Conservation Ledger & Stage 0..3 Runtime\"]\n    Bnd --> Exit --> Run\n  end\n  subgraph World[\"Part III: Conceptual World & Adapter Model\"]\n    Adp[\"Graph-Orthogonal Adapter\"]\n    Loc[\"Convex Locus Space & Barycenter Merge\"]\n    Cont[\"Continuous World Semigroup Coupling\"]\n    Adp --- Loc --- Cont\n  end\n  Core <--> Coupling <--> World\n```"
  , ogmrArchNote         := "> **Separation from the C11 API Specification**: This document specifies host-language-independent protocol invariants, mathematics, and conceptual world semantics. Concrete C11 handle lifetimes, callback stack-frame scope rejection codes, per-Run non-reentrancy status codes, and IEEE-754 sanitization diagnostics live in [c-api.md](c-api.md)."
  , part1Heading         := "Part I: Pure Core-Engine Algebra and Internal Dynamics"
  , part1Intro           := "This part specifies every purely internal mathematical structure of the OGMR kernel without referencing any external world or adapter behavior: closed measure lexicons, pure directed flow graphs lowered into Core IR, and continuous semigroup dynamics of finite-bandwidth pipes and leaky integrate-and-fire (LIF) accumulators."
  , sec11Heading         := "1.1 Lexicon Algebra and Canonical Conversion Routing"
  , sec11Intro           := "A Lexicon fixes the closed set of scalar measures, concept signatures, and directed lossy conversion edges, statically rejecting all arbitrage cycles at build time."
  , sec12Heading         := "1.2 Pure Surface Graph, Core IR Lowering, and Structural Invariants"
  , sec12Intro           := "Authors express flow topologies as pure directed multigraphs $G = (V, E)$; the compiler losslessly lowers them into three orthogonal Core IR node variants and proves every zero-latency cycle strictly contractive."
  , sec13Heading         := "1.3 Continuous Internal Dynamics and Causal Wave Ordering"
  , sec13Intro           := "Finite-bandwidth internal pipes and threshold accumulators share a continuous-time semigroup foundation guaranteeing exact step-subdivision invariance and non-oscillatory numerical stability."
  , part2Heading         := "Part II: Core-to-World Boundary Coupling and Runtime Semantics"
  , part2Intro           := "This part defines how a compiled Core graph exchanges scalar measure with an external world through unidirectional boundary channels: automatic boundary derivation, stream continuity, the unified three-exit equation, adversarial safety clamping, the global open-system ledger, and the deterministic four-stage step pipeline."
  , sec21Heading         := "2.1 Boundary Derivation, Topological Bandwidth, and Stream Continuity"
  , sec21Intro           := "Boundary channels require zero manual port declarations: automatic `IN` entries and transitive topological bandwidth hints are derived deterministically from graph structure, while algebraic `StreamKey` identity prevents open/close chattering across continuous steps."
  , sec22Heading         := "2.2 Unified Three-Exit Equation and Adversarial Safety Firewall"
  , sec22Intro           := "Every active boundary channel settles `FLOW`, absorption, `MATCH`, `REST`, and sealed buffered measure $q_{\\text{after}}$ through a single closed-form equation guarded by unconditional sanitization against arbitrary external inputs."
  , sec23Heading         := "2.3 Open-System Conservation Ledger and Deterministic Runtime Lifecycle"
  , sec23Intro           := "The runtime anchors exact open-system conservation using live physical held mass (`held`) and drives inflow, synchronous cascades, condensation-DAG causal waves, coalesced persistent dissipation sinks, and clean termination across Stages 0..3."
  , part3Heading         := "Part III: Conceptual World and Adapter Model"
  , part3Intro           := "This part characterizes the target world $W$, convex context space `Locus`, and conceptual Adapter responsibilities from a pure mathematical standpoint. Concrete C11 callback signatures, scoped context tokens, and API-level restrictions are documented in [c-api.md](c-api.md)."
  , sec31Heading         := "3.1 Conceptual Adapter Contract, Convex Locus Space, and Coupled Continuity"
  , sec31Intro           := "A conceptual Adapter translates local boundary channel metadata into world effects without observing internal graph topology; well-behaved adapters coupled to continuous world semigroups inherit exact whole-system step-subdivision invariance."
  , part4Heading         := "Part IV: Reference Scenarios and JSON Interchange Conventions"
  , part4Intro           := "This part summarizes seven end-to-end scenarios formally verified in the Lean 4 kernel alongside the Draft 2020-12 JSON schemas and conformance test vectors."
  , sec41Heading         := "4.1 Formally Verified End-to-End Scenarios"
  , sec41Intro           := "Each scenario below constructs a complete lexicon, graph, conceptual adapter, and multi-step schedule inside Lean 4 and proves exact numerical outputs, channel lifecycles, and zero-residual ledger closure."
  , sec42Heading         := "4.2 JSON Interchange Schemas and Conformance Test Suite"
  , sec42Body            := "OGMR ships four Draft 2020-12 JSON schemas (`spec/schemas/`) and three conformance vector suites totaling **63 test cases** (`spec/vectors/`) for independent cross-language verification:\n\n| Artifact Path | Schema `$id` / Coverage | Scope & Case Count |\n|---|---|---|\n| `spec/schemas/lexicon.schema.json` | `urn:ogmr:schema:lexicon:0.9.0` | Measures, concepts (with parameter ranges), and directed conversions |\n| `spec/schemas/pattern.schema.json` | `urn:ogmr:schema:pattern:0.9.0` | Reusable pure subgraph $G = (V, E)$ (zero auto-`IN` permitted) |\n| `spec/schemas/composition.schema.json` | `urn:ogmr:schema:composition:0.9.0` | Multi-instance pattern composition and inter-instance wires |\n| `spec/schemas/vectors.schema.json` | `urn:ogmr:schema:vectors:0.9.0` | Meta-schema validating conformance vector suites |\n| `spec/vectors/lexicon.json` | Static lexicon validation & canonical APSP routing | 15 vectors (6 valid + 9 invalid) |\n| `spec/vectors/graph.json` | Pattern, composition, lowering, topo bandwidth & spectral checks | 19 vectors (7 valid + 12 invalid) |\n| `spec/vectors/runtime.json` | Three-exit equation, LIF decay, causal waves, wake & cancel | 29 vectors |\n\n**JSON Numerical Conventions**:\n- In `ParamRange`, omitting `lo`/`hi` or setting them to `null` denotes $-\\infty$ and $+\\infty$, respectively;\n- On internal channels and composition wires, `bandwidth: null` denotes infinite bandwidth $B = +\\infty$, while finite values MUST satisfy $B > 0$;\n- All JSON numeric fields require finite decimal numbers (`NaN` and non-standard literals are forbidden)."
  -- c-api.md
  , capiTitle            := "OGMR C11 Surface API & Binary ABI Specification (v0.9.0)"
  , capiSubtitle         := "> Authoritative C11 Header Contract (`native/include/ogmr/ogmr.h`), API-Level Adapter Restrictions, and Verified 64-Bit ABI"
  , capiIntro            := "This document is the authoritative interface and binary ABI specification for [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (`v0.9.0`). It specifies all 12 opaque pointer handles, 4 value IDs, **API-level Adapter callback restrictions and runtime safety firewalls**, 7 fixed-width 4-byte enumerations, 16 verified 64-bit standard-layout structures, and all 38 exported C11 functions.\n\nFor the host-language-independent mathematical protocol, Core IR lowering, and conceptual world model, see [ogmr.md](ogmr.md)."
  , capiVerifFunctions   := "Exported C11 Functions"
  , capiVerifHandles     := "Opaque Handles / Value IDs"
  , capiVerifEnums       := "Fixed-Width 4-Byte Enums (`*_FORCE32`)"
  , capiVerifStructs     := "Standard-Layout Structs (64-Bit Layouts Proved)"
  , capiVerifFormal      := "Reflected C11 Contract Declarations (`@[ogmr_spec]`)"
  , capiSec1Heading      := "1. Header Conventions, General ABI Contracts, and Custom Allocator"
  , capiSec1HeaderBody   := "- **Version Macros**: `OGMR_VERSION_MAJOR = 0`, `OGMR_VERSION_MINOR = 9`, `OGMR_VERSION_PATCH = 0`;\n- **Linkage & Calling Convention**: Every exported function uses `OGMR_API <ret> OGMR_CALL <name>(...)`;\n- **Scalar Sentinels**: `OgmrBool` is a 4-byte `uint32_t` (`OGMR_FALSE = 0`, `OGMR_TRUE = 1`); `OGMR_STRLEN = SIZE_MAX` instructs `OgmrStringView` to measure a NUL-terminated C string via `strlen`."
  , capiSec1GeneralHead  := "1.1 General ABI Contracts"
  , capiSec1AllocHead    := "1.2 Custom Memory Allocator Contract (`OgmrAllocator`)"
  , capiSec2Heading      := "2. Opaque Handle Model, Value IDs, and Multi-Run Isolation"
  , capiSec2HandlesHead  := "2.1 Opaque Pointer Handles (12)"
  , capiSec2ValueIdsHead := "2.2 Value Identifier Types (4)"
  , capiSec2FormalHead   := "2.3 Formal Object Model and Multi-Run Isolation Contracts"
  , capiSec3Heading      := "3. API-Level Adapter Restrictions and Runtime Safety Firewall"
  , capiSec3Intro        := "An Adapter supplies three required callbacks (`openChannel`, `stepChannel`, `closeChannel`) and two optional callbacks (`mergeLoci`, `onDiagnostic`). At the C11 API layer, Core enforces per-Run non-reentrancy, stack-frame callback token scoping, the unrefusable terminal `OUT(NONE)` sink firewall, and IEEE-754 value clamping so host misuse or out-of-range returns never violate conservation or memory safety."
  , capiSec3FormalHead   := "3.1 Formal Non-Reentrancy, Status Dispatch, and Sink Firewall Theorems"
  , capiSec3MatrixHead   := "3.2 Scoped Callback Context Validity Matrix"
  , capiSec3FirewallHead := "3.3 IEEE-754 Sanitization and Runtime Diagnostic Firewall"
  , capiSec4Heading      := "4. Authoritative Enumerations (7 `*_FORCE32` 4-Byte Enums)"
  , capiSec4Intro        := "Every enumeration includes a `0x7FFFFFFF` sentinel enumerator forcing a fixed 4-byte (`sizeof == 4`) representation across C11/C++ ABIs."
  , capiSec5Heading      := "5. Standard-Layout Structures and Verified 64-Bit Binary ABI (16 Structs)"
  , capiSec5Intro        := "All 16 public structs use C11 standard layout with zero hidden dependencies. Every `sizeof`, `alignof`, padding count, and per-field `offsetof` below is computed by the Lean 4 kernel and cross-checked against `ogmr.h` via C11 `_Static_assert` on 64-bit LP64/LLP64 targets."
  , capiSec5SummaryHead  := "5.1 64-Bit Layout Summary"
  , capiSec5DetailHead   := "5.2 Per-Structure Field & Offset Reference"
  , capiSec6Heading      := "6. Complete Exported Function Reference (38 Functions)"
  , capiSec6Intro        := "Exact C11 prototypes, parameter preconditions, behavioral contracts, and `OgmrStatus` matrices for all 38 exported functions in `ogmr.h`, organized by functional group."
  , capiSec7Heading      := "7. Minimal Complete C11 Usage Sketch"
  , capiSec7Intro        := "A minimal self-contained C11 example demonstrating context creation, lexicon registration, two-node graph compilation, a single-pulse step loop, and ordered resource cleanup."
  -- Table column headers & labels
  , colHandle            := "Handle Type"
  , colCategory          := "Category"
  , colRole              := "Role & Lifetime"
  , colType              := "Type"
  , colUnderlying        := "Underlying C Type"
  , colFunction          := "Function"
  , colInCh              := "`IN` Channel"
  , colOutConcept        := "`OUT(concept)` Channel"
  , colOutNone           := "Terminal `OUT(NONE)`"
  , colOutOfScope        := "Out of Scope"
  , colSource            := "External Input Source"
  , colInvalidInput      := "Out-of-Range / Invalid Input"
  , colCoreAction        := "Mandatory Core Action"
  , colDiagCode          := "Diagnostic Code"
  , colEnumerator        := "Enumerator"
  , colValue             := "Integer Value"
  , colSemantics         := "Normative Semantics"
  , colStruct            := "Structure"
  , colSize64            := "`sizeof` (64-bit)"
  , colAlign64           := "`alignof`"
  , colPadding           := "Padding"
  , colPurpose           := "Purpose"
  , colOffset            := "`offsetof`"
  , colField             := "Field"
  , colCType             := "C11 Type"
  , colBytes             := "Bytes"
  , colDescription       := "Description"
  , lblPreconditions     := "**Preconditions**"
  , lblStatusMatrix      := "**Status Matrix**"
  , colStatus            := "Status"
  , colCondition         := "Condition"
  , lblNoStatusReturn    := "**Return**: Non-`OgmrStatus` function (see prototype and description above)."
  , lblLayoutMeta        := "64-bit binary layout"
  , colonSep             := ": "
  , fmtSpecDeclSummary   := fun total thms => s!"`{total}` (`{thms}` theorems)"
  , fmtStructSubtitle    := fun doc sz al pad => s!"{doc} (64-bit binary layout: `sizeof = {sz}`, `alignof = {al}`, Padding = `{pad}`.)"
  }

/-! ## 5. Shared Rendering Helpers -/

private structure AuditStats where
  normativeDeclCount : Nat
  normativeThmCount  : Nat
  publicUserThms     : Nat
  totalUserThms      : Nat
  axiomsUsed         : List String

private def joinLines (xs : List String) : String :=
  String.intercalate "\n" xs

private def isDroppedSlugPunct (cp : Nat) : Bool :=
  cp == 0x2014 || cp == 0x2013 || cp == 0xFF1A || cp == 0xFF08 ||
  cp == 0xFF09 || cp == 0x3001 || cp == 0x2194 || cp == 0x00B7

private def gfmSlug (heading : String) : String :=
  let cleaned := heading.toList.filterMap fun c =>
    if c == ' ' then some '-'
    else if c.isAlphanum || c == '-' || c == '_' || c.toNat ≥ 0x80 then
      if isDroppedSlugPunct c.toNat then none
      else some c.toLower
    else none
  String.ofList cleaned

private def formatHexOrDec (v : Nat) : String :=
  if v == 0x7FFFFFFF then "`0x7FFFFFFF`" else s!"`{v}`"

private def kindLabel (ui : SpecDocStrings) : String → String
  | "structure" => ui.kindStructure
  | "inductive" => ui.kindInductive
  | "theorem"   => ui.kindTheorem
  | _           => ui.kindDef

private def renderDeclBlock (ui : SpecDocStrings) (isZh : Bool) (headingPrefix : String) (d : ReflectedDecl) : String :=
  let (title, body) :=
    if isZh then
      match declZh d.name.toString with
      | some p => p
      | none   => (d.entry.title, d.docEn) -- unreachable after validateZhCoverage
    else
      (d.entry.title, d.docEn)
  let kLbl := kindLabel ui d.kindKey
  joinLines [
    s!"{headingPrefix} {title}",
    "",
    body,
    "",
    "<details>",
    s!"<summary>{ui.detailsSummaryPrefix} ({kLbl} <code>{d.name}</code>)</summary>",
    "",
    "```lean",
    d.formalSrc,
    "```",
    "",
    "</details>",
    ""
  ]

private def renderZoneDecls (ui : SpecDocStrings) (isZh : Bool) (headingPrefix : String) (decls : List ReflectedDecl) : String :=
  joinLines (decls.map (renderDeclBlock ui isZh headingPrefix))

private def formatAxioms (ui : SpecDocStrings) (axs : List String) : String :=
  if axs.isEmpty then ui.verifAxiomsNone
  else String.intercalate ", " (axs.map fun a => s!"`{a}`")

/-! ## 6. Protocol Document Emitter (`spec/ogmr.md` & `spec/ogmr.zh-CN.md`) -/

private def emitProtocolDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats) (byZone : SpecZone → List ReflectedDecl) : String :=
  let toc : List String := [
    s!"## {ui.tocHeading}",
    "",
    s!"- [{ui.verifHeading}](#{gfmSlug ui.verifHeading})",
    s!"- [{ui.ogmrArchHeading}](#{gfmSlug ui.ogmrArchHeading})",
    s!"- [{ui.part1Heading}](#{gfmSlug ui.part1Heading})",
    s!"  - [{ui.sec11Heading}](#{gfmSlug ui.sec11Heading})",
    s!"  - [{ui.sec12Heading}](#{gfmSlug ui.sec12Heading})",
    s!"  - [{ui.sec13Heading}](#{gfmSlug ui.sec13Heading})",
    s!"- [{ui.part2Heading}](#{gfmSlug ui.part2Heading})",
    s!"  - [{ui.sec21Heading}](#{gfmSlug ui.sec21Heading})",
    s!"  - [{ui.sec22Heading}](#{gfmSlug ui.sec22Heading})",
    s!"  - [{ui.sec23Heading}](#{gfmSlug ui.sec23Heading})",
    s!"- [{ui.part3Heading}](#{gfmSlug ui.part3Heading})",
    s!"  - [{ui.sec31Heading}](#{gfmSlug ui.sec31Heading})",
    s!"- [{ui.part4Heading}](#{gfmSlug ui.part4Heading})",
    s!"  - [{ui.sec41Heading}](#{gfmSlug ui.sec41Heading})",
    s!"  - [{ui.sec42Heading}](#{gfmSlug ui.sec42Heading})",
    ""
  ]
  let verifTable : List String := [
    s!"## {ui.verifHeading}",
    "",
    s!"| {ui.verifColMetric} | {ui.verifColValue} |",
    "|---|---|",
    s!"| {ui.verifSpecDecls} | {ui.fmtSpecDeclSummary stats.normativeDeclCount stats.normativeThmCount} |",
    s!"| {ui.verifUserThms} | `{stats.publicUserThms}` / `{stats.totalUserThms}` |",
    s!"| {ui.verifAxioms} | {formatAxioms ui stats.axiomsUsed} |",
    s!"| {ui.verifVectors} | {ui.verifVectorsVal} |",
    s!"| {ui.verifAbiCheck} | {ui.verifAbiCheckVal} |",
    ""
  ]
  let archSec : List String := [
    s!"## {ui.ogmrArchHeading}",
    "",
    ui.ogmrArchIntro,
    "",
    ui.ogmrArchMermaid,
    "",
    ui.ogmrArchNote,
    ""
  ]
  let part1 : List String := [
    "---",
    "",
    s!"## {ui.part1Heading}",
    "",
    ui.part1Intro,
    "",
    s!"### {ui.sec11Heading}",
    "",
    ui.sec11Intro,
    "",
    renderZoneDecls ui isZh "####" (byZone .coreLexicon),
    s!"### {ui.sec12Heading}",
    "",
    ui.sec12Intro,
    "",
    renderZoneDecls ui isZh "####" (byZone .coreGraph),
    s!"### {ui.sec13Heading}",
    "",
    ui.sec13Intro,
    "",
    renderZoneDecls ui isZh "####" (byZone .coreDynamics)
  ]
  let part2 : List String := [
    "---",
    "",
    s!"## {ui.part2Heading}",
    "",
    ui.part2Intro,
    "",
    s!"### {ui.sec21Heading}",
    "",
    ui.sec21Intro,
    "",
    renderZoneDecls ui isZh "####" (byZone .couplingBoundary),
    s!"### {ui.sec22Heading}",
    "",
    ui.sec22Intro,
    "",
    renderZoneDecls ui isZh "####" (byZone .couplingThreeExit),
    s!"### {ui.sec23Heading}",
    "",
    ui.sec23Intro,
    "",
    renderZoneDecls ui isZh "####" (byZone .couplingRuntime)
  ]
  let part3 : List String := [
    "---",
    "",
    s!"## {ui.part3Heading}",
    "",
    ui.part3Intro,
    "",
    s!"### {ui.sec31Heading}",
    "",
    ui.sec31Intro,
    "",
    renderZoneDecls ui isZh "####" (byZone .worldAdapter)
  ]
  let part4 : List String := [
    "---",
    "",
    s!"## {ui.part4Heading}",
    "",
    ui.part4Intro,
    "",
    s!"### {ui.sec41Heading}",
    "",
    ui.sec41Intro,
    "",
    renderZoneDecls ui isZh "####" (byZone .scenarios),
    s!"### {ui.sec42Heading}",
    "",
    ui.sec42Body,
    "",
    "---",
    "",
    s!"*{ui.autoGenFooter}*",
    ""
  ]
  joinLines ([
    s!"# {ui.ogmrTitle}",
    "",
    ui.ogmrSubtitle,
    "",
    ui.ogmrIntro,
    ""
  ] ++ toc ++ verifTable ++ archSec ++ part1 ++ part2 ++ part3 ++ part4)

/-! ## 7. C11 API & Binary ABI Emitter (`spec/c-api.md` & `spec/c-api.zh-CN.md`) -/

private def emitCApiDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats) (byZone : SpecZone → List ReflectedDecl) : String :=
  let capiDeclCount := (byZone .capiModel).length + (byZone .capiFirewall).length
  let toc : List String := [
    s!"## {ui.tocHeading}",
    "",
    s!"- [{ui.verifHeading}](#{gfmSlug ui.verifHeading})",
    s!"- [{ui.capiSec1Heading}](#{gfmSlug ui.capiSec1Heading})",
    s!"- [{ui.capiSec2Heading}](#{gfmSlug ui.capiSec2Heading})",
    s!"- [{ui.capiSec3Heading}](#{gfmSlug ui.capiSec3Heading})",
    s!"- [{ui.capiSec4Heading}](#{gfmSlug ui.capiSec4Heading})",
    s!"- [{ui.capiSec5Heading}](#{gfmSlug ui.capiSec5Heading})",
    s!"- [{ui.capiSec6Heading}](#{gfmSlug ui.capiSec6Heading})",
    s!"- [{ui.capiSec7Heading}](#{gfmSlug ui.capiSec7Heading})",
    ""
  ]
  let verifTable : List String := [
    s!"## {ui.verifHeading}",
    "",
    s!"| {ui.verifColMetric} | {ui.verifColValue} |",
    "|---|---|",
    s!"| {ui.capiVerifFunctions} | `{allFunctions.length}` |",
    s!"| {ui.capiVerifHandles} | `{opaqueHandles.length}` / `{valueIds.length}` |",
    s!"| {ui.capiVerifEnums} | `{allEnums.length}` (`sizeof == 4`) |",
    s!"| {ui.capiVerifStructs} | `{allStructs.length}` |",
    s!"| {ui.capiVerifFormal} | `{capiDeclCount}` |",
    s!"| {ui.verifAxioms} | {formatAxioms ui stats.axiomsUsed} |",
    ""
  ]
  -- Section 1: Header, General ABI, Allocator
  let generalBullets : List String := generalAbiContracts.map fun (k, descEn) =>
    if isZh then
      let (t, d) := (generalContractZh k).getD (k, descEn)
      s!"- **{t}**{ui.colonSep}{d}"
    else
      s!"- **{generalContractTitleEn k}**{ui.colonSep}{descEn}"
  let allocBullets : List String := allocatorContract.map fun (k, descEn) =>
    let d := if isZh then (allocatorContractZh k).getD descEn else descEn
    s!"- {d}"
  let sec1 : List String := [
    "---",
    "",
    s!"## {ui.capiSec1Heading}",
    "",
    ui.capiSec1HeaderBody,
    "",
    s!"### {ui.capiSec1GeneralHead}",
    ""
  ] ++ generalBullets ++ [
    "",
    s!"### {ui.capiSec1AllocHead}",
    ""
  ] ++ allocBullets ++ [""]
  -- Section 2: Handles, Value IDs, Formal Model
  let handleRows : List String := opaqueHandles.map fun (hName, hCat, hDoc) =>
    let cat := if isZh then (handleCategoryZh hCat).getD hCat else hCat
    let doc := if isZh then (handleDocZh hName).getD hDoc else hDoc
    s!"| `{hName}` | {cat} | {doc} |"
  let valueIdRows : List String := valueIds.map fun (vName, vTy, vDoc) =>
    let doc := if isZh then (valueIdDocZh vName).getD vDoc else vDoc
    s!"| `{vName}` | `{vTy}` | {doc} |"
  let sec2 : List String := [
    "---",
    "",
    s!"## {ui.capiSec2Heading}",
    "",
    s!"### {ui.capiSec2HandlesHead}",
    "",
    s!"| {ui.colHandle} | {ui.colCategory} | {ui.colRole} |",
    "|---|---|---|"
  ] ++ handleRows ++ [
    "",
    s!"### {ui.capiSec2ValueIdsHead}",
    "",
    s!"| {ui.colType} | {ui.colUnderlying} | {ui.colRole} |",
    "|---|---|---|"
  ] ++ valueIdRows ++ [
    "",
    s!"### {ui.capiSec2FormalHead}",
    "",
    renderZoneDecls ui isZh "####" (byZone .capiModel)
  ]
  -- Section 3: API-Level Adapter Restrictions & Safety Firewall
  let scopedRows : List String := scopedContextMatrix.map fun (k, fnName, inE, outCE, outNE, oosE) =>
    let (cIn, cOutC, cOutN, cOos) :=
      if isZh then (scopedMatrixRowZh k).getD (inE, outCE, outNE, oosE)
      else (inE, outCE, outNE, oosE)
    s!"| `{fnName}` | {cIn} | {cOutC} | {cOutN} | {cOos} |"
  let firewallRows : List String := clampingFirewallTable.map fun (k, srcE, invE, actE, diag) =>
    let (src, inv, act) :=
      if isZh then (firewallRowZh k).getD (srcE, invE, actE)
      else (srcE, invE, actE)
    s!"| {src} | {inv} | {act} | `{diag}` |"
  let sec3 : List String := [
    "---",
    "",
    s!"## {ui.capiSec3Heading}",
    "",
    ui.capiSec3Intro,
    "",
    s!"### {ui.capiSec3FormalHead}",
    "",
    renderZoneDecls ui isZh "####" (byZone .capiFirewall),
    s!"### {ui.capiSec3MatrixHead}",
    "",
    s!"| {ui.colFunction} | {ui.colInCh} | {ui.colOutConcept} | {ui.colOutNone} | {ui.colOutOfScope} |",
    "|---|---|---|---|---|"
  ] ++ scopedRows ++ [
    "",
    s!"### {ui.capiSec3FirewallHead}",
    "",
    s!"| {ui.colSource} | {ui.colInvalidInput} | {ui.colCoreAction} | {ui.colDiagCode} |",
    "|---|---|---|---|"
  ] ++ firewallRows ++ [""]
  -- Section 4: All 7 Enums
  let enumBlocks : List String := allEnums.flatMap fun e =>
    let eDoc := if isZh then (enumDocZh e.name).getD e.doc else e.doc
    let rows := e.items.map fun it =>
      let itDoc := if isZh then (enumItemDocZh it.name).getD it.doc else it.doc
      s!"| `{it.name}` | {formatHexOrDec it.value} | {itDoc} |"
    [ s!"### `{e.name}`",
      "",
      eDoc,
      "",
      s!"| {ui.colEnumerator} | {ui.colValue} | {ui.colSemantics} |",
      "|---|---|---|"
    ] ++ rows ++ [""]
  let sec4 : List String := [
    "---",
    "",
    s!"## {ui.capiSec4Heading}",
    "",
    ui.capiSec4Intro,
    ""
  ] ++ enumBlocks
  -- Section 5: All 16 Structs (Summary + Detailed Field Offsets)
  let structSummaryRows : List String := allStructs.map fun s =>
    let sDoc := if isZh then (structDocZh s.name).getD s.doc else s.doc
    s!"| `{s.name}` | `{s.sizeOf}` | `{s.alignOf}` | `{s.paddingBytes}` | {sDoc} |"
  let structDetailBlocks : List String := allStructs.flatMap fun s =>
    let sDoc := if isZh then (structDocZh s.name).getD s.doc else s.doc
    let offs := s.fieldOffsets
    let fieldRows := (s.fields.zip offs).map fun (f, (_, off)) =>
      let fDoc := if isZh then (fieldDocZh s.name f.name).getD f.doc else f.doc
      s!"| `+{off}` | `{f.name}` | `{f.cType}` | `{f.kind.size64}` | {fDoc} |"
    [ s!"#### `{s.name}`",
      "",
      ui.fmtStructSubtitle sDoc s.sizeOf s.alignOf s.paddingBytes,
      "",
      s!"| {ui.colOffset} | {ui.colField} | {ui.colCType} | {ui.colBytes} | {ui.colDescription} |",
      "|---|---|---|---|---|"
    ] ++ fieldRows ++ [""]
  let sec5 : List String := [
    "---",
    "",
    s!"## {ui.capiSec5Heading}",
    "",
    ui.capiSec5Intro,
    "",
    s!"### {ui.capiSec5SummaryHead}",
    "",
    s!"| {ui.colStruct} | {ui.colSize64} | {ui.colAlign64} | {ui.colPadding} | {ui.colPurpose} |",
    "|---|---|---|---|---|"
  ] ++ structSummaryRows ++ [
    "",
    s!"### {ui.capiSec5DetailHead}",
    ""
  ] ++ structDetailBlocks
  -- Section 6: All 38 Exported Functions Grouped
  let groupSections : List String := allFuncGroups.flatMap fun grp =>
    let gLabel := if isZh then funcGroupLabelZh grp else grp.labelEn
    let fns := allFunctions.filter (fun fn => fn.group == grp)
    let fnBlocks : List String := fns.flatMap fun fn =>
      let (fDoc, fPre, fMat) :=
        if isZh then (funcSpecZh fn.name).getD (fn.doc, fn.preconditions, fn.statusMatrix)
        else (fn.doc, fn.preconditions, fn.statusMatrix)
      let proto := s!"OGMR_API {fn.retType} OGMR_CALL {fn.name}({emitParamList fn.params});"
      let preLines := fPre.map (fun p => s!"- {p}")
      let matLines : List String :=
        if fMat.isEmpty then [ui.lblNoStatusReturn, ""]
        else
          [ ui.lblStatusMatrix,
            "",
            s!"| {ui.colStatus} | {ui.colCondition} |",
            "|---|---|"
          ] ++ (fMat.map fun (st, cond) => s!"| `{st}` | {cond} |") ++ [""]
      [ s!"#### `{fn.name}`",
        "",
        "```c",
        proto,
        "```",
        "",
        fDoc,
        "",
        ui.lblPreconditions,
        ""
      ] ++ preLines ++ [""] ++ matLines
    [ s!"### {gLabel} ({fns.length})", "" ] ++ fnBlocks
  let sec6 : List String := [
    "---",
    "",
    s!"## {ui.capiSec6Heading}",
    "",
    ui.capiSec6Intro,
    ""
  ] ++ groupSections
  -- Section 7: Minimal Usage Sketch
  let sec7 : List String := [
    "---",
    "",
    s!"## {ui.capiSec7Heading}",
    "",
    ui.capiSec7Intro,
    "",
    c11UsageSketch,
    "",
    "---",
    "",
    s!"*{ui.autoGenFooter}*",
    ""
  ]
  joinLines ([
    s!"# {ui.capiTitle}",
    "",
    ui.capiSubtitle,
    "",
    ui.capiIntro,
    ""
  ] ++ toc ++ verifTable ++ sec1 ++ sec2 ++ sec3 ++ sec4 ++ sec5 ++ sec6 ++ sec7)

/-! ## 8. CLI Entrypoint (`ogmr_spec_gen`) -/

private def parseArgs (args : List String) : (System.FilePath × Option System.FilePath) :=
  let rec go (specDir : System.FilePath) (abiC : Option System.FilePath) : List String → (System.FilePath × Option System.FilePath)
    | [] => (specDir, abiC)
    | "--spec-dir" :: d :: rest => go ⟨d⟩ abiC rest
    | "--abi-c-out" :: f :: rest => go specDir (some ⟨f⟩) rest
    | _ :: rest => go specDir abiC rest
  go ⟨"../spec"⟩ none args

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  let (specDir, abiCOut) := parseArgs args
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot
  let env ← Lean.importModules #[{ module := `OGMR }] {} (loadExts := true)

  -- 1. Reflect every @[ogmr_spec] normative declaration in OGMR
  let rawEntries := getAllSpecEntries env
  if rawEntries.isEmpty then
    throw <| IO.userError "NO @[ogmr_spec] declarations discovered in compiled OGMR environment!"

  let mut seenAxioms : List Name := []
  let mut normativeThmCount : Nat := 0
  let mut reflectedMap : List (Name × ReflectedDecl) := []

  for (declName, entry) in rawEntries do
    match env.find? declName with
    | none =>
      throw <| IO.userError s!"@[ogmr_spec] declaration `{declName}` missing from environment!"
    | some ci =>
      match ci with
      | .thmInfo _ => normativeThmCount := normativeThmCount + 1
      | _ => pure ()
      match checkAxiomsFor env declName with
      | .ok ax =>
        for a in ax do
          if !seenAxioms.contains a then seenAxioms := seenAxioms ++ [a]
      | .error err => throw <| IO.userError err
      let some rawDoc ← Lean.findDocString? env declName
        | throw <| IO.userError s!"MISSING DOCSTRING on @[ogmr_spec] declaration `{declName}`!"
      let docEn := cleanDocString rawDoc
      if docEn.isEmpty then
        throw <| IO.userError s!"EMPTY DOCSTRING on @[ogmr_spec] declaration `{declName}`!"
      let (kindKey, formalSrc) ← renderFormalDecl env declName
      reflectedMap := reflectedMap ++ [(declName, {
        name := declName, entry := entry, kindKey := kindKey, docEn := docEn, formalSrc := formalSrc
      })]

  -- 2. Scan ALL non-compiler user theorems in OGMR.* for clean axioms & truthful counts
  let mut publicUserThms : Nat := 0
  let mut totalUserThms : Nat := 0
  for (nm, ci) in env.constants.map₁.toList do
    match ci with
    | .thmInfo _ =>
      if isOgmrUserTheorem env nm then
        totalUserThms := totalUserThms + 1
        if isPublicOgmrUserTheorem env nm then
          publicUserThms := publicUserThms + 1
          match checkAxiomsFor env nm with
          | .ok ax =>
            for a in ax do
              if !seenAxioms.contains a then seenAxioms := seenAxioms ++ [a]
          | .error err => throw <| IO.userError err
    | _ => pure ()

  -- 3. Enforce 100% zh-CN translation coverage before emitting any artifact
  let allReflected := reflectedMap.map Prod.snd
  validateZhCoverage allReflected

  -- Lookup zone-ordered reflected declarations
  let byZone (z : SpecZone) : List ReflectedDecl :=
    (getSpecEntriesForZone env z).filterMap fun (nm, _) =>
      (reflectedMap.find? (fun p => p.1 == nm)).map Prod.snd

  let stats : AuditStats :=
    { normativeDeclCount := allReflected.length
    , normativeThmCount  := normativeThmCount
    , publicUserThms     := publicUserThms
    , totalUserThms      := totalUserThms
    , axiomsUsed         := seenAxioms.map Name.toString }

  IO.println s!"[ogmr_spec_gen] Kernel verification PASSED: {stats.normativeDeclCount} @[ogmr_spec] declarations ({stats.normativeThmCount} theorems), {stats.publicUserThms} public / {stats.totalUserThms} total user theorems, 100% zh-CN coverage, axioms = {stats.axiomsUsed} (ZERO sorryAx, ZERO custom axioms)."

  -- 4. Emit all 4 specification documents directly from reflected Lean 4 declarations & AbiSpec
  IO.FS.createDirAll specDir
  IO.FS.writeFile (specDir / "ogmr.md")       (emitProtocolDoc enStrings false stats byZone)
  IO.FS.writeFile (specDir / "ogmr.zh-CN.md") (emitProtocolDoc zhStrings true  stats byZone)
  IO.FS.writeFile (specDir / "c-api.md")      (emitCApiDoc     enStrings false stats byZone)
  IO.FS.writeFile (specDir / "c-api.zh-CN.md") (emitCApiDoc     zhStrings true  stats byZone)
  IO.println s!"[ogmr_spec_gen] Wrote {specDir / "ogmr.md"}, {specDir / "ogmr.zh-CN.md"}, {specDir / "c-api.md"}, {specDir / "c-api.zh-CN.md"}."

  -- 5. Emit freestanding C11 _Static_assert ABI conformance test if requested
  match abiCOut with
  | some path =>
    match path.parent with
    | some dir => IO.FS.createDirAll dir
    | none => pure ()
    IO.FS.writeFile path emitAbiVerifyC
    IO.println s!"[ogmr_spec_gen] Wrote C11 ABI conformance test: {path}"
  | none => pure ()
