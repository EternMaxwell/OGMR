import Lean
import Lean.Util.CollectAxioms
import OGMR.Spec.Attr
import OGMR.Interface.InterfaceSpec
import OGMR.Bindings.AbiSpec
import OGMR.Spec.I18nZh

/-!
  # SpecGen — 4-Tier Declaration-Driven OGMR Specification & C11 ABI Generator (`ogmr_spec_gen`)

  Reflects the compiled `OGMR` `.olean` kernel environment directly:
  1. Discovers every `@[ogmr_spec <zone> <order> "<title>"]` declaration across Tiers 0..2;
  2. Verifies non-empty Lean docstrings and strict axiom purity (`{propext, Classical.choice, Quot.sound}`);
  3. Audits ALL non-compiler user theorems in `OGMR.*` for clean axioms and truthful counts;
  4. Enforces 100% Chinese (`zh-CN`) translation coverage across ALL `@[ogmr_spec]`, `InterfaceSpec`,
     and `AbiSpec` items, failing hard on any missing translation key;
  5. Renders idiomatic Lean 4 formal signatures/fields/classes/theorems via `Lean.Meta.ppExpr`;
  6. Emits all 10 synchronized specification documents (`README`, `theory`, `runtime`, `interface`,
     `c-api` in both English and `zh-CN`) plus the freestanding C11 `_Static_assert` ABI verifier.
-/

open Lean
open OGMR.Spec.Attr
open OGMR.Interface.Spec
open OGMR.AbiSpec
open OGMR.Spec.I18nZh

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
  kindKey   : String   -- "class" | "structure" | "inductive" | "theorem" | "def"
  docEn     : String
  formalSrc : String

private def cleanDocString (raw : String) : String :=
  let lines := raw.splitOn "\n"
  let rec dropLeading : List String → List String
    | [] => []
    | l :: ls => if l.trimAscii.toString.isEmpty then dropLeading ls else l :: ls
  let trimmed := (dropLeading (dropLeading lines).reverse).reverse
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

private def formatBinder (userName : Name) (bi : BinderInfo) (tyStr : String) : String :=
  let isHyg := userName.hasMacroScopes
  match bi with
  | .instImplicit =>
    if isHyg then s!"[{tyStr}]" else s!"[{userName} : {tyStr}]"
  | .implicit =>
    s!"\{{userName} : {tyStr}}"
  | _ =>
    s!"({userName} : {tyStr})"

private def indentContinuation (contPrefix : String) (s : String) : String :=
  match s.splitOn "\n" with
  | [] => ""
  | first :: rest => String.intercalate "\n" (first :: rest.map (fun l => contPrefix ++ l))

private def renderFormalDecl (env : Environment) (declName : Name) : IO (String × String) :=
  runMeta env do
    let some ci := env.find? declName
      | throwError "declaration not found in environment: {declName}"
    match Lean.getStructureInfo? env declName, ci with
    | some _, .inductInfo indVal =>
      let isCls := Lean.isClass env declName
      let kw := if isCls then "class" else "structure"
      let paramsStr ← Meta.forallBoundedTelescope indVal.type (some indVal.numParams) fun xs _ => do
        let mut parts : List String := []
        for x in xs do
          let ldecl ← x.fvarId!.getDecl
          let tyStr := (← Meta.ppExpr ldecl.type).pretty 44
          parts := parts ++ [formatBinder ldecl.userName ldecl.binderInfo tyStr]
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
            fieldLines := fieldLines ++ [s!"  {fname} : {indentContinuation "    " fty}"]
          | none =>
            fieldLines := fieldLines ++ [s!"  {fname}"]
        | none =>
          fieldLines := fieldLines ++ [s!"  {fname}"]
      let header := s!"{kw} {declName}{paramsStr} where"
      return (kw, String.intercalate "\n" (header :: fieldLines))
    | none, .inductInfo indVal =>
      let (paramsStr, sortStr) ← Meta.forallBoundedTelescope indVal.type (some indVal.numParams) fun xs body => do
        let mut parts : List String := []
        for x in xs do
          let ldecl ← x.fvarId!.getDecl
          let tyStr := (← Meta.ppExpr ldecl.type).pretty 44
          parts := parts ++ [formatBinder ldecl.userName ldecl.binderInfo tyStr]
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
          ctorLines := ctorLines ++ [s!"  | {shortCtor} : {indentContinuation "    " cty}"]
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
  -- 1. All @[ogmr_spec] declarations
  for d in allDecls do
    if (declZh d.name.toString).isNone then
      missing := missing ++ [s!"declZh:{d.name}"]
  -- 2. All InterfaceSpec structured tables
  for (k, _, _, _, _) in stabilityTiers do
    if (stabilityTierZh k).isNone then missing := missing ++ [s!"stabilityTierZh:{k}"]
  for (k, _, _, _) in theoryToRuntimeTable do
    if (theoryToRuntimeZh k).isNone then missing := missing ++ [s!"theoryToRuntimeZh:{k}"]
  for (k, _, _, _) in operationalChannelRoles do
    if (operationalRoleZh k).isNone then missing := missing ++ [s!"operationalRoleZh:{k}"]
  for (k, _, _, _) in interfaceProfiles do
    if (interfaceProfileZh k).isNone then missing := missing ++ [s!"interfaceProfileZh:{k}"]
  for (k, _, _, _) in abstractObjects do
    if (abstractObjectZh k).isNone then missing := missing ++ [s!"abstractObjectZh:{k}"]
  for (k, _, _) in abstractStatuses do
    if (abstractStatusZh k).isNone then missing := missing ++ [s!"abstractStatusZh:{k}"]
  for (k, _, _, _, _, _) in abstractScopedMatrix do
    if (abstractScopedZh k).isNone then missing := missing ++ [s!"abstractScopedZh:{k}"]
  for (k, _, _, _, _) in abstractSanitizationFirewall do
    if (abstractFirewallZh k).isNone then missing := missing ++ [s!"abstractFirewallZh:{k}"]
  for (k, _, _, _) in worldPatternCards do
    if (worldPatternCardZh k).isNone then missing := missing ++ [s!"worldPatternCardZh:{k}"]
  -- 3. All AbiSpec entries
  for (hName, hCat, _) in opaqueHandles do
    if (handleCategoryZh hCat).isNone then missing := missing ++ [s!"handleCategoryZh:{hCat}"]
    if (handleDocZh hName).isNone then missing := missing ++ [s!"handleDocZh:{hName}"]
  for (vName, _, _) in valueIds do
    if (valueIdDocZh vName).isNone then missing := missing ++ [s!"valueIdDocZh:{vName}"]
  for (k, _) in generalAbiContracts do
    if (generalContractZh k).isNone then missing := missing ++ [s!"generalContractZh:{k}"]
  for (k, _) in allocatorContract do
    if (allocatorContractZh k).isNone then missing := missing ++ [s!"allocatorContractZh:{k}"]
  for (k, _, _, _, _, _) in scopedContextMatrix do
    if (scopedMatrixRowZh k).isNone then missing := missing ++ [s!"scopedMatrixRowZh:{k}"]
  for (k, _, _, _, _) in clampingFirewallTable do
    if (firewallRowZh k).isNone then missing := missing ++ [s!"firewallRowZh:{k}"]
  for e in allEnums do
    if (enumDocZh e.name).isNone then missing := missing ++ [s!"enumDocZh:{e.name}"]
    for it in e.items do
      if (enumItemDocZh it.name).isNone then missing := missing ++ [s!"enumItemDocZh:{it.name}"]
  for s in allStructs do
    if (structDocZh s.name).isNone then missing := missing ++ [s!"structDocZh:{s.name}"]
    for f in s.fields do
      if (fieldDocZh s.name f.name).isNone then missing := missing ++ [s!"fieldDocZh:{s.name}.{f.name}"]
  for fn in allFunctions do
    match funcSpecZh fn.name with
    | none => missing := missing ++ [s!"funcSpecZh:{fn.name}"]
    | some (_, preZh, matZh) =>
      if preZh.length != fn.preconditions.length then
        missing := missing ++ [s!"funcSpecZh.preconditionsLenMismatch:{fn.name} (zh={preZh.length} vs en={fn.preconditions.length})"]
      if matZh.length != fn.statusMatrix.length then
        missing := missing ++ [s!"funcSpecZh.statusMatrixLenMismatch:{fn.name} (zh={matZh.length} vs en={fn.statusMatrix.length})"]
  -- 4. Reverse orphan-key & duplicate-key audit on I18nZh registries
  let liveDeclNames := allDecls.map (fun d => d.name.toString)
  let mut seenDeclZh : List String := []
  for k in declZhKeys do
    if seenDeclZh.contains k then
      missing := missing ++ [s!"duplicateDeclZhKey:{k}"]
    else
      seenDeclZh := seenDeclZh ++ [k]
    if !liveDeclNames.contains k then
      missing := missing ++ [s!"orphanDeclZhKey:{k}"]
  let liveFuncNames := allFunctions.map CFuncSpec.name
  let mut seenFuncZh : List String := []
  for k in funcSpecZhKeys do
    if seenFuncZh.contains k then
      missing := missing ++ [s!"duplicateFuncSpecZhKey:{k}"]
    else
      seenFuncZh := seenFuncZh ++ [k]
    if !liveFuncNames.contains k then
      missing := missing ++ [s!"orphanFuncSpecZhKey:{k}"]
  if !missing.isEmpty then
    throw <| IO.userError (s!"zh-CN TRANSLATION / ORPHAN AUDIT FAILED ({missing.length} issues):\n  " ++ String.intercalate "\n  " missing)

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
  , kindClass            := "class"
  , verifHeading         := "Formal Verification Summary"
  , verifColMetric       := "Verification Dimension"
  , verifColValue        := "Kernel-Reflected Result"
  , verifSpecDecls       := "Normative Declarations (`@[ogmr_spec]`)"
  , verifTierBreakdown   := "Tier Breakdown (Theory / Runtime / Interface)"
  , verifUserThms        := "Proved User Theorems (Public / Total)"
  , verifAxioms          := "Foundational Axioms Used"
  , verifAxiomsNone      := "Pure logical kernel (no extra axioms)"
  , verifAbiCheck        := "C11 Binary ABI Conformance"
  , verifAbiCheckVal     := s!"{allFunctions.length} function signatures, {allEnums.length} 32-bit enums, and {allStructs.length} 64-bit struct layouts locked by `_Static_assert`"
  , autoGenFooter        := "Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`)."
  , fmtFooterWithAxioms  := fun ax => s!"Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`). (Foundational Axioms Used: {ax}.)"
  , colonSep             := ": "
  , fmtSpecDeclSummary   := fun total thms => s!"`{total}` (`{thms}` theorems)"
  , fmtTierBreakdown     := fun t r i => s!"`{t}` / `{r}` / `{i}`"
  , fmtStructSubtitle    := fun doc sz al pad => s!"{doc} (64-bit binary layout: `sizeof = {sz}`, `alignof = {al}`, Padding = `{pad}`.)"
  -- 1. spec/README.md
  , readmeTitle          := "OGMR Specification Suite Overview (v0.9.0)"
  , readmeSubtitle       := "> Open Graph Measure Runtime — 4-Tier Continuous-First Theory, Operational Runtime, Abstract Interface, and C11 ABI"
  , readmeIntro          := "OGMR separates its **pure continuous mathematical core**, **user-facing discrete operational runtime & world-adapter guide**, **language-agnostic abstract interface & extension rules**, and **concrete C11 binary ABI** into four clean specification tiers. Every document is generated directly from the compiled Lean 4 formalization by `ogmr_spec_gen`."
  , readmeMapHeading     := "Four-Tier Architecture and Stability Boundaries"
  , readmeDiagram        := "```text\n┌── Tier 0: theory.md ──────────────────────────────────── [Frozen at 1.0]\n│   Pure Continuous Core Theory & Discretization Bridge\n└─────────────────────────┬───────────────────────────────────────────────\n                          │  continuous -> discrete bridge\n                          ▼\n┌── Tier 1: runtime.md ─────────────────────────────────── [Highly Stable]\n│   Operational Runtime, Channel Roles & World-Adapter Guide\n└─────────────────────────┬───────────────────────────────────────────────\n                          │  language-agnostic interface contract\n                          ▼\n┌── Tier 2: interface.md ───────────────────────────────── [Core + Ext.]\n│   Abstract Interface, Pattern/Composition & Extension Soundness\n└─────────────────────────┬───────────────────────────────────────────────\n                          │  mechanical C11 ABI projection\n                          ▼\n┌── Tier 3: c-api.md ───────────────────────────────────── [Binding ABI]\n│   C11 Surface API (ogmr.h) & Verified 64-Bit Binary ABI\n└─────────────────────────────────────────────────────────────────────────\n```"
  , readmeTiersHeading   := "Reading Guide by Role"
  , colTier              := "Stability Tier"
  , colDocument          := "Document"
  , colAudience          := "Target Audience"
  , colFreezePolicy      := "Scope & Evolution Policy"
  , readmeNonCoreHeading := "Deferred Non-Core Extensions"
  , readmeNonCoreBody    := "- **JSON Data Interchange (Schemas / Vectors / `ogmr_json.h`)** and **Read-Only Lexicon/Graph Inspection Queries** are explicitly outside the formal Core. Both are deferred until the Core stabilizes and will then be formalized and generated through Lean with equal rigor.\n- Existing Draft 2020-12 JSON schemas (`spec/schemas/`) and 63 conformance vectors (`spec/vectors/`) remain validated for regression checking."
  -- 2. spec/theory.md
  , theoryTitle          := "OGMR Pure Continuous Core Theory (v0.9.0)"
  , theorySubtitle       := "> Tier 0 (Frozen at 1.0) — Continuous Measure-Flow Algebra, Skorokhod Reflection, Continuous LIF, and Discretization Bridge"
  , theoryIntro          := "This document defines the **pure continuous mathematical essence** of OGMR. All core laws are stated and proved in continuous time $t \\ge 0$ over any linearly ordered field first; Section 5 then establishes exact sampling and quantitative convergence bounds for discrete tick simulation.\n\nFor operational channel roles (`IN` / `OUT(concept)` / `OUT(NONE)`), discrete tick scheduling, and world-adapter design patterns, see [runtime.md](runtime.md)."
  , theoryScopeNote      := "> **Minimal Mathematical Primitives**: At the pure theory layer, OGMR consists solely of two irreducible primitives — the **Conservative Transport Conduit** (Skorokhod capacity reflection + arbitrage-free Lexicon conversion) and the **Open-System 3-Exit Boundary Operator** (external flux injection and 3-exit conservative partition). Operational channel taxonomy (`IN`, `OUT(concept)`, `OUT(NONE)`, `StreamKey`, `Stage 0..3`) and authoring conveniences (`Pattern`, `Composition`, `Import`) intentionally live in downstream tiers."
  , theorySec1Heading    := "1. Closed Measure Lexicon and Lyapunov Valuation Theory"
  , theorySec1Intro      := "A closed Lexicon defines scalar measures and directed lossy conversion edges, proving a global no-arbitrage iff characterization that makes multi-hop conversion strictly Lyapunov-monotone and selects unique canonical optimal routes."
  , theorySec2Heading    := "2. Pure Flow Network and Continuous Conservative Conduit"
  , theorySec2Intro      := "Flow topologies are pure portless directed multigraphs $G = (V, E)$. Every transport conduit is uniquely characterized in continuous time by the Skorokhod reflection variational principle (unifying smooth streams and Dirac impulses), while spectral contraction forbids non-convergent zero-latency cycles."
  , theorySec3Heading    := "3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics"
  , theorySec3Intro      := "Powered by the axiomatized continuous exponential semigroup `ExpSemigroup`, continuous LIF accumulators obey exact conservation, semigroup composition, the steady-state anti-spam ceiling $I / \\gamma$, and exact first-passage threshold splitting at $\\tau_0$."
  , theorySec4Heading    := "4. Open-System 3-Exit Boundary Operator and Global Thermodynamic Law"
  , theorySec4Intro      := "Every external boundary interaction follows the unified 3-exit partition and sealed-buffer continuity law. Combined with any arbitrage-free Lexicon valuation, this yields the continuous global first-and-second thermodynamic law across the entire open network."
  , theorySec5Heading    := "5. Continuous-to-Discrete Exactness and Convergence Bridge"
  , theorySec5Intro      := "The five bridge theorems below formally relate discrete tick simulation ($\\Delta\\tau \\ge 0$) to the continuous core: identifying regimes of exact zero-error agreement alongside quantitative $O(\\Delta\\tau)$ and $O((\\gamma\\Delta\\tau)^4)$ convergence bounds."
  -- 3. spec/runtime.md
  , runtimeTitle         := "OGMR Operational Runtime and World-Adapter Guide (v0.9.0)"
  , runtimeSubtitle      := "> Tier 1 (User & World-Author Facing) — Discrete Execution Model, Channel Roles, Theory-to-Runtime Map, and Verified Patterns"
  , runtimeIntro         := "This guide is written for **world designers, adapter authors, and runtime users**. It explains how the continuous core of [theory.md](theory.md) operates on finite discrete ticks $\\Delta\\tau$, clarifies where discrete execution matches continuous ideals vs introduces operational conventions, and shows how host worlds collaborate safely with the engine.\n\nFor the language-agnostic abstract interface and extension rules, see [interface.md](interface.md); for the C11 header binding, see [c-api.md](c-api.md)."
  , runtimeSec1Heading   := "1. Operational Mental Model and Theory-to-Runtime Correspondence"
  , runtimeSec1Intro     := "Real simulations advance in finite ticks $\\Delta\\tau$ where world events (hits, shatters, cancellations) arrive on frame boundaries. To make world integration intuitive and transparent about discrete approximations, the runtime unfolds the two mathematical primitives of Tier 0 into concrete channel roles and a deterministic four-stage pipeline."
  , runtimeDiagram       := "```text\n        ┌── Host World W\n        │\n        │  Stage 1: IN Supply (0 <= amt <= B_eff * dTau)\n        ▼\n  ┌ ··▶ ├── Core IR (.router / .lif / .worldOut)\n  ·     │\n  ·     ├── End of Stage 2 (coalesced <= 1/tick) · OUT(NONE)\n  ·     │     └──▶ Unrefusable Dissipation Sink (heat, sparks, overflow, refund)\n  ·     │\n  ·     └── Stage 2: Causal Wave · OUT(concept)\n  ·           └──▶ World Actions / Reversible Modulations (open / step / match / close)\n  ·                 │\n  └·················┘  1-bit Wake (settled in Stage 0 of next tick, dTau = 0)\n```"
  , runtimeCorrHeading   := "1.1 Continuous Theory to Discrete Runtime Correspondence"
  , colContPrim          := "Tier 0 Continuous Primitive"
  , colRuntimeReal       := "Tier 1 Operational Realization"
  , colExactDev          := "Exactness vs Discretization Behavior"
  , runtimeSec2Heading   := "2. Core IR Lowering, Auto-Boundary Deduction, and Topological Bandwidth"
  , runtimeSec2Intro     := "Compilation lowers every validated pure flow graph into a 3-variant Core IR, deduces automatic entry and exit boundaries deterministically, and computes transitive unit-consistent topological bottleneck bandwidths."
  , runtimeSec3Heading   := "3. Operational Channel Roles and World-Adapter Collaboration"
  , runtimeSec3Intro     := "For practical world integration, every boundary channel belongs to one of three clear operational roles: `IN` supply channels, `OUT(concept)` world-action channels, or unrefusable terminal `OUT(NONE)` dissipation sinks. Adapters remain completely graph-orthogonal and act solely on local channel metadata."
  , runtimeRolesHeading  := "3.1 Three Operational Boundary Channel Roles"
  , colChannelRole       := "Channel Role"
  , colLifecycleSem      := "Lifecycle & Responsibility"
  , colAdapterAuth       := "Adapter Authority"
  , runtimeSec4Heading   := "4. Deterministic Four-Stage Tick Pipeline and Ledger Lifecycle"
  , runtimeSec4Intro     := "Each tick advances an active Run deterministically through Stages 0..3 — handling wakes, inflows, synchronous cascades, condensation-DAG causal waves, coalesced terminal dissipation, and clean termination while preserving exact open-system balance against derived physical `held`."
  , runtimeSec5Heading   := "5. Reference World-Modeling Patterns (7 Verified Scenarios)"
  , runtimeSec5Intro     := "Seven machine-verified end-to-end scenarios illustrate idiomatic world modeling in OGMR — from multi-measure conversion and ballistic carriers to dormant escrow, reversible shields, and coincidence gates."
  , runtimePatternsHead  := "5.1 World-Modeling Pattern Quick Reference"
  , colPatternName       := "World Pattern"
  , colCoreMech          := "Graph & Channel Mechanism"
  , colVerifiedOut       := "Verified Runtime Outcome"
  -- 4. spec/interface.md
  , ifaceTitle           := "OGMR Abstract Interface and Extension Specification (v0.9.0)"
  , ifaceSubtitle        := "> Tier 2 (Language-Agnostic Interface) — Object Model, Authoring Abstractions, Callback Firewall, and Extension Rules"
  , ifaceIntro           := "This document specifies the **language-agnostic** OGMR interface contract guiding C11, C++23, Rust, Python, and future convenience/extension APIs.\n\nFor the concrete C11 header contract and 64-bit binary ABI projection, see [c-api.md](c-api.md)."
  , ifaceSec1Heading     := "1. Core Minimal Interface, Authoring Extensions, and Non-Core Profiles"
  , ifaceSec1Intro       := "Authoring conveniences such as `Pattern`, `Composition`, `LexiconImport`, and future ergonomic helpers do not exist in pure continuous flow theory. This section separates the minimal Core Interface from verified authoring extensions, admission rules for future sugar, and deferred non-core profiles (JSON interchange and read-only inspection queries)."
  , colProfileClass      := "Interface Profile"
  , colProfileScope      := "Capabilities"
  , colProfileStatus     := "Stability & Lean Verification Requirement"
  , ifaceSec2Heading     := "2. Abstract Object Model, Ownership, and Multi-Run Isolation"
  , ifaceSec2ObjectsHead := "2.1 Abstract Object Taxonomy and Concurrency"
  , colObjName           := "Abstract Object"
  , colObjTier           := "Profile"
  , colObjOwner          := "Lifetime & Concurrency Semantics"
  , ifaceSec2FormalHead  := "2.2 Formal Object Model and Multi-Run Isolation Contracts"
  , ifaceSec3Heading     := "3. Authoring Abstractions and Extension Lowering Soundness"
  , ifaceSec3Intro       := "Every authoring abstraction and future convenience API obeys one golden admission rule: **it must lower losslessly into a validated surface `FlowGraph` with zero origin-ID leakage, automatically inheriting all Tier 0 and Tier 1 conservation and safety invariants**."
  , ifaceSec4Heading     := "4. Abstract Statuses, Callback Firewall, and Numeric Sanitization"
  , ifaceSec4Intro       := "Every language binding exposing Adapter callbacks MUST enforce these abstract status codes, per-Run non-reentrancy guards, scoped callback permissions, the unrefusable `OUT(NONE)` firewall, and numeric sanitization."
  , ifaceSec4StatusHead  := "4.1 Language-Agnostic Status Outcomes"
  , ifaceSec4MatrixHead  := "4.2 Scoped Callback Action Permission Matrix"
  , ifaceSec4FirewallHead := "4.3 Numeric Sanitization and Diagnostic Event Firewall"
  , ifaceSec4FormalHead  := "4.4 Formal Non-Reentrancy and Firewall Theorems"
  , ifaceSec5Heading     := "5. Language Binding Projection Rules"
  , ifaceSec5Body        := "Every concrete host-language binding (C11, C++23, Rust, Python, etc.) MUST satisfy four projection rules:\n\n1. **Faithful Core Projection**: Preserve zero-callback `Run.Create`/`Release`, first-class arena-owned `Channel` identity, per-Run non-reentrancy, and all 8 abstract status outcomes;\n2. **Strict Graph Orthogonality**: Never expose `Pattern` instance IDs, node IDs, or internal graph topology inside Adapter callbacks;\n3. **Prove Before Extending**: Any new authoring builder, domain sugar, or loader MUST first prove lowering soundness via `extension_lowering_soundness` in `formal/OGMR/Interface/` before exposing public APIs;\n4. **Reference Binding**: See [c-api.md](c-api.md) for the authoritative C11 header & 64-bit binary ABI projection. JSON interchange helpers and read-only Lexicon/Graph inspection queries remain deferred non-core profiles to be formalized in Lean once the Core stabilizes."
  -- 5. spec/c-api.md
  , capiTitle            := "OGMR C11 Surface API & Binary ABI Specification (v0.9.0)"
  , capiSubtitle         := "> Tier 3 (C11 Binding Projection) — Authoritative `native/include/ogmr/ogmr.h` Contract and Verified 64-Bit ABI"
  , capiIntro            := s!"This document is the authoritative mechanical projection of [interface.md](interface.md) onto the C11 header [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (`v0.9.0`), specifying all {opaqueHandles.length} opaque handles, {valueIds.length} value IDs, C11 firewall mappings, {allEnums.length} fixed-width 4-byte enumerations, {allStructs.length} verified 64-bit standard-layout structs, and all {allFunctions.length} core exported functions.\n\nSee [theory.md](theory.md) for continuous mathematics, [runtime.md](runtime.md) for world-adapter semantics, and [interface.md](interface.md) for language-agnostic interface and isolation proofs."
  , capiVerifFunctions   := "Exported C11 Functions"
  , capiVerifHandles     := "Opaque Handles / Value IDs"
  , capiVerifEnums       := "Fixed-Width 4-Byte Enums (`*_FORCE32`)"
  , capiVerifStructs     := "Standard-Layout Structs (64-Bit Layouts Proved)"
  , capiSec1Heading      := "1. Header Conventions, General ABI Contracts, and Custom Allocator"
  , capiSec1HeaderBody   := "- **Version Macros**: `OGMR_VERSION_MAJOR = 0`, `OGMR_VERSION_MINOR = 9`, `OGMR_VERSION_PATCH = 0`;\n- **Linkage & Calling Convention**: Every exported function uses `OGMR_API <ret> OGMR_CALL <name>(...)`;\n- **Scalar Sentinels**: `OgmrBool` is a 4-byte `uint32_t` (`OGMR_FALSE = 0`, `OGMR_TRUE = 1`); `OGMR_STRLEN = SIZE_MAX` instructs `OgmrStringView` to measure a NUL-terminated C string via `strlen`."
  , capiSec1GeneralHead  := "1.1 General ABI Contracts"
  , capiSec1AllocHead    := "1.2 Custom Memory Allocator Contract (`OgmrAllocator`)"
  , capiSec2Heading      := "2. Opaque Handle and Value Identifier Mapping"
  , capiSec2HandlesHead  := s!"2.1 Opaque Pointer Handles ({opaqueHandles.length})"
  , capiSec2ValueIdsHead := s!"2.2 Value Identifier Types ({valueIds.length})"
  , capiSec3Heading      := "3. C11 Scoped Callback Matrix and IEEE-754 Firewall Mapping"
  , capiSec3Intro        := "The tables below project the abstract callback permissions and numeric sanitization contract of [interface.md](interface.md) §4 onto exact C11 function names, `OgmrStatus` codes, and `OgmrDiagnosticCode` enumerators (see [interface.md](interface.md) §4.4 for the formal non-reentrancy and sink firewall theorems)."
  , capiSec3MatrixHead   := "3.1 C11 Scoped Callback Context Validity Matrix"
  , capiSec3FirewallHead := "3.2 C11 IEEE-754 Sanitization and Diagnostic Firewall"
  , capiSec4Heading      := s!"4. Authoritative Enumerations ({allEnums.length} `*_FORCE32` 4-Byte Enums)"
  , capiSec4Intro        := "Every enumeration includes a `0x7FFFFFFF` sentinel enumerator forcing a fixed 4-byte (`sizeof == 4`) representation across C11/C++ ABIs."
  , capiSec5Heading      := s!"5. Standard-Layout Structures and Verified 64-Bit Binary ABI ({allStructs.length} Structs)"
  , capiSec5Intro        := s!"All {allStructs.length} public structs use C11 standard layout with zero hidden dependencies. Every `sizeof`, `alignof`, padding count, and per-field `offsetof` below is computed by the Lean 4 kernel and cross-checked against `ogmr.h` via C11 `_Static_assert` on 64-bit LP64/LLP64 targets."
  , capiSec5SummaryHead  := "5.1 64-Bit Layout Summary"
  , capiSec5DetailHead   := "5.2 Per-Structure Field & Offset Reference"
  , capiSec6Heading      := s!"6. Complete Core Exported Function Reference ({allFunctions.length} Functions)"
  , capiSec6Intro        := s!"Exact C11 prototypes, parameter preconditions, behavioral contracts, and `OgmrStatus` matrices for all {allFunctions.length} core exported functions in `ogmr.h` (read-only reflection/symbol queries and JSON helpers remain deferred non-core profiles)."
  , capiSec7Heading      := "7. Minimal Complete C11 Usage Sketch"
  , capiSec7Intro        := "A minimal self-contained C11 example demonstrating context creation, lexicon registration, two-node graph compilation, a single-pulse step loop, and ordered resource cleanup."
  -- Table column headers & labels
  , colHandle            := "Handle Type"
  , colCategory          := "Category"
  , colRole              := "Role & Lifetime"
  , colType              := "Type"
  , colUnderlying        := "Underlying C Type"
  , colAction            := "Abstract Action"
  , colFunction          := "Function"
  , colInCh              := "`IN` Channel"
  , colOutConcept        := "`OUT(concept)` Channel"
  , colOutNone           := "Terminal `OUT(NONE)`"
  , colOutOfScope        := "Out of Scope"
  , colSource            := "External Input Source"
  , colInvalidInput      := "Out-of-Range / Invalid Input"
  , colCoreAction        := "Mandatory Core Action"
  , colDiagEvent         := "Diagnostic Event"
  , colDiagCode          := "C11 Diagnostic Code"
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
  }

/-! ## 5. Shared Rendering Helpers -/

private structure AuditStats where
  normativeDeclCount : Nat
  normativeThmCount  : Nat
  theoryDeclCount    : Nat
  runtimeDeclCount   : Nat
  interfaceDeclCount : Nat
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
  | "class"     => ui.kindClass
  | "structure" => ui.kindStructure
  | "inductive" => ui.kindInductive
  | "theorem"   => ui.kindTheorem
  | _           => ui.kindDef

private def formatAxioms (ui : SpecDocStrings) (axs : List String) : String :=
  if axs.isEmpty then ui.verifAxiomsNone
  else String.intercalate ", " (axs.map fun a => s!"`{a}`")

private def renderDeclBlock (ui : SpecDocStrings) (isZh : Bool) (headingPrefix : String) (d : ReflectedDecl) : String :=
  let (title, body) :=
    if isZh then (declZh d.name.toString).getD (d.entry.title, d.docEn)
    else (d.entry.title, d.docEn)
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

/-! ## 6. Document 1: `spec/README.md` & `spec/README.zh-CN.md` -/

private def emitReadmeDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats) : String :=
  let tierRows : List String := stabilityTiers.map fun (k, badgeE, docE, audE, polE) =>
    let (badge, doc, aud, pol) :=
      if isZh then (stabilityTierZh k).getD (badgeE, docE, audE, polE)
      else (badgeE, docE, audE, polE)
    let fname := doc.replace "`" ""
    s!"| {badge} | [{fname}]({fname}) | {aud} | {pol} |"
  joinLines ([
    s!"# {ui.readmeTitle}",
    "",
    ui.readmeSubtitle,
    "",
    ui.readmeIntro,
    "",
    s!"## {ui.readmeMapHeading}",
    "",
    ui.readmeDiagram,
    "",
    s!"## {ui.readmeTiersHeading}",
    "",
    s!"| {ui.colTier} | {ui.colDocument} | {ui.colAudience} | {ui.colFreezePolicy} |",
    "|---|---|---|---|"
  ] ++ tierRows ++ [
    "",
    s!"## {ui.verifHeading}",
    "",
    s!"| {ui.verifColMetric} | {ui.verifColValue} |",
    "|---|---|",
    s!"| {ui.verifSpecDecls} | {ui.fmtSpecDeclSummary stats.normativeDeclCount stats.normativeThmCount} |",
    s!"| {ui.verifTierBreakdown} | {ui.fmtTierBreakdown stats.theoryDeclCount stats.runtimeDeclCount stats.interfaceDeclCount} |",
    s!"| {ui.verifUserThms} | `{stats.publicUserThms}` / `{stats.totalUserThms}` |",
    s!"| {ui.verifAxioms} | {formatAxioms ui stats.axiomsUsed} |",
    s!"| {ui.verifAbiCheck} | {ui.verifAbiCheckVal} |",
    "",
    s!"## {ui.readmeNonCoreHeading}",
    "",
    ui.readmeNonCoreBody,
    "",
    "---",
    "",
    s!"*{ui.autoGenFooter}*",
    ""
  ])

/-! ## 7. Document 2: `spec/theory.md` & `spec/theory.zh-CN.md` (Tier 0) -/

private def emitTheoryDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats) (byZone : SpecZone → List ReflectedDecl) : String :=
  joinLines [
    s!"# {ui.theoryTitle}",
    "",
    ui.theorySubtitle,
    "",
    ui.theoryIntro,
    "",
    ui.theoryScopeNote,
    "",
    s!"## {ui.tocHeading}",
    "",
    s!"- [{ui.theorySec1Heading}](#{gfmSlug ui.theorySec1Heading})",
    s!"- [{ui.theorySec2Heading}](#{gfmSlug ui.theorySec2Heading})",
    s!"- [{ui.theorySec3Heading}](#{gfmSlug ui.theorySec3Heading})",
    s!"- [{ui.theorySec4Heading}](#{gfmSlug ui.theorySec4Heading})",
    s!"- [{ui.theorySec5Heading}](#{gfmSlug ui.theorySec5Heading})",
    "",
    "---",
    "",
    s!"## {ui.theorySec1Heading}",
    "",
    ui.theorySec1Intro,
    "",
    renderZoneDecls ui isZh "###" (byZone .theoryLexicon),
    "---",
    "",
    s!"## {ui.theorySec2Heading}",
    "",
    ui.theorySec2Intro,
    "",
    renderZoneDecls ui isZh "###" (byZone .theoryConduit),
    "---",
    "",
    s!"## {ui.theorySec3Heading}",
    "",
    ui.theorySec3Intro,
    "",
    renderZoneDecls ui isZh "###" (byZone .theoryLif),
    "---",
    "",
    s!"## {ui.theorySec4Heading}",
    "",
    ui.theorySec4Intro,
    "",
    renderZoneDecls ui isZh "###" (byZone .theoryBoundary),
    "---",
    "",
    s!"## {ui.theorySec5Heading}",
    "",
    ui.theorySec5Intro,
    "",
    renderZoneDecls ui isZh "###" (byZone .theoryBridge),
    "---",
    "",
    s!"*{ui.fmtFooterWithAxioms (formatAxioms ui stats.axiomsUsed)}*",
    ""
  ]

/-! ## 8. Document 3: `spec/runtime.md` & `spec/runtime.zh-CN.md` (Tier 1) -/

private def emitRuntimeDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats) (byZone : SpecZone → List ReflectedDecl) : String :=
  let corrRows : List String := theoryToRuntimeTable.map fun (k, pE, rE, eE) =>
    let (p, r, e) := if isZh then (theoryToRuntimeZh k).getD (pE, rE, eE) else (pE, rE, eE)
    s!"| {p} | {r} | {e} |"
  let roleRows : List String := operationalChannelRoles.map fun (k, roleE, semE, authE) =>
    let (role, sem, auth) := if isZh then (operationalRoleZh k).getD (roleE, semE, authE) else (roleE, semE, authE)
    s!"| {role} | {sem} | {auth} |"
  let patRows : List String := worldPatternCards.map fun (k, nameE, mechE, outE) =>
    let (nm, mech, out) := if isZh then (worldPatternCardZh k).getD (nameE, mechE, outE) else (nameE, mechE, outE)
    s!"| **{nm}** | {mech} | {out} |"
  joinLines ([
    s!"# {ui.runtimeTitle}",
    "",
    ui.runtimeSubtitle,
    "",
    ui.runtimeIntro,
    "",
    s!"## {ui.tocHeading}",
    "",
    s!"- [{ui.runtimeSec1Heading}](#{gfmSlug ui.runtimeSec1Heading})",
    s!"- [{ui.runtimeSec2Heading}](#{gfmSlug ui.runtimeSec2Heading})",
    s!"- [{ui.runtimeSec3Heading}](#{gfmSlug ui.runtimeSec3Heading})",
    s!"- [{ui.runtimeSec4Heading}](#{gfmSlug ui.runtimeSec4Heading})",
    s!"- [{ui.runtimeSec5Heading}](#{gfmSlug ui.runtimeSec5Heading})",
    "",
    "---",
    "",
    s!"## {ui.runtimeSec1Heading}",
    "",
    ui.runtimeSec1Intro,
    "",
    ui.runtimeDiagram,
    "",
    s!"### {ui.runtimeCorrHeading}",
    "",
    s!"| {ui.colContPrim} | {ui.colRuntimeReal} | {ui.colExactDev} |",
    "|---|---|---|"
  ] ++ corrRows ++ [
    "",
    "---",
    "",
    s!"## {ui.runtimeSec2Heading}",
    "",
    ui.runtimeSec2Intro,
    "",
    renderZoneDecls ui isZh "###" (byZone .runtimeCoreIR),
    "---",
    "",
    s!"## {ui.runtimeSec3Heading}",
    "",
    ui.runtimeSec3Intro,
    "",
    s!"### {ui.runtimeRolesHeading}",
    "",
    s!"| {ui.colChannelRole} | {ui.colLifecycleSem} | {ui.colAdapterAuth} |",
    "|---|---|---|"
  ] ++ roleRows ++ [
    "",
    renderZoneDecls ui isZh "###" (byZone .runtimeAdapter),
    "---",
    "",
    s!"## {ui.runtimeSec4Heading}",
    "",
    ui.runtimeSec4Intro,
    "",
    renderZoneDecls ui isZh "###" (byZone .runtimeLifecycle),
    "---",
    "",
    s!"## {ui.runtimeSec5Heading}",
    "",
    ui.runtimeSec5Intro,
    "",
    s!"### {ui.runtimePatternsHead}",
    "",
    s!"| {ui.colPatternName} | {ui.colCoreMech} | {ui.colVerifiedOut} |",
    "|---|---|---|"
  ] ++ patRows ++ [
    "",
    renderZoneDecls ui isZh "###" (byZone .runtimeScenarios),
    "---",
    "",
    s!"*{ui.fmtFooterWithAxioms (formatAxioms ui stats.axiomsUsed)}*",
    ""
  ])

/-! ## 9. Document 4: `spec/interface.md` & `spec/interface.zh-CN.md` (Tier 2) -/

private def emitInterfaceDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats) (byZone : SpecZone → List ReflectedDecl) : String :=
  let profRows : List String := interfaceProfiles.map fun (k, clsE, scE, stE) =>
    let (cls, sc, st) := if isZh then (interfaceProfileZh k).getD (clsE, scE, stE) else (clsE, scE, stE)
    s!"| **{cls}** | {sc} | {st} |"
  let objRows : List String := abstractObjects.map fun (k, nmE, trE, owE) =>
    let (nm, tr, ow) := if isZh then (abstractObjectZh k).getD (nmE, trE, owE) else (nmE, trE, owE)
    s!"| `{nm}` | {tr} | {ow} |"
  let stRows : List String := abstractStatuses.map fun (k, nm, semE) =>
    let sem := if isZh then (abstractStatusZh k).getD semE else semE
    s!"| `{nm}` | {sem} |"
  let scRows : List String := abstractScopedMatrix.map fun (k, act, inE, ocE, onE, oosE) =>
    let (cIn, cOc, cOn, cOos) := if isZh then (abstractScopedZh k).getD (inE, ocE, onE, oosE) else (inE, ocE, onE, oosE)
    s!"| `{act}` | {cIn} | {cOc} | {cOn} | {cOos} |"
  let fwRows : List String := abstractSanitizationFirewall.map fun (k, srcE, invE, actE, ev) =>
    let (src, inv, act) := if isZh then (abstractFirewallZh k).getD (srcE, invE, actE) else (srcE, invE, actE)
    s!"| {src} | {inv} | {act} | `{ev}` |"
  joinLines ([
    s!"# {ui.ifaceTitle}",
    "",
    ui.ifaceSubtitle,
    "",
    ui.ifaceIntro,
    "",
    s!"## {ui.tocHeading}",
    "",
    s!"- [{ui.ifaceSec1Heading}](#{gfmSlug ui.ifaceSec1Heading})",
    s!"- [{ui.ifaceSec2Heading}](#{gfmSlug ui.ifaceSec2Heading})",
    s!"- [{ui.ifaceSec3Heading}](#{gfmSlug ui.ifaceSec3Heading})",
    s!"- [{ui.ifaceSec4Heading}](#{gfmSlug ui.ifaceSec4Heading})",
    s!"- [{ui.ifaceSec5Heading}](#{gfmSlug ui.ifaceSec5Heading})",
    "",
    "---",
    "",
    s!"## {ui.ifaceSec1Heading}",
    "",
    ui.ifaceSec1Intro,
    "",
    s!"| {ui.colProfileClass} | {ui.colProfileScope} | {ui.colProfileStatus} |",
    "|---|---|---|"
  ] ++ profRows ++ [
    "",
    "---",
    "",
    s!"## {ui.ifaceSec2Heading}",
    "",
    s!"### {ui.ifaceSec2ObjectsHead}",
    "",
    s!"| {ui.colObjName} | {ui.colObjTier} | {ui.colObjOwner} |",
    "|---|---|---|"
  ] ++ objRows ++ [
    "",
    s!"### {ui.ifaceSec2FormalHead}",
    "",
    renderZoneDecls ui isZh "####" (byZone .interfaceModel),
    "---",
    "",
    s!"## {ui.ifaceSec3Heading}",
    "",
    ui.ifaceSec3Intro,
    "",
    renderZoneDecls ui isZh "###" (byZone .interfaceAuthoring),
    "---",
    "",
    s!"## {ui.ifaceSec4Heading}",
    "",
    ui.ifaceSec4Intro,
    "",
    s!"### {ui.ifaceSec4StatusHead}",
    "",
    s!"| {ui.colStatus} | {ui.colSemantics} |",
    "|---|---|"
  ] ++ stRows ++ [
    "",
    s!"### {ui.ifaceSec4MatrixHead}",
    "",
    s!"| {ui.colAction} | {ui.colInCh} | {ui.colOutConcept} | {ui.colOutNone} | {ui.colOutOfScope} |",
    "|---|---|---|---|---|"
  ] ++ scRows ++ [
    "",
    s!"### {ui.ifaceSec4FirewallHead}",
    "",
    s!"| {ui.colSource} | {ui.colInvalidInput} | {ui.colCoreAction} | {ui.colDiagEvent} |",
    "|---|---|---|---|"
  ] ++ fwRows ++ [
    "",
    s!"### {ui.ifaceSec4FormalHead}",
    "",
    renderZoneDecls ui isZh "####" (byZone .interfaceFirewall),
    "---",
    "",
    s!"## {ui.ifaceSec5Heading}",
    "",
    ui.ifaceSec5Body,
    "",
    "---",
    "",
    s!"*{ui.fmtFooterWithAxioms (formatAxioms ui stats.axiomsUsed)}*",
    ""
  ])

/-! ## 10. Document 5: `spec/c-api.md` & `spec/c-api.zh-CN.md` (Tier 3 Pure C11 ABI) -/

private def emitCApiDoc (ui : SpecDocStrings) (isZh : Bool) (stats : AuditStats) : String :=
  let generalBullets : List String := generalAbiContracts.map fun (k, descEn) =>
    if isZh then
      let (t, d) := (generalContractZh k).getD (k, descEn)
      s!"- **{t}**{ui.colonSep}{d}"
    else
      s!"- **{generalContractTitleEn k}**{ui.colonSep}{descEn}"
  let allocBullets : List String := allocatorContract.map fun (k, descEn) =>
    let d := if isZh then (allocatorContractZh k).getD descEn else descEn
    s!"- {d}"
  let handleRows : List String := opaqueHandles.map fun (hName, hCat, hDoc) =>
    let cat := if isZh then (handleCategoryZh hCat).getD hCat else hCat
    let doc := if isZh then (handleDocZh hName).getD hDoc else hDoc
    s!"| `{hName}` | {cat} | {doc} |"
  let valueIdRows : List String := valueIds.map fun (vName, vTy, vDoc) =>
    let doc := if isZh then (valueIdDocZh vName).getD vDoc else vDoc
    s!"| `{vName}` | `{vTy}` | {doc} |"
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
  joinLines ([
    s!"# {ui.capiTitle}",
    "",
    ui.capiSubtitle,
    "",
    ui.capiIntro,
    "",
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
    "",
    s!"## {ui.verifHeading}",
    "",
    s!"| {ui.verifColMetric} | {ui.verifColValue} |",
    "|---|---|",
    s!"| {ui.capiVerifFunctions} | `{allFunctions.length}` |",
    s!"| {ui.capiVerifHandles} | `{opaqueHandles.length}` / `{valueIds.length}` |",
    s!"| {ui.capiVerifEnums} | `{allEnums.length}` (`sizeof == 4`) |",
    s!"| {ui.capiVerifStructs} | `{allStructs.length}` |",
    s!"| {ui.verifAxioms} | {formatAxioms ui stats.axiomsUsed} |",
    "",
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
  ] ++ allocBullets ++ [
    "",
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
    "---",
    "",
    s!"## {ui.capiSec3Heading}",
    "",
    ui.capiSec3Intro,
    "",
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
  ] ++ firewallRows ++ [
    "",
    "---",
    "",
    s!"## {ui.capiSec4Heading}",
    "",
    ui.capiSec4Intro,
    ""
  ] ++ enumBlocks ++ [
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
  ] ++ structDetailBlocks ++ [
    "---",
    "",
    s!"## {ui.capiSec6Heading}",
    "",
    ui.capiSec6Intro,
    ""
  ] ++ groupSections ++ [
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
  ])

/-! ## 11. CLI Entrypoint (`ogmr_spec_gen`) -/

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

  -- 1b. Audit for duplicate `(zone, order)` collisions across @[ogmr_spec] declarations
  let mut seenZoneOrder : List ((SpecZone × Nat) × Name) := []
  for (declName, entry) in rawEntries do
    let key := (entry.zone, entry.order)
    match seenZoneOrder.find? (fun p => p.1 == key) with
    | some (_, prevName) =>
      throw <| IO.userError s!"DUPLICATE @[ogmr_spec] (zone={repr entry.zone}, order={entry.order}) collision between `{prevName}` and `{declName}`!"
    | none =>
      seenZoneOrder := seenZoneOrder ++ [(key, declName)]

  -- 2. Module-owned project-wide axiom audit across ALL imported OGMR modules (`OGMR` & `OGMR.*`):
  --    - Select declarations strictly by defining module (`env.header.moduleNames` / `moduleData`),
  --      NOT by declaration name prefix, so top-level or differently-namespaced axioms cannot evade audit.
  --    - FORBID any `.axiomInfo` declared in any project module.
  --    - Audit axiom purity on ALL remaining declarations (`.thmInfo`, `.defnInfo`, `.opaqueInfo`,
  --      `.inductInfo`, `.ctorInfo`, `.recInfo`, `.quotInfo` — covering both types and bodies).
  --    - Use name/suffix filters strictly for user-theorem reporting counts.
  let isProjectModule (m : Name) : Bool :=
    m == `OGMR || m.toString.startsWith "OGMR."
  let mut auditedModules : List Name := []
  let mut publicUserThms : Nat := 0
  let mut totalUserThms : Nat := 0
  let mut auditedProjDecls : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if isProjectModule modName then
      auditedModules := auditedModules ++ [modName]
      let modData := env.header.moduleData[i]!
      for nm in modData.constNames do
        match env.find? nm with
        | none =>
          throw <| IO.userError s!"PROJECT MODULE `{modName}` DECLARATION `{nm}` MISSING FROM ENVIRONMENT!"
        | some ci =>
          match ci with
          | .axiomInfo _ =>
            throw <| IO.userError s!"FORBIDDEN PROJECT-OWNED AXIOM DECLARATION `{nm}` in module `{modName}`!"
          | .thmInfo _ =>
            auditedProjDecls := auditedProjDecls + 1
            if isOgmrUserTheorem env nm then
              totalUserThms := totalUserThms + 1
              if isPublicOgmrUserTheorem env nm then
                publicUserThms := publicUserThms + 1
            match checkAxiomsFor env nm with
            | .ok ax =>
              for a in ax do
                if !seenAxioms.contains a then seenAxioms := seenAxioms ++ [a]
            | .error err => throw <| IO.userError err
          | _ =>
            auditedProjDecls := auditedProjDecls + 1
            match checkAxiomsFor env nm with
            | .ok ax =>
              for a in ax do
                if !seenAxioms.contains a then seenAxioms := seenAxioms ++ [a]
            | .error err => throw <| IO.userError err
  if auditedModules.isEmpty then
    throw <| IO.userError "NO OGMR project modules discovered in compiled environment!"

  -- 3. Enforce 100% zh-CN translation coverage + 0 orphan/duplicate keys before emitting any artifact
  let allReflected := reflectedMap.map Prod.snd
  validateZhCoverage allReflected

  -- Single-pass zone indexing (avoids repeatedly folding env.constants per zone)
  let sortZoneDecls (ds : List ReflectedDecl) : List ReflectedDecl :=
    ds.mergeSort (fun a b =>
      if a.entry.order != b.entry.order then a.entry.order < b.entry.order
      else a.name.toString < b.name.toString)
  let byZone (z : SpecZone) : List ReflectedDecl :=
    sortZoneDecls (allReflected.filter (fun d => d.entry.zone == z))

  let theoryCount :=
    (byZone .theoryLexicon).length + (byZone .theoryConduit).length +
    (byZone .theoryLif).length + (byZone .theoryBoundary).length + (byZone .theoryBridge).length
  let runtimeCount :=
    (byZone .runtimeCoreIR).length + (byZone .runtimeAdapter).length +
    (byZone .runtimeLifecycle).length + (byZone .runtimeScenarios).length
  let ifaceCount :=
    (byZone .interfaceModel).length + (byZone .interfaceAuthoring).length + (byZone .interfaceFirewall).length

  let stats : AuditStats :=
    { normativeDeclCount := allReflected.length
    , normativeThmCount  := normativeThmCount
    , theoryDeclCount    := theoryCount
    , runtimeDeclCount   := runtimeCount
    , interfaceDeclCount := ifaceCount
    , publicUserThms     := publicUserThms
    , totalUserThms      := totalUserThms
    , axiomsUsed         := seenAxioms.map Name.toString }

  IO.println s!"[ogmr_spec_gen] Kernel verification PASSED: {stats.normativeDeclCount} @[ogmr_spec] declarations ({stats.normativeThmCount} theorems; Theory={stats.theoryDeclCount}, Runtime={stats.runtimeDeclCount}, Interface={stats.interfaceDeclCount}), {stats.publicUserThms} public / {stats.totalUserThms} total user theorems, {auditedProjDecls} declarations audited across {auditedModules.length} OGMR project modules (0 custom axioms, 0 sorryAx), 100% zh-CN coverage (0 orphan keys, 0 zone/order collisions), axioms = {stats.axiomsUsed}."

  -- 4. Emit all 10 4-tier specification documents directly from Lean 4
  IO.FS.createDirAll specDir
  IO.FS.writeFile (specDir / "README.md")          (emitReadmeDoc    enStrings false stats)
  IO.FS.writeFile (specDir / "README.zh-CN.md")    (emitReadmeDoc    zhStrings true  stats)
  IO.FS.writeFile (specDir / "theory.md")          (emitTheoryDoc    enStrings false stats byZone)
  IO.FS.writeFile (specDir / "theory.zh-CN.md")    (emitTheoryDoc    zhStrings true  stats byZone)
  IO.FS.writeFile (specDir / "runtime.md")         (emitRuntimeDoc   enStrings false stats byZone)
  IO.FS.writeFile (specDir / "runtime.zh-CN.md")   (emitRuntimeDoc   zhStrings true  stats byZone)
  IO.FS.writeFile (specDir / "interface.md")       (emitInterfaceDoc enStrings false stats byZone)
  IO.FS.writeFile (specDir / "interface.zh-CN.md") (emitInterfaceDoc zhStrings true  stats byZone)
  IO.FS.writeFile (specDir / "c-api.md")           (emitCApiDoc      enStrings false stats)
  IO.FS.writeFile (specDir / "c-api.zh-CN.md")     (emitCApiDoc      zhStrings true  stats)
  IO.println s!"[ogmr_spec_gen] Wrote all 10 4-tier spec documents under {specDir}."

  -- 5. Emit freestanding C11 _Static_assert ABI conformance test if requested
  match abiCOut with
  | some path =>
    match path.parent with
    | some dir => IO.FS.createDirAll dir
    | none => pure ()
    IO.FS.writeFile path emitAbiVerifyC
    IO.println s!"[ogmr_spec_gen] Wrote C11 ABI conformance test: {path}"
  | none => pure ()
