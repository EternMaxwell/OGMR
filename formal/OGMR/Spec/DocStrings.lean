import OGMR.Spec.Attr
import OGMR.Interface.InterfaceSpec

/-!
  # OGMR.Spec.DocStrings — Declarative Document Chrome & English Layout Strings

  Isolated leaf module (never imported by Tiers 0–3 or umbrella `OGMR`; imported only by
  `OGMR.Spec.I18nZh` and `SpecGen.lean`). Defines `SpecDocStrings`, total `SpecZone` section
  chrome mapping, and the English (`enStrings`) layout strings for all six bilingual documents
  (`README`, `theory`, `runtime`, `interface`, `c-api`, and `verification`).
-/

namespace OGMR.Spec.DocStrings

open OGMR.Spec.Attr
open OGMR.Interface.Spec

structure SpecDocStrings where
  -- Shared navigation & labels
  tocHeading              : String
  verifDocFile            : String
  fmtProofPointerDef      : String → String
  fmtProofPointerUnit     : String → String
  fmtProofPointerExample  : String → String
  fmtTableBackingPointer  : String → String → String
  fmtDetailsExample       : String → String → String
  fmtDetailsDef           : String → String → Nat → String
  fmtDetailsUnit          : String → Nat → String
  lblKeyProperties        : String
  lblFormalBacking        : String
  lblProvenBy             : String
  lblAuditedTcb           : String
  colFormalBacking        : String
  colProvenTheorems       : String
  colUniversalTheorems    : String
  colExampleWitnesses     : String
  colAuditedGates         : String
  colSpecItem             : String
  colProperty             : String
  colLeanTheorem          : String
  kindStructure           : String
  kindInductive           : String
  kindTheorem             : String
  kindDef                 : String
  kindClass               : String
  autoGenFooter           : String
  colonSep                : String
  fmtStructSubtitle       : String → Nat → Nat → Nat → String
  -- 1. spec/README.md (1-page navigation portal)
  readmeTitle             : String
  readmeSubtitle          : String
  readmeIntro             : String
  readmeMapHeading        : String
  readmeDiagram           : String
  readmeTiersHeading      : String
  colTier                 : String
  colDocument             : String
  colScope                : String
  colStability            : String
  readmeVerifRowTier      : String
  readmeVerifRowScope     : String
  readmeVerifRowStability : String
  readmeVerHeading        : String
  readmeVerIntro          : String
  colVerTrack             : String
  colVerFormat            : String
  colVerRule              : String
  colVerCoupling          : String
  readmeVerMilestone      : String
  readmeNonCoreHeading    : String
  readmeNonCoreBody       : String
  readmeVerifCalloutHead  : String
  readmeVerifSummary      : String
  -- 2. spec/theory.md (Tier 0)
  theoryTitle             : String
  theorySubtitle          : String
  theoryIntro             : String
  theoryScopeNote         : String
  theorySec1Heading       : String
  theorySec1Intro         : String
  theorySec2Heading       : String
  theorySec2Intro         : String
  theorySec3Heading       : String
  theorySec3Intro         : String
  theorySec4Heading       : String
  theorySec4Intro         : String
  theorySec5Heading       : String
  theorySec5Intro         : String
  -- 3. spec/runtime.md (Tier 1)
  runtimeTitle            : String
  runtimeSubtitle         : String
  runtimeIntro            : String
  runtimeSec1Heading      : String
  runtimeSec1Intro        : String
  runtimeGlossary         : String
  runtimeDiagram          : String
  runtimeRolesHeading     : String
  colChannelRole          : String
  colLifecycleSem         : String
  colAdapterAuth          : String
  runtimeCorrHeading      : String
  colContPrim             : String
  colRuntimeReal          : String
  colExactDev             : String
  runtimeSec2Heading      : String
  runtimeSec2Intro        : String
  runtimeSec3Heading      : String
  runtimeSec3Intro        : String
  runtimeSec4Heading      : String
  runtimeSec4Intro        : String
  runtimeClampingHead     : String
  runtimeSec5Heading      : String
  runtimeSec5Intro        : String
  runtimePatternsHead     : String
  colPatternName          : String
  colCoreMech             : String
  colVerifiedOut          : String
  runtimeExamplesPtrLabel : String
  -- 4. spec/interface.md (Tier 2)
  ifaceTitle               : String
  ifaceSubtitle            : String
  ifaceIntro               : String
  ifaceSec1Heading         : String
  ifaceSec1Intro           : String
  ifaceSec1Diagram         : String
  ifaceSec1Walkthrough     : String
  ifaceSec1ProfilesHead    : String
  colProfileClass          : String
  colProfileScope          : String
  colProfileStatus         : String
  ifaceSec2Heading         : String
  ifaceSec2OwnershipHead   : String
  ifaceSec2OwnershipBody   : String
  ifaceSec2ObjectsHead     : String
  colObjName               : String
  colObjTier               : String
  colObjOwner              : String
  ifaceSec2FormalHead      : String
  ifaceSec2LifecycleIntro  : String
  ifaceSec3ApiHeading      : String
  ifaceSec3ApiIntro        : String
  ifaceSec3ApiTypesHead    : String
  ifaceSec3ApiTypesBody    : String
  ifaceSec3ApiOpsHead      : String
  ifaceSec3ApiOpsBody      : String
  ifaceSec3ApiCbsHead      : String
  ifaceSec3ApiCbsBody      : String
  ifaceSec4Heading         : String
  ifaceSec4Intro           : String
  ifaceSec4JsonExHead      : String
  ifaceSec4JsonExBody      : String
  ifaceSec4NormativeHead   : String
  ifaceSec5Heading         : String
  ifaceSec5Intro           : String
  ifaceSec5StatusHead      : String
  ifaceSec5ScalarsHead     : String
  ifaceSec5ScalarsBody     : String
  ifaceSec5MatrixHead      : String
  ifaceSec5FirewallHead    : String
  ifaceSec5FirewallNote    : String
  ifaceSec5FormalHead      : String
  ifaceSec5ReentrancyIntro : String
  ifaceSec6Heading         : String
  ifaceSec6Intro           : String
  ifaceSec6Outro           : String
  ifaceSec7VerifHeading    : String
  ifaceSec7VerifBody       : String
  -- 5. spec/c-api.md (Tier 3)
  capiTitle               : String
  capiSubtitle            : String
  fmtCapiIntro            : Nat → Nat → Nat → Nat → Nat → Nat → String
  capiSec1Heading         : String
  capiSec1GeneralHead     : String
  capiSec1StatusHead      : String
  capiSec1StatusBody      : String
  capiSec1AllocHead       : String
  capiSec2Heading         : String
  fmtCapiSec2HandlesHead  : Nat → String
  fmtCapiSec2ValueIdsHead : Nat → String
  fmtCapiSec2CallbacksHead : Nat → String
  capiSec3Heading         : String
  capiSec3Intro           : String
  capiSec3MatrixHead      : String
  capiSec3FirewallHead    : String
  fmtCapiSec4Heading      : Nat → String
  capiSec4Intro           : String
  fmtCapiSec5Heading      : Nat → String
  fmtCapiSec5Intro        : Nat → String
  capiSec5SummaryHead     : String
  capiSec5DetailHead      : String
  fmtCapiSec6Heading      : Nat → String
  fmtCapiSec6Intro        : Nat → String
  capiSec6JumpLabel       : String
  capiSec7Heading         : String
  capiSec7Intro           : String
  capiSec8VerifHeading    : String
  capiSec8VerifBody       : String
  -- 6. spec/verification.md (Dedicated Formal Proof Ledger & CompCert TCB Inventory)
  verifDocTitle           : String
  verifDocSubtitle        : String
  verifDocIntro           : String
  verifHeading            : String
  verifColMetric          : String
  verifColValue           : String
  verifSpecUnits          : String
  verifTierBreakdown      : String
  verifTcbBreakdown       : String
  verifUserThms           : String
  verifAxioms             : String
  verifAxiomsNone         : String
  verifAbiCheck           : String
  fmtVerifAbiCheckVal     : Nat → Nat → Nat → Nat → String
  fmtSpecUnitsSummary     : Nat → Nat → Nat → Nat → String
  fmtTierBreakdown        : Nat → Nat → Nat → Nat → String
  fmtTcbBreakdown         : Nat → Nat → String
  tcbHeading              : String
  tcbZeroTier01Note       : String
  tcbTier2SubHeading      : String
  tcbTier3SubHeading      : String
  tcbColId                : String
  tcbColScope             : String
  tcbColObligation        : String
  tcbColGate              : String
  tcbGateShortAbi         : String
  tcbGateShortConformance : String
  tcbEvidenceAbi          : String
  tcbEvidenceJson         : String
  tcbEvidenceFuzz         : String
  tcbEvidenceSanitizer    : String
  tcbEvidenceConformance  : String
  fmtTcbGateTag           : String → String
  fmtScopeOverflow        : String → Nat → String → String
  verifProofsHeading      : String
  fmtVerifProofsIntro     : Nat → Nat → String
  verifTier0Head          : String
  verifTier1Head          : String
  verifTier2Head          : String
  verifExamplesHead       : String
  verifExtraThmsHead      : String
  verifExtraThmsIntro     : String
  verifAllPublicThmsHead  : String
  fmtVerifAllPublicThmsSummary : Nat → Nat → String
  verifPrimaryDecl        : String
  verifBackingHeading     : String
  fmtVerifBackingIntro    : Nat → String
  verifBackingT1Head      : String
  verifBackingExHead      : String
  verifBackingT2Head      : String
  verifBackingT2Note      : String
  verifBackingT3Head      : String
  verifBackingT3FuncsHead : String
  -- Table column headers & labels
  colHandle               : String
  colCategory             : String
  colRole                 : String
  colType                 : String
  colUnderlying           : String
  colAction               : String
  colFunction             : String
  colInCh                 : String
  colOutConcept           : String
  colOutNone              : String
  colOutOfScope           : String
  colSource               : String
  colInvalidInput         : String
  colCoreAction           : String
  colDiagEvent            : String
  colDiagCode             : String
  colEnumerator           : String
  colValue                : String
  colSemantics            : String
  colStruct               : String
  colSize64               : String
  colAlign64              : String
  colPadding              : String
  colPurpose              : String
  colOffset               : String
  colField                : String
  colCType                : String
  colBytes                : String
  colDescription          : String
  lblPreconditions        : String
  lblStatusMatrix         : String
  colStatus               : String
  colCondition            : String
  fmtNonStatusReturn      : String → String

/-- Total mapping from every `SpecZone` constructor to its localized section heading and lead-in. -/
def SpecDocStrings.zoneChrome (ui : SpecDocStrings) : SpecZone → String × String
  | .theoryLexicon      => (ui.theorySec1Heading, ui.theorySec1Intro)
  | .theoryConduit      => (ui.theorySec2Heading, ui.theorySec2Intro)
  | .theoryLif          => (ui.theorySec3Heading, ui.theorySec3Intro)
  | .theoryBoundary     => (ui.theorySec4Heading, ui.theorySec4Intro)
  | .theoryBridge       => (ui.theorySec5Heading, ui.theorySec5Intro)
  | .runtimeCoreIR      => (ui.runtimeSec2Heading, ui.runtimeSec2Intro)
  | .runtimeAdapter     => (ui.runtimeSec3Heading, ui.runtimeSec3Intro)
  | .runtimeLifecycle   => (ui.runtimeSec4Heading, ui.runtimeSec4Intro)
  | .runtimeScenarios   => (ui.runtimeSec5Heading, ui.runtimeSec5Intro)
  | .interfaceModel     => (ui.ifaceSec2Heading, "")
  | .interfaceAuthoring => (ui.ifaceSec4Heading, ui.ifaceSec4Intro)
  | .interfaceFirewall  => (ui.ifaceSec5Heading, ui.ifaceSec5Intro)

/-- English document chrome, section headings, table headers, and rendering templates. -/
def enStrings : SpecDocStrings :=
  { tocHeading              := "Table of Contents"
  , verifDocFile            := "verification.md"
  , fmtProofPointerDef      := fun anchor =>
      s!"> **Formal verification**: [Proof and theorem signatures → verification.md#{anchor}](verification.md#{anchor})"
  , fmtProofPointerUnit     := fun anchor =>
      s!"> **Formal verification**: [Proof and theorem signatures → verification.md#{anchor}](verification.md#{anchor})"
  , fmtProofPointerExample  := fun anchor =>
      s!"> **Verified example**: [Formal trace proof → verification.md#{anchor}](verification.md#{anchor})"
  , fmtTableBackingPointer  := fun label anchor =>
      s!"> **{label}**: [verification.md#{anchor}](verification.md#{anchor})"
  , fmtDetailsExample       := fun kLbl nm => s!"Lean 4 Signature ({kLbl} <code>{nm}</code>)"
  , fmtDetailsDef           := fun kLbl nm nProps =>
      let noun := if nProps == 1 then "theorem" else "theorems"
      s!"Lean 4 Signatures ({kLbl} <code>{nm}</code> + {nProps} property {noun})"
  , fmtDetailsUnit          := fun nm nExtra =>
      if nExtra == 0 then s!"Lean 4 Signature (theorem <code>{nm}</code>)"
      else
        let noun := if nExtra == 1 then "theorem" else "theorems"
        s!"Lean 4 Signatures (theorem <code>{nm}</code> + {nExtra} property {noun})"
  , lblKeyProperties        := "**Key Properties**"
  , lblFormalBacking        := "Formal Proof Index"
  , lblProvenBy             := "Proven"
  , lblAuditedTcb           := "Audited TCB"
  , colFormalBacking        := "Formal Backing"
  , colProvenTheorems       := "Lean 4 Theorems"
  , colUniversalTheorems    := "Universal Supporting Theorems"
  , colExampleWitnesses     := "Example Witness Theorems"
  , colAuditedGates         := "Audited Verification"
  , colSpecItem             := "Specification Item"
  , colProperty             : String := "Property"
  , colLeanTheorem          := "Lean 4 Theorem"
  , kindStructure           := "structure"
  , kindInductive           := "inductive"
  , kindTheorem             := "theorem"
  , kindDef                 := "def"
  , kindClass               := "class"
  , autoGenFooter           := s!"Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v{formalVersionString}`)."
  , colonSep                := ": "
  , fmtStructSubtitle       := fun doc sz al pad => s!"{doc}\n\n*64-bit ABI layout*: `sizeof = {sz}`, `alignof = {al}`, padding = `{pad}` bytes."
  -- 1. spec/README.md
  , readmeTitle             := s!"OGMR Specification (v{specVersionString})"
  , readmeSubtitle          := "> Open Graph Measure Runtime — Continuous Theory, Runtime Semantics, Abstract Interface, and C11 ABI"
  , readmeIntro             := "OGMR is a domain-agnostic kernel for conserved scalar measures flowing across directed graphs into an external host world. The specification is organized into four acyclic tiers (`Theory → Runtime → Interface → C11 ABI`), plus a formal verification appendix."
  , readmeMapHeading        := "Architecture"
  , readmeDiagram           := "```text\n┌── Tier 0: theory.md ────────────────────────────────── [Continuous Theory · Frozen at 1.0]\n│   Measure Algebra, Skorokhod Reflection, Continuous LIF & Discretization Bounds\n└─────────────────────────┬─────────────────────────────────────────────────────────────────\n                          │  continuous → discrete bridge\n                          ▼\n┌── Tier 1: runtime.md ───────────────────────────────── [Runtime Semantics · Stable in 1.x]\n│   Flow Graphs, Core IR, Boundary Channels & Four-Stage Stepping\n└─────────────────────────┬─────────────────────────────────────────────────────────────────\n                          │  language-agnostic interface\n                          ▼\n┌── Tier 2: interface.md ─────────────────────────────── [Abstract Interface · Stable in 1.x]\n│   Object Model, Modular Authoring, JSON Interchange & Callback Permissions\n└─────────────────────────┬─────────────────────────────────────────────────────────────────\n                          │  C11 ABI projection\n                          ▼\n┌── Tier 3: c-api.md ─────────────────────────────────── [C11 ABI · ABI-Stable in 1.x]\n│   Public Header (ogmr.h) & 64-Bit Standard-Layout ABI\n└───────────────────────────────────────────────────────────────────────────────────────────\n\nAppendix: verification.md — Lean 4 Proof Index, Verification Summary & TCB Inventory\n```"
  , readmeTiersHeading      := "Documents"
  , colTier                 := "Layer"
  , colDocument             := "Document"
  , colScope                := "Scope"
  , colStability            := "Stability"
  , readmeVerifRowTier      := "Appendix"
  , readmeVerifRowScope     := "Lean 4 proof index, verification summary, and TCB inventory."
  , readmeVerifRowStability := "Synced with formal suite"
  , readmeVerHeading        := "Versioning"
  , readmeVerIntro          := "All four tiers share one compatibility baseline (`MAJOR.MINOR`). Formal verification (`F`) and native implementation (`P`) advance on independent patch tracks:"
  , colVerTrack             := "Track"
  , colVerFormat            := "Format"
  , colVerRule              := "Increment Rules"
  , colVerCoupling          := "Cross-Layer Coupling"
  , readmeVerMilestone      := s!"> **v{specVersionString} Baseline**: `Spec {specVersionString}` (`formal {formalVersionString}`) freezes Tier 0 ([theory.md](theory.md)) and locks the shared `MAJOR.MINOR` compatibility baseline across all four tiers."
  , readmeNonCoreHeading    := "Core Scope and Extensions"
  , readmeNonCoreBody       := s!"- **v{specVersionString} Core**: continuous theory, discrete runtime, abstract interface, C11 ABI (`ogmr.h`), read-only inspection queries, and JSON interchange (`LoadJson` / `DumpJson`, with Draft 2020-12 `spec/schemas/` and `spec/vectors/`).\n- **Outside Core**: engine plugins, language bindings, visualizers, and authoring tools. Any new authoring extension admitted to Core must preserve validated flow-graph lowering semantics."
  , readmeVerifCalloutHead  := "Formal Verification"
  , readmeVerifSummary      := "All normative documents and `native/include/ogmr/ogmr.h` are generated directly from the Lean 4 formalization. See [verification.md](verification.md) for verification metrics, Lean 4 theorem signatures, formal backing tables, and the audited TCB inventory."
  -- 2. spec/theory.md
  , theoryTitle             := s!"OGMR Continuous Core Theory (v{specVersionString})"
  , theorySubtitle          := "> Tier 0 — Continuous Measure-Flow Algebra, Skorokhod Reflection, Continuous LIF, and Discretization Bounds"
  , theoryIntro             := "Tier 0 defines continuous-time mathematical laws and discretization bridges only. Flow graphs, discrete stepping, and boundary channel roles are specified in [runtime.md](runtime.md), and Lean 4 theorem signatures are collected in [verification.md](verification.md)."
  , theoryScopeNote         := ""
  , theorySec1Heading       := "1. Closed Measure Lexicon and Lyapunov Valuation"
  , theorySec1Intro         := ""
  , theorySec2Heading       := "2. Continuous Conservative Transport Conduit"
  , theorySec2Intro         := ""
  , theorySec3Heading       := "3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics"
  , theorySec3Intro         := ""
  , theorySec4Heading       := "4. Control-Volume 3-Exit Boundary Operator and Global Conservation"
  , theorySec4Intro         := ""
  , theorySec5Heading       := "5. Continuous-to-Discrete Exactness and Convergence Bounds"
  , theorySec5Intro         := ""
  -- 3. spec/runtime.md
  , runtimeTitle            := s!"OGMR Runtime Semantics (v{specVersionString})"
  , runtimeSubtitle         := "> Tier 1 — Flow Graphs, Boundary Channels, Four-Stage Stepping, and Walkthroughs"
  , runtimeIntro            := "This document specifies how OGMR compiles directed flow graphs, advances execution on discrete steps $\\Delta\\tau \\ge 0$, and exchanges conserved measures with an external host world through boundary channels.\n\nSee [theory.md](theory.md) for continuous mathematics, [interface.md](interface.md) for the abstract API contract, [c-api.md](c-api.md) for the native binary ABI, and [verification.md](verification.md) for Lean 4 proofs."
  , runtimeSec1Heading      := "1. Core Concepts"
  , runtimeSec1Intro        := "An OGMR execution couples a compiled directed flow graph to a host world through four primitives:"
  , runtimeGlossary         := "- **Flow Graph**: A directed multigraph of typed nodes (stateless routers, thresholded LIF accumulators, and world-action nodes) joined by weighted, capacity-bounded internal edges.\n- **Boundary Channels (`IN`, `OUT(concept)`, `OUT(NONE)`)**: The interface between the runtime and the host world: external supply inputs (`IN`), control-volume action channels (`OUT(concept)`), and unrefusable dissipation sinks (`OUT(NONE)`).\n- **Locus Isolation (`inLocus ⊥ outLocus`)**: Every boundary channel separates read-only upstream arrival context (`inLocus`) from persistent world-owned context (`outLocus`).\n- **Four-Stage Step (`Δτ ≥ 0`, Stages 0–3)**: **Stage 0** opens automatic `IN` channels on the first step, resets tick discharge counters ($D \\leftarrow 0$) and available windows ($t_{\\text{avail}}$), and resolves carried work and already-charged LIFs; **Stage 1** collects `IN` supplies (`CONTINUOUS`), applies `FIXED`-mode LIF decay ($\\Delta\\tau > 0$), and resolves the zero-latency input cascade; **Stage 2** advances finite-bandwidth pipes ($\\Delta\\tau > 0$) and `OUT(concept)` control volumes in causal wave order (while discrete `OUT(NONE)` spills dissipate immediately), resolves remaining cascades and `EXACT_SUBSTEP` tail LIF decay ($\\Delta\\tau > 0$), flushes coalesced continuous `OUT(NONE)` sinks, and checks the activation limit (`diagnostic`); **Stage 3** closes drained channels, checks keep-alive conditions, and flushes unreachable dead state on termination."
  , runtimeDiagram          := "```text\n┌────────────────────────────── Host World W (inLocus ⊥ outLocus) ──────────────────────────────┐\n│                                                                                               │\n│ Stage 0: Initialization & Preparation                                                         │\n│   open auto-IN on first step (inChannelOpen, B_eff) -> tick reset (D <- 0, t_avail)           │\n│   -> initial cascade for carried work & already-charged LIFs                                  │\n│                                                                                               │\n│ Stage 1: External Inflows & Input Cascade                                                     │\n│   inChannelStep (CONTINUOUS supply in [0, budget]) -> FIXED-mode LIF decay (Δτ > 0)           │\n│   -> zero-latency input cascade                                                               │\n│                                                                                               │\n│ Stage 2: Causal Wave, Settlement & Sink Flush                                                 │\n│   condensation-DAG wave: IntBuf (Δτ > 0) & OUT(concept) sliced by t_avail / D                 │\n│     -> outChannelPulse (PULSE, B_eff=+∞) or outChannelStream (CONTINUOUS / finite B_eff)      │\n│     -> discrete OUT(NONE) dissipates immediately upon arrival (read-only outChannelPulse)     │\n│   -> remaining cascades -> EXACT_SUBSTEP tail LIF decay (Δτ > 0)                              │\n│   -> logical coalesced continuous OUT(NONE) flush (outChannelStream) -> diagnostic limit      │\n│                                                                                               │\n│ Stage 3: Drained Closure & Termination                                                        │\n│   close drained OUT(concept) (DEPLETED; continuous only when Δτ > 0)                          │\n│   -> retire empty OUT(NONE) sinks -> keep-alive check & dead-state flush -> FINISHED          │\n└───────────────────────────────────────────────────────────────────────────────────────────────┘\n```"
  , runtimeRolesHeading     := "1.1 Boundary Channel Roles"
  , colChannelRole          := "Channel Role"
  , colLifecycleSem         := "Lifecycle & Behavior"
  , colAdapterAuth          := "Settlement & Closure"
  , runtimeCorrHeading      := "1.2 Continuous-to-Discrete Mapping"
  , colContPrim             := "Tier 0 Continuous Primitive"
  , colRuntimeReal          := "Tier 1 Discrete Realization"
  , colExactDev             := "Exactness & Error Bounds"
  , runtimeSec2Heading      := "2. Flow Graphs, Core IR Lowering, and Topological Bandwidth"
  , runtimeSec2Intro        := ""
  , runtimeSec3Heading      := "3. Channel Identity, World-Adapter Boundary, and Locus Geometry"
  , runtimeSec3Intro        := ""
  , runtimeSec4Heading      := "4. Four-Stage Step Pipeline and Conservation Lifecycle"
  , runtimeSec4Intro        := ""
  , runtimeClampingHead     := "Input Clamping and Diagnostics"
  , runtimeSec5Heading      := "5. World-Modeling Walkthroughs (Non-Normative)"
  , runtimeSec5Intro        := ""
  , runtimePatternsHead     := "5.1 Scenario Summary"
  , colPatternName          := "Scenario"
  , colCoreMech             := "Graph & Channel Mechanism"
  , colVerifiedOut          := "Verified Outcome"
  , runtimeExamplesPtrLabel := "Related Universal Theorems & Example Proofs"
  -- 4. spec/interface.md
  , ifaceTitle               := s!"OGMR Abstract Interface Specification (v{specVersionString})"
  , ifaceSubtitle            := "> Tier 2 — Language-Agnostic Object Model, Abstract API, Authoring, JSON Interchange, and Callback Permissions"
  , ifaceIntro               := "This document defines OGMR's language-agnostic abstract interface: object ownership, adapter specialization, and lifetimes (§2), the complete abstract API and callback contract (§3), modular graph composition and canonical JSON interchange (§4), status codes, scalar input domains, and scoped callback permissions (§5), and binding projection requirements (§6).\n\nSee [runtime.md](runtime.md) for stepping semantics, [c-api.md](c-api.md) for the concrete native binary ABI projection, and [verification.md](verification.md) for Lean 4 theorem signatures and host TCB obligations."
  , ifaceSec1Heading         := "1. Overview and Execution Flow"
  , ifaceSec1Intro           := "OGMR partitions compiled rules, stateless callback dispatch, live execution state, and host world data into four layers:\n\n- **Immutable compiled assets** (`Lexicon`, `Graph`): validated once and shared lock-free across threads and executions.\n- **Stateless callback table** (`Adapter`): a reusable dispatch table combining optional global fallbacks with specialized `(LocusTag, MeasureId, ConceptId)` handlers, configurable `AdapterStrictFlags`, optional `classifyLocus`, and `UnhandledLocusPolicy`, with no embedded world state.\n- **Single-owner live run** (`Execution`): holds one run's mutable buffers, accumulators, and monotonic `ChannelId`s.\n- **Per-call host state** (`world`): passed directly into `Step(dTau, world)` and `Cancel(world)` on every call — never stored inside `Adapter` or `Execution`."
  , ifaceSec1Diagram         := "```text\nContext (allocator policy, guard limits, global Measure/Concept IDs)\n  ├── LexiconBuilder  ──Build()──▶  Lexicon  (shared, immutable, lock-free reads)\n  ├── GraphBuilder    ──Build()──▶  Graph    (shared, immutable; reusable asset / Core IR when executable)\n  ├── AdapterBuilder  ──Build()──▶  Adapter  (shared, immutable, stateless dispatch + specializations)\n  │                                   └── ValidateGraph(Graph)  [read-only pre-flight coverage check]\n  │\n  └── Execution.Create(Graph, Adapter)  [0 callbacks; static coverage + entryCount >= 1]\n        │\n        ├── Step(dTau, world)  ──▶  Adapter callbacks + stack-frame tokens:\n        │                             • classifyLocus (optional)       ──▶ LocusTag (pinned at open)\n        │                             • inChannelOpen / outChannelOpen ──▶ OpenScope\n        │                             • inChannelStep                  ──▶ InScope\n        │                             • outChannelPulse / Stream       ──▶ OutScope (none on OUT(NONE))\n        │                             • mergeLoci                      ──▶ LocusSink\n        │\n        ├── Cancel(world)      ──▶  1:1 close callbacks (CANCELLED) + cancelResidual drain\n        └── Release()          ──▶  0 callbacks (call Cancel first if close hooks are needed)\n```"
  , ifaceSec1Walkthrough     := "**Minimal 5-Step Walkthrough**\n\nA complete execution proceeds from `Context` creation through immutable asset compilation to per-step world dispatch:\n\n```text\n// 1. Create a Context (owns allocator policy, step guard limits, and symbol IDs)\nctx = Context.Create(config)                                     // check status == OK\n\n// 2. Build an immutable Lexicon (measures, conversions, concepts)\nlexB = LexiconBuilder.Create(ctx)\nmana = lexB.AddMeasure(\"mana\")\nbolt = lexB.AddConcept(\"bolt\", allowedMeasures = [mana])\nlex  = lexB.Build()                                              // check status == OK\n\n// 3. Build an immutable Graph (direct nodes + channels, or nested subgraphs)\ngB  = GraphBuilder.Create(lex)\nsrc = gB.AddNode(measure = mana)                                 // no concept, 0 incoming -> automatic IN entry\ndst = gB.AddNode(concept = bolt)                                 // inherits unique measure \"mana\"\ngB.AddChannel(from = src, to = dst, exit = NONE, weight = 1.0)   // 0/omitted internal bandwidth -> unbounded\ngraph = gB.Build()                                               // check status == OK\n\n// 4. Build a stateless Adapter (global IN/OUT fallback callbacks; specialized handlers & optional hooks omitted)\nadpB = AdapterBuilder.Create(ctx)\nadpB.SetInChannelStep(|world, info, inScope| { inScope.Supply(min(10.0, info.budget)); inScope.Close() })\nadpB.SetOutChannelOpen(|world, info, openScope| { /* optional B_eff / outLocus / Close */ })\nadpB.SetOutChannelPulse(|world, info, outScope| { if outScope != none: outScope.Consume(info.budget) })\nadpB.SetOutChannelStream(|world, info, outScope| { if outScope != none: outScope.Consume(info.budget) })\nadpB.SetOutChannelClose(|world, info| { /* revert reversible host effects */ })\nadapter = adpB.Build()                                           // check status == OK\n\n// 5. Create an Execution (0 callbacks), step with live world, and release\nexec = Execution.Create(graph, adapter, desc = { initialLocus }) // check status == OK\nwhile exec.GetState() == ACTIVE:\n    status = exec.Step(dTau = 0.016, world = myWorld)            // automatic IN opens on first Step\n    if status != OK: break                                       // stop on error (e.g., OUT_OF_MEMORY)\n// For early abort with close/residual hooks, call exec.Cancel(world = myWorld) before Release\nexec.Release()                                                   // 0 callbacks; release order is arbitrary\n```"
  , ifaceSec1ProfilesHead    := "1.1 Interface Profiles"
  , colProfileClass          := "Profile"
  , colProfileScope          := "Capabilities"
  , colProfileStatus         := "Stability & Verification"
  , ifaceSec2Heading         := "2. Object Model, Ownership, and Lifetimes"
  , ifaceSec2OwnershipHead   := "2.1 Three Ownership Classes"
  , ifaceSec2OwnershipBody   := "Every OGMR object falls into one of three observable ownership classes:\n\n- **Shared Immutable Assets** (`Context`, `Lexicon`, `Graph`, `Adapter`): support lock-free concurrent reads and remain alive while any dependent object references them. **Release order is arbitrary** — releasing a `Lexicon`, child `Graph`, or `Adapter` while an `Execution` or parent `Graph` stays live is valid. Nested child `Graph` instances form an acyclic DAG, preventing ownership cycles.\n- **Single-Owner Mutable Objects** (`LexiconBuilder`, `GraphBuilder`, `AdapterBuilder`, `Execution`): require external synchronization across threads. Builders stay intact across `Build` and reset via `Clear` without recycling context-global Measure/Concept IDs. `Execution.Create` and `Execution.Release` invoke **zero Adapter callbacks** — call `Cancel(world)` before `Release` when close notifications or residual drains are needed — and concrete bindings must invalidate released handles rather than dereferencing destroyed objects.\n- **Non-Owning Borrowed Views and Stack-Frame Tokens**: scoped callback tokens (`OpenScope`, `InScope`, `OutScope`, `LocusSink`) and callback payload views (`inLocus`, `outLocus`, `locus`, `params`, `entries`) expire when their callback returns; copy any data that must outlive the call. Absent tokens return `INVALID_ARGUMENT`; expired tokens return `INVALID_STATE`. Similarly, `InstanceInfo.graph` returns a borrowed child view valid only while the parent `Graph` lives; retain independent ownership before storing it past the parent's lifetime."
  , ifaceSec2ObjectsHead     := "2.2 Object Taxonomy"
  , colObjName               := "Object"
  , colObjTier               := "Profile"
  , colObjOwner              := "Role, Ownership & Concurrency"
  , ifaceSec2FormalHead      := "2.3 Execution Lifecycle and Multi-Run Isolation"
  , ifaceSec2LifecycleIntro  := "```text\nExecution.Create (0 callbacks)\n          │\n          ▼\n    ┌──────────┐   natural drain (Stage 3: no keep-alive sources)   ┌──────────┐\n    │  ACTIVE  │ ─────────────────────────────────────────────────▶ │ FINISHED │\n    └────┬─────┘                                                    └──────────┘\n         │  Step(dTau, world) [repeats while ACTIVE; auto IN opens on Step 1]\n         │\n         │  Cancel(world) [1:1 close callbacks + cancelResidual drain]\n         ▼\n    ┌───────────┐\n    │ CANCELLED │   (Step / Cancel on FINISHED or CANCELLED -> INVALID_STATE)\n    └───────────┘\n```\n\nPassing `world` on each `Step` and `Cancel` call keeps `Adapter` stateless: one compiled `Adapter` can serve multiple worlds or concurrent executions at once, and host objects need not stay pinned in memory between steps."
  , ifaceSec3ApiHeading      := "3. Abstract API Reference"
  , ifaceSec3ApiIntro        := "This section defines the complete language-agnostic operation surface abstracted from concrete bindings. Per-binding retain/release mechanics (reference counting, RAII, or garbage collection), pointer/length spans, and out-parameter conventions belong to Tier 3 ([c-api.md](c-api.md))."
  , ifaceSec3ApiTypesHead    := "3.1 Value Types, Identifiers, and Enumerations"
  , ifaceSec3ApiTypesBody    := "#### Identifiers and Core Values\n\n| Type | Representation & Semantics |\n|---|---|\n| `MeasureId` | Context-global 1-based monotonic identifier (`0` = none; on `GraphBuilder.AddNode`, `0` auto-inherits when the concept has a unique allowed measure). |\n| `ConceptId` | Context-global 1-based monotonic identifier (`0` = internal node without concept, or read-only `OUT(NONE)` in output callbacks). |\n| `NodeId` | 1-based unified node identifier within a `GraphBuilder` or `Graph` (`0` = none). |\n| `InstanceId` | 1-based direct child subgraph instance identifier within a `GraphBuilder` or `Graph` (`0` = direct local node or channel). |\n| `ChannelId` | 1-based monotonic per-`Execution` boundary channel correlation key (`0` = none, also reported on `ACTIVATION_LIMIT_HIT` and `OUT(NONE)` `UNHANDLED_LOCUS`). |\n| `LocusTag` | 32-bit unsigned host-assigned locus classification tag returned by optional `classifyLocus` (`0` = wildcard / unclassified; non-zero selects locus-specialized handlers and `mergeLociForLocus` overrides). |\n| `Locus` | Opaque byte sequence owned by the host world (empty sequence allowed). Copied on entry (`Execution.Create`, `SetOutLocus`, `AddMatch`, `LocusSink.Write`) and borrowed read-only inside callbacks. |\n| `Range` | Closed real interval `[min, max]` for concept parameters: `min` permits $-\\infty$ (never $+\\infty$), `max` permits $+\\infty$ (never $-\\infty$), neither may be `NaN`, and `min <= max`. |\n| `ParamDesc` | Concept parameter specification `(name?, range)`: optional UTF-8 name (empty = positional only; non-empty names must be unique within a concept) paired with a validated `Range`. |\n| `InHandler` | Specialized `IN` channel handler bundle `(open?, step, close?)` registered via `AdapterBuilder.SetInHandler` (`step` required; `open` and `close` optional). |\n| `OutHandler` | Unified specialized `OUT` handler bundle `(open?, pulse, stream, close?)` registered via `AdapterBuilder.SetOutHandler` (`pulse` and `stream` always required; `open` and `close` required for `conceptId != 0` and forbidden/absent for `conceptId = 0`). |\n\n#### Enumerations\n\n| Enumeration | Values & Summary |\n|---|---|\n| `Status` | `OK`, `INVALID_ARGUMENT`, `INVALID_STATE`, `VALIDATION_FAILED`, `ALREADY_EXISTS`, `REENTRANT_CALL`, `NOT_FOUND`, `OUT_OF_MEMORY` (details in §5.1). |\n| `ExitKind` | `NONE` (internal node without concept), `FLOW` (pre-split static exit), `MATCH` (target coupling), `REST` (unconsumed/unmatched residual complement). |\n| `StepMode` | `FIXED` (uniform start-of-step LIF decay), `EXACT_SUBSTEP` (splits intra-step LIF crossings at $\\tau_0$ and propagates $\\Delta\\tau - \\tau_0$). |\n| `ExecutionState` | `FINISHED` (naturally drained terminal state), `ACTIVE` (accepts `Step`/`Cancel`), `CANCELLED` (explicitly cancelled terminal state). |\n| `FlowKind` | `CONTINUOUS` (stream from `IN`, finite-bandwidth pipe, or streaming `FLOW` exit), `PULSE` (discrete quantum from LIF firing or unsealing close). |\n| `CloseReason` | `DEPLETED` (natural depletion or pulse completion), `BY_WORLD` (explicit host close via scope token), `CANCELLED` (explicit `Execution.Cancel`). |\n| `DiagnosticCode` | `NONE`, `BANDWIDTH_CLAMPED`, `SUPPLIED_CLAMPED`, `CONSUMED_CLAMPED`, `MATCH_GAIN_CLAMPED`, `ACTIVATION_LIMIT_HIT`, `UNHANDLED_LOCUS`. |\n| `JsonErrorCode` | `NONE`, `SYNTAX`, `SCHEMA_TYPE`, `MISSING_FIELD`, `UNKNOWN_FIELD`, `UNRESOLVED_REF`, `DUPLICATE_NAME`, `VALUE_OUT_OF_RANGE`, `VALIDATION_FAILED`. |\n| `ValidationErrorCode` | `NONE`, `ARBITRAGE_CYCLE`, `EMPTY_GRAPH`, `EXIT_WEIGHT_OVERFLOW`, `ZERO_LATENCY_CYCLE`, `UNREACHABLE_CONVERSION`, `UNALLOWED_MEASURE`, `UNRESOLVED_MEASURE`, `INVALID_PARAM_COUNT`, `INVALID_EXIT_KIND`, `UNRESOLVED_CONCEPT`, `UNHANDLED_IN_MEASURE`, `UNHANDLED_OUT_CONCEPT`, `UNHANDLED_OUT_NONE`. |\n| `AdapterStrictFlags` | 5-bit mask: `NONE` (`0`), `IN` (`1`), `OUT_CONCEPT` (`2`), `OUT_CONCEPT_EXACT` (`4`), `OUT_NONE` (`8`), `LOCUS_TOTAL` (`16`); presets `DEFAULT` (`3` = `IN \\| OUT_CONCEPT`) and `ALL` (`31`). |\n| `UnhandledLocusPolicy` | `REST` (`0`, emit `UNHANDLED_LOCUS` and route arriving `OUT(concept)` measure to `REST` preserving `flowKind`), `OUT_NONE` (`1`, emit `UNHANDLED_LOCUS` and dissipate directly to `OUT(NONE)`, bypassing `REST`). |"
  , ifaceSec3ApiOpsHead      := "3.2 Object Operations"
  , ifaceSec3ApiOpsBody      := "> **Shared-handle lifecycle**: Concrete bindings expose retain/release (or language-native reference counting, RAII, or GC) for the four shared immutable handles (`Context`, `Lexicon`, `Graph`, `Adapter`). All fallible operations return a `Status` alongside any output value.\n\n#### `Context`\n\n| Operation | Signature & Behavior |\n|---|---|\n| `Context.Create` | `(config?) -> Context` — creates a root `Context`. Optional `config`: `maxActivationsPerStep` (default `65536`; `0` = default), `quantumEpsilon` (finite $\\ge 0$; `0` = default `1e-9`), and optional custom memory allocator policy. |\n\n#### `LexiconBuilder` and `Lexicon`\n\n| Object | Operation | Signature & Behavior |\n|---|---|---|\n| `LexiconBuilder` | `Create` | `(ctx) -> LexiconBuilder` — creates an empty single-owner builder bound to `ctx`. |\n| `LexiconBuilder` | `Import` | `(sourceLexicon) -> Status` — atomically merges symbols and conversions from a same-`Context` `Lexicon` preserving IDs; diamond-idempotent; returns `ALREADY_EXISTS` on distinct-ID name collision. |\n| `LexiconBuilder` | `AddMeasure` | `(name) -> MeasureId` — registers a non-empty unique UTF-8 measure name and allocates a context-global `MeasureId`. |\n| `LexiconBuilder` | `AddConversion` | `(fromId, toId, rate, loss) -> Status` — adds a directed conversion edge (`rate > 0`, `loss` in $[0, 1)$); parallel edges allowed. |\n| `LexiconBuilder` | `AddConcept` | `(name, allowedMeasures, params) -> ConceptId` — registers a unique concept with distinct measure whitelist (`[]` = any, `[m]` = auto-inherit, $\\ge 2$ = explicit) and `ParamDesc` list. |\n| `LexiconBuilder` | `LoadJson` | `(imports, json) -> (Status, JsonError)` — parses `ogmr-lexicon/1.0.0`, optionally merges `imports`, and atomically replaces staged content (rolls back content and ID allocator on error). |\n| `LexiconBuilder` | `Clear` | `() -> Status` — clears staged measures, concepts, and conversions without recycling context-global IDs. |\n| `LexiconBuilder` | `Build` | `() -> Lexicon` — validates global no-arbitrage in exact rational arithmetic and compiles optimal routes into an immutable `Lexicon` (leaves builder intact). |\n| `LexiconBuilder` | `GetLastError` | `() -> ValidationError` — copies the most recent structured validation error without mutating builder state. |\n| `LexiconBuilder` | `Release` | `()` — destroys the single-owner builder without affecting built lexicons. |\n| `Lexicon` | `FindMeasure` / `FindConcept` | `(name) -> MeasureId` / `ConceptId` — resolves symbol by UTF-8 name (`NOT_FOUND` if absent). |\n| `Lexicon` | `GetMeasureCount` / `GetMeasureAt` / `GetMeasureInfo` | `() -> count`; `(index) -> MeasureInfo`; `(id) -> MeasureInfo` — read-only measure queries (0-based `index` ordered ascending by `MeasureId`). |\n| `Lexicon` | `GetConceptCount` / `GetConceptAt` / `GetConceptInfo` | `() -> count`; `(index) -> ConceptInfo`; `(id) -> ConceptInfo` — read-only concept queries (0-based `index` ordered ascending by `ConceptId`). |\n| `Lexicon` | `GetConversionCount` / `GetConversionAt` | `() -> count`; `(index) -> ConversionInfo` — read-only queries over raw directed conversion edges. |\n| `Lexicon` | `GetConversionRoute` | `(fromId, toId) -> ConversionRoute` — queries compiled canonical optimal route (`reachable`, `hops`, `rate`, `retention`). |\n| `Lexicon` | `DumpJson` | `() -> string` — exports canonical lossless `ogmr-lexicon/1.0.0` UTF-8 JSON. |\n\n*Records*: `MeasureInfo(id, name)`, `ConceptInfo(id, name, allowedMeasures, params)`, `ConversionInfo(fromMeasureId, toMeasureId, rate, loss)`, `ConversionRoute(reachable, hops, rate, retention)`, `ValidationError(code, instanceId, nodeId, exitKind, measureId, toMeasureId, conceptId, value)`, `JsonError(byteOffset, line, column, code)`.\n\n#### `GraphBuilder` and `Graph`\n\n| Object | Operation | Signature & Behavior |\n|---|---|---|\n| `GraphBuilder` | `Create` | `(lexicon) -> GraphBuilder` — creates an empty single-owner graph builder bound to `lexicon`. |\n| `GraphBuilder` | `AddNode` | `(measureId?, conceptId?, threshold, leak, params) -> NodeId` — adds a direct local node (`instanceId = 0`), validating concept whitelist, parameter arity, and finite non-negative `threshold`/`leak`. |\n| `GraphBuilder` | `AddInstance` | `(graph) -> InstanceId` — instantiates a compiled same-`Context` child `Graph` (`entryCount >= 0`) as a contiguous node slice, checking symbol presence in the target `Lexicon`. |\n| `GraphBuilder` | `GetInstanceNode` | `(instanceId, childNodeId) -> NodeId` — maps a 1-based child node ID inside `instanceId` to its unified parent `NodeId` (`firstNodeId + childNodeId - 1`). |\n| `GraphBuilder` | `AddChannel` | `(fromNodeId, toNodeId, exitKind, weight, bandwidth) -> Status` — adds a direct channel (`instanceId = 0`) between any two unified nodes (`weight` in $[0, 1]$; `bandwidth` in $[0, +\\infty]$, with `0` lowered to $+\\infty$). |\n| `GraphBuilder` | `LoadJson` | `(namedGraphs, json) -> (Status, JsonError)` — parses recursive `ogmr-graph/1.0.0` with external `(name, graph)` assets and atomically replaces staged content (rolls back on error). |\n| `GraphBuilder` | `Clear` | `() -> Status` — clears staged nodes, instances, and channels, restarting local `NodeId` and `InstanceId` numbering at `1`. |\n| `GraphBuilder` | `Build` | `() -> Graph` — validates and compiles staged topology, child instance DAG, provenance, and (when `entryCount >= 1`) executable Core IR (leaves builder intact; rejects 0-node graphs with `EMPTY_GRAPH`). |\n| `GraphBuilder` | `GetLastError` | `() -> ValidationError` — copies the most recent structured validation error without mutating builder state. |\n| `GraphBuilder` | `Release` | `()` — destroys the single-owner builder without affecting built graphs. |\n| `Graph` | `GetNodeCount` / `GetNodeAt` / `GetNodeInfo` | `() -> count`; `(index) -> NodeInfo`; `(nodeId) -> NodeInfo` — read-only unified node metadata and provenance (`id = index + 1`). |\n| `Graph` | `GetChannelCount` / `GetChannelAt` | `() -> count`; `(index) -> ChannelInfo` — read-only internal channel metadata and provenance. |\n| `Graph` | `GetInstanceCount` / `GetInstanceAt` / `GetInstanceInfo` | `() -> count`; `(index) -> InstanceInfo`; `(instanceId) -> InstanceInfo` — read-only direct child instance metadata (`id = index + 1`; `InstanceInfo.graph` is a borrowed view). |\n| `Graph` | `GetEntryCount` / `GetEntryAt` | `() -> count`; `(index) -> GraphEntryInfo` — read-only canonical automatic `IN` entries in opening order (`0` for reusable 0-entry graphs). |\n| `Graph` | `DumpJson` | `() -> string` — exports canonical flat `ogmr-graph/1.0.0` UTF-8 JSON. |\n\n*Records*: `NodeInfo(id, instanceId, sourceNodeId, measureId, conceptId, threshold, leak, params)`, `ChannelInfo(fromNodeId, toNodeId, exitKind, instanceId, weight, bandwidth)`, `InstanceInfo(id, firstNodeId, nodeCount, graph)`, `GraphEntryInfo(measureId, topologyBandwidth)`.\n\n#### `AdapterBuilder` and `Adapter`\n\n| Object | Operation | Signature & Behavior |\n|---|---|---|\n| `AdapterBuilder` | `Create` | `(ctx) -> AdapterBuilder` — creates a builder bound to `ctx` with all callbacks and specialized handlers unset, `strictFlags = NONE`, and `unhandledLocusPolicy = REST`. |\n| `AdapterBuilder` | Global `IN`/`OUT` setters (7) | `SetInChannelOpen`, `SetInChannelStep`, `SetInChannelClose`, `SetOutChannelOpen`, `SetOutChannelPulse`, `SetOutChannelStream`, `SetOutChannelClose` — sets or clears global fallback callbacks (global `IN` requires `inChannelStep` if any global `IN` callback is set; global `OUT` must be all 4 set or all 4 unset at `Build`). |\n| `AdapterBuilder` | Global hook setters (4) | `SetMergeLoci`, `SetDiagnostic`, `SetCancelResidual`, `SetClassifyLocus` — sets or clears optional global hooks (`classifyLocus` absent treats every locus as tag `0`). |\n| `AdapterBuilder` | `SetStrictFlags` | `(strictFlags) -> Status` — sets the 5-bit `AdapterStrictFlags` mask (default `NONE`; rejects unknown bits above `ALL` with `INVALID_ARGUMENT`). |\n| `AdapterBuilder` | `SetUnhandledLocusPolicy` | `(policy) -> Status` — sets runtime `UnhandledLocusPolicy` (`REST` or `OUT_NONE`; default `REST`; rejects unknown values with `INVALID_ARGUMENT`). |\n| `AdapterBuilder` | `SetInHandler` | `(locusTag, measureId, handler?) -> Status` — registers, replaces, or removes (`absent`) a specialized `InHandler` for `(locusTag, measureId)` (`measureId` must be non-zero; `handler.step` required). |\n| `AdapterBuilder` | `SetOutHandler` | `(locusTag, measureId, conceptId, handler?) -> Status` — registers, replaces, or removes (`absent`) a specialized `OutHandler`. For `conceptId != 0`, all 4 callbacks are required. For `conceptId = 0` (`OUT(NONE)`), `(locusTag != 0, 0, 0)` is forbidden, `open`/`close` must be absent, and `pulse`/`stream` are required. |\n| `AdapterBuilder` | `SetMergeLociForLocus` | `(locusTag, fn?) -> Status` — registers, replaces, or removes (`absent`) a locus-specific `mergeLoci` override for non-zero `locusTag` (used when all incoming merge entries classify to the same non-zero tag). |\n| `AdapterBuilder` | `Clear` | `() -> Status` — clears all global callbacks, specialized handlers, `classifyLocus`, and `mergeLociForLocus` overrides, and resets `strictFlags = NONE` and `unhandledLocusPolicy = REST` while keeping `Context` binding. |\n| `AdapterBuilder` | `Build` | `() -> Adapter` — validates that global `IN` is either valid (`inChannelStep` set) or completely unset with at least one `SetInHandler`, and global `OUT` is either all 4 set or all 4 unset (`VALIDATION_FAILED` on partial global sets or missing `IN` coverage), and compiles a stateless immutable `Adapter` (leaves builder intact). |\n| `AdapterBuilder` | `Release` | `()` — destroys the single-owner builder without affecting built adapters. |\n| `Adapter` | `ValidateGraph` | `(graph) -> (Status, ValidationError)` — pure, thread-safe read-only pre-flight check performing the exact static coverage validation run by `Execution.Create` on the projected graph (checks same `Context`, `entryCount >= 1`, every `IN` entry, every `OUT(concept)` node, and all 5 static `OUT(NONE)` sources: incomplete projected splits `< 1`, `threshold > 0` or `leak > 0`, lossy conversion hops including intermediate hop source measures attributed to edge source `nodeId`, (4a) non-LIF zero-latency cycle reachability for quantum cutoff and (4b) concept nodes on positive-weight infinite-bandwidth cycles including LIF-mediated cycles for blocked re-entry, and `OUT_NONE` policy bypass). |\n\n#### `Execution`\n\n| Operation | Signature & Behavior |\n|---|---|\n| `Execution.Create` | `(graph, adapter, desc?) -> Execution` — creates an `ACTIVE` run binding same-`Context` `graph` (`entryCount >= 1`) and `adapter` after running the exact static coverage check of `Adapter.ValidateGraph` (0-entry or uncovered graphs return `VALIDATION_FAILED`). Optional `desc`: `initialLocus` (default empty), `sourceTag` (default `0`), `stepMode` (default `FIXED`). Copies `initialLocus`; invokes **0 callbacks**. |\n| `Execution.Step` | `(dTau, world) -> Status` — advances an `ACTIVE` run by finite `dTau >= 0`, passing `world` to all invoked callbacks; enforces per-`Execution` non-reentrancy. |\n| `Execution.Cancel` | `(world) -> Status` — closes all open `IN` and `OUT(concept)` channels (`CANCELLED`), drains positive held residuals in 4-pass order via optional `cancelResidual`, zeroes held measure, and transitions to `CANCELLED`. |\n| `Execution.GetState` | `() -> ExecutionState` — returns `ACTIVE`, `FINISHED`, or `CANCELLED` (sentinel `0` / absent ID returns `FINISHED` in the abstract model; never call on a released handle). |\n| `Execution.Release` | `()` — destroys the `Execution` with **0 callbacks** (call `Cancel` first if close or residual callbacks are needed). |\n\n#### Scoped Callback Tokens (`OpenScope`, `InScope`, `OutScope`, `LocusSink`)\n\n| Token | Operation | Signature & Behavior |\n|---|---|---|\n| `OpenScope` | `SetBandwidth` | `(bandwidth) -> Status` — sets effective boundary bandwidth $B_{\\text{eff}}$ (last write wins; default $+\\infty$; `0` = sealed hold; `< 0`/`NaN`/$-\\infty$ clamps to `0` + `BANDWIDTH_CLAMPED`). |\n| `OpenScope` | `SetOutLocus` | `(locus) -> Status` — copies initial persistent world-owned `outLocus` (last write wins; isolated from `inLocus`). |\n| `OpenScope` | `Close` | `() -> Status` — requests immediate `BY_WORLD` close (on `outChannelOpen`, routes arrival to `REST` preserving `flowKind`). |\n| `InScope` | `Supply` | `(amount) -> Status` — submits continuous external supply (last write wins; default `0`; clamped to `[0, budget]` + `SUPPLIED_CLAMPED`). |\n| `InScope` | `SetOutLocus` | `(locus) -> Status` — copies updated persistent `outLocus` (last write wins; isolated from `inLocus`; carried on emitted tokens). |\n| `InScope` | `Close` | `() -> Status` — schedules `BY_WORLD` close at the end of `inChannelStep` (delivers optional `inChannelClose`). |\n| `OutScope` | `Consume` | `(amount) -> Status` — submits consumption drawn from `budget` (last write wins; default `0`; clamped to `[0, budget]` + `CONSUMED_CLAMPED`). |\n| `OutScope` | `AddMatch` | `(hitLocus, gain) -> Status` — appends a target coupling share applied to the unconsumed residual pool; rejects `< 0` or non-finite `gain` with `INVALID_ARGUMENT`; sum `> 1` within one callback normalizes proportionally + `MATCH_GAIN_CLAMPED`. |\n| `OutScope` | `SetOutLocus` | `(locus) -> Status` — copies updated persistent `outLocus` (last write wins; isolated from `inLocus`; carried on subsequent callbacks and exits). |\n| `OutScope` | `Close` | `() -> Status` — on `outChannelStream`, schedules `BY_WORLD` close and unseals $q_{\\text{after}}$ as `PULSE`; on `outChannelPulse`, no-op returning `OK` (pulses always close `DEPLETED`). |\n| `LocusSink` | `Write` | `(locus) -> Status` — copies merged locus bytes inside `mergeLoci` (last successful write wins). |"
  , ifaceSec3ApiCbsHead      := "3.3 Adapter Callbacks and Firing Sequence"
  , ifaceSec3ApiCbsBody      := "Every callback receives the per-call host `world` passed to `Execution.Step(dTau, world)` or `Execution.Cancel(world)`. Borrowed payload views (`inLocus`, `outLocus`, `locus`, `params`, `entries`) and scoped tokens expire when the callback returns. No callback exposes graph topology, node IDs, instance IDs, or downstream exit weights (`FLOW`, `MATCH`, `REST`). When specialized handlers are registered, Core classifies a channel's initial `inLocus` once at channel open time via optional `classifyLocus` (tag `0` when absent), resolves the highest-precedence handler per §2.3, and pins that handler across the channel's entire `open -> step -> close` lifecycle; subsequent continuous refills (which may update `inLocus`) and `SetOutLocus` updates do not reclassify or switch the pinned handler. If no handler matches at open time, Core emits `UNHANDLED_LOCUS` and applies `UnhandledLocusPolicy` without invoking `open` or `close`.\n\n| Callback | Req. | When Invoked | Payload Fields | Scope Token | Default (if optional) / Host Contract |\n|---|---|---|---|---|---|\n| `inChannelOpen` | Opt. | Once per automatic `IN` entry in canonical order on the first `Step` (Stage 0). | `channelId`, `measureId`, `entryIndex` (0-based), `entryCount`, `topologyBandwidth`, `inLocus`, `sourceTag` | `OpenScope` | Default: $B_{\\text{eff}} = +\\infty$, `outLocus = inLocus`, stay open. |\n| `inChannelStep` | **Bundle** | Once per open `IN` channel on every `Step` (Stage 1), including $\\Delta\\tau = 0$ (`budget = 0`). | `channelId`, `measureId`, `dTau`, `budget`, `inLocus`, `outLocus`, `sourceTag` | `InScope` | Required inside `InHandler` and global `IN` fallback. Submit supply via `InScope.Supply` (default `0`, clamped to `[0, budget]`), optionally update `outLocus` or `Close`. |\n| `inChannelClose` | Opt. | Once when an open `IN` channel closes (`BY_WORLD` or `CANCELLED`; skipped on `Release`). | `channelId`, `measureId`, `reason`, `inLocus`, `outLocus`, `sourceTag` | None (read-only) | Default: no-op. |\n| `outChannelOpen` | **Bundle** | When an `OUT(concept)` channel opens (Stages 0–2; never for `OUT(NONE)` or continuous `StreamKey` reuse). | `channelId`, `flowKind`, `measureId`, `conceptId`, `params`, `topologyBandwidth`, `inLocus`, `sourceTag` | `OpenScope` | Required inside `OUT(concept)` `OutHandler` and global `OUT` fallback (forbidden for `OUT(NONE)`). Configure $B_{\\text{eff}}$ (default $+\\infty$; `0` = sealed hold), `outLocus`, or immediate `Close` (routes arrival to `REST` preserving `flowKind`). |\n| `outChannelPulse` | **Bundle** | Instantaneous `OUT(concept)` (`PULSE`, $B_{\\text{eff}} = +\\infty$) or discrete read-only `OUT(NONE)` spill (`conceptId = 0`). | `channelId`, `measureId`, `conceptId`, `params`, `budget`, `inLocus`, `outLocus`, `sourceTag` | `OutScope` (`none` on `OUT(NONE)`) | Required inside `OutHandler` and global `OUT` fallback. On `OUT(concept)`: `Consume` / `AddMatch` / `SetOutLocus` (`Close` is a no-op; closes `DEPLETED`). On `OUT(NONE)`: read-only, unrefusable. |\n| `outChannelStream` | **Bundle** | Time-stepped `OUT(concept)` (`CONTINUOUS`, or `PULSE` with finite $B_{\\text{eff}}$) or coalesced continuous `OUT(NONE)` flush (`conceptId = 0`, once per active stream origin per step at Stage 2 end). | `channelId`, `measureId`, `conceptId`, `params`, `dTau`, `budget`, `inLocus`, `outLocus`, `sourceTag` | `OutScope` (`none` on `OUT(NONE)`) | Required inside `OutHandler` and global `OUT` fallback. On `OUT(concept)`: `Consume` / `AddMatch` / `SetOutLocus` / `Close` (unseals $q_{\\text{after}}$ as `PULSE`, closes `BY_WORLD`). On `OUT(NONE)`: read-only, unrefusable. |\n| `outChannelClose` | **Bundle** | Paired 1:1 with `outChannelOpen` on `DEPLETED`, `BY_WORLD`, or `CANCELLED` (skipped on `Release`; never for `OUT(NONE)`). | `channelId`, `measureId`, `conceptId`, `reason`, `params`, `inLocus`, `outLocus`, `sourceTag` | None (read-only) | Required inside `OUT(concept)` `OutHandler` and global `OUT` fallback (forbidden for `OUT(NONE)`). Clean up channel-scoped or reversible host effects. |\n| `classifyLocus` | Opt. | On channel open, `OUT(NONE)` dispatch, and `mergeLoci` uniform-tag checks (invoked with live `world` under the non-reentrancy guard). | `locus` | None (read-only) | Returns `LocusTag` (`0` = wildcard/unclassified). Default when absent: every locus maps to `0`. |\n| `mergeLoci` | Opt. | Whenever $\\ge 2$ positive-weight branches merge into a shared pool (LIF, finite-bandwidth pipe on positive discharge, or continuous `OUT` `inLocus`). | `entries`: sequence of `(locus, weight)` (`weight >= 0`; tiny relative weights may rescale to `0`) | `LocusSink` | Checks `SetMergeLociForLocus(L)` first when all entries classify to one non-zero tag `L` (if that override returns `false` or omits `LocusSink.Write`, falls back directly to first-maximum-weight without calling global `mergeLoci`); otherwise checks global `mergeLoci` and then first-maximum-weight. |\n| `diagnostic` | Opt. | On any boundary clamping event (`BANDWIDTH_CLAMPED`, `SUPPLIED_CLAMPED`, `CONSUMED_CLAMPED`, `MATCH_GAIN_CLAMPED`), `ACTIVATION_LIMIT_HIT`, or `UNHANDLED_LOCUS`. | `code`, `channelId` (`0` for `ACTIVATION_LIMIT_HIT` and `OUT(NONE)` `UNHANDLED_LOCUS`), `reported` (`locusTag` for `UNHANDLED_LOCUS`), `clamped` (`0` for `UNHANDLED_LOCUS`), `sourceTag` | None (read-only) | Default: ignored. |\n| `cancelResidual` | Opt. | During `Execution.Cancel` after all open channels close, once per positive held residual slot in 4-pass order (`outChannels`, `nodeAcc`, `intBufs`, `pendingTokens`). | `measureId`, `amount`, `locus`, `sourceTag` | None (read-only) | Default: residual notifications suppressed (open-channel close callbacks still run). |\n\n#### Callback Firing Sequence\n\n```text\nExecution.Create(graph, adapter, desc?)\n  └── 0 callbacks (runs Adapter.ValidateGraph static coverage check)\n\nExecution.Step(dTau, world)\n  ├── Stage 0: First step opens auto-IN -> optional classifyLocus -> inChannelOpen [Opt, OpenScope]\n  │              (or diagnostic(UNHANDLED_LOCUS) + zero-supply close if unmatched)\n  │              (optional diagnostic(BANDWIDTH_CLAMPED); if closed -> inChannelClose(BY_WORLD))\n  │            Initial cascade for carried work & ready LIFs (*)\n  ├── Stage 1: Each open IN -> pinned inChannelStep [InScope]\n  │              (optional diagnostic(SUPPLIED_CLAMPED); if closed -> inChannelClose(BY_WORLD))\n  │            FIXED-mode LIF decay (dTau > 0) + zero-latency input cascade (*)\n  ├── Stage 2: Causal condensation-DAG wave (each dispatch followed by cascade (*)):\n  │              • finite-bandwidth pipes (dTau > 0; mergeLoci if >= 2 positive entries)\n  │              • OUT(concept) channels: pinned outChannelPulse or outChannelStream\n  │                -> diagnostic (if clamped) -> discrete OUT(NONE) outChannelPulse\n  │                -> pinned outChannelClose (DEPLETED on pulse; BY_WORLD if stream closed)\n  │            EXACT_SUBSTEP tail LIF decay (dTau > 0) + remaining cascades (*)\n  │            Coalesced continuous OUT(NONE) flush -> resolved outChannelStream (OutScope = none)\n  │              (or diagnostic(UNHANDLED_LOCUS) + direct dissipated ledger record if unmatched)\n  │            If activation cap hit with work left -> diagnostic(ACTIVATION_LIMIT_HIT)\n  └── Stage 3: Close drained OUT(concept) -> pinned outChannelClose(DEPLETED; continuous only if dTau > 0)\n               Retire empty OUT(NONE) sinks (no callback)\n               If no keep-alive work -> flush dead lossless LIFs (outChannelPulse, OUT(NONE)) -> FINISHED\n\n(*) Cascade callbacks on token arrival / LIF firing: mergeLoci (>= 2 positive entries; checks\n    mergeLociForLocus on uniform non-zero tag first), optional classifyLocus -> outChannelOpen\n    (new OUT(concept) channels; or diagnostic(UNHANDLED_LOCUS) + UnhandledLocusPolicy routing\n    without open/close) -> optional diagnostic(BANDWIDTH_CLAMPED) -> optional outChannelClose(BY_WORLD)\n    on immediate open-rejection, and discrete OUT(NONE) outChannelPulse spills.\n\nExecution.Cancel(world)\n  ├── Close all open IN -> pinned inChannelClose(CANCELLED) [Opt]\n  ├── Close all open OUT(concept) -> pinned outChannelClose(CANCELLED)  (OUT(NONE) retired silently)\n  └── 4-pass residual drain (outChannels -> nodeAcc -> intBufs -> pendingTokens)\n        -> cancelResidual [Opt]  (no step, cascade, mergeLoci, or diagnostic callbacks) -> CANCELLED\n\nExecution.Release()\n  └── 0 callbacks (call Cancel first if close or residual callbacks are needed)\n```"
  , ifaceSec4Heading         := "4. Authoring, Composition, and JSON Interchange"
  , ifaceSec4Intro           := "OGMR provides three composable authoring workflows that compile into validated immutable assets:\n\n- **Lexicons**: separate UTF-8 namespaces for measures and concepts, global no-arbitrage conversion routing, and atomic diamond-idempotent `Import`.\n- **Unified `GraphBuilder` & `Graph`**: direct node/channel authoring or arbitrary-depth subgraph nesting via `AddInstance` + `GetInstanceNode`. Non-empty 0-entry graphs build as reusable fragments (`Execution.Create` requires `entryCount >= 1`), and cold-path provenance queries stay isolated from runtime callbacks.\n- **JSON Interchange**: `ogmr-lexicon/1.0.0` and recursive `ogmr-graph/1.0.0` support atomic `LoadJson` replacement and canonical `DumpJson` export (details in §4.2)."
  , ifaceSec4JsonExHead      := "4.1 Example: Nested Graph JSON (`ogmr-graph/1.0.0`)"
  , ifaceSec4JsonExBody      := "Assuming a `Lexicon` with measures `mana` and `fire`, a conversion `mana -> fire`, and a 0-parameter concept `heat_wave` uniquely bound to `fire`, the payload below combines a direct local entry (`in_mana`), an inline reusable 0-entry subgraph (`sub.heat_sink`), a named child instance (`fire_branch`), symmetric local/instance endpoints in `channels`, and optional `lexicon` metadata:\n\n```json\n{\n  \"format\": \"ogmr-graph/1.0.0\",\n  \"lexicon\": \"demo.frostfire\",\n  \"subgraphs\": {\n    \"sub.heat_sink\": {\n      \"nodes\": [\n        { \"name\": \"heat\", \"concept\": \"heat_wave\" }\n      ]\n    }\n  },\n  \"nodes\": [\n    { \"name\": \"in_mana\", \"measure\": \"mana\" }\n  ],\n  \"instances\": [\n    { \"graph\": \"sub.heat_sink\", \"name\": \"fire_branch\" }\n  ],\n  \"channels\": [\n    {\n      \"from\": \"in_mana\",\n      \"to\": { \"instance\": \"fire_branch\", \"node\": \"heat\" },\n      \"weight\": 1.0,\n      \"bandwidth\": 10.0\n    }\n  ]\n}\n```\n\n`GraphBuilder.LoadJson` validates and stages this hierarchy atomically while preserving instance provenance for cold-path inspection. `Graph.DumpJson` exports the canonical flattened graph (preserving topology, authored weights, node definitions, `entryCount`, and executable behavior while omitting `subgraphs`, `instances`, and optional metadata)."
  , ifaceSec4NormativeHead   := "4.2 Authoring, Composition, and Interchange Contracts"
  , ifaceSec5Heading         := "5. Status Codes, Scalar Domains, and Callback Permissions"
  , ifaceSec5Intro           := ""
  , ifaceSec5StatusHead      := "5.1 Status Codes"
  , ifaceSec5ScalarsHead     := "5.2 Scalar Input Domains (Reject vs. Clamp)"
  , ifaceSec5ScalarsBody     := "Authoring inputs, step durations, and match gains reject out-of-domain or non-finite values with `INVALID_ARGUMENT`, whereas runtime open-bandwidth, supply, and consumption callbacks clamp out-of-domain inputs and emit a diagnostic event:\n\n| Operation & Parameter | Valid Domain | Special Values | Out-of-Domain Behavior |\n|---|---|---|---|\n| `Context.Create` (`quantumEpsilon`) | Finite $\\ge 0$ | `0` selects default `1e-9` | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $\\pm\\infty$ |\n| `Context.Create` (`maxActivationsPerStep`) | Non-negative integer | `0` selects default `65536` | **Reject** (`INVALID_ARGUMENT`) on $< 0$ or non-integer (always valid on unsigned integer types) |\n| `LexiconBuilder.AddConversion` (`rate`) | Finite $> 0$ | — | **Reject** (`INVALID_ARGUMENT`) on $\\le 0$, `NaN`, or $\\pm\\infty$ |\n| `LexiconBuilder.AddConversion` (`loss`) | Finite $[0, 1)$ | `0` = lossless | **Reject** (`INVALID_ARGUMENT`) on $< 0$, $\\ge 1$, `NaN`, or $\\pm\\infty$ |\n| `LexiconBuilder.AddConcept` (`ParamDesc.range`) | `min <= max`, no `NaN` | `min` allows $-\\infty$ (not $+\\infty$); `max` allows $+\\infty$ (not $-\\infty$) | **Reject** (`INVALID_ARGUMENT`) on `NaN`, `min > max`, `min` $= +\\infty$, or `max` $= -\\infty$ |\n| `GraphBuilder.AddNode` (`threshold`, `leak`) | Finite $\\ge 0$ | `threshold = 0` allows any finite `leak >= 0` (ignored on lowering) | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $\\pm\\infty$ |\n| `GraphBuilder.AddNode` (`params[i]`) | Any finite binary64 | Values outside `[min, max]` are accepted and clamped during compilation | **Reject** (`INVALID_ARGUMENT`) on `NaN` or $\\pm\\infty$ |\n| `GraphBuilder.AddChannel` (`weight`) | Finite $[0, 1]$ | Exit group sums in $(1, 1 + n \\cdot 2^{-52}]$ project down in Core IR on `Build` | **Reject** (`INVALID_ARGUMENT`) on $< 0$, $> 1$, `NaN`, or $\\pm\\infty$ (group sum $> 1 + n \\cdot 2^{-52}$ fails `Build` with `VALIDATION_FAILED`) |\n| `GraphBuilder.AddChannel` (`bandwidth`) *(authored internal)* | $[0, +\\infty]$ (not `NaN`) | **`0` and $+\\infty$ both lower to unbounded $+\\infty$** (contrast `OpenScope.SetBandwidth` below) | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $-\\infty$ |\n| `Execution.Step` (`dTau`) | Finite $\\ge 0$ | `0` = zero-duration step (0 finite-bandwidth capacity; instantaneous work & close still run) | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $\\pm\\infty$ (after `REENTRANT_CALL` check) |\n| `OpenScope.SetBandwidth` (`bandwidth`) *(runtime boundary)* | $[0, +\\infty]$ | Default $+\\infty$; **`0` seals channel in hold mode** (contrast authored internal `bandwidth` above) | **Clamp** $< 0$, `NaN`, or $-\\infty$ to `0` (`OK` + `BANDWIDTH_CLAMPED`) |\n| `InScope.Supply` / `OutScope.Consume` (`amount`) | Finite $[0, \\text{budget}]$ | Default `0` | **Clamp** $< 0$ or non-finite to `0`, finite $> \\text{budget}$ to `budget` (`OK` + `SUPPLIED_CLAMPED` / `CONSUMED_CLAMPED`) |\n| `OutScope.AddMatch` (`gain`) | Finite $\\ge 0$ | Per-callback sum $> 1$ normalizes all gains in that callback proportionally (`MATCH_GAIN_CLAMPED`) | **Reject** (`INVALID_ARGUMENT`) on $< 0$, `NaN`, or $\\pm\\infty$ |"
  , ifaceSec5MatrixHead      := "5.3 Scoped Callback Permission Matrix"
  , ifaceSec5FirewallHead    := "5.4 Input Clamping and Diagnostics"
  , ifaceSec5FirewallNote    := "See [runtime.md](runtime.md#input-clamping-and-diagnostics) (§4) for the clamping rules and diagnostic triggers, and §2.3 for `UNHANDLED_LOCUS` dispatch under `UnhandledLocusPolicy`. At the abstract interface boundary, `OutScope.AddMatch` rejects negative or non-finite gains with `INVALID_ARGUMENT` immediately before appending (see §5.2), so `MATCH_GAIN_CLAMPED` applies only when per-callback positive gains sum to $> 1$."
  , ifaceSec5FormalHead      := "5.5 Non-Reentrancy and Token Isolation"
  , ifaceSec5ReentrancyIntro := ""
  , ifaceSec6Heading         := "6. Abstract Interface Projection Requirements"
  , ifaceSec6Intro           := ""
  , ifaceSec6Outro           := s!"> **Concrete Binary ABI Projection**: See [c-api.md](c-api.md) for the concrete native binary ABI reference covering v{specVersionString} Core."
  , ifaceSec7VerifHeading    := "7. Formal Verification and Host TCB"
  , ifaceSec7VerifBody       := "Tier 2 interface invariants are proved in Lean 4, and host-runtime boundary obligations are tracked in the verification appendix.\n\n- [Tier 2 Host-Interface TCB Inventory → verification.md#tcb-tier2](verification.md#tcb-tier2)\n- [Tier 2 Table Backing → verification.md#backing-interface](verification.md#backing-interface)"
  -- 5. spec/c-api.md
  , capiTitle               := s!"OGMR C11 API and Binary ABI Reference (v{specVersionString})"
  , capiSubtitle            := "> Tier 3 — `native/include/ogmr/ogmr.h` Reference and 64-Bit Standard-Layout ABI"
  , fmtCapiIntro            := fun nHandles nVIds nCbs nEnums nStructs nFns =>
      s!"This document specifies [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (spec baseline `v{specVersionString}`): {nHandles} opaque handles, {nVIds} value IDs, {nCbs} callback typedefs, {nEnums} 4-byte enums, {nStructs} 64-bit standard-layout structs, and {nFns} exported functions.\n\nSee [theory.md](theory.md) for continuous theory, [runtime.md](runtime.md) for runtime semantics, [interface.md](interface.md) for the abstract interface, and [verification.md](verification.md) for ABI proofs and TCB obligations."
  , capiSec1Heading         := "1. Header Conventions, General Contracts, and Custom Allocator"
  , capiSec1GeneralHead     := "1.1 General ABI Contracts"
  , capiSec1StatusHead      := "1.2 Common Status Code Conventions"
  , capiSec1StatusBody      := "Unless noted otherwise in Section 6, `OgmrStatus`-returning functions share four common outcomes:\n\n- **`OGMR_STATUS_OK`**: operation succeeded and output pointers were populated.\n- **`OGMR_STATUS_INVALID_ARGUMENT`**: a required pointer is `NULL`, a span violates `count == 0 || ptr != NULL`, a scalar is `NaN` or out of range, an ID is sentinel `0`, or an asset belongs to another `OgmrContext`.\n- **`OGMR_STATUS_REENTRANT_CALL`**: re-entering a mutable builder from its own allocator callback, or calling `Step`/`Cancel` on an `OgmrExecution` currently inside an Adapter callback.\n- **`OGMR_STATUS_OUT_OF_MEMORY`**: the active `OgmrAllocator` returned `NULL`."
  , capiSec1AllocHead       := "1.3 Custom Memory Allocator (`OgmrAllocator`)"
  , capiSec2Heading         := "2. Opaque Handles, Value Identifiers, and Callback Typedefs"
  , fmtCapiSec2HandlesHead  := fun n => s!"2.1 Opaque Pointer Handles ({n})"
  , fmtCapiSec2ValueIdsHead := fun n => s!"2.2 Value Identifier Types ({n})"
  , fmtCapiSec2CallbacksHead := fun n => s!"2.3 Callback Typedefs ({n})"
  , capiSec3Heading         := "3. Scoped Callback Contexts and C11 Clamping Delta"
  , capiSec3Intro           := "C11 function and diagnostic-code projections of [interface.md](interface.md#53-scoped-callback-permission-matrix) §5.3 and [runtime.md](runtime.md#input-clamping-and-diagnostics) §4. The eleven scoped callback operations listed below reject `NULL` or a live token from another `OgmrContext` with `OGMR_STATUS_INVALID_ARGUMENT`, and reject expired or wrong-scope tokens with `OGMR_STATUS_INVALID_STATE`."
  , capiSec3MatrixHead      := "3.1 Scoped Callback Context Mapping"
  , capiSec3FirewallHead    := "3.2 IEEE-754 Input Clamping and C11 Diagnostic Codes"
  , fmtCapiSec4Heading      := fun n => s!"4. Enumerations ({n} `*_FORCE32` 4-Byte Enums)"
  , capiSec4Intro           := "Each enum includes a `0x7FFFFFFF` sentinel forcing a 4-byte (`sizeof == 4`) representation on 64-bit LP64/LLP64 C11/C++ targets."
  , fmtCapiSec5Heading      := fun n => s!"5. Standard-Layout Structs and 64-Bit ABI ({n} Structs)"
  , fmtCapiSec5Intro        := fun n => s!"All {n} public structs are C11 standard-layout types using natural platform alignment (do not include `ogmr.h` under `#pragma pack(1)`). C11 `_Static_assert` checks 64-bit `sizeof`, `alignof`, and field `offsetof` against the Lean 4 layout model, while the explicit padding byte counts below are derived from those verified layouts."
  , capiSec5SummaryHead     := "5.1 64-Bit Layout Summary"
  , capiSec5DetailHead      := "5.2 Field Layouts"
  , fmtCapiSec6Heading      := fun n => s!"6. Exported C11 Functions ({n} Functions)"
  , fmtCapiSec6Intro        := fun n => s!"Prototypes, preconditions, behavior, and `OgmrStatus` outcomes for all {n} exported functions in `ogmr.h`, grouped by subsystem. Per-function Lean 4 theorem and TCB traceability is listed in [verification.md#backing-capi](verification.md#backing-capi)."
  , capiSec6JumpLabel       := "**Subsystems**"
  , capiSec7Heading         := "7. Minimal C11 Usage Example"
  , capiSec7Intro           := "Self-contained C11 example covering context creation, lexicon registration, two-node graph compilation, stateless adapter setup, a single-step execution loop, and cleanup."
  , capiSec8VerifHeading    := "8. Formal Verification and ABI TCB"
  , capiSec8VerifBody       := "C11 enum widths, 64-bit struct layouts, macro values, and typed function/callback signatures are verified alongside Lean 4 backing theorems and audited ABI/host TCB obligations in the verification appendix.\n\n- [Tier 3 C11 ABI TCB Inventory → verification.md#tcb-tier3](verification.md#tcb-tier3)\n- [Per-Function Proof & TCB Matrix → verification.md#backing-capi](verification.md#backing-capi)"
  -- 6. spec/verification.md
  , verifDocTitle           := s!"OGMR Formal Verification Appendix (v{specVersionString})"
  , verifDocSubtitle        := "> Verification Appendix — Lean 4 Proof Index, Metrics, Theorem Signatures, and TCB Inventory"
  , verifDocIntro           := "This appendix collects the machine-checked verification artifacts behind [theory.md](theory.md), [runtime.md](runtime.md), [interface.md](interface.md), and [c-api.md](c-api.md)."
  , verifHeading            := "1. Verification Summary"
  , verifColMetric          := "Metric"
  , verifColValue           := "Kernel-Reflected Value"
  , verifSpecUnits          := "Spec Units & Proofs (`Def` / `Unit` / `Prop` / `Example`)"
  , verifTierBreakdown      := "Entries by Tier (Theory / Runtime / Interface / Examples)"
  , verifTcbBreakdown       := "Audited TCB Obligations (Tier 0–1 / Tier 2 / Tier 3)"
  , verifUserThms           := "Verified User Theorems (Public / Total)"
  , verifAxioms             := "Axioms Used"
  , verifAxiomsNone         := "Pure logical kernel (no extra axioms)"
  , verifAbiCheck           := "C11 Binary ABI Checks"
  , fmtVerifAbiCheckVal     := fun nEnums nStructs nFns nCbs =>
      s!"C11 `_Static_assert` checks version macros, {nEnums} enum widths/values, and {nStructs} struct 64-bit layouts (`sizeof`, `alignof`, field `offsetof`); typed function-pointer checks verify all {nFns} exports and {nCbs} callback signatures."
  , fmtSpecUnitsSummary     := fun nDef nUnit nProp nEx => s!"`{nDef}` defs + `{nUnit}` theorem units + `{nProp}` property theorems (+ `{nEx}` non-normative examples)"
  , fmtTierBreakdown        := fun t r i ex => s!"`{t}` / `{r}` / `{i}` / `{ex}`"
  , fmtTcbBreakdown         := fun t2 t3 => s!"Tier 0–1: `0` / Tier 2: `{t2}` host obligations / Tier 3: `{t3}` ABI & host obligations"
  , tcbHeading              := "2. Audited Trusted Computing Base (TCB)"
  , tcbZeroTier01Note       := "> **Scope & Zero-TCB Tiers**: Tiers 0 and 1 carry zero explicit TCB obligations. The Lean 4 kernel checks each formal theorem under its stated hypotheses, and `ogmr_spec_gen` verifies acyclic tier provenance, axiom purity, and generated-file sync. Only the abstract host interface (Tier 2) and concrete C11 ABI (Tier 3) introduce the audited boundary obligations below."
  , tcbTier2SubHeading      := "2.1 Tier 2 — Abstract Host Interface Obligations"
  , tcbTier3SubHeading      := "2.2 Tier 3 — C11 Binary ABI & Runtime Obligations"
  , tcbColId                := "ID"
  , tcbColScope             := "Object / API"
  , tcbColObligation        := "Host / ABI Boundary Obligation"
  , tcbColGate              := "Verification Evidence"
  , tcbGateShortAbi         := "C11 ABI Checks"
  , tcbGateShortConformance := "Host Conformance"
  , tcbEvidenceAbi          := "C11 ABI Static Checks (`native/tests/ogmr_abi_check.c`)"
  , tcbEvidenceJson         := "JSON Schema, Vectors & Host Conformance (`spec/schemas/*.json`, `spec/vectors/*.json`, `native/tests/test_c_api_gtest.cpp`)"
  , tcbEvidenceFuzz         := "Host Conformance & Differential Fuzz (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `native/tests/test_differential_fuzz.cpp`)"
  , tcbEvidenceSanitizer    := "Host Conformance & Sanitizer Builds (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, AddressSanitizer)"
  , tcbEvidenceConformance  := "Host Conformance (`native/tests/test_c_api_gtest.cpp`, `native/tests/test_conformance_scenarios.cpp`, `bindings/node/test/binding.test.ts`)"
  , fmtTcbGateTag           := fun g => s!"TCB ({g})"
  , fmtScopeOverflow        := fun head3 total full => s!"<details><summary>{total} items: {head3}, …</summary>{full}</details>"
  , verifProofsHeading      := "3. Proof Index (Lean 4 Declarations & Theorems)"
  , fmtVerifProofsIntro     := fun pub tot => s!"Sections 3.1–3.5 present the specification-facing theorem selection backing the normative units and tables in [theory.md](theory.md), [runtime.md](runtime.md), [interface.md](interface.md), and [c-api.md](c-api.md) (each `#proof-<anchor>` matches a proof link in Tiers 0–2). Section 3.6 lists the complete catalog of all `{pub}` public verified user theorems (out of `{tot}` total verified user theorems including private helpers) across `formal/OGMR/`."
  , verifTier0Head          := "3.1 Tier 0 — Continuous Core Theory (`theory.md`)"
  , verifTier1Head          := "3.2 Tier 1 — Runtime Semantics (`runtime.md`)"
  , verifTier2Head          := "3.3 Tier 2 — Abstract Interface (`interface.md`)"
  , verifExamplesHead       := "3.4 Tier 1 Walkthrough Proofs (`runtime.md` §5)"
  , verifExtraThmsHead      := "3.5 Additional Referenced Backing Theorems"
  , verifExtraThmsIntro     := "Lean 4 type signatures for backing theorems and example witness theorems cited in Section 4 that are not primary unit anchors or properties in Sections 3.1–3.4."
  , verifAllPublicThmsHead  := "3.6 Full Public Verified Theorem Index"
  , fmtVerifAllPublicThmsSummary := fun nThms nMods => s!"All {nThms} public verified user theorems across {nMods} audited modules (grouped by module)"
  , verifPrimaryDecl        := "**Primary Lean 4 Declaration**"
  , verifBackingHeading     := "4. Table & C11 API Backing Matrix"
  , fmtVerifBackingIntro    := fun nFns => s!"Theorem and TCB traceability for backed structured tables and all {nFns} exported C11 functions."
  , verifBackingT1Head      := "4.1 Tier 1 Runtime Tables (Zero TCB)"
  , verifBackingExHead      := "4.2 Walkthrough Cross-References"
  , verifBackingT2Head      := "4.3 Tier 2 Interface Tables & Projection Rules"
  , verifBackingT2Note      := "[interface.md](interface.md#11-interface-profiles) §1.1 (Interface Profiles), §3.1–§3.3 (Abstract API Reference, projected onto §4.4 below), and §5.2 (Scalar Input Domains, backed by `INVALID_ARGUMENT` and clamping entries) summarize the abstract surface; all five formally backed Tier 2 tables and projection rules appear below."
  , verifBackingT3Head      := "4.4 Tier 3 C11 Clamping Table & Exported Functions"
  , verifBackingT3FuncsHead := "Exported C11 Functions"
  -- Table column headers & labels
  , colHandle               := "Handle Type"
  , colCategory             := "Category"
  , colRole                 := "Role"
  , colType                 := "Type"
  , colUnderlying           := "Underlying C Type"
  , colAction               := "Action"
  , colFunction             := "Function"
  , colInCh                 := "`IN`"
  , colOutConcept           := "`OUT(concept)`"
  , colOutNone              := "`OUT(NONE)`"
  , colOutOfScope           := "Out of Scope"
  , colSource               := "Input Source"
  , colInvalidInput         := "Out-of-Range / Invalid Input"
  , colCoreAction           := "Mandatory Core Action"
  , colDiagEvent            := "Diagnostic Event"
  , colDiagCode             := "C11 Diagnostic Code"
  , colEnumerator           := "Enumerator"
  , colValue                := "Value"
  , colSemantics            := "Semantics"
  , colStruct               := "Structure"
  , colSize64               := "`sizeof`"
  , colAlign64              := "`alignof`"
  , colPadding              := "Padding"
  , colPurpose              := "Purpose"
  , colOffset               := "`offsetof`"
  , colField                := "Field"
  , colCType                := "C11 Type"
  , colBytes                := "Bytes"
  , colDescription          := "Description"
  , lblPreconditions        := "**Preconditions**"
  , lblStatusMatrix         := "**Status Codes**"
  , colStatus               := "Status"
  , colCondition            := "Condition"
  , fmtNonStatusReturn      := fun r => s!"**Return**: `{r}`"
  }

end OGMR.Spec.DocStrings
