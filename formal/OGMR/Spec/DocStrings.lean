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
  ifaceSec3Heading         : String
  ifaceSec3Intro           : String
  ifaceSec3JsonExHead      : String
  ifaceSec3JsonExBody      : String
  ifaceSec3NormativeHead   : String
  ifaceSec4Heading         : String
  ifaceSec4Intro           : String
  ifaceSec4StatusHead      : String
  ifaceSec4MatrixHead      : String
  ifaceSec4FirewallHead    : String
  ifaceSec4FirewallNote    : String
  ifaceSec4FormalHead      : String
  ifaceSec4ReentrancyIntro : String
  ifaceSec5Heading         : String
  ifaceSec5Intro           : String
  ifaceSec5Outro           : String
  ifaceSec6VerifHeading    : String
  ifaceSec6VerifBody       : String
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
  | .interfaceAuthoring => (ui.ifaceSec3Heading, ui.ifaceSec3Intro)
  | .interfaceFirewall  => (ui.ifaceSec4Heading, ui.ifaceSec4Intro)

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
  , ifaceSubtitle            := "> Tier 2 — Language-Agnostic Object Model, Modular Authoring, JSON Interchange, and Callback Permissions"
  , ifaceIntro               := "This document defines OGMR's language-agnostic abstract interface: object lifetimes, modular graph composition, canonical JSON interchange, status precedence, and scoped callback permissions.\n\nSee [runtime.md](runtime.md) for stepping semantics, [c-api.md](c-api.md) for the concrete native binary ABI projection, and [verification.md](verification.md) for Lean 4 theorem signatures and host TCB obligations."
  , ifaceSec1Heading         := "1. Object Relationships and Execution Flow"
  , ifaceSec1Intro           := "OGMR partitions compiled rules, stateless callback dispatch, live execution state, and host world data into four layers:\n\n- **Immutable compiled assets** (`Lexicon`, `Graph`): validated once and shared lock-free across threads and executions.\n- **Stateless callback table** (`Adapter`): a reusable 10-callback dispatch interface (5 required, 5 optional) with no embedded world state.\n- **Single-owner live run** (`Execution`): holds one run's mutable buffers, accumulators, and monotonic `ChannelId`s.\n- **Per-call host state** (`world`): passed directly into `Step(dTau, world)` and `Cancel(world)` on every call — never stored inside `Adapter` or `Execution`."
  , ifaceSec1Diagram         := "```text\nContext (allocator policy, guard limits, global Measure/Concept IDs)\n  ├── LexiconBuilder  ──Build()──▶  Lexicon  (shared, immutable, lock-free reads)\n  ├── GraphBuilder    ──Build()──▶  Graph    (shared, immutable; reusable asset / Core IR when executable)\n  ├── AdapterBuilder  ──Build()──▶  Adapter  (shared, immutable, stateless 10 callbacks)\n  │\n  └── Execution.Create(Graph, Adapter)  [0 callbacks; requires entryCount >= 1]\n        │\n        ├── Step(dTau, world)  ──▶  Adapter callbacks + stack-frame tokens:\n        │                             • inChannelOpen / outChannelOpen ──▶ OpenScope\n        │                             • inChannelStep                  ──▶ InScope\n        │                             • outChannelPulse / Stream       ──▶ OutScope (none on OUT(NONE))\n        │                             • mergeLoci                      ──▶ LocusSink\n        │\n        ├── Cancel(world)      ──▶  1:1 close callbacks (CANCELLED) + cancelResidual drain\n        └── Release()          ──▶  0 callbacks (call Cancel first if close hooks are needed)\n```"
  , ifaceSec1Walkthrough     := "**Minimal 5-Step Walkthrough**\n\nA complete execution proceeds from `Context` creation through immutable asset compilation to per-step world dispatch:\n\n```text\n// 1. Create a Context (owns allocator policy, step guard limits, and symbol IDs)\nctx = Context.Create(config)                                     // check status == OK\n\n// 2. Build an immutable Lexicon (measures, conversions, concepts)\nlexB = LexiconBuilder.Create(ctx)\nmana = lexB.AddMeasure(\"mana\")\nbolt = lexB.AddConcept(\"bolt\", allowedMeasures = [mana])\nlex  = lexB.Build()                                              // check status == OK\n\n// 3. Build an immutable Graph (direct nodes + channels, or nested subgraphs)\ngB  = GraphBuilder.Create(lex)\nsrc = gB.AddNode(measure = mana)                                 // no concept, 0 incoming -> automatic IN entry\ndst = gB.AddNode(concept = bolt)                                 // inherits unique measure \"mana\"\ngB.AddChannel(from = src, to = dst, exit = NONE, weight = 1.0)   // 0/omitted internal bandwidth -> unbounded\ngraph = gB.Build()                                               // check status == OK\n\n// 4. Build a stateless Adapter (all 5 required callbacks registered; 5 optional omitted)\nadpB = AdapterBuilder.Create(ctx)\nadpB.OnInStep(|world, chId, budget, inScope| { inScope.Supply(min(10.0, budget)); inScope.Close() })\nadpB.OnOutOpen(|world, chId, flowKind, openScope| { /* optional B_eff / outLocus / Close */ })\nadpB.OnOutPulse(|world, chId, concept, budget, outScope| { if outScope != none: outScope.Consume(budget) })\nadpB.OnOutStream(|world, chId, concept, budget, outScope| { if outScope != none: outScope.Consume(budget) })\nadpB.OnOutClose(|world, chId, reason| { /* revert reversible host effects */ })\nadapter = adpB.Build()                                           // check status == OK\n\n// 5. Create an Execution (0 callbacks), step with live world, and release\nexec = Execution.Create(graph, adapter, initLocus)               // check status == OK\nwhile exec.GetState() == ACTIVE:\n    status = exec.Step(dTau = 0.016, world = myWorld)            // automatic IN opens on first Step\n    if status != OK: break                                       // stop on error (e.g., OUT_OF_MEMORY)\n// For early abort with close/residual hooks, call exec.Cancel(world = myWorld) before Release\nexec.Release()                                                   // 0 callbacks; release order is arbitrary\n```"
  , ifaceSec1ProfilesHead    := "1.1 Interface Profiles"
  , colProfileClass          := "Profile"
  , colProfileScope          := "Capabilities"
  , colProfileStatus         := "Stability & Verification"
  , ifaceSec2Heading         := "2. Object Model, Ownership, and Lifetimes"
  , ifaceSec2OwnershipHead   := "2.1 Three Ownership Classes"
  , ifaceSec2OwnershipBody   := "Every OGMR object falls into one of three observable ownership classes:\n\n- **Shared Immutable Assets** (`Context`, `Lexicon`, `Graph`, `Adapter`): support lock-free concurrent reads and stay alive as long as any dependent object references them. **Release order is arbitrary** — releasing a `Lexicon`, child `Graph`, or `Adapter` while an `Execution` or parent `Graph` remains alive is valid. Because nested child `Graph` instances form an acyclic DAG, ownership cycles cannot occur.\n- **Single-Owner Mutable Objects** (`LexiconBuilder`, `GraphBuilder`, `AdapterBuilder`, `Execution`): require external synchronization across threads. Builders stay intact across `Build` calls and reset via `Clear` without recycling context-global Measure/Concept IDs. `Execution.Create` and `Execution.Release` invoke **zero Adapter callbacks** (automatic `IN` channels open on the first `Step`), so call `Cancel(world)` before `Release` whenever close notifications or residual drains are needed. Concrete bindings must invalidate released handles rather than dereferencing destroyed objects.\n- **Non-Owning Borrowed Views and Stack-Frame Tokens**: scoped callback tokens (`OpenScope`, `InScope`, `OutScope`, `LocusSink`) and callback payload views (`inLocus`, `outLocus`, `params`) expire when their enclosing callback frame returns; copy any payload data that must outlive the callback. Calling a scoped action with an absent token returns `INVALID_ARGUMENT`, while calling with an expired token returns `INVALID_STATE`. Likewise, `InstanceInfo.graph` returns a borrowed child `Graph` view valid only while the parent `Graph` remains alive; retain independent ownership before storing it beyond the parent's lifetime."
  , ifaceSec2ObjectsHead     := "2.2 Object Taxonomy"
  , colObjName               := "Object"
  , colObjTier               := "Profile"
  , colObjOwner              := "Role, Ownership & Concurrency"
  , ifaceSec2FormalHead      := "2.3 Execution Lifecycle and Multi-Run Isolation"
  , ifaceSec2LifecycleIntro  := "```text\nExecution.Create (0 callbacks)\n          │\n          ▼\n    ┌──────────┐   natural drain (Stage 3: no keep-alive sources)   ┌──────────┐\n    │  ACTIVE  │ ─────────────────────────────────────────────────▶ │ FINISHED │\n    └────┬─────┘                                                    └──────────┘\n         │  Step(dTau, world) [repeats while ACTIVE; auto IN opens on Step 1]\n         │\n         │  Cancel(world) [1:1 close callbacks + cancelResidual drain]\n         ▼\n    ┌───────────┐\n    │ CANCELLED │   (Step / Cancel on FINISHED or CANCELLED -> INVALID_STATE)\n    └───────────┘\n```\n\nPassing `world` on each `Step` and `Cancel` call keeps `Adapter` stateless: one compiled `Adapter` can serve multiple worlds or concurrent executions at once, and host objects need not stay pinned in memory between steps."
  , ifaceSec3Heading         := "3. Authoring, Nested Composition, and JSON Interchange"
  , ifaceSec3Intro           := "OGMR supports three authoring workflows producing validated immutable assets (with executable graphs compiling to Core IR):\n\n- **Lexicons**: measures and concepts live in separate UTF-8 namespaces, conversions compile to canonical optimal routes under global no-arbitrage, and multi-source `Import` is atomic and diamond-idempotent.\n- **Unified `GraphBuilder` and `Graph`**: add direct nodes and channels without `Instance` boilerplate, or combine `AddInstance` + `GetInstanceNode` to nest reusable subgraphs to arbitrary depth. Non-empty 0-entry graphs build as reusable fragments, while `Execution.Create` requires `entryCount >= 1`. Cold-path provenance queries (`GetInstanceCount`/`GetInstanceAt`/`GetInstanceInfo`, `NodeInfo.(instanceId, sourceNodeId)`, `ChannelInfo.instanceId`) support editors and debuggers while remaining isolated from runtime callbacks.\n- **JSON Interchange**: `ogmr-lexicon/1.0.0` and unified recursive `ogmr-graph/1.0.0` provide atomic `LoadJson` replacement on builders and canonical `DumpJson` export (lossless for lexicons, and lossless on graphs with respect to flattened topology, authored weights, node definitions, and executable behavior, omitting optional metadata and instance DAG provenance)."
  , ifaceSec3JsonExHead      := "3.1 Example: Nested Graph JSON (`ogmr-graph/1.0.0`)"
  , ifaceSec3JsonExBody      := "Assuming a `Lexicon` with measures `mana` and `fire`, a conversion `mana -> fire`, and a 0-parameter concept `heat_wave` uniquely bound to `fire`, the payload below combines a direct local entry (`in_mana`), an inline reusable 0-entry subgraph (`sub.heat_sink`), a named child instance (`fire_branch`), symmetric local/instance endpoints in `channels`, and optional `lexicon` metadata:\n\n```json\n{\n  \"format\": \"ogmr-graph/1.0.0\",\n  \"lexicon\": \"demo.frostfire\",\n  \"subgraphs\": {\n    \"sub.heat_sink\": {\n      \"nodes\": [\n        { \"name\": \"heat\", \"concept\": \"heat_wave\" }\n      ]\n    }\n  },\n  \"nodes\": [\n    { \"name\": \"in_mana\", \"measure\": \"mana\" }\n  ],\n  \"instances\": [\n    { \"graph\": \"sub.heat_sink\", \"name\": \"fire_branch\" }\n  ],\n  \"channels\": [\n    {\n      \"from\": \"in_mana\",\n      \"to\": { \"instance\": \"fire_branch\", \"node\": \"heat\" },\n      \"weight\": 1.0,\n      \"bandwidth\": 10.0\n    }\n  ]\n}\n```\n\n`GraphBuilder.LoadJson` validates and stages this hierarchy atomically (retaining instance provenance for cold-path inspection). `Graph.DumpJson` exports the canonical flat form — lossless with respect to flattened topology, authored weights, node definitions, `entryCount`, and executable behavior, while omitting optional `lexicon`/`id` metadata, `subgraphs`, `instances`, and child instance DAG provenance."
  , ifaceSec3NormativeHead   := "3.2 Authoring, Composition, and Interchange Contracts"
  , ifaceSec4Heading         := "4. Status Codes, Callback Permissions, and Safety"
  , ifaceSec4Intro           := ""
  , ifaceSec4StatusHead      := "4.1 Status Codes"
  , ifaceSec4MatrixHead      := "4.2 Scoped Callback Permissions"
  , ifaceSec4FirewallHead    := "4.3 Input Clamping and Diagnostics"
  , ifaceSec4FirewallNote    := "See [runtime.md](runtime.md#input-clamping-and-diagnostics) (§4) for the authoritative input clamping rules and diagnostic triggers."
  , ifaceSec4FormalHead      := "4.4 Non-Reentrancy and Token Isolation"
  , ifaceSec4ReentrancyIntro := ""
  , ifaceSec5Heading         := "5. Abstract Interface Projection Requirements"
  , ifaceSec5Intro           := ""
  , ifaceSec5Outro           := s!"> **Concrete Binary ABI Projection**: See [c-api.md](c-api.md) for the concrete native binary ABI reference covering v{specVersionString} Core."
  , ifaceSec6VerifHeading    := "6. Formal Verification and Host TCB"
  , ifaceSec6VerifBody       := "Tier 2 interface invariants are proved in Lean 4, and host-runtime boundary obligations are tracked in the verification appendix.\n\n- [Tier 2 Host-Interface TCB Inventory → verification.md#tcb-tier2](verification.md#tcb-tier2)\n- [Tier 2 Table Backing → verification.md#backing-interface](verification.md#backing-interface)"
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
  , capiSec3Intro           := "C11 function and diagnostic-code projections of [interface.md](interface.md#42-scoped-callback-permissions) §4.2 and [runtime.md](runtime.md#input-clamping-and-diagnostics) §4. The eleven scoped callback operations listed below reject `NULL` or a live token from another `OgmrContext` with `OGMR_STATUS_INVALID_ARGUMENT`, and reject expired or wrong-scope tokens with `OGMR_STATUS_INVALID_STATE`."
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
  , tcbEvidenceSanitizer    := "Host Conformance & Sanitizer Gates (`native/tests/test_c_api_gtest.cpp`, `bindings/node/test/binding.test.ts`, `scripts/verify_release_gates.ps1`)"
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
  , verifBackingT2Note      := "[interface.md](interface.md#11-interface-profiles) §1.1 (Interface Profiles) is a conformance classification table; all five formally backed Tier 2 tables and projection rules appear below."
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
