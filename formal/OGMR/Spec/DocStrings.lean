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
  fmtProofPointerDef      : String → Nat → String → String
  fmtProofPointerUnit     : String → Nat → String → String
  fmtProofPointerExample  : String → String → String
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
  fmtFooterWithAxioms     : String → String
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
  fmtReadmeVerifSummary   : Nat → Nat → Nat → Nat → Nat → Nat → String → String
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
  runtimeSupplyDischargeNote : String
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
  runtimeSec5Heading      : String
  runtimeSec5Intro        : String
  runtimeScenariosNote    : String
  runtimePatternsHead     : String
  colPatternName          : String
  colCoreMech             : String
  colVerifiedOut          : String
  runtimeExamplesPtrLabel : String
  -- 4. spec/interface.md (Tier 2)
  ifaceTitle              : String
  ifaceSubtitle           : String
  ifaceIntro              : String
  ifaceSec1Heading        : String
  ifaceSec1Intro          : String
  colProfileClass         : String
  colProfileScope         : String
  colProfileStatus        : String
  ifaceSec2Heading        : String
  ifaceSec2ObjectsHead    : String
  colObjName              : String
  colObjTier              : String
  colObjOwner             : String
  ifaceSec2FormalHead     : String
  ifaceSec3Heading        : String
  ifaceSec3Intro          : String
  ifaceSec4Heading        : String
  ifaceSec4Intro          : String
  ifaceSec4StatusHead     : String
  ifaceSec4MatrixHead     : String
  ifaceSec4FirewallHead   : String
  ifaceSec4FormalHead     : String
  ifaceSec5Heading        : String
  ifaceSec5Intro          : String
  ifaceSec5Outro          : String
  ifaceSec6VerifHeading   : String
  fmtIfaceSec6VerifBody   : Nat → String
  -- 5. spec/c-api.md (Tier 3)
  capiTitle               : String
  capiSubtitle            : String
  fmtCapiIntro            : Nat → Nat → Nat → Nat → Nat → String
  capiSec1Heading         : String
  capiSec1GeneralHead     : String
  capiSec1StatusHead      : String
  capiSec1StatusBody      : String
  capiSec1AllocHead       : String
  capiSec2Heading         : String
  fmtCapiSec2HandlesHead  : Nat → String
  fmtCapiSec2ValueIdsHead : Nat → String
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
  fmtCapiSec8VerifBody    : Nat → Nat → Nat → Nat → Nat → String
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
  tcbColScope             : String
  tcbColObligation        : String
  tcbColGate              : String
  fmtTcbGateTag           : String → String
  fmtScopeOverflow        : String → Nat → String
  verifProofsHeading      : String
  verifProofsIntro        : String
  verifTier0Head          : String
  verifTier1Head          : String
  verifTier2Head          : String
  verifExamplesHead       : String
  verifPrimaryDecl        : String
  verifBackingHeading     : String
  fmtVerifBackingIntro    : Nat → String
  verifBackingT1Head      : String
  verifBackingExHead      : String
  verifBackingT2Head      : String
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
  lblNoStatusReturn       : String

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
  , fmtProofPointerDef      := fun declNm nProps anchor =>
      let noun := if nProps == 1 then "property" else "properties"
      s!"> **Formal Proof**: [`{declNm}` + {nProps} {noun} → verification.md#{anchor}](verification.md#{anchor})"
  , fmtProofPointerUnit     := fun declNm nProps anchor =>
      if nProps == 0 then
        s!"> **Formal Proof**: [`{declNm}` → verification.md#{anchor}](verification.md#{anchor})"
      else
        let noun := if nProps == 1 then "property" else "properties"
        s!"> **Formal Proof**: [`{declNm}` + {nProps} {noun} → verification.md#{anchor}](verification.md#{anchor})"
  , fmtProofPointerExample  := fun declNm anchor =>
      s!"> **Verified Example Proof**: [`{declNm}` → verification.md#{anchor}](verification.md#{anchor})"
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
  , colAuditedGates         := "Audited Verification"
  , colSpecItem             := "Specification Item"
  , colProperty             := "Property"
  , colLeanTheorem          := "Lean 4 Theorem"
  , kindStructure           := "structure"
  , kindInductive           := "inductive"
  , kindTheorem             := "theorem"
  , kindDef                 := "def"
  , kindClass               := "class"
  , autoGenFooter           := s!"Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v{formalVersionString}`)."
  , fmtFooterWithAxioms     := fun ax => s!"Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v{formalVersionString}`; axioms: {ax})."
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
  , readmeVerMilestone      := s!"> **v1.0.0 Baseline**: `Spec {specVersionString}` (`formal {formalVersionString}`, `native 1.0.0`) freezes Tier 0 ([theory.md](theory.md)) and includes read-only inspection queries, `LoadJson`/`DumpJson` interchange, Draft 2020-12 schemas, and 69 conformance vectors."
  , readmeNonCoreHeading    := "Core Scope and Extensions"
  , readmeNonCoreBody       := "- **v1.0.0 Core**: continuous theory, discrete runtime, abstract interface, C11 ABI (`ogmr.h`), read-only queries, and JSON interchange (`LoadJson` / `DumpJson`, with `spec/schemas/` and `spec/vectors/`).\n- **Outside Core**: engine plugins, language bindings, visualizers, and authoring tools. Any new graph-lowering convenience added to Core must first prove `extension_lowering_soundness`."
  , readmeVerifCalloutHead  := "Formal Verification"
  , fmtReadmeVerifSummary   := fun nDef nUnit nProp totalThms t2 t3 ax =>
      s!"All normative documents and `native/include/ogmr/ogmr.h` are generated from the Lean 4 formalization (`{nDef}` definitions, `{nUnit}` theorem units, `{nProp}` property theorems; `{totalThms}` verified user theorems; axioms: {ax}). Tiers 0–1 have zero explicit TCB obligations; Tiers 2–3 record `{t2}` host-interface and `{t3}` C11 ABI boundary obligations.\n\nSee [verification.md](verification.md) for the proof index, theorem signatures, and TCB inventory."
  -- 2. spec/theory.md
  , theoryTitle             := s!"OGMR Continuous Core Theory (v{specVersionString})"
  , theorySubtitle          := "> Tier 0 — Continuous Measure-Flow Algebra, Skorokhod Reflection, Continuous LIF, and Discretization Bounds"
  , theoryIntro             := "This document defines the continuous-time mathematical model of OGMR: closed measure lexicons with global no-arbitrage, conservative Skorokhod transport conduits, continuous leaky integrate-and-fire (LIF) accumulators, the open-system control-volume boundary operator, and discretization error bounds.\n\nSee [runtime.md](runtime.md) for flow graphs, discrete stepping, and channel semantics, and [verification.md](verification.md) for Lean 4 theorem signatures."
  , theoryScopeNote         := "> **Scope**: Tier 0 covers continuous laws and discretization bridges only. Flow graphs, boundary channel roles (`IN` / `OUT(concept)` / `OUT(NONE)`), and authoring abstractions (`Pattern`, `GraphBuilder`, JSON) are specified in Tiers 1–2."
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
  , runtimeGlossary         := "- **Flow Graph**: A directed multigraph of typed nodes (stateless routers, thresholded LIF accumulators, and world-action nodes) joined by weighted, capacity-bounded internal edges.\n- **Boundary Channels (`IN`, `OUT(concept)`, `OUT(NONE)`)**: The interface between the runtime and the host world: external supply inputs (`IN`), control-volume action channels (`OUT(concept)`), and unrefusable dissipation sinks (`OUT(NONE)`).\n- **Locus Isolation (`inLocus ⊥ outLocus`)**: Every boundary channel separates read-only upstream arrival context (`inLocus`) from persistent world-owned context (`outLocus`).\n- **Four-Stage Step (`Δτ ≥ 0`, Stages 0–3)**: **Stage 0** opens automatic `IN` channels on the first step; **Stage 1** collects `IN` supplies and propagates zero-latency cascades; **Stage 2** advances finite-bandwidth pipes and `OUT(concept)` control volumes in causal wave order, then flushes coalesced `OUT(NONE)` sinks; **Stage 3** checks keep-alive conditions and flushes unreachable dead state."
  , runtimeDiagram          := "```text\n                 ┌───────────────────────────── Host World W (x_in ⊥ x_out) ──────────────────────────────┐\n                 │                                                                                        │\n  Stage 1: IN    │ inChannelOpen (opt, B_eff) -> inChannelStep (supply in [0, budget]) -> inChannelClose  │\n                 ▼                                                                                        │\n       ┌─── Core IR Graph (.router / .lif / .worldOut; FlowKind: CONTINUOUS | PULSE)                      │\n       │         │                                                                                        │\n       │         ├── Stage 2: OUT(concept) Control Volume                                                 │\n       │         │     outChannelOpen(flowKind) -> outChannelPulse (PULSE, B_eff=+∞, no dTau)             │\n       │         │                              or outChannelStream (CONTINUOUS or finite B_eff)          │\n       │         │     -> outChannelClose (1:1 on drain/cancel; close unseals to MATCH/REST)              │\n       │         │                                                                                        │\n       │         └── End of Stage 2: OUT(NONE) Dissipation Sink (no outChannelOpen/outChannelClose)       │\n       │               read-only outChannelPulse (discrete) / outChannelStream (coalesced cont.)          │\n       │                                                                                                  │\n       └───────────────────────── FLOW / MATCH / REST feedback & outLocus propagation ────────────────────┘\n```"
  , runtimeRolesHeading     := "1.1 Boundary Channel Roles"
  , runtimeSupplyDischargeNote := "> **`supply`, `B_eff`, and `consumed`**: Every `IN` entry is a `CONTINUOUS` source; optional `inChannelOpen` sets its effective bandwidth $B_{\\text{eff}} \\in [0, +\\infty]$ (default $+\\infty$), and `inChannelStep` accepts `supply` clamped to `[0, budget]` (`0` at $\\Delta\\tau = 0$, else $B_{\\text{eff}}\\Delta\\tau$). On `OUT(concept)`, `outChannelOpen` receives graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) and sets $B_{\\text{eff}}$ (default $+\\infty$; explicit $0$ holds buffer $Q$ sealed). Core slices $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}}\\Delta\\tau - \\text{dischargedThisTick}))$ (or $Q$ for $B_{\\text{eff}} = +\\infty$), pre-splits `FLOW`, passes `budget = (1 - W_flow) * dq` to `outChannelPulse` (instantaneous `PULSE` with $B_{\\text{eff}} = +\\infty$, no $\\Delta\\tau$) or `outChannelStream`, and distributes `budget - consumed` (plus unsealed $q_{\\text{after}}$ on close) across `MATCH` and `REST`."
  , colChannelRole          := "Channel Role"
  , colLifecycleSem         := "Lifecycle & Behavior"
  , colAdapterAuth          := "Adapter Authority"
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
  , runtimeSec5Heading      := "5. World-Modeling Walkthroughs (Non-Normative)"
  , runtimeSec5Intro        := ""
  , runtimeScenariosNote    := "> **Non-Normative Examples**: The seven scenarios below illustrate modeling patterns built on Sections 1–4 and are not normative requirements."
  , runtimePatternsHead     := "5.1 Scenario Summary"
  , colPatternName          := "Scenario"
  , colCoreMech             := "Graph & Channel Mechanism"
  , colVerifiedOut          := "Verified Outcome"
  , runtimeExamplesPtrLabel := "Related Universal Theorems & Example Proofs"
  -- 4. spec/interface.md
  , ifaceTitle              := s!"OGMR Abstract Interface Specification (v{specVersionString})"
  , ifaceSubtitle           := "> Tier 2 — Object Model, Modular Authoring, JSON Interchange, and Callback Permissions"
  , ifaceIntro              := "This document defines the language-agnostic OGMR interface contract used by host-language bindings and authoring extensions.\n\nSee [runtime.md](runtime.md) for runtime semantics, [c-api.md](c-api.md) for the native binary ABI projection, and [verification.md](verification.md) for Lean 4 proofs and host TCB obligations."
  , ifaceSec1Heading        := "1. Interface Profiles"
  , ifaceSec1Intro          := ""
  , colProfileClass         := "Profile"
  , colProfileScope         := "Capabilities"
  , colProfileStatus        := "Stability & Verification"
  , ifaceSec2Heading        := "2. Object Model and Multi-Execution Isolation"
  , ifaceSec2ObjectsHead    := "2.1 Object Taxonomy"
  , colObjName              := "Object"
  , colObjTier              := "Profile"
  , colObjOwner             := "Role, Ownership & Concurrency"
  , ifaceSec2FormalHead     := "2.2 Multi-Execution Context and Isolation"
  , ifaceSec3Heading        := "3. Modular Authoring, JSON Interchange, and Extensions"
  , ifaceSec3Intro          := ""
  , ifaceSec4Heading        := "4. Status Codes, Callback Permissions, and Input Clamping"
  , ifaceSec4Intro          := ""
  , ifaceSec4StatusHead     := "4.1 Status Codes"
  , ifaceSec4MatrixHead     := "4.2 Scoped Callback Permissions"
  , ifaceSec4FirewallHead   := "4.3 Input Clamping and Diagnostics"
  , ifaceSec4FormalHead     := "4.4 Non-Reentrancy and Token Isolation"
  , ifaceSec5Heading        := "5. Language Binding Projection Rules"
  , ifaceSec5Intro          := "Host-language bindings projecting Tier 2 must satisfy four structural rules:"
  , ifaceSec5Outro          := "> **Native Binding**: See [c-api.md](c-api.md) for the native binary ABI projection covering v1.0.0 Core."
  , ifaceSec6VerifHeading   := "6. Formal Verification and Host TCB"
  , fmtIfaceSec6VerifBody   := fun t2 =>
      s!"Tier 2 interface invariants are proved in Lean 4; `{t2}` host-runtime boundary obligations (allocator failure, thread safety, callback stack frames, and JSON lexical/schema checks) are tracked as audited TCB.\n\n- [Tier 2 Host-Interface TCB Inventory → verification.md#tcb-tier2](verification.md#tcb-tier2)\n- [Tier 2 Table Backing → verification.md#backing-interface](verification.md#backing-interface)"
  -- 5. spec/c-api.md
  , capiTitle               := s!"OGMR C11 API and Binary ABI Reference (v{specVersionString})"
  , capiSubtitle            := "> Tier 3 — `native/include/ogmr/ogmr.h` Reference and 64-Bit Standard-Layout ABI"
  , fmtCapiIntro            := fun nHandles nVIds nEnums nStructs nFns =>
      s!"This document specifies [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (spec baseline `v{specVersionString}`): {nHandles} opaque handles, {nVIds} value IDs, {nEnums} 4-byte enums, {nStructs} 64-bit standard-layout structs, and {nFns} exported functions.\n\nSee [theory.md](theory.md) for continuous theory, [runtime.md](runtime.md) for runtime semantics, [interface.md](interface.md) for the abstract interface, and [verification.md](verification.md) for ABI proofs and TCB obligations."
  , capiSec1Heading         := "1. Header Conventions, General Contracts, and Custom Allocator"
  , capiSec1GeneralHead     := "1.1 General ABI Contracts"
  , capiSec1StatusHead      := "1.2 Common Status Code Conventions"
  , capiSec1StatusBody      := "Unless noted otherwise in Section 6, `OgmrStatus`-returning functions share four common outcomes:\n\n- **`OGMR_STATUS_OK`**: operation succeeded and output pointers were populated.\n- **`OGMR_STATUS_INVALID_ARGUMENT`**: a required pointer is `NULL`, a span violates `count == 0 || ptr != NULL`, a scalar is `NaN` or out of range, an ID is sentinel `0`, or an asset belongs to another `OgmrContext`.\n- **`OGMR_STATUS_REENTRANT_CALL`**: re-entering a mutable builder from its own allocator callback, or calling `Step`/`Cancel` on an `OgmrExecution` currently inside an Adapter callback.\n- **`OGMR_STATUS_OUT_OF_MEMORY`**: the active `OgmrAllocator` returned `NULL`."
  , capiSec1AllocHead       := "1.3 Custom Memory Allocator (`OgmrAllocator`)"
  , capiSec2Heading         := "2. Opaque Handles and Value Identifiers"
  , fmtCapiSec2HandlesHead  := fun n => s!"2.1 Opaque Pointer Handles ({n})"
  , fmtCapiSec2ValueIdsHead := fun n => s!"2.2 Value Identifier Types ({n})"
  , capiSec3Heading         := "3. C11 Callback Permissions and Input Clamping"
  , capiSec3Intro           := "Projections of [interface.md](interface.md) §4 onto C11 functions and `OgmrDiagnosticCode` enumerators."
  , capiSec3MatrixHead      := "3.1 Scoped Callback Permissions"
  , capiSec3FirewallHead    := "3.2 IEEE-754 Input Clamping and Diagnostics"
  , fmtCapiSec4Heading      := fun n => s!"4. Enumerations ({n} `*_FORCE32` 4-Byte Enums)"
  , capiSec4Intro           := "Each enum includes a `0x7FFFFFFF` sentinel forcing a 4-byte (`sizeof == 4`) representation on 64-bit LP64/LLP64 C11/C++ targets."
  , fmtCapiSec5Heading      := fun n => s!"5. Standard-Layout Structs and 64-Bit ABI ({n} Structs)"
  , fmtCapiSec5Intro        := fun n => s!"All {n} public structs are C11 standard-layout types using natural platform alignment (do not include `ogmr.h` under `#pragma pack(1)`). Every 64-bit `sizeof`, `alignof`, padding count, and field `offsetof` is checked by Lean 4 and C11 `_Static_assert`."
  , capiSec5SummaryHead     := "5.1 64-Bit Layout Summary"
  , capiSec5DetailHead      := "5.2 Field Layouts"
  , fmtCapiSec6Heading      := fun n => s!"6. Exported C11 Functions ({n} Functions)"
  , fmtCapiSec6Intro        := fun n => s!"Prototypes, preconditions, behavior, and `OgmrStatus` outcomes for all {n} exported functions in `ogmr.h`, grouped by subsystem. Per-function Lean 4 theorem and TCB traceability is listed in [verification.md#backing-capi](verification.md#backing-capi)."
  , capiSec6JumpLabel       := "**Subsystems**"
  , capiSec7Heading         := "7. Minimal C11 Usage Example"
  , capiSec7Intro           := "Self-contained C11 example covering context creation, lexicon registration, two-node graph compilation, stateless adapter setup, a single-step execution loop, and cleanup."
  , capiSec8VerifHeading    := "8. Formal Verification and ABI TCB"
  , fmtCapiSec8VerifBody    := fun nFns nCbs nEnums nStructs t3 =>
      s!"All `{nFns}` exported C11 functions, {nCbs} callback signatures, {nEnums} enum widths, and {nStructs} struct layouts are checked by Lean 4 and C11 `_Static_assert`, with `{t3}` audited ABI and host boundary obligations.\n\n- [Tier 3 C11 ABI TCB Inventory → verification.md#tcb-tier3](verification.md#tcb-tier3)\n- [Per-Function Proof & TCB Matrix → verification.md#backing-capi](verification.md#backing-capi)"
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
  , tcbColScope             := "Object / API"
  , tcbColObligation        := "Host / ABI Boundary Obligation"
  , tcbColGate              := "Verification Method"
  , fmtTcbGateTag           := fun g => s!"TCB ({g})"
  , fmtScopeOverflow        := fun head3 total => s!"{head3}, ... ({total} total)"
  , verifProofsHeading      := "3. Proof Index (Lean 4 Declarations & Theorems)"
  , verifProofsIntro        := "Each `#proof-<unitKey>` anchor below corresponds to the proof links in [theory.md](theory.md), [runtime.md](runtime.md), and [interface.md](interface.md)."
  , verifTier0Head          := "3.1 Tier 0 — Continuous Core Theory (`theory.md`)"
  , verifTier1Head          := "3.2 Tier 1 — Runtime Semantics (`runtime.md`)"
  , verifTier2Head          := "3.3 Tier 2 — Abstract Interface (`interface.md`)"
  , verifExamplesHead       := "3.4 Tier 1 Walkthrough Proofs (`runtime.md` §5)"
  , verifPrimaryDecl        := "**Primary Lean 4 Declaration**"
  , verifBackingHeading     := "4. Table & C11 API Backing Matrix"
  , fmtVerifBackingIntro    := fun nFns => s!"Theorem and TCB traceability for every structured table and all {nFns} exported C11 functions."
  , verifBackingT1Head      := "4.1 Tier 1 Runtime Tables (Zero TCB)"
  , verifBackingExHead      := "4.2 Walkthrough Cross-References"
  , verifBackingT2Head      := "4.3 Tier 2 Interface Tables & Projection Rules"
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
  , lblNoStatusReturn       := "**Return**: Non-`OgmrStatus` function (see prototype and description above)."
  }

end OGMR.Spec.DocStrings
