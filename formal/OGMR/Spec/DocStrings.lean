import OGMR.Spec.Attr
import OGMR.Interface.InterfaceSpec

/-!
  # OGMR.Spec.DocStrings — Declarative Document Chrome & English Layout Strings

  Isolated leaf module (never imported by Tiers 0–3 or umbrella `OGMR`; imported only by
  `OGMR.Spec.I18nZh` and `SpecGen.lean`). Defines `SpecDocStrings`, total `SpecZone` section
  chrome mapping, and the English (`enStrings`) layout strings — keeping `SpecGen.lean` free
  of hardcoded English prose, diagrams, milestones, and policy paragraphs.
-/

namespace OGMR.Spec.DocStrings

open OGMR.Spec.Attr
open OGMR.Interface.Spec

structure SpecDocStrings where
  -- Shared
  tocHeading            : String
  fmtDetailsExample     : String → String → String
  fmtDetailsDef         : String → String → Nat → String
  fmtDetailsUnit        : String → Nat → String
  lblVerifiedProps      : String
  lblMainTheorem        : String
  lblFormalBacking      : String
  lblProvenBy           : String
  lblAuditedTcb         : String
  colFormalBacking      : String
  kindStructure         : String
  kindInductive         : String
  kindTheorem           : String
  kindDef               : String
  kindClass             : String
  verifHeading          : String
  verifColMetric        : String
  verifColValue         : String
  verifSpecUnits        : String
  verifTierBreakdown    : String
  verifTcbBreakdown     : String
  verifUserThms         : String
  verifAxioms           : String
  verifAxiomsNone       : String
  verifAbiCheck         : String
  fmtVerifAbiCheckVal   : Nat → Nat → Nat → Nat → String
  autoGenFooter         : String
  fmtFooterWithAxioms   : String → String
  colonSep              : String
  fmtSpecUnitsSummary   : Nat → Nat → Nat → Nat → String
  fmtTierBreakdown      : Nat → Nat → Nat → Nat → String
  fmtTcbBreakdown       : Nat → Nat → String
  fmtStructSubtitle     : String → Nat → Nat → Nat → String
  -- CompCert-style TCB inventory chrome
  tcbHeading            : String
  tcbZeroTier01Note     : String
  tcbColScope           : String
  tcbColObligation      : String
  tcbColGate            : String
  fmtTcbGateTag         : String → String
  fmtScopeOverflow      : String → Nat → String
  -- 1. spec/README.md
  readmeTitle           : String
  readmeSubtitle        : String
  readmeIntro           : String
  readmeMapHeading      : String
  readmeDiagram         : String
  readmeTiersHeading    : String
  colTier               : String
  colDocument           : String
  colAudience           : String
  colFreezePolicy       : String
  readmeVerHeading      : String
  readmeVerIntro        : String
  colVerTrack           : String
  colVerFormat          : String
  colVerRule            : String
  colVerCoupling        : String
  readmeVerMilestone    : String
  readmeNonCoreHeading  : String
  readmeNonCoreBody     : String
  -- 2. spec/theory.md (Tier 0)
  theoryTitle           : String
  theorySubtitle        : String
  theoryIntro           : String
  theoryScopeNote       : String
  theorySec1Heading     : String
  theorySec1Intro       : String
  theorySec2Heading     : String
  theorySec2Intro       : String
  theorySec3Heading     : String
  theorySec3Intro       : String
  theorySec4Heading     : String
  theorySec4Intro       : String
  theorySec5Heading     : String
  theorySec5Intro       : String
  -- 3. spec/runtime.md (Tier 1)
  runtimeTitle          : String
  runtimeSubtitle       : String
  runtimeIntro          : String
  runtimeSec1Heading    : String
  runtimeSec1Intro      : String
  runtimeDiagram        : String
  runtimeCorrHeading    : String
  colContPrim           : String
  colRuntimeReal        : String
  colExactDev           : String
  runtimeSec2Heading    : String
  runtimeSec2Intro      : String
  runtimeSec3Heading    : String
  runtimeSec3Intro      : String
  runtimeRolesHeading   : String
  colChannelRole        : String
  colLifecycleSem       : String
  colAdapterAuth        : String
  runtimeSec4Heading    : String
  runtimeSec4Intro      : String
  runtimeSec5Heading    : String
  runtimeSec5Intro      : String
  runtimeScenariosNote  : String
  runtimePatternsHead   : String
  colPatternName        : String
  colCoreMech           : String
  colVerifiedOut        : String
  colIllustratesThms    : String
  -- 4. spec/interface.md (Tier 2)
  ifaceTitle            : String
  ifaceSubtitle         : String
  ifaceIntro            : String
  ifaceSec1Heading      : String
  ifaceSec1Intro        : String
  colProfileClass       : String
  colProfileScope       : String
  colProfileStatus      : String
  ifaceSec2Heading      : String
  ifaceSec2ObjectsHead  : String
  colObjName            : String
  colObjTier            : String
  colObjOwner           : String
  ifaceSec2FormalHead   : String
  ifaceSec3Heading      : String
  ifaceSec3Intro        : String
  ifaceSec4Heading      : String
  ifaceSec4Intro        : String
  ifaceSec4StatusHead   : String
  ifaceSec4MatrixHead   : String
  ifaceSec4FirewallHead : String
  ifaceSec4FormalHead   : String
  ifaceSec5Heading      : String
  ifaceSec5Intro        : String
  ifaceSec5Outro        : String
  ifaceSec6TcbHeading   : String
  -- 5. spec/c-api.md (Tier 3)
  capiTitle             : String
  capiSubtitle          : String
  fmtCapiIntro          : Nat → Nat → Nat → Nat → Nat → String
  capiVerifFunctions    : String
  capiVerifHandles      : String
  capiVerifEnums        : String
  capiVerifStructs      : String
  capiSec1Heading       : String
  capiSec1GeneralHead   : String
  capiSec1AllocHead     : String
  capiSec2Heading       : String
  fmtCapiSec2HandlesHead  : Nat → String
  fmtCapiSec2ValueIdsHead : Nat → String
  capiSec3Heading       : String
  capiSec3Intro         : String
  capiSec3MatrixHead    : String
  capiSec3FirewallHead  : String
  fmtCapiSec4Heading    : Nat → String
  capiSec4Intro         : String
  fmtCapiSec5Heading    : Nat → String
  fmtCapiSec5Intro      : Nat → String
  capiSec5SummaryHead   : String
  capiSec5DetailHead    : String
  fmtCapiSec6Heading    : Nat → String
  fmtCapiSec6Intro      : Nat → String
  capiSec7Heading       : String
  capiSec7Intro         : String
  capiSec8TcbHeading    : String
  -- Table column headers & labels
  colHandle             : String
  colCategory           : String
  colRole               : String
  colType               : String
  colUnderlying         : String
  colAction             : String
  colFunction           : String
  colInCh               : String
  colOutConcept         : String
  colOutNone            : String
  colOutOfScope         : String
  colSource             : String
  colInvalidInput       : String
  colCoreAction         : String
  colDiagEvent          : String
  colDiagCode           : String
  colEnumerator         : String
  colValue              : String
  colSemantics          : String
  colStruct             : String
  colSize64             : String
  colAlign64            : String
  colPadding            : String
  colPurpose            : String
  colOffset             : String
  colField              : String
  colCType              : String
  colBytes              : String
  colDescription        : String
  lblPreconditions      : String
  lblStatusMatrix       : String
  colStatus             : String
  colCondition          : String
  lblNoStatusReturn     : String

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
  { tocHeading           := "Table of Contents"
  , fmtDetailsExample    := fun kLbl nm => s!"Illustrative Lean 4 Proof ({kLbl} <code>{nm}</code>)"
  , fmtDetailsDef        := fun kLbl nm nProps =>
      let noun := if nProps == 1 then "theorem" else "theorems"
      s!"Formal Lean 4 Specification ({kLbl} <code>{nm}</code> + {nProps} proved property {noun})"
  , fmtDetailsUnit       := fun nm nExtra =>
      if nExtra == 0 then s!"Formal Lean 4 Proof (theorem <code>{nm}</code>)"
      else
        let noun := if nExtra == 1 then "theorem" else "theorems"
        s!"Formal Lean 4 Proof (main theorem <code>{nm}</code> + {nExtra} attached property {noun})"
  , lblVerifiedProps     := "**Verified Properties (Lean 4 Theorems)**"
  , lblMainTheorem       := "Primary Theorem"
  , lblFormalBacking     := "**Formal Backing / TCB**"
  , lblProvenBy          := "Proven"
  , lblAuditedTcb        := "Audited TCB"
  , colFormalBacking     := "Formal Theorem / Gate Backing"
  , kindStructure        := "structure"
  , kindInductive        := "inductive"
  , kindTheorem          := "theorem"
  , kindDef              := "def"
  , kindClass            := "class"
  , verifHeading         := "Formal Verification Summary"
  , verifColMetric       := "Verification Dimension"
  , verifColValue        := "Kernel-Reflected Result"
  , verifSpecUnits       := "Normative Units & Proofs (`Def` / `Unit` / `Prop` / `Example`)"
  , verifTierBreakdown   := "Tier Breakdown (Theory / Runtime / Interface / Examples)"
  , verifTcbBreakdown    := "CompCert-Style Audited TCB Boundary (Tier 0-1 / Tier 2 / Tier 3)"
  , verifUserThms        := "Source-Ranged Theorems, Excluding Projections and Generated Names (Public / Total)"
  , verifAxioms          := "Foundational Axioms Used"
  , verifAxiomsNone      := "Pure logical kernel (no extra axioms)"
  , verifAbiCheck        := "C11 Binary ABI Conformance"
  , fmtVerifAbiCheckVal  := fun nEnums nStructs nFns nCbs =>
      s!"`_Static_assert` checks macro values, the values and widths of {nEnums} enum types, and {nStructs} struct layouts on 64-bit targets. Under strict compiler diagnostics, typed function-pointer checks verify {nFns} exported signatures (`CheckFn_`) and {nCbs} callback signatures (`CheckCb_`)."
  , autoGenFooter        := s!"Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v{formalVersionString}`)."
  , fmtFooterWithAxioms  := fun ax => s!"Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v{formalVersionString}`). (Foundational Axioms Used: {ax}.)"
  , colonSep             := ": "
  , fmtSpecUnitsSummary  := fun nDef nUnit nProp nEx => s!"`{nDef}` defs + `{nUnit}` theorem units + `{nProp}` property theorems (+ `{nEx}` non-normative examples)"
  , fmtTierBreakdown     := fun t r i ex => s!"`{t}` / `{r}` / `{i}` / `{ex}`"
  , fmtTcbBreakdown      := fun t2 t3 => s!"Tier 0-1: `0` (strictly zero TCB) / Tier 2: `{t2}` host boundary obligations / Tier 3: `{t3}` ABI & host boundary obligations"
  , fmtStructSubtitle    := fun doc sz al pad => s!"{doc} (64-bit binary layout: `sizeof = {sz}`, `alignof = {al}`, Padding = `{pad}`.)"
  , tcbHeading           := "Audited Trusted Computing Base (CompCert-Style TCB Inventory)"
  , tcbZeroTier01Note    := "> **Strict Zero-TCB Invariant in Tiers 0 & 1**: Tiers 0 and 1 contain zero explicit TCB obligations. The kernel checks the formal propositions of `@[ogmr_prop]` theorems under their stated hypotheses. The audit verifies references, tier provenance and axiom dependencies. It does not prove that every sentence or table covers all runtime behavior. Only the language-agnostic host interface (Tier 2) and concrete binding ABI (Tier 3) introduce the explicitly audited host/ABI obligations listed below."
  , tcbColScope          := "Affected Object / API"
  , tcbColObligation     := "Host / ABI Boundary Obligation"
  , tcbColGate           := "Verification Gate"
  , fmtTcbGateTag        := fun g => s!"TCB ({g})"
  , fmtScopeOverflow     := fun head3 total => s!"{head3}, ... ({total} total)"
  -- 1. spec/README.md
  , readmeTitle          := s!"OGMR Specification Suite Overview (v{specVersionString})"
  , readmeSubtitle       := "> Open Graph Measure Runtime — 4-Tier Continuous-First Theory, Operational Runtime, Abstract Interface, and C11 ABI"
  , readmeIntro          := "OGMR separates its **pure continuous mathematical core**, **user-facing discrete operational runtime & world-adapter guide**, **language-agnostic abstract interface & extension rules**, and **concrete C11 binary ABI** into four strictly acyclic tiers (`Theory -> Runtime -> Interface -> Bindings`). Every document is generated directly from the compiled Lean 4 `Definition + Properties` formalization by `ogmr_spec_gen`."
  , readmeMapHeading     := "Four-Tier Architecture and Stability Boundaries"
  , readmeDiagram        := "```text\n┌── Tier 0: theory.md ────────────────────────────────── [Frozen at 1.0 · 0 TCB]\n│   Pure Continuous Core Theory & Discretization Bridge\n└─────────────────────────┬─────────────────────────────────────────────────────\n                          │  continuous -> discrete bridge\n                          ▼\n┌── Tier 1: runtime.md ───────────────────────────────── [Highly Stable · 0 TCB]\n│   Operational Runtime, Channel Roles & World-Adapter Guide\n└─────────────────────────┬─────────────────────────────────────────────────────\n                          │  language-agnostic interface contract\n                          ▼\n┌── Tier 2: interface.md ─────────────────────────────── [Core + Ext. · Audited TCB]\n│   Abstract Interface, Pattern/Composition & Extension Soundness\n└─────────────────────────┬─────────────────────────────────────────────────────\n                          │  mechanical C11 ABI projection\n                          ▼\n┌── Tier 3: c-api.md ─────────────────────────────────── [Binding ABI · Audited TCB]\n│   C11 Surface API (ogmr.h) & Verified 64-Bit Binary ABI\n└───────────────────────────────────────────────────────────────────────────────\n```"
  , readmeTiersHeading   := "Reading Guide by Role"
  , colTier              := "Stability Tier"
  , colDocument          := "Document"
  , colAudience          := "Target Audience"
  , colFreezePolicy      := "Scope & Evolution Policy"
  , readmeVerHeading     := "Versioning and Evolution Policy"
  , readmeVerIntro       := "OGMR anchors all four specification tiers to a single shared compatibility version (`MAJOR.MINOR`) while decoupling independent patch tracks for formal verification (`F`) and native implementation (`P`):"
  , colVerTrack          := "Release Track"
  , colVerFormat         := "Version Format"
  , colVerRule           := "Increment Rules"
  , colVerCoupling       := "Cross-Layer Coupling"
  , readmeVerMilestone   := s!"> **1.0 Promotion Milestone**: `{specVersionString}` is the pre-1.0 formal specification and C11 ABI baseline (the native C++23 runtime and Gate 4 host conformance suite are implemented). Promotion to `1.0` (`Spec 1.0`, `formal 1.0.0`, `native 1.0.0`) occurs once real-world executable examples and final release freeze are complete, at which point Tier 0 (`theory.md`) freezes."
  , readmeNonCoreHeading := "Deferred Non-Core Extensions"
  , readmeNonCoreBody    := "- **JSON Data Interchange (Schemas / Vectors / `ogmr_json.h`)** and **Read-Only Lexicon/Graph Inspection Queries** are explicitly outside the formal Core. Both are deferred until the Core stabilizes and will then be formalized and generated through Lean with equal rigor.\n- Existing Draft 2020-12 JSON schemas (`spec/schemas/`) and 63 conformance vectors (`spec/vectors/`) remain structurally schema-validated (legacy TypeScript vector runners remain deferred until the JSON phase)."
  -- 2. spec/theory.md
  , theoryTitle          := s!"OGMR Pure Continuous Core Theory (v{specVersionString})"
  , theorySubtitle       := "> Tier 0 (Frozen at 1.0 · Pure Kernel-Proved) — Continuous Measure-Flow Algebra, Skorokhod Reflection, Continuous LIF, and Discretization Bridge"
  , theoryIntro          := "This Tier 0 document collects the formal continuous-time definitions and `@[ogmr_prop]` theorems below (Sections 1–4) together with the continuous-to-discrete bridge theorems in Section 5.\n\nFor surface graph validation, Core IR lowering, operational channel roles (`IN` / `OUT(concept)` / `OUT(NONE)`), and world-adapter design patterns, see [runtime.md](runtime.md)."
  , theoryScopeNote      := "> **Document Scope**: This Tier 0 document organizes the formal continuous lexicon, transport-conduit, continuous LIF, 3-exit boundary, and discretization-bridge items listed below. Surface flow graphs, operational channel taxonomy (`IN`, `OUT(concept)`, `OUT(NONE)`, `StreamKey`, `Stage 0..3`), and authoring conveniences (`Pattern`, `Composition`, `Import`) are specified in downstream tiers."
  , theorySec1Heading    := "1. Closed Measure Lexicon and Lyapunov Valuation Theory"
  , theorySec1Intro      := "This section presents the formal closed Lexicon definitions, no-arbitrage Lyapunov valuation theorems, and canonical all-pairs routing properties below."
  , theorySec2Heading    := "2. Continuous Conservative Transport Conduit (Skorokhod Reflection)"
  , theorySec2Intro      := "This section presents the formal Skorokhod reflection definitions, uniqueness, monotonicity, and closed-form transport conduit theorems below."
  , theorySec3Heading    := "3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics"
  , theorySec3Intro      := "This section presents the axiomatized continuous exponential semigroup `ExpSemigroup` together with the formal continuous LIF conservation, semigroup, steady-state ceiling, and threshold-splitting theorems below."
  , theorySec4Heading    := "4. Open-System 3-Exit Boundary Operator and Global Thermodynamic Law"
  , theorySec4Intro      := "This section presents the formal 3-exit boundary partition, sealed-buffer continuity law, and global open-system thermodynamic theorems below."
  , theorySec5Heading    := "5. Continuous-to-Discrete Exactness and Convergence Bridge"
  , theorySec5Intro      := "This section presents the formal continuous-to-discrete bridge theorems below, relating discrete tick simulation ($\\Delta\\tau \\ge 0$) to the continuous core."
  -- 3. spec/runtime.md
  , runtimeTitle         := s!"OGMR Operational Runtime and World-Adapter Guide (v{specVersionString})"
  , runtimeSubtitle      := "> Tier 1 (Highly Stable · Pure Kernel-Proved) — Discrete Execution Model, Channel Roles, Universal Runtime Proofs, and Illustrative Scenarios"
  , runtimeIntro         := "This guide is written for **world designers, adapter authors, and runtime users**. It explains how the continuous core of [theory.md](theory.md) operates on finite discrete ticks $\\Delta\\tau$, and describes operational conventions. Kernel-checked `@[ogmr_prop]` theorems establish the displayed propositions under their hypotheses. The prose explains the specification and the audit checks theorem references and dependencies. Runtime coverage is limited to the formal statements. Section 5 provides seven non-normative illustrative walkthroughs.\n\nFor the language-agnostic abstract interface and extension rules, see [interface.md](interface.md); for the concrete native binary ABI binding, see [c-api.md](c-api.md)."
  , runtimeSec1Heading   := "1. Operational Mental Model and Theory-to-Runtime Correspondence"
  , runtimeSec1Intro     := "This section summarizes how the continuous primitives of Tier 0 map onto discrete tick execution, channel roles, and the four-stage pipeline specified below."
  , runtimeDiagram       := "```text\n        ┌── Host World W\n        │\n        │  Stage 1: IN Supply (0 <= amt <= B_eff * dTau)\n        ▼\n  ┌ ··▶ ├── Core IR (.router / .lif / .worldOut)\n  ·     │\n  ·     ├── End of Stage 2 (coalesced per tick in Core) · OUT(NONE)\n  ·     │     └──▶ Unrefusable Dissipation Sink (heat, sparks, overflow, refund)\n  ·     │\n  ·     └── Stage 2: Causal Wave · OUT(concept)\n  ·           └──▶ World Actions / Reversible Modulations (open / step / match / close)\n  ·                 │\n  └·················┘  1-bit Wake (settled in Stage 0 of next tick, dTau = 0)\n```"
  , runtimeCorrHeading   := "1.1 Continuous Theory to Discrete Runtime Correspondence"
  , colContPrim          := "Tier 0 Continuous Primitive"
  , colRuntimeReal       := "Tier 1 Operational Realization"
  , colExactDev          := "Exactness vs Discretization Behavior"
  , runtimeSec2Heading   := "2. Surface Flow Graph Validation, Core IR Lowering, and Topological Bandwidth"
  , runtimeSec2Intro     := "This section presents the formal surface flow-graph definitions, validation predicates, 3-variant Core IR lowering, canonical entry ordering, and transitive topological bandwidth theorems below."
  , runtimeSec3Heading   := "3. Operational Channel Roles and World-Adapter Collaboration"
  , runtimeSec3Intro     := "This section summarizes the three operational boundary channel roles (`IN`, `OUT(concept)`, and terminal `OUT(NONE)`) and the formal world-adapter theorems below."
  , runtimeRolesHeading  := "3.1 Three Operational Boundary Channel Roles"
  , colChannelRole       := "Channel Role"
  , colLifecycleSem      := "Lifecycle & Responsibility"
  , colAdapterAuth       := "Adapter Authority"
  , runtimeSec4Heading   := "4. Deterministic Four-Stage Tick Pipeline and Ledger Lifecycle"
  , runtimeSec4Intro     := "This section specifies the open-system conservation ledger, the deterministic four-stage tick pipeline (`stepRunCore`), and kernel-proved lifecycle, causal-wave, termination, cancellation, and firewall theorems."
  , runtimeSec5Heading   := "5. Non-Normative Illustrative World-Modeling Walkthroughs"
  , runtimeSec5Intro     := "Seven machine-checked end-to-end walkthroughs illustrate idiomatic world modeling in OGMR — from multi-measure conversion and ballistic carriers to dormant escrow, reversible shields, and coincidence gates."
  , runtimeScenariosNote := "> **Non-Normative Illustrative Examples**: The seven scenarios in this section are strictly pedagogical walkthroughs and NEVER serve as sole backing for any normative requirement. Each concrete scenario outcome in Section 5.1 is proved directly by the corresponding `Examples.lean` theorems below, while the rightmost column cross-references related universal Tier 0–1 theorems from Sections 1–4 (audited by `SpecGen` for module provenance, tier cap, and axiom purity)."
  , runtimePatternsHead  := "5.1 Illustrative Walkthroughs and Related Universal Theorems"
  , colPatternName       := "Walkthrough"
  , colCoreMech          := "Graph & Channel Mechanism"
  , colVerifiedOut       := "Scenario Outcome (Proved in `Examples.lean`)"
  , colIllustratesThms   := "Related Universal Theorems Illustrated"
  -- 4. spec/interface.md
  , ifaceTitle           := s!"OGMR Abstract Interface and Extension Specification (v{specVersionString})"
  , ifaceSubtitle        := "> Tier 2 (Language-Agnostic Interface · Audited Host TCB) — Object Model, Authoring Abstractions, Callback Firewall, and Extension Rules"
  , ifaceIntro           := "This document specifies the **language-agnostic** OGMR interface contract guiding concrete host-language bindings and future convenience/extension APIs, paired with an explicit CompCert-style inventory of all host-boundary TCB obligations.\n\nFor the authoritative reference native binary ABI projection, see [c-api.md](c-api.md)."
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
  , ifaceSec3Intro       := "This section specifies kernel-verified lossless lowering contracts for multi-source lexicon authoring, modular pattern composition, and future convenience extensions."
  , ifaceSec4Heading     := "4. Abstract Statuses, Callback Firewall, and Numeric Sanitization"
  , ifaceSec4Intro       := "This section presents the abstract status outcomes, per-Run non-reentrancy guards, scoped callback permissions, unrefusable `OUT(NONE)` firewall, and numeric sanitization rules specified by the audited tables and formal theorems below."
  , ifaceSec4StatusHead  := "4.1 Language-Agnostic Status Outcomes"
  , ifaceSec4MatrixHead  := "4.2 Scoped Callback Action Permission Matrix"
  , ifaceSec4FirewallHead := "4.3 Numeric Sanitization and Diagnostic Event Firewall"
  , ifaceSec4FormalHead  := "4.4 Formal Non-Reentrancy and Firewall Theorems"
  , ifaceSec5Heading     := "5. Language Binding Projection Rules"
  , ifaceSec5Intro       := "The Lean-declared, theorem-backed projection rules for concrete host-language bindings are listed below:"
  , ifaceSec5Outro       := "> **Reference Binding & Deferred Non-Core Profiles**: See [c-api.md](c-api.md) for the authoritative reference native binary ABI projection. JSON interchange helpers and read-only Lexicon/Graph inspection queries remain deferred non-core profiles to be formalized in Lean once the Core stabilizes."
  , ifaceSec6TcbHeading  := "6. Audited Host-Interface TCB Boundary Inventory"
  -- 5. spec/c-api.md
  , capiTitle            := s!"OGMR C11 Surface API & Binary ABI Specification (v{specVersionString})"
  , capiSubtitle         := "> Tier 3 (C11 Binding Projection · Audited ABI/Host TCB) — Authoritative `native/include/ogmr/ogmr.h` Contract and Verified 64-Bit ABI"
  , fmtCapiIntro         := fun nHandles nVIds nEnums nStructs nFns =>
      s!"This document is the authoritative mechanical projection of [interface.md](interface.md) onto the C11 header [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h) (spec baseline `v{specVersionString}`), specifying all {nHandles} opaque handles, {nVIds} value IDs, C11 firewall mappings, {nEnums} fixed-width 4-byte enumerations, {nStructs} verified 64-bit standard-layout structs, and all {nFns} core exported functions.\n\nSee [theory.md](theory.md) for continuous mathematics, [runtime.md](runtime.md) for world-adapter semantics, and [interface.md](interface.md) for language-agnostic interface and isolation proofs."
  , capiVerifFunctions   := "Exported C11 Functions"
  , capiVerifHandles     := "Opaque Handles / Value IDs"
  , capiVerifEnums       := "Fixed-Width 4-Byte Enums (`*_FORCE32`)"
  , capiVerifStructs     := "Standard-Layout Structs (64-Bit Model Size/Align/Padding Proved; Field Offsets Checked via C11 _Static_assert)"
  , capiSec1Heading      := "1. Header Conventions, General ABI Contracts, and Custom Allocator"
  , capiSec1GeneralHead  := "1.1 General ABI Contracts"
  , capiSec1AllocHead    := "1.2 Custom Memory Allocator Contract (`OgmrAllocator`)"
  , capiSec2Heading      := "2. Opaque Handle and Value Identifier Mapping"
  , fmtCapiSec2HandlesHead  := fun n => s!"2.1 Opaque Pointer Handles ({n})"
  , fmtCapiSec2ValueIdsHead := fun n => s!"2.2 Value Identifier Types ({n})"
  , capiSec3Heading      := "3. C11 Scoped Callback Matrix and IEEE-754 Firewall Mapping"
  , capiSec3Intro        := "The tables below are mechanically projected from [interface.md](interface.md) §4 onto exact C11 function names and `OgmrDiagnosticCode` enumerators (see [interface.md](interface.md) §4.4 for the formal non-reentrancy and sink firewall theorems)."
  , capiSec3MatrixHead   := "3.1 C11 Scoped Callback Context Validity Matrix"
  , capiSec3FirewallHead := "3.2 C11 IEEE-754 Sanitization and Diagnostic Firewall"
  , fmtCapiSec4Heading   := fun n => s!"4. Authoritative Enumerations ({n} `*_FORCE32` 4-Byte Enums)"
  , capiSec4Intro        := "Every enumeration includes a `0x7FFFFFFF` sentinel enumerator forcing a fixed 4-byte (`sizeof == 4`) representation on standard 64-bit LP64/LLP64 C11/C++ targets (statically verified via `_Static_assert(sizeof(...) == 4)`)."
  , fmtCapiSec5Heading   := fun n => s!"5. Standard-Layout Structures and Verified 64-Bit Binary ABI ({n} Structs)"
  , fmtCapiSec5Intro     := fun n => s!"All {n} public structs use C11 standard layout with zero hidden dependencies (natural platform packing required). Every `sizeof`, `alignof`, and padding count is proved in the `OGMR.AbiSpec` 64-bit layout model, and `sizeof`, `alignof`, and per-field `offsetof` are cross-checked against `ogmr.h` via C11 `_Static_assert` on 64-bit LP64/LLP64 targets."
  , capiSec5SummaryHead  := "5.1 64-Bit Layout Summary"
  , capiSec5DetailHead   := "5.2 Per-Structure Field & Offset Reference"
  , fmtCapiSec6Heading   := fun n => s!"6. Complete Core Exported Function Reference ({n} Functions)"
  , fmtCapiSec6Intro     := fun n => s!"Exact C11 prototypes, parameter preconditions, behavioral contracts, `OgmrStatus` matrices, and formal/TCB backing for all {n} core exported functions in `ogmr.h` (read-only reflection/symbol queries and JSON helpers remain deferred non-core profiles)."
  , capiSec7Heading      := "7. Minimal Complete C11 Usage Sketch"
  , capiSec7Intro        := "A minimal self-contained C11 example demonstrating context creation, lexicon registration, two-node graph compilation, a single-pulse step loop, and ordered resource cleanup."
  , capiSec8TcbHeading   := "8. Audited C11 Binding TCB Boundary Inventory"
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

end OGMR.Spec.DocStrings
