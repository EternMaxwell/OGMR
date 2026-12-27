import OGMR.Spec.Attr
import OGMR.Runtime.Adapter

/-!
  # OGMR.Interface.InterfaceSpec — Attribute-Reflected Language-Agnostic Architectural & Interface Specs (v1.0.0)

  Single source of truth for structured specification items and tables across `spec/README.md`,
  `spec/runtime.md`, and `spec/interface.md` (zero C11 ABI details, zero `uint32_t`/`sizeof`/`*_FORCE32`
  leakage). Every entry is registered via Lean attribute reflection:
  - Open/extensible items (`stabilityTier`, `versioningTrack`, `theoryToRuntime`,
    `operationalChannelRole`, `worldPatternCard`, `interfaceProfile`, `abstractObject`,
    `bindingProjectionRule`) are declared as individual `@[ogmr_spec_item <slot> <order>]` defs —
    zero monolithic hand-aggregated lists.
  - Closed-inductive bijective tables (`abstractStatuses` over `ApiStatus`, `abstractScopedMatrix`
    over `ScopedAction`, `abstractSanitizationFirewall` over `DiagnosticCode`) are registered via
    `@[ogmr_spec_list <slot> 10]` with kernel-checked totality/bijection theorems and mechanically
    projected into Tier 3 `OGMR.Bindings.AbiSpec`.
  - Tier 1 (`theoryToRuntime`, `operationalChannelRole`): **STRICTLY `.proven` Lean theorems** (ZERO TCB!).
  - Tier 2 (`abstractObject`, `abstractStatus`, `abstractScopedAction`, `abstractFirewall`,
    `bindingProjectionRule`): `.proven` Lean theorems + CompCert-style audited `.tcb` obligations.
-/

namespace OGMR.Interface.Spec

open OGMR.Spec.Attr

/-- Shared protocol & specification baseline (`MAJOR.MINOR`), locked across Tiers 0–3 and Gate 3A. -/
def specVersionMajor : Nat := 1
def specVersionMinor : Nat := 0
/-- Independent formal verification suite patch revision (`MAJOR.MINOR.F`), decoupled from native `OGMR_VERSION_PATCH`. -/
def formalRev : Nat := 0
def specVersionString : String := s!"{specVersionMajor}.{specVersionMinor}"
def formalVersionString : String := s!"{specVersionMajor}.{specVersionMinor}.{formalRev}"

/-! ## 1. Structured Spec Record Types & Exhaustive `ScopedAction` Inductive -/

structure StabilityTierRow where
  key       : String
  tierLabel : String
  document  : String
  scope     : String
  stability : String
  deriving Repr

structure VersioningTrackRow where
  key           : String
  track         : String
  format        : String
  incrementRule : String
  crossLayer    : String
  deriving Repr

structure TheoryRuntimeRow where
  key                 : String
  continuousPrimitive : String
  runtimeRealization  : String
  exactnessAndDev     : String
  backing             : List BackingRef  -- Audited by SpecGen: ZERO `.tcb` allowed!
  deriving Repr

structure ChannelRoleRow where
  key                   : String
  channelRole           : String
  lifecycleAndSemantics : String
  adapterAuthority      : String
  backing               : List BackingRef  -- Audited by SpecGen: ZERO `.tcb` allowed!
  deriving Repr

structure InterfaceProfileRow where
  key            : String
  profileClass   : String
  scope          : String
  statusAndRules : String
  deriving Repr

structure AbstractObjectRow where
  key                     : String
  objectName              : String
  profileTier             : String
  ownershipAndConcurrency : String
  backing                 : List BackingRef
  deriving Repr

structure AbstractStatusRow where
  key        : String
  apiStatus  : OGMR.ApiStatus
  statusName : String
  semantics  : String
  backing    : List BackingRef
  deriving Repr

/-- Exhaustive language-agnostic scoped callback actions (4 scoped handles, 11 actions). -/
inductive ScopedAction where
  | openSetBandwidth
  | openSetOutLocus
  | openClose
  | inSupply
  | inSetOutLocus
  | inClose
  | outConsume
  | outAddMatch
  | outSetOutLocus
  | outClose
  | locusWrite
  deriving DecidableEq, Repr, Inhabited

def ScopedAction.key : ScopedAction → String
  | .openSetBandwidth => "openSetBandwidth"
  | .openSetOutLocus  => "openSetOutLocus"
  | .openClose        => "openClose"
  | .inSupply         => "inSupply"
  | .inSetOutLocus    => "inSetOutLocus"
  | .inClose          => "inClose"
  | .outConsume       => "outConsume"
  | .outAddMatch      => "outAddMatch"
  | .outSetOutLocus   => "outSetOutLocus"
  | .outClose         => "outClose"
  | .locusWrite       => "locusWrite"

structure ScopedMatrixRow where
  key          : String
  scopedAction : ScopedAction
  action       : String
  inCh         : String
  outConcept   : String
  outNone      : String
  outOfScope   : String
  backing      : List BackingRef
  deriving Repr

structure FirewallRow where
  key          : String
  source       : String
  invalidInput : String
  coreAction   : String
  diagCode     : OGMR.DiagnosticCode
  diagEvent    : String
  backing      : List BackingRef
  deriving Repr

structure BindingProjectionRule where
  key     : String
  title   : String
  doc     : String
  backing : List BackingRef
  deriving Repr

structure WorldPatternCard where
  key             : String
  patternName     : String
  coreMechanism   : String
  verifiedOutcome : String
  illustrates     : List Lean.Name  -- Universal Tier 0–1 theorems illustrated by this non-normative scenario
  deriving Repr

instance : SpecRecord StabilityTierRow where
  recordKey r := r.key
  enTexts r   := [r.tierLabel, r.document, r.scope, r.stability]

instance : SpecRecord VersioningTrackRow where
  recordKey r := r.key
  enTexts r   := [r.track, r.format, r.incrementRule, r.crossLayer]

instance : SpecRecord TheoryRuntimeRow where
  recordKey r   := r.key
  enTexts r     := [r.continuousPrimitive, r.runtimeRealization, r.exactnessAndDev]
  backingRefs r := r.backing

instance : SpecRecord ChannelRoleRow where
  recordKey r   := r.key
  enTexts r     := [r.channelRole, r.lifecycleAndSemantics, r.adapterAuthority]
  backingRefs r := r.backing

instance : SpecRecord InterfaceProfileRow where
  recordKey r := r.key
  enTexts r   := [r.profileClass, r.scope, r.statusAndRules]

instance : SpecRecord AbstractObjectRow where
  recordKey r   := r.key
  enTexts r     := [r.objectName, r.profileTier, r.ownershipAndConcurrency]
  backingRefs r := r.backing
  scopeName r   := r.objectName

instance : SpecRecord AbstractStatusRow where
  recordKey r   := r.key
  enTexts r     := [r.statusName, r.semantics]
  backingRefs r := r.backing
  scopeName r   := r.statusName

instance : SpecRecord ScopedMatrixRow where
  recordKey r   := r.key
  enTexts r     := [r.action, r.inCh, r.outConcept, r.outNone, r.outOfScope]
  backingRefs r := r.backing
  scopeName r   := r.action

instance : SpecRecord FirewallRow where
  recordKey r   := r.key
  enTexts r     := [r.source, r.invalidInput, r.coreAction, r.diagEvent]
  backingRefs r := r.backing
  scopeName r   := r.diagEvent

instance : SpecRecord BindingProjectionRule where
  recordKey r   := r.key
  enTexts r     := [r.title, r.doc]
  backingRefs r := r.backing

instance : SpecRecord WorldPatternCard where
  recordKey r   := r.key
  enTexts r     := [r.patternName, r.coreMechanism, r.verifiedOutcome]
  backingRefs r := r.illustrates.map BackingRef.proven

/-! ## 2. README Architectural Stability Tiers & Versioning Tracks (Individual `@[ogmr_spec_item]`) -/

@[ogmr_spec_item stabilityTier 10]
def stabilityTier0 : StabilityTierRow :=
  { key := "tier0", tierLabel := "Tier 0", document := "`theory.md`",
    scope := "Continuous measure-flow algebra, Skorokhod reflection, continuous LIF, and discretization bounds.",
    stability := "Frozen at 1.0" }

@[ogmr_spec_item stabilityTier 20]
def stabilityTier1 : StabilityTierRow :=
  { key := "tier1", tierLabel := "Tier 1", document := "`runtime.md`",
    scope := "Surface flow graphs, Core IR, boundary channels, four-stage stepping, and walkthroughs.",
    stability := "Stable in 1.x" }

@[ogmr_spec_item stabilityTier 30]
def stabilityTier2 : StabilityTierRow :=
  { key := "tier2", tierLabel := "Tier 2", document := "`interface.md`",
    scope := "Language-agnostic API, modular authoring, JSON interchange, and callback permissions.",
    stability := "Stable in 1.x (extensible)" }

@[ogmr_spec_item stabilityTier 40]
def stabilityTier3 : StabilityTierRow :=
  { key := "tier3", tierLabel := "Tier 3", document := "`c-api.md`",
    scope := "C11 header (`ogmr.h`) and 64-bit standard-layout ABI.",
    stability := "ABI-stable in 1.x" }

@[ogmr_spec_item versioningTrack 10]
def versioningTrackSpecBaseline : VersioningTrackRow :=
  { key := "specBaseline",
    track := "Protocol & Spec Baseline (`spec/*.md`, `spec/schemas/`)",
    format := "`MAJOR.MINOR` (e.g. `1.0`, `1.1`, `2.0`)",
    incrementRule := "**`MAJOR`** increments on any breaking semantic or ABI change across Tiers 0–3. **`MINOR`** increments on backward-compatible Tier 1–3 additions or refinements while Tier 0 remains frozen.",
    crossLayer := "Synchronizes all four tiers and resets both patch counters (`F = 0`, `P = 0`)." }

@[ogmr_spec_item versioningTrack 20]
def versioningTrackFormalPatch : VersioningTrackRow :=
  { key := "formalPatch",
    track := "Formal Verification Suite (`formal/` & spec prose errata)",
    format := s!"`MAJOR.MINOR.F` (currently `{formalVersionString}`, tracked in `formal/lakefile.toml` and spec footers)",
    incrementRule := "Increments on stronger Lean 4 proofs, toolchain or `SpecGen` updates, and prose errata without semantic or ABI changes.",
    crossLayer := "Decoupled from `native/src/` and the `ogmr.h` ABI. Only generated header comments change when shared docstrings update." }

@[ogmr_spec_item versioningTrack 30]
def versioningTrackImplPatch : VersioningTrackRow :=
  { key := "implPatch",
    track := "Native Runtime & C11 Surface (`native/` & `ogmr.h`)",
    format := "`MAJOR.MINOR.P` (`OGMR_VERSION_MAJOR` / `MINOR` / `PATCH`, 12-bit `P`)",
    incrementRule := "Increments on bug fixes, performance improvements, compiler or allocator fixes, and header hygiene without semantic or ABI changes.",
    crossLayer := "Advances `OGMR_VERSION_PATCH` in `ogmr.h` independently. Leaves `formalRev`, Tiers 0–2 proofs, and `spec/*.md` unchanged." }

/-! ## 3. Tier 1 Continuous Theory → Discrete Runtime Correspondence & Channel Roles (ZERO TCB) -/

@[ogmr_spec_item theoryToRuntime 10]
def theoryRuntimeConduit : TheoryRuntimeRow :=
  { key := "conduit",
    continuousPrimitive := "Conservative Transport Conduit ($B \\in (0, +\\infty]$)",
    runtimeRealization := "Zero-latency edges ($B = +\\infty$) resolve synchronously during causal cascades (Stages 1–2). Finite-bandwidth pipes (`IntBuf`, $B < +\\infty$) advance in Stage 2.",
    exactnessAndDev := "Exact for constant inflow (`Refill-Then-Slice`), with $(I_{\\max} - I_{\\min})\\Delta\\tau$ deviation for varying inflow. Zero-latency cycles require strict contraction ($< 1$).",
    backing := [.proven `OGMR.Theory.bridge_skorokhod_refill_then_slice_exact, .proven `OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound, .proven `OGMR.validateGraph_zeroLatencyCycles_contractive, .proven `OGMR.engine_stepOneIntBuf_exact_law] }

@[ogmr_spec_item theoryToRuntime 20]
def theoryRuntimeBoundaryIn : TheoryRuntimeRow :=
  { key := "boundaryIn",
    continuousPrimitive := "Open-System Boundary Inflow Flux $J_{\\text{in}}(t)$",
    runtimeRealization := "Automatic `IN` channels derive from conceptless zero-in-degree nodes, open on Tick 1 in canonical topological order as continuous streams, and isolate `inLocus` from `outLocus` ($x_{\\text{in}} \\perp x_{\\text{out}}$).",
    exactnessAndDev := "Optional `inChannelOpen` sets $B_{\\text{eff}} \\in [0, +\\infty]$ (default $+\\infty$; $< 0$ clamps to $0$ with `BANDWIDTH_CLAMPED`) or closes immediately. `inChannelStep` submits supply clamped to `[0, budget]` (`0` at $\\Delta\\tau = 0$, else $B_{\\text{eff}}\\Delta\\tau$; `SUPPLIED_CLAMPED`) and closes via `InScope.Close` (`BY_WORLD`).",
    backing := [.proven `OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant, .proven `OGMR.engine_openAutoInStep_exact_trace, .proven `OGMR.engine_stepInChOne_exact_trace, .proven `OGMR.engine_stepInChannel_supply_clamped] }

@[ogmr_spec_item theoryToRuntime 30]
def theoryRuntimeBoundaryOut : TheoryRuntimeRow :=
  { key := "boundaryOut",
    continuousPrimitive := "Control-Volume 3-Exit Boundary Operator ($\\mu_{\\text{flow}}, c, \\mu_{\\text{match}}, \\mu_{\\text{rest}}$)",
    runtimeRealization := "`OUT(concept)` channels receive graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) in `outChannelOpen` and isolate `inLocus` from `outLocus`. Core slices $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}}\\Delta\\tau - \\text{dischargedThisTick}))$ (or $Q$ for $B_{\\text{eff}} = +\\infty$), pre-splits `FLOW`, and dispatches `outChannelPulse` (`PULSE` with $B_{\\text{eff}} = +\\infty$, no $\\Delta\\tau$) or `outChannelStream` (`CONTINUOUS` or finite $B_{\\text{eff}}$).",
    exactnessAndDev := "Conserves measure on every tick for any `consumed` in `[0, budget]` while enforcing aggregate per-tick discharge $\\le B_{\\text{eff}}\\Delta\\tau$; $B_{\\text{eff}} = 0$ holds $Q$ sealed while open. Immediate `outChannelOpen` rejection preserves the incoming `FlowKind` and routes directly through `REST`; closing via `outChannelStream` with unsealed positive remainder unseals $q_{\\text{after}}$ into `MATCH` + `REST` as a `PULSE`-origin distribution with an $O(\\Delta\\tau)$ closing bound.",
    backing := [.proven `OGMR.controlVolume_conservation, .proven `OGMR.Theory.bridge_collision_close_discretization_bound, .proven `OGMR.engine_controlVolume_hold_and_close_unseal_exact, .proven `OGMR.engine_stepRunCore_finite_bandwidth_compliance, .proven `OGMR.engine_out_locus_fiber_isolation] }

@[ogmr_spec_item theoryToRuntime 40]
def theoryRuntimeDissipation : TheoryRuntimeRow :=
  { key := "dissipation",
    continuousPrimitive := "Open-System Conservation Complement / Slack Flux $\\Phi_{\\text{diss}}(t)$",
    runtimeRealization := "Terminal `OUT(NONE)` dissipation sinks (`conceptId = none`) never invoke `outChannelOpen` or `outChannelClose`: discrete sinks report directly to `outChannelPulse` and continuous sinks coalesce per stream origin at the end of Stage 2 into at most one `outChannelStream` per tick.",
    exactnessAndDev := "Closes global conservation with `held = 0` on `FINISHED`. The Adapter receives read-only `(inLocus, outLocus)` with no writable callback context and cannot consume, refuse, add matches, mutate `outLocus`, or close.",
    backing := [.proven `OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick, .proven `OGMR.engine_flushPersistentUnhandled_firewall_and_trace, .proven `OGMR.engine_stepRunCore_finished_exact_conservation] }

@[ogmr_spec_item theoryToRuntime 50]
def theoryRuntimeLif : TheoryRuntimeRow :=
  { key := "lif",
    continuousPrimitive := "Continuous LIF Accumulator ($\\text{decay}(\\gamma t)$ & first-passage $\\tau_0$)",
    runtimeRealization := "Core `.lif` nodes use a pluggable `DecayModel` (exponential $e^{-\\gamma\\Delta\\tau}$ in floating-point runtimes; exact-rational Padé `[0/3]` reference model in Lean 4), with `FIXED` or `EXACT_SUBSTEP` crossing and scale-invariant `quantumEpsilon` dust flush.",
    exactnessAndDev := "Padé `[0/3]` gives positive monotone damping with 4th-order local error $\\le (\\gamma\\Delta\\tau)^4 / 24$. `EXACT_SUBSTEP` brackets crossings to $\\Delta\\tau / 2^{32}$ (exact for $\\gamma \\le 0$) and propagates $\\Delta\\tau_{\\text{rem}} = \\Delta\\tau - \\tau_0$.",
    backing := [.proven `OGMR.Theory.bridge_pade03_local_error_and_damping, .proven `OGMR.bisectLifCrossing_bounds_and_zero_leak_exact, .proven `OGMR.engine_lif_trickle_protection_exact, .proven `OGMR.engine_final_decay_dust, .proven `OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant] }

@[ogmr_spec_item theoryToRuntime 60]
def theoryRuntimeCausalWave : TheoryRuntimeRow :=
  { key := "causalWave",
    continuousPrimitive := "Simultaneous Continuous Multi-Stage Coupling",
    runtimeRealization := "Stage 2 schedules work in condensation-DAG causal wave order (`OutCh(u) < IntBuf(u→v) < OutCh(v)`). Finite pipes and open sealed control volumes step at most once per positive tick; drained contractive cycles iterate synchronously.",
    exactnessAndDev := "Preserves two-stage constant-inflow pipe semigroup invariance and deterministic cycle bounds under `maxActivationsPerStep`. Zero-duration steps ($\\Delta\\tau = 0$) preserve open continuous channels without draining finite pipes.",
    backing := [.proven `OGMR.MetaTheorems.stage2_causal_rank_strict_order, .proven `OGMR.MetaTheorems.two_stage_skorokhod_semigroup, .proven `OGMR.engine_diag_activationLimitHit_iff, .proven `OGMR.engine_dt_zero_preserves_channels] }

@[ogmr_spec_item operationalChannelRole 10]
def channelRoleIn : ChannelRoleRow :=
  { key := "roleIn",
    channelRole := "`IN` Supply Channel (`conceptId = none`, always `CONTINUOUS`)",
    lifecycleAndSemantics := "Auto-opens on Tick 1 in canonical topological order via optional `inChannelOpen` with read-only `topologyBandwidth` and arrival `inLocus`. Injects continuous external measure on `inChannelStep` until closed (`inChannelClose`).",
    adapterAuthority := "In `inChannelOpen`, sets optional `bandwidth` ($B_{\\text{eff}} \\in [0, +\\infty]$, default $+\\infty$), initial `outLocus`, or immediate `Close`. In `inChannelStep`, submits `supply` clamped to `[0, budget]` (`0` when $\\Delta\\tau = 0$, else $B_{\\text{eff}}\\Delta\\tau$), optional `outLocus`, and `Close` (`BY_WORLD`).",
    backing := [.proven `OGMR.engine_openAutoInStep_exact_trace, .proven `OGMR.engine_stepInChOne_exact_trace, .proven `OGMR.engine_stepInChannel_supply_clamped] }

@[ogmr_spec_item operationalChannelRole 20]
def channelRoleOutConcept : ChannelRoleRow :=
  { key := "roleOutConcept",
    channelRole := "`OUT(concept)` Control-Volume Channel (`conceptId = some c`)",
    lifecycleAndSemantics := "Opens via `outChannelOpen` with graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) and isolated `inLocus`/`outLocus`. `CONTINUOUS` streams reuse their channel via `StreamKey`; `PULSE` deliveries always open an independent channel. Natural termination and cancellation pair `outChannelOpen` 1:1 with `outChannelClose`, whereas releasing an active Execution discards remaining state without Adapter callbacks.",
    adapterAuthority := "In `outChannelOpen`, sets optional `bandwidth` ($B_{\\text{eff}} \\in [0, +\\infty]$, default $+\\infty$; $0$ = sealed hold), `outLocus`, or immediate `Close` (routing to `REST`). In `outChannelPulse` (instantaneous `PULSE` with $B_{\\text{eff}} = +\\infty$) or `outChannelStream`, submits `consumed` in `[0, budget]`, `matchList`, `outLocus`, and (in `outChannelStream`) `Close` (unsealing $q_{\\text{after}}$; no-op in `outChannelPulse`).",
    backing := [.proven `OGMR.engine_streamKey_reuse_and_matchSlot_isolation, .proven `OGMR.engine_controlVolume_hold_and_close_unseal_exact, .proven `OGMR.engine_out_locus_fiber_isolation, .proven `OGMR.engine_normalizeMatches_ratio_exact] }

@[ogmr_spec_item operationalChannelRole 30]
def channelRoleOutNone : ChannelRoleRow :=
  { key := "roleOutNone",
    channelRole := "Terminal `OUT(NONE)` Dissipation Sink (`conceptId = none`)",
    lifecycleAndSemantics := "Collects sub-Markovian deficit, conversion loss, LIF leakage, unconnected `MATCH`/`REST` spill, and dead-state flush. Never calls `outChannelOpen` or `outChannelClose`: discrete sinks dispatch directly to `outChannelPulse`, and continuous sinks coalesce to at most one `outChannelStream` per sink per tick.",
    adapterAuthority := "Read-only observation with no writable callback context (e.g. heat, sparks, overflow, refund). Cannot consume, add matches, set `outLocus`, or close.",
    backing := [.proven `OGMR.engine_unhandled_unrefusable_firewall, .proven `OGMR.engine_emitUnhandled_discrete_exact_trace, .proven `OGMR.engine_flushPersistentUnhandled_firewall_and_trace] }

/-! ## 4. Tier 1 Illustrative World-Modeling Pattern Cards (Individual `@[ogmr_spec_item]`) -/

@[ogmr_spec_item worldPatternCard 10]
def worldPatternCardSc1 : WorldPatternCard :=
  { key := "sc1", patternName := "Conversion Diamond & Throttled Sensor",
    coreMechanism := "Routes `fire → mana → ice` via canonical APSP with persistent `StreamKey`, finite pipe $B < I$, and open-time channel bandwidth pacing ($B_{\\text{eff}} = 4$).",
    verifiedOutcome := "Unthrottled `outChannelPulse` matches large-$B_{\\text{eff}}$ `outChannelStream` pacing, with substep invariance across $1\\times 1, 2\\times 0.5, 4\\times 0.25$, and $\\Delta\\tau = 0$.",
    illustrates := [`OGMR.compileApsp_canonical_optimal_and_invariant, `OGMR.theorem1_capacity_continuity_and_lipschitz, `OGMR.engine_dt_zero_preserves_channels] }

@[ogmr_spec_item worldPatternCard 20]
def worldPatternCardSc2 : WorldPatternCard :=
  { key := "sc2", patternName := "Ballistic Carrier, Pierce & Pulse/Stream Duality",
    coreMechanism := "Drives the same `ballistic` concept as a finite-rate `PULSE` fireball (`IN → LIF → ballistic`, $B_{\\text{eff}} = 10$) or a `CONTINUOUS` flamethrower (`IN → ballistic`, $B_{\\text{eff}} = +\\infty$) with `FLOW` aura, `MATCH` pierce, `REST` detonation/self-loop, and isolated `outLocus`.",
    verifiedOutcome := "Preserves exact $100$-unit conservation across bare flight, multi-target pierce, max-range expiry, partial threshold detonation, and same-concept pulse/continuous duality.",
    illustrates := [`OGMR.controlVolume_conservation, `OGMR.engine_out_locus_fiber_isolation, `OGMR.engine_streamKey_reuse_and_matchSlot_isolation] }

@[ogmr_spec_item worldPatternCard 30]
def worldPatternCardSc3 : WorldPatternCard :=
  { key := "sc3", patternName := "Sealed Control-Volume Escrow",
    coreMechanism := "Feeds a shared LIF pool ($\\Theta = 100$) into a control volume opened with explicit zero bandwidth ($B_{\\text{eff}} = 0$) to seal held measure until settlement or close.",
    verifiedOutcome := "Seals held funds with zero passive flux, supporting exact settlement (`100`), proportional refund `(60, 40)`, and underfunded dead-state flush (`60`).",
    illustrates := [`OGMR.controlVolume_hold_sealing, `OGMR.engine_controlVolume_hold_and_close_unseal_exact, `OGMR.engine_stage3_keepAlive_and_flush] }

@[ogmr_spec_item worldPatternCard 40]
def worldPatternCardSc4 : WorldPatternCard :=
  { key := "sc4", patternName := "Charge-and-Beam LIF Laser",
    coreMechanism := "Chains `.lif` ($\\Theta = 30, \\gamma = 0.1$) into `IntBuf(B = 10)` and `OUT` under both `FIXED` and `EXACT_SUBSTEP` crossing modes.",
    verifiedOutcome := "Derives `topologyBandwidth = 10`, keeps the beam alive after `IN` closes, and reuses one persistent laser channel (`opens = 1`).",
    illustrates := [`OGMR.lowerGraph_topoBandwidth_and_clamped_params, `OGMR.bisectLifCrossing_bounds_and_zero_leak_exact, `OGMR.engine_stage3_keepAlive_and_flush] }

@[ogmr_spec_item worldPatternCard 50]
def worldPatternCardSc5 : WorldPatternCard :=
  { key := "sc5", patternName := "Contractive Feedback Echo Loop",
    coreMechanism := "Splits flow at router `N_A` ($w = 1/2$ to `N_Pulse`; $w = 1/2, B = 20$ to LIF `N_B` with $\\Theta = 10, \\gamma = 0$) feeding back to `N_A`.",
    verifiedOutcome := "Produces the deterministic echo train `[50, 5, 5, ..., 5]` (`absorbed = 95`) and flushes the remaining `5` in Stage 3 (`held = 0`).",
    illustrates := [`OGMR.validateGraph_zeroLatencyCycles_contractive, `OGMR.engine_stepOneIntBuf_exact_law, `OGMR.engine_stepRunCore_finished_exact_conservation] }

@[ogmr_spec_item worldPatternCard 60]
def worldPatternCardSc6 : WorldPatternCard :=
  { key := "sc6", patternName := "Reversible Upkeep Shield & Rollback",
    coreMechanism := "Sets open-time $B_{\\text{eff}} = 10$ slicing $\\min(Q, 10 \\cdot \\Delta\\tau)$ for continuous upkeep with `REST` recoil on zero-consumption shatter close versus clean `Cancel` rollback.",
    verifiedOutcome := "Distinguishes natural `DEPLETED` (`recoil = 0`), shatter close (`recoil = 30`), and `Cancel` rollback (`status = cancelled`, `upkeep = 20`, `recoil = 0`).",
    illustrates := [`OGMR.engine_cancelRun_exact_trace, `OGMR.controlVolume_close_unsealing, `OGMR.engine_controlVolume_hold_and_close_unseal_exact] }

@[ogmr_spec_item worldPatternCard 70]
def worldPatternCardSc7 : WorldPatternCard :=
  { key := "sc7", patternName := "Dual-Stream Coincidence Gate",
    coreMechanism := "Merges two sources (`spirit` and `lifespan`) into a shared leaky LIF node ($\\Theta = 90, \\gamma = 0.5$).",
    verifiedOutcome := "Blocks repeated single-source input below the steady-state ceiling (`0`), fires on a staggered $\\Delta t = 0.5$ coincidence (`90`), and decays to `0` at $\\Delta t = 5$.",
    illustrates := [`OGMR.Theory.continuous_lif_properties, `OGMR.Theory.bridge_pade03_local_error_and_damping, `OGMR.engine_lif_trickle_protection_exact] }

/-! ## 5. Tier 2 Interface Profiles, Abstract Objects & Binding Projection Rules (Individual `@[ogmr_spec_item]`) -/

@[ogmr_spec_item interfaceProfile 10]
def interfaceProfileCoreMinimal : InterfaceProfileRow :=
  { key := "coreMinimal",
    profileClass := "Core Minimal Interface",
    scope := "`Context`, `Lexicon` registration and no-arbitrage build, `Graph` compilation, stateless 9-callback `Adapter`, `Execution` lifecycle (`Create`, `Step`, `Cancel`, `Release`, `GetState`), value `ChannelId`, 4 scoped callback tokens (`OpenScope` / `InScope` / `OutScope` / `LocusSink`), and read-only inspection queries.",
    statusAndRules := "Required in every v1.0 language binding; stable across 1.x." }

@[ogmr_spec_item interfaceProfile 20]
def interfaceProfileStdAuthoring : InterfaceProfileRow :=
  { key := "stdAuthoring",
    profileClass := "Modular Authoring",
    scope := "Multi-source `Lexicon` import (diamond-idempotent), reusable `Pattern` subgraphs, multi-instance `GraphBuilder` composition, and resettable builders (`Clear`).",
    statusAndRules := "Verified in Lean (`OGMR.Interface.Authoring`) to lower into Core IR while preserving graph orthogonality." }

@[ogmr_spec_item interfaceProfile 30]
def interfaceProfileJsonInterchange : InterfaceProfileRow :=
  { key := "jsonInterchange",
    profileClass := "JSON Interchange",
    scope := "Typed JSON interchange (`OGMR.JsonLexicon`, `OGMR.JsonPattern`, `OGMR.JsonGraph`), atomic `LoadJson` on authoring builders, and canonical `DumpJson` export.",
    statusAndRules := "Verified in Lean (`OGMR.Interface.JsonCodec`) for lowering soundness and exact round-trip completeness. Lexical parsing and schema validation are audited host TCB." }

@[ogmr_spec_item interfaceProfile 40]
def interfaceProfileFutureSugar : InterfaceProfileRow :=
  { key := "futureSugar",
    profileClass := "Future Extensions & Sugar",
    scope := "Higher-level builders, batch helpers, typed wrappers, and language-idiomatic APIs.",
    statusAndRules := "Must prove `extension_lowering_soundness` in Lean before admission into Core." }

@[ogmr_spec_item abstractObject 10]
def abstractObjectContext : AbstractObjectRow :=
  { key := "Context", objectName := "Context", profileTier := "Core",
    ownershipAndConcurrency := "Owns allocator policy, step guard thresholds, and global Measure/Concept ID namespaces; thread-safe for shared immutable handle use.",
    backing := [.proven `OGMR.ApiContract.api_createRun_preserves_contextInv, .tcb .gate4Conformance "Host memory allocator & thread-safe immutable handle sharing"] }

@[ogmr_spec_item abstractObject 20]
def abstractObjectLexicon : AbstractObjectRow :=
  { key := "Lexicon", objectName := "Lexicon", profileTier := "Core",
    ownershipAndConcurrency := "Immutable arbitrage-free vocabulary with canonical all-pairs conversion routes; supports lock-free concurrent reads.",
    backing := [.proven `OGMR.validateLexicon_sound, .proven `OGMR.compileApsp_canonical_optimal_and_invariant, .proven `OGMR.lexicon_json_roundtrip_complete, .tcb .gate4Conformance "Atomic refcount & lock-free concurrent read sharing"] }

@[ogmr_spec_item abstractObject 30]
def abstractObjectPattern : AbstractObjectRow :=
  { key := "Pattern", objectName := "Pattern", profileTier := "Authoring",
    ownershipAndConcurrency := "Immutable reusable flow-graph fragment $G = (V, E)$ for modular composition; lock-free concurrent reads.",
    backing := [.proven `OGMR.patternBuilderBuild_sound, .proven `OGMR.pattern_json_roundtrip_complete, .tcb .gate4Conformance "Atomic refcount & lock-free concurrent read sharing"] }

@[ogmr_spec_item abstractObject 40]
def abstractObjectGraph : AbstractObjectRow :=
  { key := "Graph", objectName := "Graph", profileTier := "Core",
    ownershipAndConcurrency := "Compiled executable Core IR graph (requires $\\ge 1$ automatic `IN` entry); lock-free concurrent reads, retained internally by active Executions.",
    backing := [.proven `OGMR.lowerGraph_wellTyped, .tcb .gate4Conformance "Internal reference retention across arbitrary release orders"] }

@[ogmr_spec_item abstractObject 50]
def abstractObjectAdapter : AbstractObjectRow :=
  { key := "Adapter", objectName := "Adapter", profileTier := "Core",
    ownershipAndConcurrency := "Stateless immutable callback dispatch handle bound at `Execution.Create`; safe to share concurrently across Executions with per-call world state.",
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv, .tcb .gate4Conformance "Atomic refcount & lock-free concurrent read sharing"] }

@[ogmr_spec_item abstractObject 60]
def abstractObjectExecution : AbstractObjectRow :=
  { key := "Execution", objectName := "Execution", profileTier := "Core",
    ownershipAndConcurrency := "Single-owner mutable run instance taking per-call world state on `Step`/`Cancel`; enforces zero-callback `Create`/`Release` and per-Execution non-reentrancy.",
    backing := [.proven `OGMR.channelId_allocSeq_valid_and_distinct, .proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .tcb .gate4Conformance "Host runtime callback dispatch pushes/pops the owning Execution on the per-Execution active callback stack across every callback entry and exit"] }

@[ogmr_spec_item abstractObject 70]
def abstractObjectCallbackTokens : AbstractObjectRow :=
  { key := "CallbackTokens", objectName := "OpenScope / InScope / OutScope / LocusSink", profileTier := "Core",
    ownershipAndConcurrency := "Non-owning stack-frame tokens valid only in their issuing Context during the enclosing `inChannelOpen`/`outChannelOpen`, `inChannelStep`, `outChannelPulse`/`outChannelStream` (absent on read-only `OUT(NONE)`), or `mergeLoci` callback.",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, .tcb .gate4Conformance "Stack-frame host reference lifetime enforcement for scoped callback tokens"] }

@[ogmr_spec_item abstractObject 80]
def abstractObjectBuilders : AbstractObjectRow :=
  { key := "Builders", objectName := "Lexicon / Pattern / Graph / Adapter Builders", profileTier := "Core / Authoring",
    ownershipAndConcurrency := "Single-owner mutable builders left intact across `Build` calls, resettable via `Clear`, with atomic `LoadJson` on authoring builders; require external synchronization.",
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.json_pattern_graph_lowering_sound, .proven `OGMR.json_graph_lowering_sound, .proven `OGMR.json_builder_load_atomic_sound, .tcb .gate4Conformance "Host JSON syntax parsing & schema checking before typed AST lowering"] }

@[ogmr_spec_item bindingProjectionRule 10]
def projRuleFaithfulCore : BindingProjectionRule :=
  { key := "faithfulCore",
    title := "Faithful Core Projection",
    doc := "Preserve zero-callback `Execution.Create`/`Release`, stateless `Adapter` handles with per-call world state, monotonic value `ChannelId` correlation (`0` = none), per-Execution non-reentrancy, and all 8 status outcomes.",
    backing := [.proven `OGMR.channelId_allocSeq_valid_and_distinct, .proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard] }

@[ogmr_spec_item bindingProjectionRule 20]
def projRuleGraphOrthogonality : BindingProjectionRule :=
  { key := "graphOrthogonality",
    title := "Strict Graph Orthogonality",
    doc := "Keep Adapter callbacks independent of `Pattern` instance IDs, node IDs, and internal graph topology, and isolate upstream `inLocus` from world-owned `outLocus` ($x_{\\text{in}} \\perp x_{\\text{out}}$).",
    backing := [.proven `OGMR.authoring_builder_and_composition_sound, .proven `OGMR.engine_out_locus_fiber_isolation, .tcb .gate4Conformance "Concrete host-binding callback payloads omit Pattern instance IDs, node IDs, and internal graph topology"] }

@[ogmr_spec_item bindingProjectionRule 30]
def projRuleJsonInterchange : BindingProjectionRule :=
  { key := "jsonInterchange",
    title := "Exact Canonical JSON Interchange & Atomic Load",
    doc := "Implement `LoadJson` as atomic replacement on staging builders and `DumpJson` as exact canonical export preserving `OGMR.JsonLexicon` and `OGMR.JsonPattern` round-trip completeness. Syntax or schema failures must leave builder state untouched.",
    backing := [.proven `OGMR.json_pattern_graph_lowering_sound, .proven `OGMR.json_graph_lowering_sound, .proven `OGMR.json_builder_load_atomic_sound, .proven `OGMR.lexicon_json_roundtrip_complete, .proven `OGMR.pattern_json_roundtrip_complete, .tcb .gate4Conformance "Host JSON syntax parsing & schema checking before typed AST lowering"] }

@[ogmr_spec_item bindingProjectionRule 40]
def projRuleProveBeforeExtending : BindingProjectionRule :=
  { key := "proveBeforeExtending",
    title := "Prove Before Extending",
    doc := "Any new authoring builder, domain sugar, or loader MUST prove lowering soundness via `extension_lowering_soundness` in `formal/OGMR/Interface/` before public exposure.",
    backing := [.proven `OGMR.extension_lowering_soundness] }

/-! ## 6. Tier 2 Closed-Inductive Bijective Tables (`@[ogmr_spec_list]` — Mechanically Projected to Tier 3) -/

/-- Language-agnostic abstract status outcomes (bijective with `OGMR.ApiStatus`; mechanically projected to Tier 3). -/
@[ogmr_spec_list abstractStatus 10]
def abstractStatuses : List AbstractStatusRow := [
  { key := "ok", apiStatus := .ok, statusName := "OK",
    semantics := "Operation succeeded.",
    backing := [.proven `OGMR.engine_status_checks_exact] },
  { key := "invalidArgument", apiStatus := .invalidArgument, statusName := "INVALID_ARGUMENT",
    semantics := "Missing required input, empty name, out-of-domain or non-finite scalar, $B < 0$ (note: $B = 0$ defaults to $+\\infty$), negative or non-finite $\\Delta\\tau$, cross-Context asset or live foreign callback token, or sentinel-zero ID.",
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .tcb .gate4Conformance "Absent required input reference & IEEE-754 `NaN`/`±INFINITY` input rejection"] },
  { key := "invalidState", apiStatus := .invalidState, statusName := "INVALID_STATE",
    semantics := "Expired callback token (regardless of former Context), terminal `Execution` (`FINISHED`/`CANCELLED`), or disallowed action for the active channel role.",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_stepRun_and_cancelRun_terminal_rejected] },
  { key := "validationFailed", apiStatus := .validationFailed, statusName := "VALIDATION_FAILED",
    semantics := "Lexicon arbitrage cycle, sub-Markovian weight sum $> 1$, unreachable measure conversion, non-contractive zero-latency cycle, missing automatic `IN` entry, or invalid JSON payload.",
    backing := [.proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.patternBuilderBuild_sound, .proven `OGMR.builders_status_matrix_sound, .proven `OGMR.json_pattern_graph_lowering_sound, .proven `OGMR.json_graph_lowering_sound] },
  { key := "alreadyExists", apiStatus := .alreadyExists, statusName := "ALREADY_EXISTS",
    semantics := "Duplicate symbol name within a Lexicon namespace, or distinct-ID name collision during atomic `Import`.",
    backing := [.proven `OGMR.lexiconBuilderImport_collision_iff, .proven `OGMR.lexiconBuilder_import_and_build_sound] },
  { key := "reentrantCall", apiStatus := .reentrantCall, statusName := "REENTRANT_CALL",
    semantics := "Control call (`Step` or `Cancel`) targeting an `Execution` inside an active Adapter callback, or same-thread allocator callback reentry into a mutable builder.",
    backing := [.proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, .tcb .gate4Conformance "Host runtime callback dispatch pushes/pops the owning Execution on the per-Execution active callback stack across every callback entry and exit"] },
  { key := "notFound", apiStatus := .notFound, statusName := "NOT_FOUND",
    semantics := "Unknown non-zero Measure, Concept, Node, or Instance ID, or absent symbol in a read-only inspection query.",
    backing := [.proven `OGMR.builders_status_matrix_sound] },
  { key := "outOfMemory", apiStatus := .outOfMemory, statusName := "OUT_OF_MEMORY",
    semantics := "Underlying memory allocator failed to satisfy an allocation request.",
    backing := [.tcb .gate4Conformance "Host allocator allocation failure returns `OUT_OF_MEMORY` cleanly"] }
]

/-- Language-agnostic scoped callback action matrix (bijective with `ScopedAction`; mechanically projected to Tier 3). -/
@[ogmr_spec_list abstractScopedAction 10]
def abstractScopedMatrix : List ScopedMatrixRow := [
  { key := "openSetBandwidth", scopedAction := .openSetBandwidth, action := "OpenScope.SetBandwidth",
    inCh := "Allowed (`inChannelOpen`; default $+\\infty$; $0$ = hold)",
    outConcept := "Allowed (`outChannelOpen`; default $+\\infty$; $0$ = hold)",
    outNone := "Not called (no `outChannelOpen`)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_diag_bandwidthClamped_on_open] },
  { key := "openSetOutLocus", scopedAction := .openSetOutLocus, action := "OpenScope.SetOutLocus",
    inCh := "Allowed (`inChannelOpen`)",
    outConcept := "Allowed (`outChannelOpen`)",
    outNone := "Not called (no `outChannelOpen`)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_out_locus_fiber_isolation] },
  { key := "openClose", scopedAction := .openClose, action := "OpenScope.Close",
    inCh := "Allowed (`inChannelOpen`; closes `BY_WORLD`)",
    outConcept := "Allowed (`outChannelOpen`; routes to `REST`, closes `BY_WORLD`)",
    outNone := "Not called (no `outChannelOpen`)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_openAutoInStep_exact_trace] },
  { key := "inSupply", scopedAction := .inSupply, action := "InScope.Supply",
    inCh := "Allowed (`inChannelStep`; clamped to `[0, budget]`)",
    outConcept := "Not applicable (`inChannelStep` only)",
    outNone := "Not applicable (`inChannelStep` only)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_stepInChannel_supply_clamped] },
  { key := "inSetOutLocus", scopedAction := .inSetOutLocus, action := "InScope.SetOutLocus",
    inCh := "Allowed (`inChannelStep`)",
    outConcept := "Not applicable (`inChannelStep` only)",
    outNone := "Not applicable (`inChannelStep` only)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_out_locus_fiber_isolation] },
  { key := "inClose", scopedAction := .inClose, action := "InScope.Close",
    inCh := "Allowed (`inChannelStep`; closes `BY_WORLD`)",
    outConcept := "Not applicable (`inChannelStep` only)",
    outNone := "Not applicable (`inChannelStep` only)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_stepInChOne_exact_trace] },
  { key := "outConsume", scopedAction := .outConsume, action := "OutScope.Consume",
    inCh := "Not applicable (`outChannelPulse`/`outChannelStream` only)",
    outConcept := "Allowed (clamped to `[0, budget]`)",
    outNone := "Read-only (no context minted)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.controlVolume_conservation] },
  { key := "outAddMatch", scopedAction := .outAddMatch, action := "OutScope.AddMatch",
    inCh := "Not applicable (`outChannelPulse`/`outChannelStream` only)",
    outConcept := "Allowed (finite gain $\\ge 0$)",
    outNone := "Read-only (no context minted)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .tcb .gate4Conformance "IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT`"] },
  { key := "outSetOutLocus", scopedAction := .outSetOutLocus, action := "OutScope.SetOutLocus",
    inCh := "Not applicable (`outChannelPulse`/`outChannelStream` only)",
    outConcept := "Allowed",
    outNone := "Read-only (no context minted)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_out_locus_fiber_isolation] },
  { key := "outClose", scopedAction := .outClose, action := "OutScope.Close",
    inCh := "Not applicable (`outChannelPulse`/`outChannelStream` only)",
    outConcept := "Allowed (`outChannelStream`: unseals $q_{\\text{after}}$, closes `BY_WORLD`; `outChannelPulse`: no-op returning `OK`)",
    outNone := "Read-only (no context minted)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_outChannelPulse_close_noop, .proven `OGMR.engine_controlVolume_hold_and_close_unseal_exact] },
  { key := "locusWrite", scopedAction := .locusWrite, action := "LocusSink.Write",
    inCh := "Allowed (`mergeLoci` only)",
    outConcept := "Allowed (`mergeLoci` only)",
    outNone := "Allowed (`mergeLoci` only)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime] }
]

/-- Language-agnostic numeric sanitization & diagnostic firewall (bijective with `OGMR.DiagnosticCode`; mechanically projected to Tier 3). -/
@[ogmr_spec_list abstractFirewall 10]
def abstractSanitizationFirewall : List FirewallRow := [
  { key := "bwClamped", source := "`IN` `inChannelOpen` or `OUT(concept)` `outChannelOpen` bandwidth $B_{\\text{eff}}$",
    invalidInput := "`NaN`, $-\\infty$, or $< 0$",
    coreAction := "Clamped to $0$ (sealed hold); $+\\infty$ and default remain unbounded",
    diagCode := .bandwidthClamped, diagEvent := "BANDWIDTH_CLAMPED",
    backing := [.proven `OGMR.engine_diag_bandwidthClamped_on_open, .tcb .gate4Conformance "IEEE-754 `NaN`/`-INFINITY` open bandwidth clamped to `0`"] },
  { key := "supClamped", source := "`IN` `inChannelStep` supplied amount",
    invalidInput := "`NaN`, $\\pm\\infty$, $< 0$, or $> \\text{budget}$",
    coreAction := "Non-finite or $< 0 \\to 0$; $> \\text{budget} \\to \\text{budget}$ ($0$ when $\\Delta\\tau = 0$)",
    diagCode := .suppliedClamped, diagEvent := "SUPPLIED_CLAMPED",
    backing := [.proven `OGMR.engine_diag_suppliedClamped_on_inStep, .proven `OGMR.engine_stepInChannel_supply_clamped, .tcb .gate4Conformance "IEEE-754 `NaN`/`±INFINITY` supply clamped to `0`"] },
  { key := "consClamped", source := "`OUT(concept)` `outChannelPulse` / `outChannelStream` consumed amount",
    invalidInput := "`NaN`, $\\pm\\infty$, $< 0$, or $> \\text{budget}$",
    coreAction := "Non-finite or $< 0 \\to 0$; $> \\text{budget} \\to \\text{budget}$",
    diagCode := .consumedClamped, diagEvent := "CONSUMED_CLAMPED",
    backing := [.proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, .proven `OGMR.controlVolume_adversarial_safety, .tcb .gate4Conformance "IEEE-754 `NaN`/`±INFINITY` consumption clamped to `0`"] },
  { key := "matchClamp", source := "Cumulative per-step `AddMatch` gains",
    invalidInput := "$\\sum g_k > 1$ within a step",
    coreAction := "Proportionally normalized to sum to $1$, preserving pairwise ratios",
    diagCode := .matchGainClamped, diagEvent := "MATCH_GAIN_CLAMPED",
    backing := [.proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, .proven `OGMR.engine_normalizeMatches_ratio_exact] },
  { key := "actLimit", source := "Synchronous cascade and wave activations",
    invalidInput := "Reaches `maxActivationsPerStep` with wave work remaining",
    coreAction := "Remaining ready tokens and LIF nodes preserved for the next step",
    diagCode := .activationLimitHit, diagEvent := "ACTIVATION_LIMIT_HIT",
    backing := [.proven `OGMR.engine_diag_activationLimitHit_iff, .proven `OGMR.engine_stage3_keepAlive_and_flush] }
]

/-- Completeness proof: `abstractStatuses` covers every `OGMR.ApiStatus` constructor with zero duplicates. -/
theorem abstractStatuses_bijective :
    (abstractStatuses.map AbstractStatusRow.apiStatus).Nodup ∧
    ∀ s : OGMR.ApiStatus, s ∈ abstractStatuses.map AbstractStatusRow.apiStatus := by
  refine ⟨by decide +kernel, fun s => by cases s <;> decide +kernel⟩

/-- Completeness proof: `abstractScopedMatrix` covers every `ScopedAction` constructor with zero duplicates and matching keys. -/
theorem abstractScopedMatrix_bijective :
    (abstractScopedMatrix.map ScopedMatrixRow.scopedAction).Nodup ∧
    (abstractScopedMatrix.all fun r => r.key == r.scopedAction.key) = true ∧
    ∀ a : ScopedAction, a ∈ abstractScopedMatrix.map ScopedMatrixRow.scopedAction := by
  refine ⟨by decide +kernel, by decide +kernel, fun a => by cases a <;> decide +kernel⟩

/-- Completeness proof: `abstractSanitizationFirewall` covers every `OGMR.DiagnosticCode` constructor with zero duplicates. -/
theorem abstractSanitizationFirewall_bijective :
    (abstractSanitizationFirewall.map FirewallRow.diagCode).Nodup ∧
    ∀ c : OGMR.DiagnosticCode, c ∈ abstractSanitizationFirewall.map FirewallRow.diagCode := by
  refine ⟨by decide +kernel, fun c => by cases c <;> decide +kernel⟩

end OGMR.Interface.Spec
