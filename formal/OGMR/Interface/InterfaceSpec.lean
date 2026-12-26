import OGMR.Spec.Attr
import OGMR.Runtime.Adapter

/-!
  # OGMR.Interface.InterfaceSpec — Attribute-Reflected Language-Agnostic Architectural & Interface Specs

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
def specVersionMajor : Nat := 0
def specVersionMinor : Nat := 9
/-- Independent formal verification suite patch revision (`MAJOR.MINOR.F`), decoupled from native `OGMR_VERSION_PATCH`. -/
def formalRev : Nat := 0
def specVersionString : String := s!"{specVersionMajor}.{specVersionMinor}"
def formalVersionString : String := s!"{specVersionMajor}.{specVersionMinor}.{formalRev}"

/-! ## 1. Structured Spec Record Types & Exhaustive `ScopedAction` Inductive -/

structure StabilityTierRow where
  key          : String
  tierBadge    : String
  document     : String
  audience     : String
  freezePolicy : String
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

/-- Exhaustive language-agnostic scoped callback actions (eliminating string-key pattern switches). -/
inductive ScopedAction where
  | openSetLocus
  | openClose
  | stepSetLocus
  | stepAddMatch
  | stepClose
  | locusWrite
  deriving DecidableEq, Repr, Inhabited

def ScopedAction.key : ScopedAction → String
  | .openSetLocus => "openSetLocus"
  | .openClose    => "openClose"
  | .stepSetLocus => "stepSetLocus"
  | .stepAddMatch => "stepAddMatch"
  | .stepClose    => "stepClose"
  | .locusWrite   => "locusWrite"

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
  enTexts r   := [r.tierBadge, r.document, r.audience, r.freezePolicy]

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
  { key := "tier0", tierBadge := "Tier 0 (Frozen at 1.0)", document := "`theory.md`",
    audience := "Theorists, formal verifiers, core engine architects",
    freezePolicy := "Pure continuous mathematical core and discretization bridge; zero TCB; frozen once formalization reaches 1.0." }

@[ogmr_spec_item stabilityTier 20]
def stabilityTier1 : StabilityTierRow :=
  { key := "tier1", tierBadge := "Tier 1 (Highly Stable)", document := "`runtime.md`",
    audience := "World designers, adapter authors, runtime users",
    freezePolicy := "Discrete operational model, channel roles, and world collaboration guide; zero TCB; universal example-independent proofs." }

@[ogmr_spec_item stabilityTier 30]
def stabilityTier2 : StabilityTierRow :=
  { key := "tier2", tierBadge := "Tier 2 (Core + Ext.)", document := "`interface.md`",
    audience := "Language binding authors & extension designers",
    freezePolicy := "Language-agnostic minimal core interface + extensible authoring/sugar profiles with lowering proofs and explicit host TCB inventory." }

@[ogmr_spec_item stabilityTier 40]
def stabilityTier3 : StabilityTierRow :=
  { key := "tier3", tierBadge := "Tier 3 (Binding ABI)", document := "`c-api.md`",
    audience := "C11 / FFI integrators",
    freezePolicy := "Mechanical C11 projection of Tier 2 (`ogmr.h`, 64-bit ABI `_Static_assert`) with explicit ABI/host TCB inventory." }

@[ogmr_spec_item versioningTrack 10]
def versioningTrackSpecBaseline : VersioningTrackRow :=
  { key := "specBaseline",
    track := "Protocol & Spec Baseline (`spec/*.md`, `spec/schemas/`)",
    format := "`MAJOR.MINOR` (e.g. `0.9`, `1.0`, `1.1`, `2.0`)",
    incrementRule := "**`MAJOR`**: any breaking semantic or ABI change in Tiers 0–3. **`MINOR`**: any backward-compatible semantic/property refinement in Tiers 0–1 affecting Tiers 2–3, or any backward-compatible additive API/extension/sugar in Tiers 2–3 (leaving Tier 0 frozen).",
    crossLayer := "Synchronizes all 4 tiers and resets both independent patch counters (`F = 0`, `P = 0`)." }

@[ogmr_spec_item versioningTrack 20]
def versioningTrackFormalPatch : VersioningTrackRow :=
  { key := "formalPatch",
    track := "Formal Verification Suite (`formal/` & spec prose errata)",
    format := s!"`MAJOR.MINOR.F` (currently `{formalVersionString}`, tracked in `formal/lakefile.toml` and spec footers)",
    incrementRule := "Strengthened Lean 4 theorems, proof refactoring, Lean toolchain upgrades, `SpecGen` gate hardening, or documentation/translation errata with **zero** semantic or ABI change.",
    crossLayer := "Decoupled from native implementation: does **not** touch `native/src/` or change `ogmr.h` ABI (only regenerated comments if shared `AbiSpec` docstrings change)." }

@[ogmr_spec_item versioningTrack 30]
def versioningTrackImplPatch : VersioningTrackRow :=
  { key := "implPatch",
    track := "Native Runtime & C11 Surface (`native/` & `ogmr.h`)",
    format := "`MAJOR.MINOR.P` (`OGMR_VERSION_MAJOR` / `MINOR` / `PATCH`, 12-bit `P`)",
    incrementRule := "Implementation bug fixes, performance optimizations, allocator/compiler fixes, or non-ABI header hygiene with **zero** semantic or ABI change.",
    crossLayer := "Decoupled from `formalRev` and `spec/*.md`: advances `OGMR_VERSION_PATCH` (emitted from Tier 3 `AbiSpec.nativeVersionPatch` into `ogmr.h`) without modifying `formalRev`, Tiers 0–2 proofs, or `spec/*.md`." }

/-! ## 3. Tier 1 Continuous Theory → Discrete Runtime Correspondence & Channel Roles (ZERO TCB) -/

@[ogmr_spec_item theoryToRuntime 10]
def theoryRuntimeConduit : TheoryRuntimeRow :=
  { key := "conduit",
    continuousPrimitive := "Conservative Transport Conduit ($B \\in (0, +\\infty]$)",
    runtimeRealization := "Zero-latency edges ($B = +\\infty$) resolved synchronously in Stage 1; finite-bandwidth internal pipes (`IntBuf`, $B < +\\infty$) advanced in Stage 2.",
    exactnessAndDev := "Exact for constant inflow (`Refill-Then-Slice`); $(I_{\\max} - I_{\\min})\\Delta\\tau$ bound for time-varying inflow; zero-latency cycles require strict contraction ($< 1$).",
    backing := [.proven `OGMR.Theory.bridge_skorokhod_refill_then_slice_exact, .proven `OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound, .proven `OGMR.validateGraph_zeroLatencyCycles_contractive, .proven `OGMR.engine_stepOneIntBuf_exact_law] }

@[ogmr_spec_item theoryToRuntime 20]
def theoryRuntimeBoundaryIn : TheoryRuntimeRow :=
  { key := "boundaryIn",
    continuousPrimitive := "Open-System Boundary Inflow Flux $J_{\\text{in}}(t)$",
    runtimeRealization := "Automatic `IN` supply channels derived from concept-less zero-in-degree nodes, opened on Tick 1 in canonical topological order (isomorphism-equivariant when entry signatures are distinct; ties break stably by node index).",
    exactnessAndDev := "Adapter supplies finite measure $\\le B_{\\text{eff}}\\Delta\\tau$ per tick; $B_{\\text{eff}} = 0$ closes immediately with `BY_WORLD` to prevent zombie runs.",
    backing := [.proven `OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant, .proven `OGMR.engine_openAutoInStep_exact_trace, .proven `OGMR.engine_immediateClose_and_zeroBwIn_sound, .proven `OGMR.engine_stepInChannel_supply_cap_clamped] }

@[ogmr_spec_item theoryToRuntime 30]
def theoryRuntimeBoundaryOut : TheoryRuntimeRow :=
  { key := "boundaryOut",
    continuousPrimitive := "Open-System 3-Exit Boundary Operator ($\\mu_{\\text{flow}}, c, \\mu_{\\text{match}}, \\mu_{\\text{rest}}$)",
    runtimeRealization := "`OUT(concept)` world-action channels carrying `(measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`, with sealed $q_{\\text{after}}$ while open and dormant $B_{\\text{eff}} = 0$ wake support.",
    exactnessAndDev := "Exact conservation on every tick; open-step buffer sealing eliminates jump discontinuities; on a finite-bandwidth closing step with bounded consumption ($0 \\le c \\le (1 - W_{\\text{flow}})\\,\\text{sliceQty}$) and a single unit-gain collision ($g = 1$), the excess pool release satisfies $0 \\le P - q_{\\text{after}} \\le (1 - W_{\\text{flow}}) B\\Delta\\tau$ ($O(\\Delta\\tau)$ single-step boundary bound); early depletion settles at exact $Q/B$.",
    backing := [.proven `OGMR.theorem1_conservation, .proven `OGMR.Theory.bridge_collision_close_discretization_bound, .proven `OGMR.engine_out_early_depletion_exact_time, .proven `OGMR.engine_dormant_zero_bw_out_and_wake] }

@[ogmr_spec_item theoryToRuntime 40]
def theoryRuntimeDissipation : TheoryRuntimeRow :=
  { key := "dissipation",
    continuousPrimitive := "Open-System Conservation Complement / Slack Flux $\\Phi_{\\text{diss}}(t)$",
    runtimeRealization := "Unrefusable terminal `OUT(NONE)` dissipation sinks (`conceptId = none`), coalesced per stream origin at the end of Stage 2 (at most 1 step per channel per tick).",
    exactnessAndDev := "Exact conservation closure (`held = 0` on `FINISHED`); Adapter observes and realizes waste/heat/overflow via `locus` but cannot refuse or delay delivery.",
    backing := [.proven `OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick, .proven `OGMR.engine_flushPersistentUnhandled_firewall_and_trace, .proven `OGMR.engine_stepRunCore_finished_exact_conservation] }

@[ogmr_spec_item theoryToRuntime 50]
def theoryRuntimeLif : TheoryRuntimeRow :=
  { key := "lif",
    continuousPrimitive := "Continuous LIF Accumulator ($\\text{decay}(\\gamma t)$ & first-passage $\\tau_0$)",
    runtimeRealization := "Core IR `.lif` nodes parameterized by a `DecayModel` (analytical exponential $e^{-\\gamma\\Delta\\tau}$ in floating-point implementations; exact-rational Padé `[0/3]` `defaultDecayModel` in Lean 4), with selectable `FIXED` or `EXACT_SUBSTEP` intra-step crossing mode and relative `quantumEpsilon` dust flush.",
    exactnessAndDev := "Padé `[0/3]` has positive, monotone damping on the positive real axis, tends to zero at infinity and has local one-step error $\\le (\\gamma\\Delta\\tau)^4 / 24$; `EXACT_SUBSTEP` solves crossing exactly for $\\gamma \\le 0$ and produces a 32-step rational evaluator endpoint bracket ($\\Delta\\tau / 2^{32}$ width on the configured `DecayModel`) when $\\Delta\\tau > 0$, $\\text{amt} > 0$, $\\gamma > 0$, and $\\text{evalAt}(0) < \\Theta \\le \\text{evalAt}(\\Delta\\tau)$, propagating $\\Delta\\tau_{\\text{rem}} = \\Delta\\tau - \\tau_0$; dust flush is scale-invariant.",
    backing := [.proven `OGMR.Theory.bridge_pade03_local_error_and_damping, .proven `OGMR.bisectLifCrossing_bounds_and_zero_leak_exact, .proven `OGMR.engine_lif_trickle_protection_exact, .proven `OGMR.engine_final_decay_dust, .proven `OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant] }

@[ogmr_spec_item theoryToRuntime 60]
def theoryRuntimeCausalWave : TheoryRuntimeRow :=
  { key := "causalWave",
    continuousPrimitive := "Simultaneous Continuous Multi-Stage Coupling",
    runtimeRealization := "Condensation-DAG Stage-2 causal rank wave (`OutCh(u) < IntBuf(u→v) < OutCh(v)`) with single-step-per-tick scheduling on finite-bandwidth internal edges and finite-bandwidth `OUT(concept)` channels (subsequent arrivals on an already-stepped finite edge or channel buffer for the next tick; infinite-bandwidth `OUT(concept)` channels on contractive zero-latency feedback cycles iterate synchronously under `quantumEpsilon` and `maxActivationsPerStep`).",
    exactnessAndDev := "Exact two-stage constant-inflow pipe semigroup invariance and strict condensation-DAG minimum-key scheduling across inter-SCC edges; cyclic feedback advances deterministically with each finite-bandwidth edge and finite-bandwidth `OUT(concept)` channel stepping at most once per tick in ordinary Stage-2 delivery (in addition to any Stage-0 Wake) under `maxActivationsPerStep`.",
    backing := [.proven `OGMR.MetaTheorems.stage2_causal_rank_strict_order, .proven `OGMR.MetaTheorems.two_stage_skorokhod_semigroup, .proven `OGMR.engine_diag_activationLimitHit_iff] }

@[ogmr_spec_item operationalChannelRole 10]
def channelRoleIn : ChannelRoleRow :=
  { key := "roleIn",
    channelRole := "`IN` Supply Channel (`conceptId = none`)",
    lifecycleAndSemantics := "Auto-opened on Tick 1 in canonical topological order; supplies external measure into the flow graph until closed.",
    adapterAuthority := "Authoritatively sets $B_{\\text{eff}} \\in [0, +\\infty]$ ($0$ closes immediately); supplies $[0, B_{\\text{eff}}\\Delta\\tau]$; may update `locus`, wake, or close.",
    backing := [.proven `OGMR.engine_openAutoInStep_exact_trace, .proven `OGMR.engine_stepInChannel_supply_cap_clamped, .proven `OGMR.engine_wakeIn_exact_trace_and_clamp] }

@[ogmr_spec_item operationalChannelRole 20]
def channelRoleOutConcept : ChannelRoleRow :=
  { key := "roleOutConcept",
    channelRole := "`OUT(concept)` Action Channel (`conceptId = some c`)",
    lifecycleAndSemantics := "Opened when measure reaches a world-action node; persists across continuous ticks via `StreamKey`; drives irreversible transfers, reversible modulations, or dormant $B_{\\text{eff}} = 0$ holds.",
    adapterAuthority := "Sets $B_{\\text{eff}} \\in [0, +\\infty]$; consumes $[0, \\text{budget}]$; emits $0..N$ dimensionless `match` shares; may update `locus`, close (unsealing $q_{\\text{after}}$), or wake via 1-bit signal.",
    backing := [.proven `OGMR.engine_streamKey_reuse_and_matchSlot_isolation, .proven `OGMR.engine_out_openShouldClose_exact_trace_and_rest, .proven `OGMR.engine_dormant_zero_bw_out_and_wake, .proven `OGMR.engine_normalizeMatches_ratio_exact] }

@[ogmr_spec_item operationalChannelRole 30]
def channelRoleOutNone : ChannelRoleRow :=
  { key := "roleOutNone",
    channelRole := "Terminal `OUT(NONE)` Dissipation Sink (`conceptId = none`)",
    lifecycleAndSemantics := "Receives sub-Markovian deficit, conversion loss, LIF leakage, unconnected `MATCH`/`REST` spill, and dead-state flush; coalesced to $\\le 1$ step per sink per tick.",
    adapterAuthority := "Read-only observation and world realization (heat, sparks, overflow, refund); **cannot** set bandwidth, refuse, add matches, mutate locus, wake, or close.",
    backing := [.proven `OGMR.engine_unhandled_unrefusable_firewall, .proven `OGMR.engine_emitUnhandled_discrete_exact_trace, .proven `OGMR.engine_flushPersistentUnhandled_firewall_and_trace, .proven `OGMR.isOpenWakeTarget_false_of_closed_or_unhandled] }

/-! ## 4. Tier 1 Illustrative World-Modeling Pattern Cards (Individual `@[ogmr_spec_item]`) -/

@[ogmr_spec_item worldPatternCard 10]
def worldPatternCardSc1 : WorldPatternCard :=
  { key := "sc1", patternName := "Conversion Diamond & Throttled Sensor",
    coreMechanism := "Canonical APSP `fire → mana → ice`, persistent `StreamKey`, finite $B < I$",
    verifiedOutcome := "`B = +∞` equals `B = 10⁶`; substep invariance across $1\\times 1, 2\\times 0.5, 4\\times 0.25$ and $\\Delta\\tau = 0$.",
    illustrates := [`OGMR.compileApsp_canonical_optimal_and_invariant, `OGMR.theorem1_capacity_continuity_and_lipschitz, `OGMR.engine_dt_zero_preserves_channels] }

@[ogmr_spec_item worldPatternCard 20]
def worldPatternCardSc2 : WorldPatternCard :=
  { key := "sc2", patternName := "Ballistic Carrier, Pierce & Detonation",
    coreMechanism := "Finite-bandwidth flight channel (`FLOW` aura, `MATCH` pierce, `REST` detonation / self-loop)",
    verifiedOutcome := "Exact $100$-unit conservation across bare flight, multi-target pierce, max-range, and partial threshold detonation.",
    illustrates := [`OGMR.theorem1_conservation, `OGMR.engine_out_early_depletion_exact_time, `OGMR.engine_streamKey_reuse_and_matchSlot_isolation] }

@[ogmr_spec_item worldPatternCard 30]
def worldPatternCardSc3 : WorldPatternCard :=
  { key := "sc3", patternName := "Dormant Escrow & Payload-Free Wake",
    coreMechanism := "Shared LIF pool ($\\Theta = 100$) → dormant $B_{\\text{eff}} = 0$ action woken by 1-bit `Wake`",
    verifiedOutcome := "Zero idle polling ticks; exact settlement (`100`), proportional refund `(60, 40)`, and underfunded dead-state flush (`60`).",
    illustrates := [`OGMR.engine_dormant_zero_bw_out_and_wake, `OGMR.engine_stage3_keepAlive_and_flush, `OGMR.engine_wakeIn_exact_trace_and_clamp] }

@[ogmr_spec_item worldPatternCard 40]
def worldPatternCardSc4 : WorldPatternCard :=
  { key := "sc4", patternName := "Charge-and-Beam LIF Laser",
    coreMechanism := "`.lif` ($\\Theta = 30, \\gamma = 0.1$) → `IntBuf(B = 10)` → `OUT` (`FIXED` vs `EXACT_SUBSTEP`)",
    verifiedOutcome := "Derived `topologyBandwidth = 10`; keep-alive after `IN` close; single persistent laser channel (`opens = 1`).",
    illustrates := [`OGMR.lowerGraph_topoBandwidth_and_clamped_params, `OGMR.bisectLifCrossing_bounds_and_zero_leak_exact, `OGMR.engine_stage3_keepAlive_and_flush] }

@[ogmr_spec_item worldPatternCard 50]
def worldPatternCardSc5 : WorldPatternCard :=
  { key := "sc5", patternName := "Contractive Feedback Echo Loop",
    coreMechanism := "Router splitter `N_A` ($w = 1/2$ to `N_Pulse`, $w = 1/2, B = 20$ to LIF `N_B` ($\\Theta = 10, \\gamma = 0$) feeding back to `N_A`)",
    verifiedOutcome := "Deterministic echo train `[50, 5, 5, ..., 5]` (`absorbed = 95`), automatic Stage-3 dead-state flush (`unhandled = 5`, `held = 0`).",
    illustrates := [`OGMR.validateGraph_zeroLatencyCycles_contractive, `OGMR.engine_stepOneIntBuf_exact_law, `OGMR.engine_stepRunCore_finished_exact_conservation] }

@[ogmr_spec_item worldPatternCard 60]
def worldPatternCardSc6 : WorldPatternCard :=
  { key := "sc6", patternName := "Reversible Upkeep Shield & Rollback",
    coreMechanism := "Continuous upkeep (`10/s`) + `REST` recoil on shatter vs `Cancel` rollback",
    verifiedOutcome := "Natural `DEPLETED` (`recoil = 0`), `Wake` shatter (`recoil = 30`), and `Cancel` rollback (`status = cancelled`, `shieldActive = false`, `upkeep = 20`, `recoil = 0`, `reason = cancelled`).",
    illustrates := [`OGMR.engine_cancelRun_exact_trace, `OGMR.engine_out_openShouldClose_exact_trace_and_rest] }

@[ogmr_spec_item worldPatternCard 70]
def worldPatternCardSc7 : WorldPatternCard :=
  { key := "sc7", patternName := "Dual-Stream Coincidence Gate",
    coreMechanism := "Two sources (`spirit` + `lifespan`) → shared leaky LIF ($\\Theta = 90, \\gamma = 0.5$)",
    verifiedOutcome := "Discrete recurrence bound prevents single-source spam (`0`, matching continuous $I/\\gamma < \\Theta$ intuition); staggered window $\\Delta t = 0.5$ fires (`90`), $\\Delta t = 5$ leaks (`0`).",
    illustrates := [`OGMR.Theory.continuous_lif_properties, `OGMR.Theory.bridge_pade03_local_error_and_damping, `OGMR.engine_lif_trickle_protection_exact] }

/-! ## 5. Tier 2 Interface Profiles, Abstract Objects & Binding Projection Rules (Individual `@[ogmr_spec_item]`) -/

@[ogmr_spec_item interfaceProfile 10]
def interfaceProfileCoreMinimal : InterfaceProfileRow :=
  { key := "coreMinimal",
    profileClass := "Core Minimal Interface",
    scope := "`Context`, `Lexicon` registration & no-arbitrage build, direct `FlowGraph` compilation, `Run` lifecycle (`Create`, `Step`, `Cancel`, `Release`, `GetState`), first-class `Channel` (`GetRun`, `Wake`), and `Adapter` callbacks + scoped tokens.",
    statusAndRules := "Normative core required by every language binding; stable once 1.0 ships." }

@[ogmr_spec_item interfaceProfile 20]
def interfaceProfileStdAuthoring : InterfaceProfileRow :=
  { key := "stdAuthoring",
    profileClass := "Standard Authoring Extensions",
    scope := "Multi-source `LexiconImport` (diamond idempotent), reusable `Pattern` subgraphs (zero auto-`IN` permitted), and multi-instance `Composition` wiring.",
    statusAndRules := "Formally verified in Lean (`OGMR.Interface.Authoring`) to lower losslessly to Core IR with zero origin-ID leakage." }

@[ogmr_spec_item interfaceProfile 30]
def interfaceProfileFutureSugar : InterfaceProfileRow :=
  { key := "futureSugar",
    profileClass := "Future Convenience & Domain Sugar",
    scope := "Higher-level builders, batch helpers, typed wrappers, and language-idiomatic ergonomic APIs.",
    statusAndRules := "Must be backed by a Lean lowering proof instantiating `extension_lowering_soundness` before promotion." }

@[ogmr_spec_item interfaceProfile 40]
def interfaceProfileDeferredNonCore : InterfaceProfileRow :=
  { key := "deferredNonCore",
    profileClass := "Deferred Non-Core Profiles (JSON & Read-Only Queries)",
    scope := "JSON interchange schemas/helpers (`ogmr_json.h`, `spec/schemas/*.json`, `spec/vectors/*.json`) and read-only Lexicon/Graph inspection queries (e.g., symbol lookup & reflection queries).",
    statusAndRules := "Explicitly outside the formal Core; prioritized after Core stabilization and subject to dedicated Lean formalization." }

@[ogmr_spec_item abstractObject 10]
def abstractObjectContext : AbstractObjectRow :=
  { key := "Context", objectName := "Context", profileTier := "Core",
    ownershipAndConcurrency := "Owns allocator policy, `maxActivationsPerStep` / `quantumEpsilon` guards, and Context-global Measure/Concept ID namespaces.",
    backing := [.proven `OGMR.ApiContract.api_createRun_preserves_contextInv, .tcb .gate4Conformance "Host memory allocator & thread-safe immutable handle sharing"] }

@[ogmr_spec_item abstractObject 20]
def abstractObjectLexicon : AbstractObjectRow :=
  { key := "Lexicon", objectName := "Lexicon", profileTier := "Core",
    ownershipAndConcurrency := "Immutable arbitrage-free vocabulary with canonical 4-tuple all-pairs conversion routes; lock-free concurrent read sharing.",
    backing := [.proven `OGMR.validateLexicon_sound, .proven `OGMR.compileApsp_canonical_optimal_and_invariant, .tcb .gate4Conformance "Atomic refcount & lock-free concurrent read sharing"] }

@[ogmr_spec_item abstractObject 30]
def abstractObjectGraph : AbstractObjectRow :=
  { key := "Graph", objectName := "Graph", profileTier := "Core",
    ownershipAndConcurrency := "Immutable compiled Core IR graph ($\\ge 1$ auto-`IN` entry); lock-free concurrent read sharing; internally retained by active Runs.",
    backing := [.proven `OGMR.lowerGraph_wellTyped, .tcb .gate4Conformance "Internal reference retention across arbitrary release orders"] }

@[ogmr_spec_item abstractObject 40]
def abstractObjectRun : AbstractObjectRow :=
  { key := "Run", objectName := "Run", profileTier := "Core",
    ownershipAndConcurrency := "Single-owner mutable execution instance; zero-callback `Create`/`Release`; strict per-Run non-reentrancy.",
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .tcb .gate4Conformance "Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit"] }

@[ogmr_spec_item abstractObject 50]
def abstractObjectChannel : AbstractObjectRow :=
  { key := "Channel", objectName := "Channel", profileTier := "Core",
    ownershipAndConcurrency := "First-class arena-owned boundary identity owned by its `Run` (valid until `Run` release; $O(1)$ owning-Run lookup; no independent refcount).",
    backing := [.proven `OGMR.channelHandle_disjoint_across_runs, .proven `OGMR.ApiContract.api_channelGetRun_exact, .tcb .gate4Conformance "Raw handle arena memory validity until `Run.Release` and $O(1)$ direct owning-Run lookup"] }

@[ogmr_spec_item abstractObject 60]
def abstractObjectCallbackTokens : AbstractObjectRow :=
  { key := "CallbackTokens", objectName := "OpenScope / StepScope / LocusSink", profileTier := "Core",
    ownershipAndConcurrency := "Non-owning tokens are valid only in their issuing Context during the enclosing Adapter callback.",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, .tcb .gate4Conformance "Stack-frame host pointer/reference lifetime enforcement for scoped callback tokens"] }

@[ogmr_spec_item abstractObject 70]
def abstractObjectPattern : AbstractObjectRow :=
  { key := "Pattern", objectName := "Pattern", profileTier := "Authoring",
    ownershipAndConcurrency := "Immutable reusable pure subgraph $G = (V, E)$ permitting zero auto-`IN` entries; lock-free concurrent reads.",
    backing := [.proven `OGMR.patternBuilderBuild_sound, .tcb .gate4Conformance "Atomic refcount & lock-free concurrent read sharing"] }

@[ogmr_spec_item abstractObject 80]
def abstractObjectBuilders : AbstractObjectRow :=
  { key := "Builders", objectName := "Lexicon / Pattern / Composition Builders", profileTier := "Authoring",
    ownershipAndConcurrency := "Single-owner mutable staging builders left intact across `Build` calls; never shared concurrently without synchronization.",
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.lexiconBuilder_import_and_build_sound] }

@[ogmr_spec_item bindingProjectionRule 10]
def projRuleFaithfulCore : BindingProjectionRule :=
  { key := "faithfulCore",
    title := "Faithful Core Projection",
    doc := "Preserve zero-callback `Run.Create`/`Release`, first-class arena-owned `Channel` identity, per-Run non-reentrancy, and all 8 abstract status outcomes.",
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .proven `OGMR.ApiContract.api_channelGetRun_exact] }

@[ogmr_spec_item bindingProjectionRule 20]
def projRuleGraphOrthogonality : BindingProjectionRule :=
  { key := "graphOrthogonality",
    title := "Strict Graph Orthogonality",
    doc := "Never expose `Pattern` instance IDs, node IDs, or internal graph topology inside Adapter callbacks.",
    backing := [.proven `OGMR.authoring_builder_and_composition_sound, .tcb .gate4Conformance "Concrete host-binding callback payloads omit Pattern instance IDs, node IDs, and internal graph topology"] }

@[ogmr_spec_item bindingProjectionRule 30]
def projRuleProveBeforeExtending : BindingProjectionRule :=
  { key := "proveBeforeExtending",
    title := "Prove Before Extending",
    doc := "Any new authoring builder, domain sugar, or loader MUST first prove lowering soundness via `extension_lowering_soundness` in `formal/OGMR/Interface/` before exposing public APIs.",
    backing := [.proven `OGMR.extension_lowering_soundness] }

/-! ## 6. Tier 2 Closed-Inductive Bijective Tables (`@[ogmr_spec_list]` — Mechanically Projected to Tier 3) -/

/-- Language-agnostic abstract status outcomes (bijective with `OGMR.ApiStatus`; mechanically projected to Tier 3). -/
@[ogmr_spec_list abstractStatus 10]
def abstractStatuses : List AbstractStatusRow := [
  { key := "ok", apiStatus := .ok, statusName := "OK",
    semantics := "Operation succeeded.",
    backing := [.proven `OGMR.engine_status_checks_exact] },
  { key := "invalidArgument", apiStatus := .invalidArgument, statusName := "INVALID_ARGUMENT",
    semantics := "Missing required input, empty name, out-of-domain or non-finite scalar, $B \\le 0$, negative/non-finite $\\Delta\\tau$, cross-Context asset, or sentinel-zero ID.",
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete, .tcb .gate4Conformance "NULL pointer & IEEE-754 `NaN`/`±INFINITY` input rejection"] },
  { key := "invalidState", apiStatus := .invalidState, statusName := "INVALID_STATE",
    semantics := "Expired callback token, terminal `Run` (`FINISHED`/`CANCELLED`), closed `Channel`, or disallowed action on `IN` / terminal `OUT(NONE)`.",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_channelWake_rejects_closed_and_unhandled_concrete, .proven `OGMR.ApiContract.api_stepRun_and_cancelRun_terminal_rejected] },
  { key := "validationFailed", apiStatus := .validationFailed, statusName := "VALIDATION_FAILED",
    semantics := "Lexicon arbitrage cycle, sub-Markovian weight sum $> 1$, unreachable measure conversion, non-contractive zero-latency cycle, or zero auto-`IN` entries.",
    backing := [.proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.patternBuilderBuild_sound, .proven `OGMR.builders_status_matrix_sound] },
  { key := "alreadyExists", apiStatus := .alreadyExists, statusName := "ALREADY_EXISTS",
    semantics := "Duplicate symbol name within a Lexicon namespace or conflicting distinct-ID name collision during atomic `Import`.",
    backing := [.proven `OGMR.lexiconBuilderImport_collision_iff, .proven `OGMR.lexiconBuilder_import_and_build_sound] },
  { key := "reentrantCall", apiStatus := .reentrantCall, statusName := "REENTRANT_CALL",
    semantics := "Runtime control call (`Step`, `Cancel`, or `Wake`) targeting a `Run` executing an Adapter callback, or same-thread allocator callback reentry into a mutable builder.",
    backing := [.proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, .tcb .gate4Conformance "Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit"] },
  { key := "notFound", apiStatus := .notFound, statusName := "NOT_FOUND",
    semantics := "Unknown non-zero Measure, Concept, Node, or Instance ID (or absent symbol in query extensions).",
    backing := [.proven `OGMR.builders_status_matrix_sound] },
  { key := "outOfMemory", apiStatus := .outOfMemory, statusName := "OUT_OF_MEMORY",
    semantics := "Underlying memory allocator failed to satisfy an allocation request.",
    backing := [.tcb .gate4Conformance "Host allocator `malloc`/`realloc` failure returns `OUT_OF_MEMORY` cleanly"] }
]

/-- Language-agnostic scoped callback action matrix (bijective with `ScopedAction`; mechanically projected to Tier 3). -/
@[ogmr_spec_list abstractScopedAction 10]
def abstractScopedMatrix : List ScopedMatrixRow := [
  { key := "openSetLocus", scopedAction := .openSetLocus, action := "OpenScope.SetLocus",
    inCh := "Allowed", outConcept := "Allowed", outNone := "`INVALID_STATE`", outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime] },
  { key := "openClose", scopedAction := .openClose, action := "OpenScope.Close",
    inCh := "Allowed (closes `BY_WORLD`)", outConcept := "Allowed (skips step → `REST`)", outNone := "`INVALID_STATE`", outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_out_openShouldClose_exact_trace_and_rest] },
  { key := "stepSetLocus", scopedAction := .stepSetLocus, action := "StepScope.SetLocus",
    inCh := "Allowed", outConcept := "Allowed", outNone := "`INVALID_STATE`", outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime] },
  { key := "stepAddMatch", scopedAction := .stepAddMatch, action := "StepScope.AddMatch",
    inCh := "`INVALID_STATE`", outConcept := "Allowed (finite gain $\\ge 0$)", outNone := "`INVALID_STATE`", outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .tcb .gate4Conformance "IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT`"] },
  { key := "stepClose", scopedAction := .stepClose, action := "StepScope.Close",
    inCh := "Allowed (closes `BY_WORLD`)", outConcept := "Allowed (unseals $q_{\\text{after}}$)", outNone := "`INVALID_STATE`", outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.theorem1_conservation] },
  { key := "locusWrite", scopedAction := .locusWrite, action := "LocusSink.Write",
    inCh := "N/A (`mergeLoci` only)", outConcept := "N/A (`mergeLoci` only)", outNone := "N/A (`mergeLoci` only)", outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime] }
]

/-- Language-agnostic numeric sanitization & diagnostic firewall (bijective with `OGMR.DiagnosticCode`; mechanically projected to Tier 3). -/
@[ogmr_spec_list abstractFirewall 10]
def abstractSanitizationFirewall : List FirewallRow := [
  { key := "bwClamped", source := "`openChannel` effective bandwidth $B_{\\text{eff}}$",
    invalidInput := "`NaN` or $< 0$",
    coreAction := "Clamped to $0$ (auto-`IN` closes immediately with `BY_WORLD`)",
    diagCode := .bandwidthClamped, diagEvent := "BANDWIDTH_CLAMPED",
    backing := [.proven `OGMR.engine_diag_bandwidthClamped_on_outOpen, .proven `OGMR.engine_openAutoInStep_exact_trace, .tcb .gate4Conformance "IEEE-754 `NaN` bandwidth sanitized to `0`"] },
  { key := "supClamped", source := "`IN` `stepChannel` supplied amount",
    invalidInput := "`NaN`, $\\pm\\infty$, $< 0$, or $> \\text{budget}$",
    coreAction := "Non-finite / $< 0 \\to 0$; $> \\text{budget} \\to \\text{budget}$",
    diagCode := .suppliedClamped, diagEvent := "SUPPLIED_CLAMPED",
    backing := [.proven `OGMR.engine_diag_suppliedClamped_on_inStep, .proven `OGMR.engine_diag_suppliedClamped_on_inWake, .proven `OGMR.engine_stepInChannel_supply_cap_clamped, .tcb .gate4Conformance "IEEE-754 `NaN`/`±INFINITY` supply sanitized to `0`"] },
  { key := "consClamped", source := "`OUT(concept)` `stepChannel` consumed amount",
    invalidInput := "`NaN`, $\\pm\\infty$, $< 0$, or $> \\text{budget}$",
    coreAction := "Non-finite / $< 0 \\to 0$; $> \\text{budget} \\to \\text{budget}$",
    diagCode := .consumedClamped, diagEvent := "CONSUMED_CLAMPED",
    backing := [.proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, .proven `OGMR.theorem1_adversarial_safety, .tcb .gate4Conformance "IEEE-754 `NaN`/`±INFINITY` consumption sanitized to `0`"] },
  { key := "matchClamp", source := "Cumulative per-step `AddMatch` gains",
    invalidInput := "$\\sum g_k > 1$ within a step",
    coreAction := "Proportionally normalized to sum to $1$ preserving pairwise ratios",
    diagCode := .matchGainClamped, diagEvent := "MATCH_GAIN_CLAMPED",
    backing := [.proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, .proven `OGMR.engine_normalizeMatches_ratio_exact] },
  { key := "actLimit", source := "Synchronous cascade / wave activations",
    invalidInput := "Reaches `maxActivationsPerStep` with unfinished wave work remaining",
    coreAction := "Remaining ready tokens and LIF nodes preserved intact for next step",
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
