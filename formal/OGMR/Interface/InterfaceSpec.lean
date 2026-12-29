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
    stability := "Stable in 1.x" }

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
    crossLayer := "Advances `OGMR_VERSION_PATCH` in `ogmr.h` independently; leaves the formal suite revision (`F`), Tiers 0–2 proofs, and normative protocol semantics unchanged (generated Tier 3 version-macro snapshots track `ogmr.h`)." }

/-! ## 3. Tier 1 Continuous Theory → Discrete Runtime Correspondence & Channel Roles (ZERO TCB) -/

@[ogmr_spec_item theoryToRuntime 10]
def theoryRuntimeConduit : TheoryRuntimeRow :=
  { key := "conduit",
    continuousPrimitive := "Conservative Transport Conduit ($B \\in (0, +\\infty]$)",
    runtimeRealization := "Zero-latency edges ($B = +\\infty$) resolve synchronously during causal cascades (Stages 0–2). Finite-bandwidth pipes (`IntBuf`, $B < +\\infty$) advance in Stage 2.",
    exactnessAndDev := "Exact for constant inflow (`Refill-Then-Slice`), with $(I_{\\max} - I_{\\min})\\Delta\\tau$ deviation for varying inflow. Zero-latency cycles require strict contraction ($< 1$).",
    backing := [.proven `OGMR.Theory.bridge_skorokhod_refill_then_slice_exact, .proven `OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound, .proven `OGMR.validateGraph_zeroLatencyCycles_contractive, .proven `OGMR.engine_stepOneIntBuf_exact_law] }

@[ogmr_spec_item theoryToRuntime 20]
def theoryRuntimeBoundaryIn : TheoryRuntimeRow :=
  { key := "boundaryIn",
    continuousPrimitive := "Open-System Boundary Inflow Flux $J_{\\text{in}}(t)$",
    runtimeRealization := "Automatic `IN` channels derive from conceptless zero-in-degree nodes, open on the first step in canonical topological order as `CONTINUOUS` streams, and isolate `inLocus` from `outLocus` ($x_{\\text{in}} \\perp x_{\\text{out}}$).",
    exactnessAndDev := "Conserves all injected supply across every step ($\\Delta\\tau \\ge 0$). `inChannelOpen` sets $B_{\\text{eff}} \\in [0, +\\infty]$ (default $+\\infty$; $< 0$ clamps to $0$ with `BANDWIDTH_CLAMPED`) or closes immediately (`BY_WORLD`); `inChannelStep` clamps supply to `[0, budget]` (`0` at $\\Delta\\tau = 0$, else $B_{\\text{eff}}\\Delta\\tau$; `SUPPLIED_CLAMPED`) and optionally closes (`BY_WORLD`).",
    backing := [.proven `OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant, .proven `OGMR.engine_openAutoInStep_exact_trace, .proven `OGMR.engine_stepInChOne_exact_trace, .proven `OGMR.engine_stepInChannel_supply_clamped] }

@[ogmr_spec_item theoryToRuntime 30]
def theoryRuntimeBoundaryOut : TheoryRuntimeRow :=
  { key := "boundaryOut",
    continuousPrimitive := "Control-Volume 3-Exit Boundary Operator ($\\mu_{\\text{flow}}, c, \\mu_{\\text{match}}, \\mu_{\\text{rest}}$)",
    runtimeRealization := "`OUT(concept)` channels open via `outChannelOpen` with graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) and isolate `inLocus` from `outLocus`. Core slices $\\Delta q = Q$ when $B_{\\text{eff}} = +\\infty$ and $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}} t_{\\text{avail}} - D))$ when $B_{\\text{eff}} < +\\infty$ (over current available window $t_{\\text{avail}} \\le \\Delta\\tau$ and earlier current-tick discharge $D$, where later same-tick refills may extend $t_{\\text{avail}}$ up to $\\Delta\\tau$; see §3.2), pre-splits `FLOW`, and dispatches `outChannelPulse` (`PULSE` with $B_{\\text{eff}} = +\\infty$, no $\\Delta\\tau$) or `outChannelStream` (`CONTINUOUS` or finite $B_{\\text{eff}}$).",
    exactnessAndDev := "Conserves measure on every step for any clamped `consumed` in `[0, budget]` and normalized `MATCH` gains while enforcing aggregate per-tick discharge $D \\le B_{\\text{eff}} t_{\\text{avail}} \\le B_{\\text{eff}} \\Delta\\tau$ for finite bandwidth ($B_{\\text{eff}} < +\\infty$; any later same-tick refill that extends $t_{\\text{avail}}$ unlocks only the incremental margin $B_{\\text{eff}} t_{\\text{avail}} - D$); $B_{\\text{eff}} = 0$ holds $Q$ sealed while open. Immediate `outChannelOpen` close routes through `REST` preserving `FlowKind`; closing via `outChannelStream` unseals any positive remainder $q_{\\text{after}}$ into `MATCH` + `REST` as a `PULSE` distribution with an $O(\\Delta\\tau)$ closing bound.",
    backing := [.proven `OGMR.controlVolume_conservation, .proven `OGMR.Theory.bridge_collision_close_discretization_bound, .proven `OGMR.engine_controlVolume_hold_and_close_unseal_exact, .proven `OGMR.engine_stepRunCore_finite_bandwidth_compliance, .proven `OGMR.engine_out_locus_fiber_isolation] }

@[ogmr_spec_item theoryToRuntime 40]
def theoryRuntimeDissipation : TheoryRuntimeRow :=
  { key := "dissipation",
    continuousPrimitive := "Open-System Conservation Complement / Slack Flux $\\Phi_{\\text{diss}}(t)$",
    runtimeRealization := "Terminal `OUT(NONE)` dissipation sinks (conceptless) never invoke `outChannelOpen` or `outChannelClose`: discrete sinks emit directly to `outChannelPulse` and continuous sinks perform one logical coalesced `outChannelStream` flush per stream origin per tick at the end of Stage 2.",
    exactnessAndDev := "Closes global conservation with `held = 0` on `FINISHED`. The Adapter receives read-only `(inLocus, outLocus)` and cannot consume, refuse, add matches, mutate `outLocus`, or close.",
    backing := [.proven `OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick, .proven `OGMR.engine_flushPersistentUnhandled_firewall_and_trace, .proven `OGMR.engine_stepRunCore_finished_exact_conservation] }

@[ogmr_spec_item theoryToRuntime 50]
def theoryRuntimeLif : TheoryRuntimeRow :=
  { key := "lif",
    continuousPrimitive := "Continuous LIF Accumulator ($\\text{decay}(\\gamma t)$ & first-passage $\\tau_0$)",
    runtimeRealization := "Core LIF nodes evolve under a pluggable positive monotone `DecayModel`, with `FIXED` or `EXACT_SUBSTEP` threshold crossing and scale-invariant `quantumEpsilon` dust flush.",
    exactnessAndDev := "Preserves non-negative conservation and monotone damping (4th-order local truncation bound $\\le (\\gamma\\Delta\\tau)^4 / 24$ for the rational reference `DecayModel`). Under `EXACT_SUBSTEP`, 32-step rational bisection brackets intra-step crossings to $\\Delta\\tau / 2^{32}$ when $\\Delta\\tau > 0, I > 0, \\gamma > 0$ with a bracketed crossing (and resolves crossings analytically when $\\gamma = 0, \\Delta\\tau > 0, I > 0$), propagating remaining window $\\Delta\\tau_{\\text{rem}} = \\Delta\\tau - \\tau_0$.",
    backing := [.proven `OGMR.Theory.bridge_pade03_local_error_and_damping, .proven `OGMR.bisectLifCrossing_bounds_and_zero_leak_exact, .proven `OGMR.engine_lif_trickle_protection_exact, .proven `OGMR.engine_final_decay_dust, .proven `OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant] }

@[ogmr_spec_item theoryToRuntime 60]
def theoryRuntimeCausalWave : TheoryRuntimeRow :=
  { key := "causalWave",
    continuousPrimitive := "Simultaneous Continuous Multi-Stage Coupling",
    runtimeRealization := "Stage 2 schedules work in condensation-DAG causal wave order (`OutCh(u) < IntBuf(u→v) < OutCh(v)` along positive-weight edges connecting distinct SCCs). Finite pipes step at most once per positive tick, finite-bandwidth control volumes enforce cumulative discharge $\\le B_{\\text{eff}} t_{\\text{avail}}$, and drained contractive cycles iterate synchronously.",
    exactnessAndDev := "Preserves two-stage constant-inflow pipe semigroup invariance and deterministic cycle bounds under `maxActivationsPerStep`. A zero-duration step ($\\Delta\\tau = 0$) provides zero finite-bandwidth transfer capacity (no internal pipe transfers), still delivers zero-budget steps to open `IN` channels and honors instantaneous work / explicit closure, and protects continuous `OUT(concept)` channels from ordinary Stage 3 depletion closure.",
    backing := [.proven `OGMR.MetaTheorems.stage2_causal_rank_strict_order, .proven `OGMR.MetaTheorems.two_stage_skorokhod_semigroup, .proven `OGMR.engine_diag_activationLimitHit_iff, .proven `OGMR.engine_dt_zero_preserves_channels] }

@[ogmr_spec_item operationalChannelRole 10]
def channelRoleIn : ChannelRoleRow :=
  { key := "roleIn",
    channelRole := "`IN` Supply Channel (conceptless, always `CONTINUOUS`)",
    lifecycleAndSemantics := "Derived from conceptless zero-in-degree nodes; opens on the first step in canonical topological order via `inChannelOpen` (with `entryIndex`, `entryCount`, `topologyBandwidth`, and `inLocus`), and receives continuous external supply via `inChannelStep`.",
    adapterAuthority := "Effective bandwidth $B_{\\text{eff}} \\in [0, +\\infty]$ (default $+\\infty$; $< 0$ clamps to $0$ with `BANDWIDTH_CLAMPED`) bounds step supply to `[0, budget]` (`0` at $\\Delta\\tau = 0$, else $B_{\\text{eff}}\\Delta\\tau$; `SUPPLIED_CLAMPED`). Closes via `inChannelClose` (`BY_WORLD` or `CANCELLED`).",
    backing := [.proven `OGMR.engine_openAutoInStep_exact_trace, .proven `OGMR.engine_stepInChOne_exact_trace, .proven `OGMR.engine_stepInChannel_supply_clamped] }

@[ogmr_spec_item operationalChannelRole 20]
def channelRoleOutConcept : ChannelRoleRow :=
  { key := "roleOutConcept",
    channelRole := "`OUT(concept)` Control-Volume Channel (concept-bearing)",
    lifecycleAndSemantics := "Opens via `outChannelOpen` with graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) and isolated `inLocus`/`outLocus`. `CONTINUOUS` streams reuse their channel via `StreamKey`; `PULSE` deliveries always open an independent channel.",
    adapterAuthority := "Slices $\\Delta q = Q$ for $B_{\\text{eff}} = +\\infty$ and $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}} t_{\\text{avail}} - D))$ for $B_{\\text{eff}} < +\\infty$ ($B_{\\text{eff}} = 0$ holds $Q$ sealed; see §3.2), pre-splits `FLOW`, and settles `outChannelPulse` (`PULSE`, $B_{\\text{eff}} = +\\infty$) or `outChannelStream` with clamped `consumed` and normalized `MATCH` shares. Pairs `outChannelOpen` 1:1 with `outChannelClose` on drain (`DEPLETED`), close (`BY_WORLD`, unsealing $q_{\\text{after}}$ on stream close or routing via `REST` on open rejection), and cancellation (`CANCELLED`).",
    backing := [.proven `OGMR.engine_streamKey_reuse_and_matchSlot_isolation, .proven `OGMR.engine_controlVolume_hold_and_close_unseal_exact, .proven `OGMR.engine_out_locus_fiber_isolation, .proven `OGMR.engine_normalizeMatches_ratio_exact] }

@[ogmr_spec_item operationalChannelRole 30]
def channelRoleOutNone : ChannelRoleRow :=
  { key := "roleOutNone",
    channelRole := "Terminal `OUT(NONE)` Dissipation Sink (conceptless)",
    lifecycleAndSemantics := "Collects sub-Markov deficit, conversion loss, LIF leakage, unconnected `MATCH`/`REST` spill, and Stage 3 dead-state flush. Never invokes `outChannelOpen` or `outChannelClose`.",
    adapterAuthority := "Discrete sinks emit directly to `outChannelPulse`; continuous sinks perform one logical coalesced `outChannelStream` flush per stream origin per tick at the end of Stage 2. Read-only and unrefusable: cannot consume, route `MATCH`/`REST`, modify `outLocus`, or close.",
    backing := [.proven `OGMR.engine_unhandled_unrefusable_firewall, .proven `OGMR.engine_emitUnhandled_discrete_exact_trace, .proven `OGMR.engine_flushPersistentUnhandled_firewall_and_trace] }

/-! ## 4. Tier 1 Illustrative World-Modeling Pattern Cards (Individual `@[ogmr_spec_item]`) -/

@[ogmr_spec_item worldPatternCard 10]
def worldPatternCardSc1 : WorldPatternCard :=
  { key := "sc1", patternName := "Conversion Diamond & Throttled Sensor",
    coreMechanism := "Three-measure lexicon (`mana`, `fire`, `ice`, APSP `fire → mana → ice`) over four unbounded internal edges ($B = +\\infty$): `mana` entry feeds `sensor_wet` directly, routing `MATCH` to `shock` and `REST` to `heat` then `REST` to `nova`, with persistent `StreamKey` and open-time channel bandwidth throttling ($B_{\\text{eff}} = 4$) on continuous `outChannelStream`.",
    verifiedOutcome := "Unbounded $B_{\\text{eff}} = +\\infty$ matches large finite $B_{\\text{eff}} = 10^6$ on continuous `outChannelStream`, with substep invariance (`held = 6`) across $1\\times 1, 2\\times 0.5, 4\\times 0.25$, and $\\Delta\\tau = 0$.",
    illustrates := [`OGMR.compileApsp_canonical_optimal_and_invariant, `OGMR.theorem1_capacity_continuity_and_lipschitz, `OGMR.engine_streamKey_reuse_and_matchSlot_isolation, `OGMR.engine_stepRunCore_finite_bandwidth_compliance, `OGMR.engine_dt_zero_preserves_channels] }

@[ogmr_spec_item worldPatternCard 20]
def worldPatternCardSc2 : WorldPatternCard :=
  { key := "sc2", patternName := "Ballistic Carrier, Pierce & Pulse/Stream Duality",
    coreMechanism := "Drives the same `ballistic` concept as a finite-rate `PULSE` fireball (`IN → LIF → ballistic`, $B_{\\text{eff}} = 10$) or a `CONTINUOUS` flamethrower (`IN → ballistic`, $B_{\\text{eff}} = +\\infty$) with `FLOW` aura, `MATCH` pierce, `REST` detonation/self-loop, and isolated `outLocus`.",
    verifiedOutcome := "Conserves all $100$ units across bare flight, multi-target pierce, max-range expiry, partial threshold detonation, and same-concept pulse/continuous duality.",
    illustrates := [`OGMR.controlVolume_conservation, `OGMR.engine_out_locus_fiber_isolation, `OGMR.engine_streamKey_reuse_and_matchSlot_isolation] }

@[ogmr_spec_item worldPatternCard 30]
def worldPatternCardSc3 : WorldPatternCard :=
  { key := "sc3", patternName := "Sealed Control-Volume Escrow",
    coreMechanism := "Feeds a shared LIF pool ($\\Theta = 100$) into an escrow control volume opened with zero bandwidth ($B_{\\text{eff}} = 0$) to seal held measure until host-requested channel close.",
    verifiedOutcome := "Seals held funds with zero passive flux; host-requested close unseals `100` into `MATCH` settlement (`100`) or unconnected `REST` proportional refund `(60, 40)` (not execution `Cancel`), and underfunded pools flush `60` in Stage 3.",
    illustrates := [`OGMR.controlVolume_hold_sealing, `OGMR.engine_controlVolume_hold_and_close_unseal_exact, `OGMR.engine_stage3_keepAlive_and_flush] }

@[ogmr_spec_item worldPatternCard 40]
def worldPatternCardSc4 : WorldPatternCard :=
  { key := "sc4", patternName := "Charge-and-Beam LIF Laser",
    coreMechanism := "Chains a LIF node ($\\Theta = 30, \\gamma = 0.1$) into `IntBuf(B = 10)` and `OUT` under both `FIXED` and `EXACT_SUBSTEP` crossing modes.",
    verifiedOutcome := "Derives `topologyBandwidth = 10`, keeps the beam alive after `IN` closes, and reuses one persistent laser channel (`opens = 1`).",
    illustrates := [`OGMR.lowerGraph_topoBandwidth_and_clamped_params, `OGMR.bisectLifCrossing_bounds_and_zero_leak_exact, `OGMR.engine_stage3_keepAlive_and_flush] }

@[ogmr_spec_item worldPatternCard 50]
def worldPatternCardSc5 : WorldPatternCard :=
  { key := "sc5", patternName := "Contractive Feedback Echo Loop",
    coreMechanism := "Splits flow at router `N_A` ($w = 1/2$ to `N_Pulse`; $w = 1/2, B = 20$ to LIF `N_B` with $\\Theta = 10, \\gamma = 0$) feeding back to `N_A`.",
    verifiedOutcome := "Emits an initial continuous stream delivery of `50` (`outChannelStream`) followed by nine discrete pulse echoes of `5` (`outChannelPulse`, `absorbed = 95`), then flushes the remaining `5` in Stage 3 (`held = 0`).",
    illustrates := [`OGMR.validateGraph_zeroLatencyCycles_contractive, `OGMR.engine_stepOneIntBuf_exact_law, `OGMR.engine_stepRunCore_finished_exact_conservation] }

@[ogmr_spec_item worldPatternCard 60]
def worldPatternCardSc6 : WorldPatternCard :=
  { key := "sc6", patternName := "Reversible Upkeep Shield & Rollback",
    coreMechanism := "Sets open-time $B_{\\text{eff}} = 10$ slicing $\\min(Q, 10 \\cdot \\Delta\\tau)$ ($t_{\\text{avail}} = \\Delta\\tau, D = 0$) for continuous upkeep with `REST` recoil on zero-consumption shatter close versus clean `Cancel` rollback with `cancelResidual` refund.",
    verifiedOutcome := "Distinguishes natural `DEPLETED` (`recoil = 0`), shatter close (`recoil = 30`), and `Cancel` rollback (`status = cancelled`, `upkeep = 20`, `recoil = 0`, `cancelled = 30`, `held = 0`).",
    illustrates := [`OGMR.engine_cancelRun_exact_trace, `OGMR.engine_cancelRun_zero_residual, `OGMR.controlVolume_close_unsealing, `OGMR.engine_controlVolume_hold_and_close_unseal_exact] }

@[ogmr_spec_item worldPatternCard 70]
def worldPatternCardSc7 : WorldPatternCard :=
  { key := "sc7", patternName := "Dual-Stream Coincidence Gate",
    coreMechanism := "Merges two sources (`spirit` and `lifespan`) into a shared leaky LIF node ($\\Theta = 90, \\gamma = 0.5$).",
    verifiedOutcome := "Under `FIXED` stepping, fires on `[0.5 s, 0.2 s]` coincidence (`1` summon of `90`) vs `[5 s, 1 s]` (`0` summons), and blocks repeated single-source 50-unit / 5 s input below threshold over arbitrary horizons (`summonCount = 0`).",
    illustrates := [`OGMR.Theory.continuous_lif_properties, `OGMR.Theory.bridge_pade03_local_error_and_damping, `OGMR.engine_lif_trickle_protection_exact] }

/-! ## 5. Tier 2 Interface Profiles, Abstract Objects & Interface Projection Requirements (Individual `@[ogmr_spec_item]`) -/

@[ogmr_spec_item interfaceProfile 10]
def interfaceProfileCoreMinimal : InterfaceProfileRow :=
  { key := "coreMinimal",
    profileClass := "Core Minimal Interface",
    scope := "`Context`, `Lexicon`, `Graph`, stateless 10-callback `Adapter` (5 required, 5 optional), `Execution` lifecycle (`Create`/`Step`/`Cancel`/`Release`/`GetState`), value `ChannelId`, 4 scoped callback tokens, and read-only queries.",
    statusAndRules := "Conformance classification (not a theorem-backed table entry; object and callback proofs are tracked in §§2–4): required for Core v1.0 conformance and stable across 1.x." }

@[ogmr_spec_item interfaceProfile 20]
def interfaceProfileStdAuthoring : InterfaceProfileRow :=
  { key := "stdAuthoring",
    profileClass := "Modular Authoring",
    scope := "Multi-source `Lexicon` import (diamond-idempotent), unified `GraphBuilder` (`AddNode`/`AddInstance`/`GetInstanceNode`/`AddChannel`), acyclic subgraph instance DAGs, cold-path provenance queries, 1-ULP downward weight projection, `GetLastError`, and `Clear`.",
    statusAndRules := "Conformance classification (not a theorem-backed table entry; authoring proofs are tracked in §3): required for Core v1.0 conformance; lowers into Core IR while preserving runtime callback orthogonality." }

@[ogmr_spec_item interfaceProfile 30]
def interfaceProfileJsonInterchange : InterfaceProfileRow :=
  { key := "jsonInterchange",
    profileClass := "JSON Interchange",
    scope := "`ogmr-lexicon/1.0.0` and recursive `ogmr-graph/1.0.0` (inline `subgraphs` up to depth 64, symmetric `from`/`to` endpoints, optional `id`/`lexicon` metadata), atomic `LoadJson`, and canonical `DumpJson` (lossless for lexicons, and lossless on graphs with respect to flattened topology, authored weights, node definitions, and executable behavior, omitting optional metadata and instance DAG provenance).",
    statusAndRules := "Conformance classification (not a theorem-backed table entry; codec proofs and host TCB are tracked in §3 & §6): required for Core v1.0 conformance; lexical parsing and JSON Schema validation sit at the host interchange boundary." }

@[ogmr_spec_item interfaceProfile 40]
def interfaceProfileFutureSugar : InterfaceProfileRow :=
  { key := "futureSugar",
    profileClass := "Future Extensions & Sugar",
    scope := "Higher-level builders, batch helpers, typed wrappers, and domain-specific loaders.",
    statusAndRules := "Conformance classification (not a theorem-backed table entry; lowering soundness is tracked in §3): optional outside Core conformance; must lower through validated Core flow graphs without breaking runtime invariants or callback orthogonality." }

@[ogmr_spec_item abstractObject 10]
def abstractObjectContext : AbstractObjectRow :=
  { key := "Context", objectName := "Context", profileTier := "Core",
    ownershipAndConcurrency := "Root shared handle owning memory allocation policy, step guard thresholds, and global Measure/Concept ID namespaces. Safe for concurrent shared use; remains valid as long as any dependent object holds a reference, and release order is arbitrary.",
    backing := [.proven `OGMR.ApiContract.api_createRun_preserves_contextInv, .tcb .gate4Conformance "Host memory allocator & thread-safe immutable handle sharing"] }

@[ogmr_spec_item abstractObject 20]
def abstractObjectLexicon : AbstractObjectRow :=
  { key := "Lexicon", objectName := "Lexicon", profileTier := "Core",
    ownershipAndConcurrency := "Immutable arbitrage-free vocabulary with precomputed optimal conversion routes. Lock-free concurrent reads; remains valid while any dependent builder, `Graph`, or `Execution` holds a reference, with arbitrary release order.",
    backing := [.proven `OGMR.validateLexicon_sound, .proven `OGMR.compileApsp_canonical_optimal_and_invariant, .proven `OGMR.lexicon_json_roundtrip_complete, .tcb .gate4Conformance "Thread-safe shared ownership & lock-free concurrent reads"] }

@[ogmr_spec_item abstractObject 30]
def abstractObjectGraph : AbstractObjectRow :=
  { key := "Graph", objectName := "Graph", profileTier := "Core / Authoring",
    ownershipAndConcurrency := "Immutable compiled `Graph` asset retaining authored topology, acyclic child instance dependency DAG, bidirectional provenance, and executable Core IR (compiled when `entryCount >= 1`). Reusable via `AddInstance` for any `entryCount >= 0`, executable when `entryCount >= 1`, lock-free concurrent reads, arbitrary release order. Borrowed child graphs from `InstanceInfo.graph` remain valid while the parent `Graph` is alive; retain independent ownership before storing beyond the parent's lifetime.",
    backing := [.proven `OGMR.graphBuilderBuild_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, .proven `OGMR.lowerGraph_wellTyped, .proven `OGMR.graph_json_roundtrip_complete, .proven `OGMR.ApiContract.api_createRun_rejects_zero_entry_graph, .tcb .gate4Conformance "Thread-safe shared ownership & lock-free concurrent reads", .tcb .gate4Conformance "Internal reference retention across arbitrary release orders"] }

@[ogmr_spec_item abstractObject 40]
def abstractObjectAdapter : AbstractObjectRow :=
  { key := "Adapter", objectName := "Adapter", profileTier := "Core",
    ownershipAndConcurrency := "Stateless immutable 10-callback dispatch table bound at `Execution.Create`: 5 required callbacks (`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`) and 5 optional callbacks (`inChannelOpen`, `inChannelClose`, `mergeLoci`, `diagnostic`, `cancelResidual`). Building an `Adapter` missing a required callback returns `VALIDATION_FAILED`. Safe to share across worlds and concurrent Executions with arbitrary release order.",
    backing := [.proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv, .tcb .gate4Conformance "Thread-safe shared ownership & lock-free concurrent reads"] }

@[ogmr_spec_item abstractObject 50]
def abstractObjectExecution : AbstractObjectRow :=
  { key := "Execution", objectName := "Execution", profileTier := "Core",
    ownershipAndConcurrency := "Single-owner mutable run created from an executable `Graph` (`entryCount >= 1`; 0-entry `Graph` assets return `VALIDATION_FAILED`). Receives live world state per `Step`/`Cancel`; zero-callback `Create`/`Release`; per-instance non-reentrant. In the abstract multi-run model, `GetState` returns `FINISHED` for sentinel `0` or absent/released IDs; concrete bindings must invalidate released native handles rather than dereferencing destroyed objects.",
    backing := [.proven `OGMR.channelId_allocSeq_valid_and_distinct, .proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_createRun_rejects_zero_entry_graph, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .tcb .gate4Conformance "Host runtime callback dispatch pushes/pops the owning Execution on the per-Execution active callback stack across every callback entry and exit"] }

@[ogmr_spec_item abstractObject 60]
def abstractObjectCallbackTokens : AbstractObjectRow :=
  { key := "CallbackTokens", objectName := "OpenScope / InScope / OutScope / LocusSink", profileTier := "Core",
    ownershipAndConcurrency := "Non-owning stack-frame tokens valid only in their issuing `Context` during the active open, input-step, output-step (`OUT(NONE)` mints no writable token), or `mergeLoci` callback. Calling a scoped action with an absent token returns `INVALID_ARGUMENT`, while calling with an expired token returns `INVALID_STATE`.",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, .tcb .gate4Conformance "Stack-frame host reference lifetime enforcement for scoped callback tokens"] }

@[ogmr_spec_item abstractObject 70]
def abstractObjectBuilders : AbstractObjectRow :=
  { key := "Builders", objectName := "LexiconBuilder / GraphBuilder / AdapterBuilder", profileTier := "Core / Authoring",
    ownershipAndConcurrency := "Single-owner mutable builders paired 1:1 with `Lexicon`, `Graph`, and `Adapter`. Stay intact across `Build`, reset via `Clear`, and require external synchronization. Authoring builders (`LexiconBuilder`, `GraphBuilder`) also support atomic `LoadJson` replacement (preserving prior staged authored content, and ID allocator state on `LexiconBuilder`, on failure) and read-only `GetLastError` (preserved by read-only queries such as `GetLastError`/`GetInstanceNode`; reset on entry by accepted mutable operations and populated on validation failure).",
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.builder_lastError_contract_sound, .proven `OGMR.snapExitWeightsDown_sound, .proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.graphBuilderBuild_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, .proven `OGMR.json_graph_lowering_sound, .proven `OGMR.json_builder_load_atomic_sound, .tcb .gate4Conformance "Host JSON syntax parsing & schema checking before typed AST lowering"] }

@[ogmr_spec_item bindingProjectionRule 10]
def projRuleFaithfulCore : BindingProjectionRule :=
  { key := "faithfulCore",
    title := "Faithful Core Semantics and Callback Surface",
    doc := "Preserve zero-callback `Execution.Create`/`Release`, stateless immutable `Adapter` handles with 5 required (`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, `outChannelClose`) and 5 optional (`inChannelOpen`, `inChannelClose`, `mergeLoci`, `diagnostic`, `cancelResidual`) callbacks receiving per-call world state on `Step`/`Cancel`, monotonic value `ChannelId` correlation (`0` = none), logical dissipation accounting across physical callback projections, per-Execution non-reentrancy, and all 8 status outcomes.",
    backing := [.proven `OGMR.channelId_allocSeq_valid_and_distinct, .proven `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks, .proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard] }

@[ogmr_spec_item bindingProjectionRule 20]
def projRuleGraphOrthogonality : BindingProjectionRule :=
  { key := "graphOrthogonality",
    title := "Graph Orthogonality and Locus Isolation",
    doc := "Keep runtime `Adapter` callbacks independent of subgraph instance IDs, node IDs, internal graph topology, and downstream exit weights (`FLOW`, `MATCH`, or `REST`; `budget` already excludes the `FLOW` share), and isolate upstream `inLocus` from world-owned `outLocus` ($x_{\\text{in}} \\perp x_{\\text{out}}$). Cold-path static introspection on `Graph` remains outside callbacks.",
    backing := [.proven `OGMR.authoring_builder_and_composition_sound, .proven `OGMR.graphAsset_provenance_bidirectional_sound, .proven `OGMR.engine_out_locus_fiber_isolation, .tcb .gate4Conformance "Concrete host-binding callback payloads omit subgraph instance IDs, node IDs, internal graph topology, and downstream exit weights"] }

@[ogmr_spec_item bindingProjectionRule 30]
def projRuleJsonInterchange : BindingProjectionRule :=
  { key := "jsonInterchange",
    title := "Canonical JSON Interchange and Atomic Loading",
    doc := "Implement `LoadJson` as atomic replacement on `LexiconBuilder` (supporting pre-compiled `imports`) and `GraphBuilder` (supporting external pre-compiled `Graph` assets) for `ogmr-lexicon/1.0.0` and recursive `ogmr-graph/1.0.0` (optional `id`/`lexicon` metadata, acyclic inline `subgraphs` up to depth 64, symmetric `from`/`to` endpoints). Implement `DumpJson` as canonical export — lossless for lexicons, and lossless on graphs with respect to flattened topology, authored weights, node definitions, and executable behavior (omitting optional metadata and instance DAG provenance). Accepted `LoadJson` calls reset `lastError` on entry; syntax, schema, or semantic failures preserve prior staged authored content (and ID allocator state on `LexiconBuilder`) while recording a new structured validation error in `lastError` on semantic validation failures.",
    backing := [.proven `OGMR.json_graph_lowering_sound, .proven `OGMR.json_builder_load_atomic_sound, .proven `OGMR.lexicon_json_roundtrip_complete, .proven `OGMR.graph_json_roundtrip_complete, .tcb .gate4Conformance "Host JSON syntax parsing & schema checking before typed AST lowering"] }

@[ogmr_spec_item bindingProjectionRule 40]
def projRuleProveBeforeExtending : BindingProjectionRule :=
  { key := "proveBeforeExtending",
    title := "Observable Ownership, Borrowing, and Error Boundaries",
    doc := "Preserve observable lifetime and error contracts across concrete APIs: shared immutable assets (`Context`, `Lexicon`, `Graph`, `Adapter`) remain valid under arbitrary release orders while any dependent references them; scoped callback tokens always expire on callback return (never retainable); borrowed callback payloads (`inLocus`, `outLocus`, `params`) must be copied if needed after the callback returns; a borrowed child graph (`InstanceInfo.graph`) remains valid while its parent lives and may outlive the parent only when independent ownership is retained beforehand; released `Execution` handles are invalidated rather than dereferenced; and higher-level extensions lower through validated Core flow graphs without breaking status precedence or callback isolation.",
    backing := [.proven `OGMR.extension_lowering_soundness, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, .proven `OGMR.builder_lastError_contract_sound, .tcb .gate4Conformance "Internal reference retention across arbitrary release orders", .tcb .gate4Conformance "Stack-frame host reference lifetime enforcement for scoped callback tokens"] }

/-! ## 6. Tier 2 Closed-Inductive Bijective Tables (`@[ogmr_spec_list]` — Mechanically Projected to Tier 3) -/

/-- Language-agnostic abstract status outcomes (bijective with `OGMR.ApiStatus`; mechanically projected to Tier 3). -/
@[ogmr_spec_list abstractStatus 10]
def abstractStatuses : List AbstractStatusRow := [
  { key := "ok", apiStatus := .ok, statusName := "OK",
    semantics := "Operation succeeded.",
    backing := [.proven `OGMR.engine_status_checks_exact] },
  { key := "invalidArgument", apiStatus := .invalidArgument, statusName := "INVALID_ARGUMENT",
    semantics := "Missing required input or absent scoped callback token (including on read-only `OUT(NONE)`), empty name, out-of-domain or non-finite scalar on rejected scalar domains — specifically negative threshold or leak, negative authored internal-channel bandwidth $B < 0$ (authored $B = 0$ and $+\\infty$ lower to $+\\infty$), channel weight outside `[0, 1]`, non-positive conversion rate, conversion loss outside `[0, 1)`, invalid parameter bounds (`min > max`, `NaN`, $+\\infty$ lower, or $-\\infty$ upper; parameter bounds permit $-\\infty$ lower and $+\\infty$ upper), negative or non-finite $\\Delta\\tau$, negative or non-finite `OutScope.AddMatch` gains, or non-finite builder scalars (except $+\\infty$ on authored internal bandwidth and $-\\infty$ lower / $+\\infty$ upper on parameter bounds; finite concept parameter values outside `[lo, hi]` are accepted and clamped to `[lo, hi]` during compilation; by contrast, boundary `OpenScope.SetBandwidth` treats $0$ as sealed hold and clamps $< 0$ / `NaN` / $-\\infty$ to $0$ with `BANDWIDTH_CLAMPED`, while `InScope.Supply` and `OutScope.Consume` clamp out-of-range or non-finite values with `SUPPLIED_CLAMPED` / `CONSUMED_CLAMPED`) — out-of-range 0-based positional index (unlike unknown non-zero domain IDs, which return `NOT_FOUND`), cross-Context asset or live foreign callback token, or sentinel-zero ID.",
    backing := [.proven `OGMR.builders_status_matrix_sound, .proven `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete, .proven `OGMR.ApiContract.api_cross_context_token_isolation, .tcb .gate4Conformance "Absent required input reference & scalar-domain rejection (non-finite builder scalars, Δτ, and OutScope.AddMatch gains; negative threshold, leak, authored internal bandwidth, Δτ, or OutScope.AddMatch gains; channel weight outside [0, 1]; non-positive conversion rate; conversion loss outside [0, 1); invalid parameter-range ordering min > max; authored internal bandwidth permits +∞, parameter bounds permit -∞ lower / +∞ upper, and finite concept parameters outside [lo, hi] are accepted and clamped during compilation)"] },
  { key := "invalidState", apiStatus := .invalidState, statusName := "INVALID_STATE",
    semantics := "Expired callback token (regardless of former Context), terminal `Execution` (`FINISHED`/`CANCELLED`), or action disallowed for the active callback role.",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_stepRun_and_cancelRun_terminal_rejected] },
  { key := "validationFailed", apiStatus := .validationFailed, statusName := "VALIDATION_FAILED",
    semantics := "Lexicon arbitrage cycle, empty 0-node graph, sub-Markov weight sum exceeding $1 + n \\cdot 2^{-52}$, unreachable measure conversion, non-contractive zero-latency cycle, executing a 0-entry `Graph` asset in `Execution.Create`, building an `Adapter` missing a required callback (`inChannelStep`, `outChannelOpen`, `outChannelPulse`, `outChannelStream`, or `outChannelClose`), or invalid JSON payload / cyclic subgraph references.",
    backing := [.proven `OGMR.lexiconBuilder_import_and_build_sound, .proven `OGMR.graphBuilderBuild_sound, .proven `OGMR.ApiContract.api_createRun_rejects_zero_entry_graph, .proven `OGMR.snapExitWeightsDown_sound, .proven `OGMR.builders_status_matrix_sound, .proven `OGMR.json_graph_lowering_sound] },
  { key := "alreadyExists", apiStatus := .alreadyExists, statusName := "ALREADY_EXISTS",
    semantics := "Duplicate symbol name within a Lexicon namespace, or distinct-ID name collision during atomic `Import`.",
    backing := [.proven `OGMR.lexiconBuilderImport_collision_iff, .proven `OGMR.lexiconBuilder_import_and_build_sound] },
  { key := "reentrantCall", apiStatus := .reentrantCall, statusName := "REENTRANT_CALL",
    semantics := "Control call (`Step` or `Cancel`) targeting an `Execution` that is currently executing an `Adapter` callback (directly or across nested callbacks). Custom allocator callback reentry into mutable builders belongs to Tier 3.",
    backing := [.proven `OGMR.ApiContract.api_perRun_nonReentrancy_guard, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime, .tcb .gate4Conformance "Host runtime callback dispatch pushes/pops the owning Execution on the per-Execution active callback stack across every callback entry and exit"] },
  { key := "notFound", apiStatus := .notFound, statusName := "NOT_FOUND",
    semantics := "Unknown non-zero domain ID (Measure, Concept, Node, or Instance) or absent symbol name in a read-only lookup query (out-of-range positional indices return `INVALID_ARGUMENT`).",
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
    outNone := "No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.controlVolume_conservation] },
  { key := "outAddMatch", scopedAction := .outAddMatch, action := "OutScope.AddMatch",
    inCh := "Not applicable (`outChannelPulse`/`outChannelStream` only)",
    outConcept := "Allowed (finite gain $\\ge 0$)",
    outNone := "No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .tcb .gate4Conformance "IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT`"] },
  { key := "outSetOutLocus", scopedAction := .outSetOutLocus, action := "OutScope.SetOutLocus",
    inCh := "Not applicable (`outChannelPulse`/`outChannelStream` only)",
    outConcept := "Allowed",
    outNone := "No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.engine_out_locus_fiber_isolation] },
  { key := "outClose", scopedAction := .outClose, action := "OutScope.Close",
    inCh := "Not applicable (`outChannelPulse`/`outChannelStream` only)",
    outConcept := "Allowed (`outChannelStream`: unseals $q_{\\text{after}}$, closes `BY_WORLD`; `outChannelPulse`: no-op returning `OK`)",
    outNone := "No token minted (`INVALID_ARGUMENT` on absent token; `INVALID_STATE` on expired token)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_outChannelPulse_close_noop, .proven `OGMR.engine_controlVolume_hold_and_close_unseal_exact] },
  { key := "locusWrite", scopedAction := .locusWrite, action := "LocusSink.Write",
    inCh := "Allowed (`mergeLoci` only)",
    outConcept := "Allowed (`mergeLoci` only)",
    outNone := "Allowed (`mergeLoci` only)",
    outOfScope := "`INVALID_STATE`",
    backing := [.proven `OGMR.ApiContract.scoped_callback_firewall_exact, .proven `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime] }
]

/-- Language-agnostic input clamping and diagnostic boundary table (bijective with `OGMR.DiagnosticCode`; mechanically projected to Tier 3). -/
@[ogmr_spec_list abstractFirewall 10]
def abstractSanitizationFirewall : List FirewallRow := [
  { key := "bwClamped", source := "`IN` `inChannelOpen` or `OUT(concept)` `outChannelOpen` bandwidth $B_{\\text{eff}}$",
    invalidInput := "`NaN`, $-\\infty$, or $< 0$",
    coreAction := "Clamped to $0$ (sealed hold); $+\\infty$ and default remain unbounded",
    diagCode := .bandwidthClamped, diagEvent := "BANDWIDTH_CLAMPED",
    backing := [.proven `OGMR.engine_diag_bandwidthClamped_on_open, .tcb .gate4Conformance "IEEE-754 `NaN`/`-∞` open bandwidth clamped to `0`"] },
  { key := "supClamped", source := "`IN` `inChannelStep` supplied amount",
    invalidInput := "`NaN`, $\\pm\\infty$, $< 0$, or $> \\text{budget}$",
    coreAction := "Non-finite or $< 0 \\to 0$; $> \\text{budget} \\to \\text{budget}$ ($0$ when $\\Delta\\tau = 0$)",
    diagCode := .suppliedClamped, diagEvent := "SUPPLIED_CLAMPED",
    backing := [.proven `OGMR.engine_diag_suppliedClamped_on_inStep, .proven `OGMR.engine_stepInChannel_supply_clamped, .tcb .gate4Conformance "IEEE-754 `NaN`/`±∞` supply clamped to `0`"] },
  { key := "consClamped", source := "`OUT(concept)` `outChannelPulse` / `outChannelStream` consumed amount",
    invalidInput := "`NaN`, $\\pm\\infty$, $< 0$, or $> \\text{budget}$",
    coreAction := "Non-finite or $< 0 \\to 0$; $> \\text{budget} \\to \\text{budget}$",
    diagCode := .consumedClamped, diagEvent := "CONSUMED_CLAMPED",
    backing := [.proven `OGMR.engine_diag_outStep_consumed_and_matchGain_exact, .proven `OGMR.controlVolume_adversarial_safety, .tcb .gate4Conformance "IEEE-754 `NaN`/`±∞` consumption clamped to `0`"] },
  { key := "matchClamp", source := "Gains appended during one output callback (`outChannelPulse` / `outChannelStream`)",
    invalidInput := "Negative raw gain or $\\sum g_k > 1$ within one output settlement",
    coreAction := "Clamp negative raw gains to `0`; proportionally normalize positive gains summing to $> 1$ within that settlement, preserving pairwise ratios",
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
