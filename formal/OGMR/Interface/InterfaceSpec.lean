/-!
  # OGMR.Interface.InterfaceSpec — Language-Agnostic Architectural & Abstract Interface Tables

  Single source of truth for structured tables across `spec/README.md`, `spec/runtime.md`,
  and `spec/interface.md` (zero C11 ABI details, zero `uint32_t`/`sizeof`/`*_FORCE32` leakage).
  Every entry key is cross-checked by `ogmr_spec_gen` for 100% Chinese (`zh-CN`) translation coverage.
-/

namespace OGMR.Interface.Spec

/-- Architectural stability tier entry: (key, tierBadge, document, audience, freezePolicy). -/
def stabilityTiers : List (String × String × String × String × String) := [
  ("tier0", "Tier 0 (Frozen at 1.0)",  "`theory.md`",    "Theorists, formal verifiers, core engine architects", "Pure continuous mathematical core and discretization bridge; frozen once formalization reaches 1.0."),
  ("tier1", "Tier 1 (Highly Stable)",  "`runtime.md`",   "World designers, adapter authors, runtime users",     "Discrete operational model, channel roles, and world collaboration guide; preserves all Tier 0 laws."),
  ("tier2", "Tier 2 (Core + Ext.)",    "`interface.md`", "Language binding authors & extension designers",      "Language-agnostic minimal core interface + extensible authoring/sugar profiles with lowering proofs."),
  ("tier3", "Tier 3 (Binding ABI)",    "`c-api.md`",     "C11 / FFI integrators",                               "Mechanical C11 projection (`ogmr.h`, 64-bit ABI `_Static_assert`); extensible across minor versions.")
]

/-- Continuous Theory -> Discrete Runtime correspondence table (for `runtime.md` §1):
    (key, continuousPrimitive, runtimeRealization, exactnessAndDeviation). -/
def theoryToRuntimeTable : List (String × String × String × String) := [
  ("conduit",
    "Conservative Transport Conduit ($B \\in (0, +\\infty]$)",
    "Zero-latency edges ($B = +\\infty$) resolved synchronously in Stage 1; finite-bandwidth internal pipes (`IntBuf`, $B < +\\infty$) advanced in Stage 2.",
    "Exact for constant inflow (`Refill-Then-Slice`); $(I_{\\max} - I_{\\min})\\Delta\\tau$ bound for time-varying inflow; zero-latency cycles require strict contraction ($< 1$)."),
  ("boundaryIn",
    "Open-System Boundary Inflow Flux $J_{\\text{in}}(t)$",
    "Automatic `IN` supply channels derived from concept-less zero-in-degree nodes, opened in canonical isomorphism-equivariant order on Tick 1.",
    "Adapter supplies finite measure $\\le B_{\\text{eff}}\\Delta\\tau$ per tick; $B_{\\text{eff}} = 0$ closes immediately with `BY_WORLD` to prevent zombie runs."),
  ("boundaryOut",
    "Open-System 3-Exit Boundary Operator ($\\mu_{\\text{flow}}, c, \\mu_{\\text{match}}, \\mu_{\\text{rest}}$)",
    "`OUT(concept)` world-action channels carrying `(measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`, with sealed $q_{\\text{after}}$ while open and dormant $B_{\\text{eff}} = 0$ wake support.",
    "Exact conservation on every tick; open-step buffer sealing eliminates jump discontinuities; mid-flight collision close converges as $O(\\Delta\\tau)$."),
  ("dissipation",
    "Open-System Conservation Complement / Slack Flux $\\Phi_{\\text{diss}}(t)$",
    "Unrefusable terminal `OUT(NONE)` dissipation sinks (`conceptId = none`), coalesced per stream origin at the end of Stage 2 (at most 1 step per channel per tick).",
    "Exact conservation closure (`held = 0` on `FINISHED`); Adapter observes and realizes waste/heat/overflow via `locus` but cannot refuse or delay delivery."),
  ("lif",
    "Continuous LIF Accumulator ($\\text{decay}(\\gamma t)$ & first-passage $\\tau_0$)",
    "Core IR `.lif` nodes using exact-rational Padé `[0/3]` decay kernel, selectable `FIXED` or `EXACT_SUBSTEP` intra-step crossing mode, and relative `quantumEpsilon` dust flush.",
    "Padé `[0/3]` is L-stable with universal error $\\le (\\gamma\\Delta\\tau)^4 / 24$; `EXACT_SUBSTEP` solves crossing exactly for $\\gamma \\le 0$ and produces a 32-step rational evaluator endpoint bracket ($\\Delta\\tau / 2^{32}$ width on the configured `DecayModel`) when $\\Delta\\tau > 0$, $\\text{amt} > 0$, $\\gamma > 0$, and $\\text{evalAt}(0) < \\Theta \\le \\text{evalAt}(\\Delta\\tau)$, propagating $\\Delta\\tau_{\\text{rem}} = \\Delta\\tau - \\tau_0$; dust flush is scale-invariant."),
  ("causalWave",
    "Simultaneous Continuous Multi-Stage Coupling",
    "Condensation-DAG Stage-2 causal rank wave (`OutCh(u) < IntBuf(u→v) < OutCh(v)`) with double-buffered strongly connected feedback cycles and `maxActivationsPerStep` DoS cap.",
    "Exact two-stage constant-inflow pipe semigroup invariance and strict condensation-DAG minimum-key scheduling across inter-SCC edges; cyclic feedback advances deterministically under `maxActivationsPerStep`.")
]

/-- Operational channel role guide (for `runtime.md` §3):
    (key, channelRole, lifecycleAndSemantics, adapterAuthority). -/
def operationalChannelRoles : List (String × String × String × String) := [
  ("roleIn",
    "`IN` Supply Channel (`conceptId = none`)",
    "Auto-opened on Tick 1 in canonical topological order; supplies external measure into the flow graph until closed.",
    "Authoritatively sets $B_{\\text{eff}} \\in [0, +\\infty]$ ($0$ closes immediately); supplies $[0, B_{\\text{eff}}\\Delta\\tau]$; may update `locus` or close."),
  ("roleOutConcept",
    "`OUT(concept)` Action Channel (`conceptId = some c`)",
    "Opened when measure reaches a world-action node; persists across continuous ticks via `StreamKey`; drives irreversible transfers, reversible modulations, or dormant $B_{\\text{eff}} = 0$ holds.",
    "Sets $B_{\\text{eff}} \\in [0, +\\infty]$; consumes $[0, \\text{budget}]$; emits $0..N$ dimensionless `match` shares; may update `locus`, close (unsealing $q_{\\text{after}}$), or wake via 1-bit signal."),
  ("roleOutNone",
    "Terminal `OUT(NONE)` Dissipation Sink (`conceptId = none`)",
    "Receives sub-Markovian deficit, conversion loss, LIF leakage, unconnected `MATCH`/`REST` spill, and dead-state flush; coalesced to $\\le 1$ step per sink per tick.",
    "Read-only observation and world realization (heat, sparks, overflow, refund); **cannot** set bandwidth, refuse, add matches, mutate locus, wake, or close.")
]

/-- Core Interface vs Authoring / Deferred Extension Profiles (for `interface.md` §1):
    (key, profileClass, scope, statusAndRules). -/
def interfaceProfiles : List (String × String × String × String) := [
  ("coreMinimal",
    "Core Minimal Interface",
    "`Context`, `Lexicon` registration & no-arbitrage build, direct `FlowGraph` compilation, `Run` lifecycle (`Create`, `Step`, `Cancel`, `Release`, `GetState`), first-class `Channel` (`GetRun`, `Wake`), and `Adapter` callbacks + scoped tokens.",
    "Normative core required by every language binding; stable once 1.0 ships."),
  ("stdAuthoring",
    "Standard Authoring Extensions",
    "Multi-source `LexiconImport` (diamond idempotent), reusable `Pattern` subgraphs (zero auto-`IN` permitted), and multi-instance `Composition` wiring.",
    "Formally verified in Lean (`OGMR.Interface.Authoring`) to lower losslessly to Core IR with zero origin-ID leakage."),
  ("futureSugar",
    "Future Convenience & Domain Sugar",
    "Higher-level builders, batch helpers, typed wrappers, and language-idiomatic ergonomic APIs.",
    "Must be backed by a Lean lowering proof instantiating `extension_lowering_soundness` before promotion."),
  ("deferredNonCore",
    "Deferred Non-Core Profiles (JSON & Read-Only Queries)",
    "JSON interchange schemas/helpers (`ogmr_json.h`, `spec/schemas/*.json`, `spec/vectors/*.json`) and read-only Lexicon/Graph inspection queries (e.g., symbol lookup & reflection queries).",
    "Explicitly outside the formal Core; prioritized after Core stabilization and subject to dedicated Lean formalization.")
]

/-- Language-agnostic abstract object taxonomy (for `interface.md` §2):
    (key, objectName, profileTier, ownershipAndConcurrency). -/
def abstractObjects : List (String × String × String × String) := [
  ("Context",            "Context",            "Core",      "Owns allocator policy, `maxActivationsPerStep` / `quantumEpsilon` guards, and Context-global Measure/Concept ID namespaces."),
  ("Lexicon",            "Lexicon",            "Core",      "Immutable arbitrage-free vocabulary with canonical 4-tuple all-pairs conversion routes; lock-free concurrent read sharing."),
  ("Graph",              "Graph",              "Core",      "Immutable compiled Core IR graph ($\\ge 1$ auto-`IN` entry); lock-free concurrent read sharing; internally retained by active Runs."),
  ("Run",                "Run",                "Core",      "Single-owner mutable execution instance; zero-callback `Create`/`Release`; strict per-Run non-reentrancy."),
  ("Channel",            "Channel",            "Core",      "First-class arena-owned boundary identity owned by its `Run` (valid until `Run` release; $O(1)$ owning-Run lookup; no independent refcount)."),
  ("CallbackTokens",     "OpenScope / StepScope / LocusSink", "Core", "Stack-frame-scoped non-owning tokens valid strictly during their enclosing Adapter callback invocation."),
  ("Pattern",            "Pattern",            "Authoring", "Immutable reusable pure subgraph $G = (V, E)$ permitting zero auto-`IN` entries; lock-free concurrent reads."),
  ("Builders",           "Lexicon / Pattern / Composition Builders", "Authoring", "Single-owner mutable staging builders left intact across `Build` calls; never shared concurrently without synchronization.")
]

/-- Language-agnostic abstract status outcomes (for `interface.md` §4):
    (key, statusName, semantics). -/
def abstractStatuses : List (String × String × String) := [
  ("ok",               "OK",                "Operation succeeded."),
  ("invalidArgument",  "INVALID_ARGUMENT",  "Missing required input, empty name, out-of-domain or non-finite scalar, $B \\le 0$, negative/non-finite $\\Delta\\tau$, cross-Context asset, or sentinel-zero ID."),
  ("invalidState",     "INVALID_STATE",     "Expired callback token, terminal `Run` (`FINISHED`/`CANCELLED`), closed `Channel`, or disallowed action on `IN` / terminal `OUT(NONE)`."),
  ("validationFailed", "VALIDATION_FAILED", "Lexicon arbitrage cycle, sub-Markovian weight sum $> 1$, unreachable measure conversion, non-contractive zero-latency cycle, or zero auto-`IN` entries."),
  ("alreadyExists",    "ALREADY_EXISTS",    "Duplicate symbol name within a Lexicon namespace or conflicting distinct-ID name collision during atomic `Import`."),
  ("reentrantCall",    "REENTRANT_CALL",    "Runtime control call (`Step`, `Cancel`, or `Wake`) targeting a `Run` currently executing an Adapter callback."),
  ("notFound",         "NOT_FOUND",         "Unknown non-zero Measure, Concept, Node, or Instance ID (or absent symbol in query extensions)."),
  ("outOfMemory",      "OUT_OF_MEMORY",     "Underlying memory allocator failed to satisfy an allocation request.")
]

/-- Language-agnostic scoped callback action matrix (for `interface.md` §4):
    (key, action, inCh, outConcept, outNone, outOfScope). -/
def abstractScopedMatrix : List (String × String × String × String × String × String) := [
  ("openSetLocus", "OpenScope.SetLocus",  "Allowed",                        "Allowed",                          "`INVALID_STATE`", "`INVALID_STATE`"),
  ("openClose",    "OpenScope.Close",     "Allowed (closes `BY_WORLD`)",    "Allowed (skips step → `REST`)",    "`INVALID_STATE`", "`INVALID_STATE`"),
  ("stepSetLocus", "StepScope.SetLocus",  "Allowed",                        "Allowed",                          "`INVALID_STATE`", "`INVALID_STATE`"),
  ("stepAddMatch", "StepScope.AddMatch",  "`INVALID_STATE`",                "Allowed (finite gain $\\ge 0$)",   "`INVALID_STATE`", "`INVALID_STATE`"),
  ("stepClose",    "StepScope.Close",     "Allowed (closes `BY_WORLD`)",    "Allowed (unseals $q_{\\text{after}}$)", "`INVALID_STATE`", "`INVALID_STATE`"),
  ("locusWrite",   "LocusSink.Write",     "N/A (`mergeLoci` only)",         "N/A (`mergeLoci` only)",           "N/A (`mergeLoci` only)", "`INVALID_STATE`")
]

/-- Language-agnostic numeric sanitization & diagnostic firewall (for `interface.md` §4):
    (key, source, invalidInput, coreAction, diagEvent). -/
def abstractSanitizationFirewall : List (String × String × String × String × String) := [
  ("bwClamped",   "`openChannel` effective bandwidth $B_{\\text{eff}}$", "`NaN` or $< 0$",                   "Clamped to $0$ (auto-`IN` closes immediately with `BY_WORLD`)", "BANDWIDTH_CLAMPED"),
  ("supClamped",  "`IN` `stepChannel` supplied amount",                  "`NaN`, $\\pm\\infty$, $< 0$, or $> \\text{budget}$", "Non-finite / $< 0 \\to 0$; $> \\text{budget} \\to \\text{budget}$", "SUPPLIED_CLAMPED"),
  ("consClamped", "`OUT(concept)` `stepChannel` consumed amount",        "`NaN`, $\\pm\\infty$, $< 0$, or $> \\text{budget}$", "Non-finite / $< 0 \\to 0$; $> \\text{budget} \\to \\text{budget}$", "CONSUMED_CLAMPED"),
  ("matchClamp",  "Cumulative per-step `AddMatch` gains",                "$\\sum g_k > 1$ within a step",   "Proportionally normalized to sum to $1$ preserving pairwise ratios", "MATCH_GAIN_CLAMPED"),
  ("actLimit",    "Synchronous cascade / wave activations",              "Reaches `maxActivationsPerStep`", "Remaining ready tokens and LIF nodes preserved intact for next step", "ACTIVATION_LIMIT_HIT")
]

/-- Concise world-modeling pattern quick-reference (for `runtime.md` §5):
    (key, patternName, coreMechanism, verifiedOutcome). -/
def worldPatternCards : List (String × String × String × String) := [
  ("sc1", "Conversion Diamond & Throttled Sensor",    "Canonical APSP `fire → mana → ice`, persistent `StreamKey`, finite $B < I$", "`B = +∞` equals `B = 10⁶`; substep invariance across $1\\times 1, 2\\times 0.5, 4\\times 0.25$ and $\\Delta\\tau = 0$."),
  ("sc2", "Ballistic Carrier, Pierce & Detonation",   "Finite-bandwidth flight channel (`FLOW` aura, `MATCH` pierce, `REST` detonation / self-loop)", "Exact $100$-unit conservation across bare flight, multi-target pierce, max-range, and partial threshold detonation."),
  ("sc3", "Dormant Escrow & Payload-Free Wake",       "Shared LIF pool ($\\Theta = 100$) → dormant $B_{\\text{eff}} = 0$ action woken by 1-bit `Wake`", "Zero idle polling ticks; exact settlement (`100`), proportional refund `(60, 40)`, and underfunded dead-state flush (`60`)."),
  ("sc4", "Charge-and-Beam LIF Laser",                "`.lif` ($\\Theta = 30, \\gamma = 0.1$) → `IntBuf(B = 10)` → `OUT` (`FIXED` vs `EXACT_SUBSTEP`)", "Derived `topologyBandwidth = 10`; keep-alive after `IN` close; single persistent laser channel (`opens = 1`)."),
  ("sc5", "Contractive Feedback Echo Loop",           "Router splitter `N_A` ($w = 1/2$ to `N_Pulse`, $w = 1/2, B = 20$ to LIF `N_B` ($\\Theta = 10, \\gamma = 0$) feeding back to `N_A`)", "Deterministic echo train `[50, 5, 5, ..., 5]` (`absorbed = 95`), automatic Stage-3 dead-state flush (`unhandled = 5`, `held = 0`)."),
  ("sc6", "Reversible Upkeep Shield & Rollback",      "Continuous upkeep (`10/s`) + `REST` recoil on shatter vs `Cancel` rollback", "Natural `DEPLETED` (`recoil = 0`), `Wake` shatter (`recoil = 30`), and `Cancel` clean rollback (`recoil = 0`, zero step/cascade)."),
  ("sc7", "Dual-Stream Coincidence Gate",             "Two sources (`spirit` + `lifespan`) → shared leaky LIF ($\\Theta = 90, \\gamma = 0.5$)", "Single-source steady state $I/\\gamma < \\Theta$ prevents spam (`0`); staggered window $\\Delta t = 0.5$ fires (`90`), $\\Delta t = 5$ leaks (`0`).")
]

end OGMR.Interface.Spec
