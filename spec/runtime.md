# OGMR Runtime Semantics (v1.0)

> Tier 1 — Flow Graphs, Boundary Channels, Four-Stage Stepping, and Walkthroughs

This document specifies how OGMR compiles directed flow graphs, advances execution on discrete steps $\Delta\tau \ge 0$, and exchanges conserved measures with an external host world through boundary channels.

See [theory.md](theory.md) for continuous mathematics, [interface.md](interface.md) for the abstract API contract, [c-api.md](c-api.md) for the native binary ABI, and [verification.md](verification.md) for Lean 4 proofs.

## Table of Contents

- [1. Core Concepts](#1-core-concepts)
- [2. Flow Graphs, Core IR Lowering, and Topological Bandwidth](#2-flow-graphs-core-ir-lowering-and-topological-bandwidth)
- [3. Channel Identity, World-Adapter Boundary, and Locus Geometry](#3-channel-identity-world-adapter-boundary-and-locus-geometry)
- [4. Four-Stage Step Pipeline and Conservation Lifecycle](#4-four-stage-step-pipeline-and-conservation-lifecycle)
- [5. World-Modeling Walkthroughs (Non-Normative)](#5-world-modeling-walkthroughs-non-normative)

---

## 1. Core Concepts

An OGMR execution couples a compiled directed flow graph to a host world through four primitives:

- **Flow Graph**: A directed multigraph of typed nodes (stateless routers, thresholded LIF accumulators, and world-action nodes) joined by weighted, capacity-bounded internal edges.
- **Boundary Channels (`IN`, `OUT(concept)`, `OUT(NONE)`)**: The interface between the runtime and the host world: external supply inputs (`IN`), control-volume action channels (`OUT(concept)`), and unrefusable dissipation sinks (`OUT(NONE)`).
- **Locus Isolation (`inLocus ⊥ outLocus`)**: Every boundary channel separates read-only upstream arrival context (`inLocus`) from persistent world-owned context (`outLocus`).
- **Four-Stage Step (`Δτ ≥ 0`, Stages 0–3)**: **Stage 0** opens automatic `IN` channels on the first step; **Stage 1** collects `IN` supplies and propagates zero-latency cascades; **Stage 2** advances finite-bandwidth pipes and `OUT(concept)` control volumes in causal wave order, then flushes coalesced `OUT(NONE)` sinks; **Stage 3** checks keep-alive conditions and flushes unreachable dead state.

```text
                 ┌───────────────────────────── Host World W (x_in ⊥ x_out) ──────────────────────────────┐
                 │                                                                                        │
  Stage 1: IN    │ inChannelOpen (opt, B_eff) -> inChannelStep (supply in [0, budget]) -> inChannelClose  │
                 ▼                                                                                        │
       ┌─── Core IR Graph (.router / .lif / .worldOut; FlowKind: CONTINUOUS | PULSE)                      │
       │         │                                                                                        │
       │         ├── Stage 2: OUT(concept) Control Volume                                                 │
       │         │     outChannelOpen(flowKind) -> outChannelPulse (PULSE, B_eff=+∞, no dTau)             │
       │         │                              or outChannelStream (CONTINUOUS or finite B_eff)          │
       │         │     -> outChannelClose (1:1 on drain/cancel; close unseals to MATCH/REST)              │
       │         │                                                                                        │
       │         └── End of Stage 2: OUT(NONE) Dissipation Sink (no outChannelOpen/outChannelClose)       │
       │               read-only outChannelPulse (discrete) / outChannelStream (coalesced cont.)          │
       │                                                                                                  │
       └───────────────────────── FLOW / MATCH / REST feedback & outLocus propagation ────────────────────┘
```

### 1.1 Boundary Channel Roles

| Channel Role | Lifecycle & Behavior | Adapter Authority |
|---|---|---|
| `IN` Supply Channel (`conceptId = none`, always `CONTINUOUS`) | Auto-opens on Tick 1 in canonical topological order via optional `inChannelOpen` with read-only `topologyBandwidth` and arrival `inLocus`. Injects continuous external measure on `inChannelStep` until closed (`inChannelClose`). | In `inChannelOpen`, sets optional `bandwidth` ($B_{\text{eff}} \in [0, +\infty]$, default $+\infty$), initial `outLocus`, or immediate `Close`. In `inChannelStep`, submits `supply` clamped to `[0, budget]` (`0` when $\Delta\tau = 0$, else $B_{\text{eff}}\Delta\tau$), optional `outLocus`, and `Close` (`BY_WORLD`). |
| `OUT(concept)` Control-Volume Channel (`conceptId = some c`) | Opens via `outChannelOpen` with graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) and isolated `inLocus`/`outLocus`. `CONTINUOUS` streams reuse their channel via `StreamKey`; `PULSE` deliveries always open an independent channel. Natural termination and cancellation pair `outChannelOpen` 1:1 with `outChannelClose`, whereas releasing an active Execution discards remaining state without Adapter callbacks. | In `outChannelOpen`, sets optional `bandwidth` ($B_{\text{eff}} \in [0, +\infty]$, default $+\infty$; $0$ = sealed hold), `outLocus`, or immediate `Close` (routing to `REST`). In `outChannelPulse` (instantaneous `PULSE` with $B_{\text{eff}} = +\infty$) or `outChannelStream`, submits `consumed` in `[0, budget]`, `matchList`, `outLocus`, and (in `outChannelStream`) `Close` (unsealing $q_{\text{after}}$; no-op in `outChannelPulse`). |
| Terminal `OUT(NONE)` Dissipation Sink (`conceptId = none`) | Collects sub-Markovian deficit, conversion loss, LIF leakage, unconnected `MATCH`/`REST` spill, and dead-state flush. Never calls `outChannelOpen` or `outChannelClose`: discrete sinks dispatch directly to `outChannelPulse`, and continuous sinks coalesce to at most one `outChannelStream` per sink per tick. | Read-only observation with no writable callback context (e.g. heat, sparks, overflow, refund). Cannot consume, add matches, set `outLocus`, or close. |

> **`supply`, `B_eff`, and `consumed`**: Every `IN` entry is a `CONTINUOUS` source; optional `inChannelOpen` sets its effective bandwidth $B_{\text{eff}} \in [0, +\infty]$ (default $+\infty$), and `inChannelStep` accepts `supply` clamped to `[0, budget]` (`0` at $\Delta\tau = 0$, else $B_{\text{eff}}\Delta\tau$). On `OUT(concept)`, `outChannelOpen` receives graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) and sets $B_{\text{eff}}$ (default $+\infty$; explicit $0$ holds buffer $Q$ sealed). Core slices $\Delta q = \min(Q, \max(0, B_{\text{eff}}\Delta\tau - \text{dischargedThisTick}))$ (or $Q$ for $B_{\text{eff}} = +\infty$), pre-splits `FLOW`, passes `budget = (1 - W_flow) * dq` to `outChannelPulse` (instantaneous `PULSE` with $B_{\text{eff}} = +\infty$, no $\Delta\tau$) or `outChannelStream`, and distributes `budget - consumed` (plus unsealed $q_{\text{after}}$ on close) across `MATCH` and `REST`.

### 1.2 Continuous-to-Discrete Mapping

| Tier 0 Continuous Primitive | Tier 1 Discrete Realization | Exactness & Error Bounds |
|---|---|---|
| Conservative Transport Conduit ($B \in (0, +\infty]$) | Zero-latency edges ($B = +\infty$) resolve synchronously during causal cascades (Stages 1–2). Finite-bandwidth pipes (`IntBuf`, $B < +\infty$) advance in Stage 2. | Exact for constant inflow (`Refill-Then-Slice`), with $(I_{\max} - I_{\min})\Delta\tau$ deviation for varying inflow. Zero-latency cycles require strict contraction ($< 1$). |
| Open-System Boundary Inflow Flux $J_{\text{in}}(t)$ | Automatic `IN` channels derive from conceptless zero-in-degree nodes, open on Tick 1 in canonical topological order as continuous streams, and isolate `inLocus` from `outLocus` ($x_{\text{in}} \perp x_{\text{out}}$). | Optional `inChannelOpen` sets $B_{\text{eff}} \in [0, +\infty]$ (default $+\infty$; $< 0$ clamps to $0$ with `BANDWIDTH_CLAMPED`) or closes immediately. `inChannelStep` submits supply clamped to `[0, budget]` (`0` at $\Delta\tau = 0$, else $B_{\text{eff}}\Delta\tau$; `SUPPLIED_CLAMPED`) and closes via `InScope.Close` (`BY_WORLD`). |
| Control-Volume 3-Exit Boundary Operator ($\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$) | `OUT(concept)` channels receive graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) in `outChannelOpen` and isolate `inLocus` from `outLocus`. Core slices $\Delta q = \min(Q, \max(0, B_{\text{eff}}\Delta\tau - \text{dischargedThisTick}))$ (or $Q$ for $B_{\text{eff}} = +\infty$), pre-splits `FLOW`, and dispatches `outChannelPulse` (`PULSE` with $B_{\text{eff}} = +\infty$, no $\Delta\tau$) or `outChannelStream` (`CONTINUOUS` or finite $B_{\text{eff}}$). | Conserves measure on every tick for any `consumed` in `[0, budget]` while enforcing aggregate per-tick discharge $\le B_{\text{eff}}\Delta\tau$; $B_{\text{eff}} = 0$ holds $Q$ sealed while open. Immediate `outChannelOpen` rejection preserves the incoming `FlowKind` and routes directly through `REST`; closing via `outChannelStream` with unsealed positive remainder unseals $q_{\text{after}}$ into `MATCH` + `REST` as a `PULSE`-origin distribution with an $O(\Delta\tau)$ closing bound. |
| Open-System Conservation Complement / Slack Flux $\Phi_{\text{diss}}(t)$ | Terminal `OUT(NONE)` dissipation sinks (`conceptId = none`) never invoke `outChannelOpen` or `outChannelClose`: discrete sinks report directly to `outChannelPulse` and continuous sinks coalesce per stream origin at the end of Stage 2 into at most one `outChannelStream` per tick. | Closes global conservation with `held = 0` on `FINISHED`. The Adapter receives read-only `(inLocus, outLocus)` with no writable callback context and cannot consume, refuse, add matches, mutate `outLocus`, or close. |
| Continuous LIF Accumulator ($\text{decay}(\gamma t)$ & first-passage $\tau_0$) | Core `.lif` nodes use a pluggable `DecayModel` (exponential $e^{-\gamma\Delta\tau}$ in floating-point runtimes; exact-rational Padé `[0/3]` reference model in Lean 4), with `FIXED` or `EXACT_SUBSTEP` crossing and scale-invariant `quantumEpsilon` dust flush. | Padé `[0/3]` gives positive monotone damping with 4th-order local error $\le (\gamma\Delta\tau)^4 / 24$. `EXACT_SUBSTEP` brackets crossings to $\Delta\tau / 2^{32}$ (exact for $\gamma \le 0$) and propagates $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$. |
| Simultaneous Continuous Multi-Stage Coupling | Stage 2 schedules work in condensation-DAG causal wave order (`OutCh(u) < IntBuf(u→v) < OutCh(v)`). Finite pipes and open sealed control volumes step at most once per positive tick; drained contractive cycles iterate synchronously. | Preserves two-stage constant-inflow pipe semigroup invariance and deterministic cycle bounds under `maxActivationsPerStep`. Zero-duration steps ($\Delta\tau = 0$) preserve open continuous channels without draining finite pipes. |

> **Formal Proof Index**: [verification.md#backing-runtime](verification.md#backing-runtime)

---

## 2. Flow Graphs, Core IR Lowering, and Topological Bandwidth

### Surface Flow Graph and Static Validation

A surface flow graph is a directed multigraph $G = (V, E)$ of typed nodes and weighted,
capacity-bounded internal edges. External `IN` and `OUT` world boundaries are derived directly
from node definitions and graph topology.

- Each node specifies a measure, activation threshold $\Theta \ge 0$, leak rate $\gamma \ge 0$,
  an optional world concept, and concept parameters.
- Each internal edge connects two nodes in $V$ with a weight, a capacity bandwidth
  $B \in (0, +\infty]$, and an optional exit kind.
- Internal nodes without a concept omit the exit kind, whereas world-action nodes partition
  outgoing edges across three disjoint exits (`FLOW` for static pre-split, `MATCH` for target
  coupling, and `REST` for the residual complement).

**Key Properties**

- **Rejection of Non-Positive Internal Bandwidth**: Both pattern validation and full graph validation reject any flow graph containing an internal
  edge with non-positive finite bandwidth ($b \le 0$), preventing stalled zero-capacity internal pipes.
  Surface authoring lowers internal bandwidth `0` to $+\infty$ before Tier 1 Core graph validation,
  so every finite bandwidth remaining in the normalized Core graph must be strictly positive.
- **Parameter Arity and Measure Whitelists**: Every validated graph satisfies $\Theta \ge 0$ and $\gamma \ge 0$ at every node. Nodes without a
  concept carry an empty parameter list. World-action nodes match their Lexicon concept's parameter
  count and use a measure accepted by that concept's whitelist.
- **Contractive Zero-Latency Subgraph**: Consider the zero-latency subgraph $G_0$ formed by positive-weight infinite-bandwidth edges
  leaving internal nodes or `FLOW` exits of world-action nodes. Static validation checks that every
  non-empty closed walk in $G_0$ has cumulative weight-times-conversion gain strictly below $1$,
  rejecting non-contractive (gain $\ge 1$) infinite-bandwidth loops at compile time. Whenever $G_0$
  is acyclic, this check accepts the graph and every directed walk in $G_0$ has length strictly
  below $|V|$.

> **Formal Proof**: [`OGMR.FlowGraph` + 3 properties → verification.md#proof-core_surface_graph](verification.md#proof-core_surface_graph)

### Three-Variant Core IR and Lowering

Compilation lowers every validated surface graph into a three-variant Core IR before
execution:

1. Router: a stateless zero-threshold internal routing node ($\Theta = 0$, no concept).
2. LIF Accumulator: a stateful Leaky Integrate-and-Fire node ($\Theta > 0$, $\gamma \ge 0$).
3. World Action (`OUT`): a zero-threshold external action node carrying clamped concept
   parameters and derived topological bandwidth.

Any surface node combining accumulation ($\Theta > 0$) with a world concept lowers into two
connected Core IR nodes: a LIF accumulator feeding a World Action node over a unit-weight
infinite-bandwidth edge.

Parallel infinite-bandwidth edges sharing source, destination, and exit combine into a single
edge summing their weights at the first edge's position. Finite-bandwidth pipes remain distinct
with separate buffers.

**Key Properties**

- **Well-Typed Lowering and Sub-Markovian Weights**: Every statically validated graph lowers to a well-typed Core IR before any Execution begins.
  Every internal edge has strictly positive bandwidth $B \in (0, +\infty]$, non-negative weight, a
  unique edge identifier, and a valid conversion route between its endpoint measures. Outgoing
  weights sum to at most $1$ per node (and per exit kind on world-action nodes). Every world-action
  node uses an allowed measure for its concept and carries parameters matching its concept's arity,
  clamped to the Lexicon's valid ranges. Every runnable graph also has at least one automatic `IN`
  entry.
- **Zero-Threshold Lowering to Stateless Router**: Any node without a concept and with zero threshold ($\Theta = 0$) lowers to a stateless router
  of the same measure, regardless of its leak rate $\gamma$.
- **Isomorphism-Equivariant Automatic IN Entry Order**: Every internal node without a concept and with zero internal in-degree becomes an automatic
  `IN` entry in a runnable graph. Compilation orders these entries by a canonical topological
  signature derived from graph structure, measures, concepts, weights, and bandwidths, preserving
  insertion order on ties. Under any graph isomorphism whose automatic `IN` entries have distinct
  signatures, the canonical entry list maps equivariantly. Lowered entry measure sequences match,
  and Stage 0 opens `IN` channels in the same measure order for both graphs.
- **Lowering Under Parallel Infinite-Bandwidth Subdivision**: Subdividing an infinite-bandwidth edge into adjacent parallel edges with the same total weight
  produces the same lowered internal edges and edge identifiers. When the surface automatic `IN`
  order is unchanged, the lowered Core IR is identical, so every Adapter observes the same execution
  and callback trace (including weighted inputs to `mergeLoci`).

> **Formal Proof**: [`OGMR.CoreNode` + 4 properties → verification.md#proof-core_ir_lowering](verification.md#proof-core_ir_lowering)

### Transitive Topological Bandwidth

Compilation derives a read-only, unit-consistent topological bandwidth hint across stateless
routers and presents it to `inChannelOpen` and `outChannelOpen`. The Adapter sets effective boundary bandwidth
$B_{\text{eff}} \in [0, +\infty]$ at open (defaulting to $+\infty$; explicit $0$ creates a sealed
hold) and reports supply or consumption during `inChannelStep`, `outChannelPulse`, and `outChannelStream`.

- Entry `IN` node: the greatest fixed-point downstream drain capacity in $[0, +\infty]$. At each
  node it takes the minimum of $B_e / w_e$ over active outgoing edges, traversing stateless
  routers recursively and scaling across measure conversions by the optimal conversion rate $R^*$.
- Action `OUT` node: the minimum of its transitive upstream supply cap and its transitive `FLOW`
  drain cap in $[0, +\infty]$. Each incoming active edge from $u$ contributes at most
  $\min(B_e, w_e S(u)) \cdot R^*(m_u \to m_v)$, yielding $+\infty$ when unthrottled and $0$ on an
  unfed pure-router cycle.

**Key Properties**

- **Topological Bandwidth Bounds and Clamped Parameters**: Every validated graph lowers so that automatic `IN` entries carry strictly positive topological
  bandwidth ($> 0$ or $+\infty$), while world-action nodes carry non-negative topological bandwidth
  ($\ge 0$ or $+\infty$). World-action parameters match their concept's arity and lie within each
  parameter's validated Lexicon range.
- **Fixed-Point Soundness and Router Splice Invariance**: Topological bandwidth compilation satisfies fixed-point soundness and structural invariance
  across arbitrary graphs. On any validated graph, the drain-capacity solver reaches the greatest
  fixed point and stays strictly positive at every slot. The supply-capacity solver extends any
  active-router fixed point to all slots and reaches the greatest fixed point on acyclic router
  subgraphs. Splicing a stateless router with unit-weight, equal-measure edges preserves both drain
  and supply bottleneck capacities. Lowering a combined threshold-and-concept node inserts a single
  unit-weight, infinite-bandwidth bridge from its LIF accumulator to its world-action node.
  End-to-end fixed-point bandwidths are also verified on acyclic conduits, combined
  threshold-and-concept nodes, fed contractive cycles, and unfed dead cycles (zero supply).
- **Parallel-Edge Linear Superposition**: Replacing two adjacent parallel outgoing edges of weights $w_1, w_2 \ge 0$ with a single
  merged edge of weight $w_1 + w_2$ preserves total allocated measure, the unallocated remainder,
  the `FLOW` allocation sum, and every sibling edge's share. The merged edge receives the sum of
  the two individual shares in both sub-Markovian ($\sum w \le 1$) and normalized ($\sum w > 1$)
  regimes.

> **Formal Proof**: [`OGMR.topoInBandwidth` + 3 properties → verification.md#proof-core_topo_bw](verification.md#proof-core_topo_bw)

---

## 3. Channel Identity, World-Adapter Boundary, and Locus Geometry

### Channel Identity and Stream Correlation

A `ChannelId` is a pure value key identifying a boundary channel within its owning Execution.
Value `0` denotes the absence of a channel; live channels receive strictly positive monotonic
identifiers (`1, 2, 3, ...`). Continuous output channels also carry a stable stream key so
repeated deliveries on the same stream reuse their open `ChannelId` across ticks.

**Key Properties**

- **Non-Zero Pairwise-Distinct Channel IDs**: Starting from any counter $\ge 1$, monotonic per-Execution allocation yields the requested
  number of strictly positive, pairwise-distinct `ChannelId` values, all disjoint from the
  absent-channel sentinel `0`.
- **StreamKey Channel Reuse and Match-Slot Isolation**: Continuous deliveries matching an open `OUT(concept)` channel's node, measure, and stream key
  reuse that channel without emitting another `outChannelOpen` callback, adding to its buffer while
  preserving its world-owned `outLocus`. Closed channels and channels with a different stream key
  are never reused for another stream. Distinct match-slot indices ($i \ne j$) always produce
  distinct downstream stream keys and terminal spill keys.

> **Formal Proof**: [`OGMR.ChannelId` + 2 properties → verification.md#proof-adapter_channel_handle](verification.md#proof-adapter_channel_handle)

### World-Adapter Boundary and Graph Orthogonality

The `Adapter` defines the boundary between the pure OGMR Core and an arbitrary Target World $W$
with context space `Locus` ($x$). Every callback receives only channel-local metadata
(`channelId`, `flowKind`, `measureId`, `conceptId`, `params`, `topologyBandwidth`, `inLocus`,
`outLocus`, and `sourceTag`), keeping the Target World decoupled from internal graph structure.

- Explicit flow kind (`CONTINUOUS` vs `PULSE`): `IN` channels are always continuous; `.lif`
  accumulators fire discrete pulses; finite internal pipes smooth flow into continuous streams;
  and closing an `OUT(concept)` channel with unsealed remainder or pulse origin emits a pulse.
- Bandwidth-sliced boundary channels: `inChannelOpen` and `outChannelOpen` set an effective channel bandwidth
  $B_{\text{eff}} \in [0, +\infty]$ (defaulting to $+\infty$; explicit $0$ holds buffer sealed),
  optional `newOutLocus`, or immediate closure. On `IN`, `inChannelStep` receives `budget = 0` when
  $\Delta\tau = 0$, else $B_{\text{eff}}\Delta\tau$ ($+\infty$ when unbounded). On `OUT(concept)`,
  Core slices $\Delta q = \min(Q, \max(0, B_{\text{eff}}\Delta\tau - \text{dischargedThisTick}))$
  (or $Q$ when $B_{\text{eff}} = +\infty$), pre-splits `FLOW`, and passes
  `budget = (1 - W_{\text{flow}})\,\Delta q` to `outChannelPulse` (instantaneous `PULSE` with
  $B_{\text{eff}} = +\infty$, no $\Delta\tau$) or `outChannelStream` (continuous streams and
  finite-bandwidth carriers).
- Paired teardown on drain and cancellation: natural termination and cancellation pair every opened
  `IN` and `OUT(concept)` channel 1:1 with `inChannelClose` and `outChannelClose`, whereas destroying an active
  Execution via `Release` intentionally discards remaining state without Adapter callbacks.
- Locus fiber separation ($x_{\text{in}} \perp x_{\text{out}}$): `inLocus` records upstream
  arrivals, while `outLocus` is a world-owned fiber writable during open and step callbacks.
  Until explicitly set, `outLocus` defaults to `inLocus`; updates to `outLocus` stay on the
  output fiber, and `outLocus` is read-only on `OUT(NONE)`.
- Unrefusable terminal dissipation: `OUT(NONE)` deliveries bypass `outChannelOpen` and `outChannelClose` and
  arrive directly at `outChannelPulse` (discrete) or `outChannelStream` (coalesced continuous) with
  `conceptId = none` and read-only context.

**Key Properties**

- **Coupled Continuous World Semigroup Invariance**: Consider a continuous Target World $W$ evolving by a two-parameter semigroup flow coupled to an
  open bandwidth-sealed channel with stationary consumption fraction $c_{\text{ratio}} \in [0, 1]$
  and normalized match gains. Splitting any interval $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$
  preserves the final world state, final channel buffer, and cumulative `FLOW`, consumed, per-target
  `MATCH`, and `REST` totals, while maintaining per-substep bandwidth compliance
  ($\le b \cdot \Delta\tau_i$) and exact open-system conservation.
- **Consistency of Core and World Contracts**: A concrete Lexicon, graph, and Adapter jointly satisfy all static validation rules, lowered
  Core IR invariants, dynamic Execution and `ChannelId` invariants, and World-Adapter laws
  (permutation-symmetric and scale-invariant locus merging, plus dimensional soundness for unbound
  concepts). The specification therefore contains no contradictory requirements.

> **Formal Proof**: [`OGMR.Adapter` + 2 properties → verification.md#proof-adapter_boundary](verification.md#proof-adapter_boundary)

### Context Locus Space and N-ary Merge Laws

When multiple measure streams merge into a shared scalar pool (a LIF accumulator, a
finite-bandwidth internal pipe, or the arrival fiber `inLocus` of a continuous `OUT` channel),
the Core invokes `mergeLoci` with positive scalar weights $\{(x_i, w_i)\}_{i=1}^N$.

Well-behaved Adapters satisfy two convex-space laws:

1. Reordering the incoming weighted entries leaves the merged locus unchanged (permutation symmetry).
2. Scaling all weights by any $\lambda > 0$ leaves the merged locus unchanged (positive 1-homogeneity).

When no custom `mergeLoci` callback is supplied, the Core falls back to `maxWeightLocus`.

**Key Properties**

- **Default Maximum-Weight Locus Selection**: On any non-empty weighted locus list, the default `maxWeightLocus` fallback selects an entry
  from the input list whose weight achieves the global maximum.
- **First-Occurrence Tie-Break**: Whenever the first entry attains the maximum weight across all entries, `maxWeightLocus`
  breaks ties in favor of that first occurrence.
- **N-ary mergeLoci Invocation Count**: Buffering inflows into a finite-bandwidth internal pipe appends raw weighted loci without
  invoking any Adapter callback. A pipe with zero discharge invokes no merge callback. On a positive
  discharge ($\Delta q > 0$), as well as on any pooled locus merge, zero or one positive-weight
  entry requires no callback, whereas two or more positive-weight entries invoke `mergeLoci` once
  with the list of positive weighted entries.

> **Formal Proof**: [`OGMR.SymmetricMergeLoci` + 3 properties → verification.md#proof-adapter_locus](verification.md#proof-adapter_locus)

### Dimensional Soundness of Unbound Concepts

Concepts with an empty measure whitelist may be instantiated on nodes carrying any
user-defined measure and unit. To preserve physical consistency under unit rescaling
($m \mapsto \lambda m$, $\lambda > 0$), an Adapter implementing an unbound concept obeys
positive 1-homogeneity:

- Scaling `topologyBandwidth` by $\lambda$ in `outChannelOpen` scales the chosen `bandwidth` by $\lambda$
  while leaving world state, `newOutLocus`, and `shouldClose` unchanged.
- Scaling `budget` by $\lambda$ in `outChannelPulse` or `outChannelStream` scales `consumed` linearly by
  $\lambda$ while keeping world state, `newOutLocus`, `matchList` hits and gains, and
  `shouldClose` unchanged.

**Key Properties**

- **Satisfiability of Scale-Invariant Adapter Laws**: A linear passthrough Adapter using the default `maxWeightLocus` fallback simultaneously
  satisfies both scale-invariant locus merging and positive 1-homogeneity for arbitrary unbound
  concepts and rational consumption fractions $k$.
- **Whole-Engine Unit-Rescaling Homogeneity**: Rescaling all measures uniformly by any $\lambda > 0$ ($m \mapsto \lambda m$) commutes with
  the entire runtime engine under both `FIXED` and `EXACT_SUBSTEP` modes. Relative dust thresholds
  (using dimensionless `quantumEpsilon`), edge allocation, and control-volume splits all scale
  linearly by $\lambda$. Any scale-invariant Adapter pairs canonically with its $\lambda$-rescaled
  counterpart so that stepping, multi-tick schedules, and cancellation produce the same Target
  World state and the $\lambda$-rescaled Execution state.

> **Formal Proof**: [`OGMR.DimensionallySoundUnbound` + 2 properties → verification.md#proof-adapter_dimensional](verification.md#proof-adapter_dimensional)

---

## 4. Four-Stage Step Pipeline and Conservation Lifecycle

### Open-System Conservation Ledger and Execution Invariant

For every measure $m$ in a compiled Lexicon, the runtime maintains five cumulative
non-negative boundary and conversion columns (`inflow`, `convIn`, `convOut`, `absorbed`, and
`unhandled`). The instantaneous held quantity (`held`) is computed directly as the sum of measure
residing in node accumulators, finite-bandwidth internal pipes, open output channel buffers, and
in-flight tokens:

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

**Key Properties**

- **Single-Step Execution Invariant Preservation**: Every Execution tick preserves the Execution invariant: exact per-measure open-system
  conservation against derived physical `held`, non-negativity across all accumulators, buffers,
  and pending dissipation channels, empty buffers on closed output channels, and strictly positive
  collision-free `ChannelId` allocation.
- **Global Thermodynamic Lyapunov Bound**: For every compiled Lexicon, lowered Core IR graph, Target World, arbitrary Adapter,
  configuration, and finite multi-tick schedule, the Lexicon's strictly positive Bellman-Ford
  valuation $V : M \to \mathbb{Q}_{>0}$ enforces the global thermodynamic Lyapunov inequality
  against derived physical `held`:
  $\sum_{m \in M} V(m)\,(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m)) \le \sum_{m \in M} V(m)\,\text{inflow}(m)$.
  Total valuation-weighted measure inside and exiting the system therefore never exceeds total
  valuation-weighted inflow.
- **Cumulative Ledger Counter Monotonicity**: All four atomic ledger transitions (external inflow, terminal unhandled dissipation,
  world-action settlement, and measure conversion) are monotonically non-decreasing across every
  cumulative counter (`inflow`, `absorbed`, `unhandled`, `convIn`, and `convOut`).
- **Zero-Callback Creation and Initial State**: Creating a fresh Execution invokes zero Adapter callbacks and leaves the Target World state
  untouched. The new Execution starts in the `ACTIVE` state with automatic `IN` entries not yet
  opened, `nextChannelId = 1`, its recorded `runId` and `sourceTag`, and all measure ledger columns
  initialized to zero.
- **Idempotent First-Tick Auto-IN Opening**: Once automatic `IN` entries have been opened on the first tick, all subsequent ticks skip entry
  opening with no state changes and no Adapter callbacks.
- **Auto-IN Open Trace and Locus Isolation**: Opening each automatic `IN` entry emits one `inChannelOpen` callback carrying its derived read-only
  `topologyBandwidth` and initial `inLocus`. If the reply specifies a negative finite bandwidth, it
  emits `BANDWIDTH_CLAMPED` clamping the effective bandwidth to $0$. If `shouldClose` is set, it
  emits `inChannelClose(BY_WORLD)` with the resolved output fiber. The created channel keeps its `inLocus`
  fixed at the initial locus, stores the clamped effective bandwidth, initializes its output fiber
  to `newOutLocus` (defaulting to `inLocus`), records `closed = rep.shouldClose`, and increments
  the Execution's `ChannelId` counter by $1$.
- **Stage-1 IN Step Trace and Clamping**: Stepping an open `IN` channel at any duration $\Delta\tau \ge 0$ (including $\Delta\tau = 0$)
  emits one `inChannelStep` callback carrying its `inLocus`, `outLocus`, and bandwidth-sliced `budget`
  ($0$ when $\Delta\tau = 0$, else $B_{\text{eff}} \cdot \Delta\tau$). It then emits
  `SUPPLIED_CLAMPED` if and only if reported supply falls outside $[0, \text{budget}]$, and
  `inChannelClose(BY_WORLD)` if and only if `shouldClose` is set. The measure's cumulative inflow
  increments by the clamped supply, while every channel's `inLocus` stays unchanged.

> **Formal Proof**: [`OGMR.MeasureLedger` + 7 properties → verification.md#proof-lifecycle_ledger](verification.md#proof-lifecycle_ledger)

### Four-Stage Tick Execution Pipeline

Each tick advances an active Execution through a four-stage pipeline over non-negative
duration $\Delta\tau \ge 0$:

- Stage 0 (Initialization and Preparation): On the first tick, opens all automatic `IN` channels
  via `inChannelOpen` in canonical topological order (receiving optional effective bandwidth $B_{\text{eff}}$,
  initial `outLocus`, or immediate close). Resets per-tick channel stepping flags and caps any
  carried token's remaining time at $\Delta\tau$ (and its active span at that remaining time).
  Fires already-charged LIF accumulators before pending tokens consume activation fuel.
- Stage 1 (External Inflows): Steps every open `IN` channel via `inChannelStep` regardless of $\Delta\tau$
  (including $\Delta\tau = 0$, where `budget = 0`). Clamps reported `supply` to $[0, \text{budget}]$,
  injects positive external measure as a strictly `CONTINUOUS` token into the entry node, keeps
  upstream `inLocus` isolated from world-owned `outLocus`, and routes positive inflows into the
  Core IR graph.
- Stage 2 (Causal Cascade and Bandwidth-Sliced Settlement): Advances ready finite-bandwidth
  internal pipes and open `OUT(concept)` channels with positive buffer in condensation-DAG causal
  rank order. Pipes accumulate weighted loci during refill and invoke `mergeLoci` once on positive
  discharge only when at least two entries have positive weight. Each `OUT(concept)` channel
  settles atomically by slicing $\Delta q$ from its buffered pool $Q$ up to its remaining per-tick
  finite bandwidth $\max(0, B_{\text{eff}}\cdot\text{availDt} - \text{dischargedThisTick})$ (or
  all of $Q$ when $B_{\text{eff}} = +\infty$), pre-splitting `FLOW`, and handing `budget` to
  `outChannelPulse` (instantaneous `PULSE` with $B_{\text{eff}} = +\infty$, no $\Delta\tau$, closing
  `DEPLETED`) or `outChannelStream` (continuous streams and finite-bandwidth carriers) while keeping
  `inLocus` and `outLocus` isolated. Held channels (remaining open with positive buffer) step at
  most once per tick, whereas drained channels remain eligible for contractive revisits within the
  same tick only while remaining per-tick finite bandwidth
  $\max(0, B_{\text{eff}}\cdot\text{availDt} - \text{dischargedThisTick})$ is strictly positive
  (or unbounded for $B_{\text{eff}} = +\infty$), bounded by activation fuel and `quantumEpsilon`;
  once a finite-bandwidth channel saturates its tick capacity, any excess refill stays buffered
  for subsequent ticks without extra callbacks. Zero-time refusals and non-consuming `MATCH`
  deliveries record visited action nodes and loci to prevent zero-time livelocks. At the end of
  Stage 2, every open continuous `OUT(NONE)` stream with positive pending measure flushes once via
  `outChannelStream` (`conceptId = none`).
- Stage 3 (Drained Closure and Termination): Closes drained discrete `OUT(concept)` channels with
  `outChannelClose(DEPLETED)` once empty. Drained continuous `OUT(concept)` channels close only when
  $\Delta\tau > 0$, preserving continuous channels across zero-time ticks. Continuous `OUT(NONE)`
  streams retire internally without callbacks. Finally, checks for remaining live work,
  transitioning the Execution to `FINISHED` and flushing any dead-state residue via `outChannelPulse`
  (`conceptId = none`) when none remains.

In `EXACT_SUBSTEP` mode, continuous tokens carry an active sub-interval within the tick, whereas
pulses have zero span. Substeps run chronologically across subthreshold pulses, LIF threshold
crossings, and input start/end boundaries. Ties favor nodes with no pending tokens at proper
upstream nodes, and then direct events over passive boundaries. Across positive decay intervals,
a leaky subthreshold LIF decays normally while upstream supply remains live, or flushes when
upstream is dead and the decayed remainder falls below the relative dust cutoff.

**Key Properties**

- **Multi-Step Execution Invariant Preservation**: Executing any finite multi-step schedule preserves the Execution invariant across all ticks
  and intervening Target World state updates.
- **ChannelId Invariant Across Step and Cancel**: Both stepping and cancelling an Execution preserve the `ChannelId` invariant: all allocated
  channel identifiers remain strictly positive, strictly below the next counter, and pairwise
  distinct.
- **Zero-Time-Step Continuous Channel Preservation**: When $\Delta\tau \le 0$ (such as a mid-frame zero-time step), Stage 3 closes only empty
  discrete `OUT(concept)` channels via `outChannelClose(DEPLETED)`, leaving every open continuous
  `OUT(concept)` channel open and unchanged. Persistent `OUT(NONE)` streams emit no callbacks during
  Stage 3 closure and remain preserved whenever any active source exists (open `IN` or `OUT`,
  non-empty internal pipe, fuel truncation/pending tokens/ready LIF, or leaking LIF). If no open
  discrete `OUT(concept)` channel is empty and an active source exists, drained-channel closure is a
  no-op emitting no callbacks.
- **Aggregate Per-Tick Finite-Bandwidth Compliance**: Across a full `stepRunCore` tick of duration `dTau` on an active Execution (including arbitrary
  Stage 2 contractive revisits and refills), every `OUT(concept)` channel with finite clamped
  bandwidth $B_{\text{eff}} = b$ satisfies
  $0 \le c.\text{dischargedThisTick} \le b \cdot \max(0, c.\text{availDt}) \le b \cdot \max(0, \Delta\tau)$
  and $c.\text{availDt} \le \max(0, \Delta\tau)$. Once a finite-bandwidth channel's per-tick
  discharge reaches its window capacity ($c.\text{dischargedThisTick} \ge b \cdot \max(0, c.\text{availDt})$
  with $c.\text{dischargedThisTick} > 0$), Stage 2 skips it (`outChReadyForStage2 c = false`) and any
  further `sliceQtyRemaining` debit is `0`, leaving excess refills buffered for subsequent ticks.

> **Formal Proof**: [`OGMR.stepRunCore` + 4 properties → verification.md#proof-lifecycle_tick](verification.md#proof-lifecycle_tick)

### Causal Wave Ordering, Queues, and Substep Precision

During Stage 2, ready internal finite-bandwidth pipes and open output channels advance in
causal rank order over the graph's condensed strongly connected components (SCCs):

1. Across every positive-weight edge $(u \to v)$ linking two distinct SCCs, topological rank
   strictly increases ($r(u) < r(v)$). An output channel at $u$ (rank $2r(u)$) therefore precedes
   the outgoing pipe $u \to v$ (rank $2r(u) + 1$), which in turn precedes any output channel or
   outgoing pipe at $v$ (rank $\ge 2r(v)$).
2. Each Stage 2 dispatch chooses the ready candidate with the smallest `(rank, priority)` key,
   so ready upstream work runs before ready downstream work.

**Key Properties**

- **Cascaded Pipe Semigroup Invariance**: Cascading two finite-bandwidth pipes $Q_1(b_1) \to Q_2(b_2)$ under constant inflow $I$ obeys
  two-stage semigroup invariance across any time split $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$.
  Running the two substeps in sequence produces the same cumulative downstream output and final
  buffer levels as a single step of duration $\Delta\tau_1 + \Delta\tau_2$.
- **Stage-2 Internal Pipe Slicing Law**: Each finite-bandwidth internal pipe integrates carried backlog and new arrivals over successive
  constant-rate intervals (exact Skorokhod refill-then-slice), splitting discharge at any backlog
  drain boundary. On positive discharge it resolves its pooled locus once, emits the scheduled
  pieces, debits the pipe buffer, and clears the tick's arrival list; on tick reset, only pipes with
  prior positive backlog receive a full-tick drain window.
- **Intra-Step LIF Crossing and 32-Step Bracketing**: In `EXACT_SUBSTEP` mode, intra-step LIF threshold crossing computation always returns a
  crossing time $\tau_0 \in [0, \max(0, \Delta\tau)]$. When leak is zero ($\gamma = 0$) and the
  threshold lies within the tick's accumulation range, $\tau_0$ solves the exact linear crossing
  equation $a_0 + \text{amt} \cdot (\tau_0 / \Delta\tau) = \Theta$. When $\gamma > 0$, 32-step
  rational bisection brackets the crossing point of the configured decay evaluator within width
  $\Delta\tau / 2^{32}$.
- **Substep Head-Token Splitting**: Splitting a pending token into a leading slice of size $a_1 \in [0, a]$ assigns amount $a_1$
  and remaining duration $\tau_0$ to the first piece (with continuous span $\tau_0$, or $0$ for an
  impulse). When $a_1 = a$ no trailing remainder is emitted; otherwise the trailing piece carries
  the remainder $a - a_1$ and unconsumed continuous active duration, conserving total measure.
- **Parallel-Edge Token Coalescing**: Coalescing compatible parallel-edge pending tokens preserves target node, measure, and
  continuous-versus-impulse kind, sums all merged amounts, and takes the maximum remaining time and
  active span across the merged tokens. Continuous LIF inputs coalesce only when they share both
  active-window endpoints and agree on whether their rejection histories are empty.
- **OUT Coalescing Cycle Boundary and Scale**: At a world-action node, parallel tokens coalesce only when they lie on the same side of the
  cycle hop-count threshold ($\ge |V|$), keeping acyclic tokens exempt from the cycle dust cutoff.
  The merged token takes the maximum reference scale over all coalesced entries, leaving the
  reference scale unchanged whenever parallel shares carry the same scale.
- **Zero-Time Resumption After Activation Truncation**: A zero-duration step ($\Delta\tau = 0$) from any active Execution (including one suspended at
  its activation limit) executes no internal finite-bandwidth pipe transfers, since every finite
  pipe has zero slice capacity at $\Delta\tau = 0$. Instantaneous zero-latency routing may still
  enqueue and process measure during the step.

> **Formal Proof**: [`OGMR.MetaTheorems.stage2_causal_rank_strict_order` + 7 properties → verification.md#proof-lifecycle_pipeline](verification.md#proof-lifecycle_pipeline)

### Termination, Keep-Alive, Sub-Epsilon Protection, and Cycle Cutoff

Whenever an active Execution finishes naturally (`FINISHED`), every boundary channel (`IN`,
`OUT(concept)`, and `OUT(NONE)`) is closed, all physical buffers and accumulators are empty
(`held = 0`), and the open-system ledger closes with zero residual for every measure $m$ in the
Lexicon:

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

To terminate on graphs with zero-time loops without losing threshold crossings, OGMR separates
fresh (clean) charge from measure already rejected during a zero-time settlement. Routers and LIF
accumulators track each node's clean balance alongside its zero-time rejection history, so
rejected measure cannot spin indefinitely while new inflow still triggers normal firing.

**Key Properties**

- **Stage-3 Keep-Alive and Dead-State Flush**: Whenever any keep-alive condition holds (including open channels, non-empty internal pipes,
  leaking charged accumulators, or pending tokens and ready LIF nodes left after
  `ACTIVATION_LIMIT_HIT` fuel truncation), Stage 3 keeps the Execution active with no changes. Once
  all keep-alive conditions clear on an active Execution, Stage 3 flushes any remaining non-leaking
  dead-state accumulators to `OUT(NONE)` and transitions to `FINISHED` with all channels closed,
  all accumulators at zero, and `held = 0`.
- **Sub-Epsilon LIF Protection Under Live Upstream**: Across a positive decay interval, a subthreshold leaky LIF accumulator with live upstream
  supply applies the decay-model loss even when its charge lies below the relative dust cutoff. When
  no live upstream supply remains and a positive relative cutoff is configured, any decayed
  remainder below the cutoff flushes to zero, updating the node's decay clock in both cases.
- **Dead-Upstream Dust Removal After Full Integration**: On a positive `EXACT_SUBSTEP` tick, the final decay pass flushes any leaky subthreshold LIF
  accumulator that falls below the relative dust cutoff with no live upstream supply, even if prior
  substeps already used the node's full decay allowance.
- **Cycle Dust Cutoff vs DAG Preservation**: On acyclic paths (fewer than $|V|$ zero-latency hops), the relative dust cutoff never
  triggers, preserving arbitrarily small slices on DAGs. Once a token reaches at least $|V|$
  zero-latency hops with a positive `quantumEpsilon` and amount strictly below
  $\varepsilon \cdot \text{refScale}$, the router flushes the entire token to `OUT(NONE)` and
  removes it from the queue.
- **Local Clean Charge at the Firing Node**: A positive LIF firing strictly reduces the firing node's positive clean-charge balance,
  including when the clean balance is smaller than the fired pulse.
- **Rejection History Across a Threshold Bridge**: Once a LIF accumulator's fresh clean charge is exhausted, any pulse fired across a unit-weight
  infinite-bandwidth bridge inherits the accumulator's zero-time rejection history. Emptying the
  accumulator clears that history.
- **Union of Rejection Histories**: Merging two positive contributions preserves the union of their zero-time rejection histories,
  even when the two histories are disjoint.
- **Rejected Inflow Preserves Zero Clean Charge**: Accumulating a token with a non-empty zero-time rejection history adds no fresh charge to a
  LIF accumulator whose clean balance is zero.
- **Global Clean Charge Across LIF Firing**: Firing a LIF accumulator never increases total clean charge (across all accumulators and
  pending tokens) on any measure, and a mixed pulse containing both fresh and rejected charge
  strictly reduces total clean charge on its measure. Whenever the firing node's clean balance is
  smaller than the pulse, every newly emitted token carries no clean credit.
- **Clean Charge Through Routers**: Routing a token through a stateless router never increases total clean charge on any measure,
  across arbitrary edge splits, finite-bandwidth pipe transfers, and cycle dust cutoffs.
- **Clean Charge Through LIF Integration**: Integrating a token into a LIF accumulator never increases total clean charge on any measure.
  A token without clean credit leaves every node's clean balance unchanged even if its rejection
  history is empty.

> **Formal Proof**: [`OGMR.engine_stepRunCore_finished_exact_conservation` + 11 properties → verification.md#proof-lifecycle_termination](verification.md#proof-lifecycle_termination)

### Cancellation, Control-Volume Hold, and Closure Unsealing

Cancelling an active Execution transitions it immediately to `CANCELLED` and closes every open
`IN`, `OUT(concept)`, and `OUT(NONE)` channel. Each previously open `IN` channel receives one
`inChannelClose(CANCELLED)` callback and each previously open `OUT(concept)` channel receives one
`outChannelClose(CANCELLED)` callback carrying its live `inLocus`, `outLocus`, and clamped concept
parameters, while continuous `OUT(NONE)` streams retire internally without calling `outChannelClose`.
No open, step, `mergeLoci`, or `onDiagnostic` callbacks are emitted, and all ledgers, node
accumulators, internal pipe buffers, pending tokens, output buffers, and physical held totals
remain frozen in place.

**Key Properties**

- **Control-Volume Hold Sealing and Closure Unsealing**: Settling a time-stepped (`isInstantPulseCh ch = false`) active `OUT(concept)` channel obeys
  hold sealing and closure unsealing. When the bandwidth-sliced discharge `p.dq = 0` (such as a
  zero-bandwidth hold `B_eff = 0` or zero-duration tick on finite `B_eff`) and `outChannelStream` keeps
  the channel open with positive buffer, the channel remains open with its entire buffer sealed,
  all other Execution buffers and ledgers stay unchanged, and Stage 2 skips that channel for the
  remainder of the tick. When `outChannelStream` requests closure (`shouldClose = true`), the channel
  closes with zero remaining buffer and is skipped thereafter; if `p.dq = 0`, zero measure is
  absorbed and the entire sealed buffer unseals directly into `MATCH` and `REST`.
- **Stage-2 Control-Volume OUT Settlement Trace**: Settling an active `OUT(concept)` channel slices
  $\Delta q = \min(Q, \max(0, B_{\text{eff}}\Delta\tau - \text{dischargedThisTick}))$ (or $Q$ when
  $B_{\text{eff}} = +\infty$), pre-splits `FLOW`, and emits one concept step callback carrying the
  post-`FLOW` `budget`, `flowWeight`, `inLocus`, and `outLocus`: `outChannelPulse` for an instantaneous
  pulse channel (`flowKind = pulse` and $B_{\text{eff}} = +\infty$, with no $\Delta\tau$), or
  `outChannelStream` otherwise. In order, this is followed by any clamping diagnostics
  (`CONSUMED_CLAMPED`, `MATCH_GAIN_CLAMPED`), any terminal `OUT(NONE)` spill callbacks (with no
  nested concept steps), and `outChannelClose` when closing (always `DEPLETED` for `outChannelPulse`, or
  `BY_WORLD` for `outChannelStream` if and only if `shouldClose` is set). The channel's `inLocus` stays
  unchanged, its output fiber updates to `newOutLocus` when provided, cumulative absorbed measure
  increments by the clamped `consumed` amount, and `dischargedThisTick` increments by $\Delta q$.

> **Formal Proof**: [`OGMR.engine_cancelRun_exact_trace` + 2 properties → verification.md#proof-lifecycle_cancel_wake](verification.md#proof-lifecycle_cancel_wake)

### Terminal Dissipation Sink, Status Guards, and Clamping

Continuous unhandled dissipation (LIF decay leakage, continuous conversion loss, or
unconnected continuous `MATCH` and `REST` spills) shares a persistent terminal `OUT(NONE)`
stream keyed by stream origin without calling `outChannelOpen` or `outChannelClose`. This includes unallocated
`REST` spills from an immediately rejected continuous `OUT` delivery. Each feed reuses the live
`OUT(NONE)` stream ID and contributes its incoming active duration clipped to the remaining tick
window.

For an immediately rejected discrete pulse, a positive `REST` spill instead emits a single
`outChannelPulse` callback (`conceptId = none`) directly without calling `outChannelOpen` or `outChannelClose`.

At the end of Stage 2, the runtime flushes every open persistent `OUT(NONE)` stream with positive
pending measure at most once per tick via `outChannelStream` (`conceptId = none`), keeps all pending
balances non-negative across ticks, and drains each flushed stream to zero regardless of the
Adapter's reply.

**Key Properties**

- **OUT(NONE) Reply Independence**: Terminal `OUT(NONE)` deliveries form an unrefusable dissipation sink. Regardless of what reply
  values (`consumed`, `newOutLocus`, `matchList`, or `shouldClose`) an Adapter returns during
  terminal `outChannelPulse` or `outChannelStream` dissipation, the Core's channel ID counter and persistent
  `OUT(NONE)` stream states remain invariant.
- **Discrete Unhandled Sink Trace**: Delivering a positive discrete unhandled spill emits one `outChannelPulse` callback on a fresh
  `OUT(NONE)` `ChannelId` (`conceptId = none`) with budget equal to the spill amount, without
  calling `outChannelOpen` or `outChannelClose`. It increments the `ChannelId` counter by $1$ and leaves
  persistent `OUT(NONE)` streams untouched.
- **Persistent Sink Flush Independence and Trace**: Flushing persistent continuous `OUT(NONE)` streams produces the same Execution state regardless
  of what reply values an Adapter returns (including negative numbers, locus changes, match reports,
  or `shouldClose`). Each open persistent `OUT(NONE)` stream with positive pending measure receives
  one coalesced `outChannelStream` callback (`conceptId = none`) per tick, with no `outChannelOpen`, `outChannelClose`,
  `mergeLoci`, or diagnostic callbacks.
- **Unhandled Accounting on Leak and Drop**: Both LIF decay leakage and dropping an unhandled or cycle-cutoff token increment the measure's
  cumulative `unhandled` ledger column by the dissipated amount.
- **Status Validation and Terminal Rejection**: Runtime entry points validate inputs and Execution status before mutating state or invoking
  any Adapter callback. Passing a negative time increment ($\Delta\tau < 0$) to step returns
  `INVALID_ARGUMENT`, while stepping or cancelling a `FINISHED` or `CANCELLED` Execution returns
  `INVALID_STATE` with no side effects.
- **Active Support of Conversion Losses**: Each measure conversion hop routes its own conversion loss to a terminal `OUT(NONE)` sink. For
  continuous flows, the persistent stream records the smaller of the token's active span and the
  available window without calling `outChannelOpen`, and its end-of-tick flush reports the longest pending
  span contributed to that stream via `outChannelStream`.
- **Active Support of Router Deficits and Dust**: A stateless router sends its unallocated weight deficit, or the full token when the cycle dust
  cutoff triggers, to the stream's terminal `OUT(NONE)` sink. Continuous feeds contribute their
  active span clipped to the available window toward the duration reported at end-of-tick
  `outChannelStream` flush.
- **Blocked OUT Feed and Terminal Channel Reuse**: When a token arrives at a world-action node already recorded in its zero-time rejection
  history, it is consumed without invoking a concept callback. Positive continuous measure allocates
  or reuses that stream's persistent `OUT(NONE)` `REST` sink with its clipped active span without
  calling `outChannelOpen`, while a positive impulse emits one `outChannelPulse` (`conceptId = none`) without
  calling `outChannelOpen` or `outChannelClose`.
- **Blocked OUT Dispatch Before Dust Cutoff**: After ready-token promotion and parallel-edge coalescing, a blocked `OUT` token takes priority
  over the cycle dust cutoff and produces the same terminal `OUT(NONE)` trace as direct blocked
  feeding. It removes the token without opening or stepping any concept channel.
- **Locus Fiber Separation (inLocus vs outLocus)**: Opening or stepping an `IN` channel and settling an `OUT(concept)` channel leave every
  channel's upstream arrival fiber (`inLocus`) unchanged, regardless of any `newOutLocus` returned
  by the Adapter. Conversely, refilling a continuous `OUT(concept)` channel updates only `inLocus`
  and preserves the channel's world-owned output fiber (`outLocus`).
- **Match-Gain Normalization and Ratio Preservation**: Match-gain clamping and normalization preserve the match list length and leave non-negative
  gains unchanged whenever their sum is at most $1$. Whenever positive gains sum above $1$,
  proportional normalization preserves pairwise ratios ($g_i' \cdot g_j = g_j' \cdot g_i$) across
  all non-negative entries.
- **Stage-1 IN Supply Clamping and Accounting**: Under any Adapter and at any duration $\Delta\tau$, stepping an open `IN` channel computes its
  bandwidth-sliced budget ($0$ when $\Delta\tau \le 0$, else $B_{\text{eff}} \cdot \Delta\tau$)
  and clamps `inChannelStep`'s reported `supply` to $[0, \text{budget}]$ (or $[0, \infty)$ when the budget
  is infinite). The measure's cumulative inflow increments by the clamped supply without altering
  other measures, and a positive clamped supply injects one continuous pending token
  (`isContinuous = true`) at the channel's effective output locus while zero clamped supply injects
  no token. Across all `IN` channels in an Execution, Stage 1 never decreases any measure's
  cumulative inflow.
- **BANDWIDTH_CLAMPED Diagnostic Condition**: During boundary channel opening, `BANDWIDTH_CLAMPED` fires (reporting `b` and clamping the
  stored channel bandwidth to `0`) if and only if the Adapter returns a negative finite bandwidth
  `rep.bandwidth = .finite b` with `b < 0`:
  1. On `inChannelOpen` (`openAutoInStep`), recording the diagnostic on the allocated `IN` channel and
     storing `clampBandwidth rep.bandwidth`;
  2. On `outChannelOpen` (`vrFeedHeadToOutChWorldRun` when `refillOutCh = none`), recording the diagnostic
     on `vr.run.nextChannelId` and storing `clampBandwidth rep.bandwidth`.
- **SUPPLIED_CLAMPED Diagnostic Condition**: During Stage 1 stepping of an open `IN` channel at any duration $\Delta\tau \ge 0$ (including
  $\Delta\tau = 0$, where `budget = .finite 0`), `SUPPLIED_CLAMPED` fires if and only if the Adapter
  reports `supply < 0` when `budget = .infinite` (clamping to `0`), or `supply < 0 ∨ supply > cap`
  when `budget = .finite cap` (clamping to `fclamp supply 0 cap`).
- **ACTIVATION_LIMIT_HIT Diagnostic Condition**: The `ACTIVATION_LIMIT_HIT` diagnostic fires (reporting the configured activation limit on
  absent channel `0`) if and only if per-tick activation fuel reaches zero while unfinished Stage 2
  work still remains.
- **OUT Step Clamping Diagnostics**: On every `OUT(concept)` channel step (`outChannelPulse` when `isPulse = true`, `outChannelStream` when
  `isPulse = false`), the runtime emits out-of-range clamping diagnostics in order:
  `CONSUMED_CLAMPED` (against the pre-split remaining `budget`), and `MATCH_GAIN_CLAMPED` (when any
  match gain is negative or positive gains sum above $1$).

> **Formal Proof**: [`OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick` + 16 properties → verification.md#proof-lifecycle_firewall](verification.md#proof-lifecycle_firewall)

---

## 5. World-Modeling Walkthroughs (Non-Normative)

> **Non-Normative Examples**: The seven scenarios below illustrate modeling patterns built on Sections 1–4 and are not normative requirements.

### 5.1 Scenario Summary

| Scenario | Graph & Channel Mechanism | Verified Outcome |
|---|---|---|
| **Conversion Diamond & Throttled Sensor** | Routes `fire → mana → ice` via canonical APSP with persistent `StreamKey`, finite pipe $B < I$, and open-time channel bandwidth pacing ($B_{\text{eff}} = 4$). | Unthrottled `outChannelPulse` matches large-$B_{\text{eff}}$ `outChannelStream` pacing, with substep invariance across $1\times 1, 2\times 0.5, 4\times 0.25$, and $\Delta\tau = 0$. |
| **Ballistic Carrier, Pierce & Pulse/Stream Duality** | Drives the same `ballistic` concept as a finite-rate `PULSE` fireball (`IN → LIF → ballistic`, $B_{\text{eff}} = 10$) or a `CONTINUOUS` flamethrower (`IN → ballistic`, $B_{\text{eff}} = +\infty$) with `FLOW` aura, `MATCH` pierce, `REST` detonation/self-loop, and isolated `outLocus`. | Preserves exact $100$-unit conservation across bare flight, multi-target pierce, max-range expiry, partial threshold detonation, and same-concept pulse/continuous duality. |
| **Sealed Control-Volume Escrow** | Feeds a shared LIF pool ($\Theta = 100$) into a control volume opened with explicit zero bandwidth ($B_{\text{eff}} = 0$) to seal held measure until settlement or close. | Seals held funds with zero passive flux, supporting exact settlement (`100`), proportional refund `(60, 40)`, and underfunded dead-state flush (`60`). |
| **Charge-and-Beam LIF Laser** | Chains `.lif` ($\Theta = 30, \gamma = 0.1$) into `IntBuf(B = 10)` and `OUT` under both `FIXED` and `EXACT_SUBSTEP` crossing modes. | Derives `topologyBandwidth = 10`, keeps the beam alive after `IN` closes, and reuses one persistent laser channel (`opens = 1`). |
| **Contractive Feedback Echo Loop** | Splits flow at router `N_A` ($w = 1/2$ to `N_Pulse`; $w = 1/2, B = 20$ to LIF `N_B` with $\Theta = 10, \gamma = 0$) feeding back to `N_A`. | Produces the deterministic echo train `[50, 5, 5, ..., 5]` (`absorbed = 95`) and flushes the remaining `5` in Stage 3 (`held = 0`). |
| **Reversible Upkeep Shield & Rollback** | Sets open-time $B_{\text{eff}} = 10$ slicing $\min(Q, 10 \cdot \Delta\tau)$ for continuous upkeep with `REST` recoil on zero-consumption shatter close versus clean `Cancel` rollback. | Distinguishes natural `DEPLETED` (`recoil = 0`), shatter close (`recoil = 30`), and `Cancel` rollback (`status = cancelled`, `upkeep = 20`, `recoil = 0`). |
| **Dual-Stream Coincidence Gate** | Merges two sources (`spirit` and `lifespan`) into a shared leaky LIF node ($\Theta = 90, \gamma = 0.5$). | Blocks repeated single-source input below the steady-state ceiling (`0`), fires on a staggered $\Delta t = 0.5$ coincidence (`90`), and decays to `0` at $\Delta t = 5$. |

> **Related Universal Theorems & Example Proofs**: [verification.md#backing-examples](verification.md#backing-examples)

### Scenario 1: Conversion Diamond and Throttled Sensor

A three-measure lexicon (`mana`, `fire`, `ice`) with indirect conversion `fire → mana → ice`
feeds a `mana` entry into a world sensor node. The sensor sets its effective channel bandwidth
$B_{\text{eff}}$ in `outChannelOpen` and reports `{ consumed := 0, matchList := [...] }` in `outChannelStream`
while Core slices by $B_{\text{eff}}$. Its `MATCH` exit drives `shock`, its `REST` exit drives
`heat`, and `heat`'s downstream `REST` exit drives `nova`.

Observed outcomes:
- Unbounded bandwidth ($B_{\text{eff}} = +\infty$) produces the same world effects (`shock = 56`,
  `heat = 14`, `nova = 3`, `unhandled = (21/2 mana, 3 fire, 1 ice)`, `held = 0`) as a large
  finite bandwidth ($B_{\text{eff}} = 10^6/\text{s}$).
- Continuous supply ($10 \cdot \Delta\tau$) keeps persistent channels open across ticks without
  close-and-reopen churn (`sensorOpens = shockOpens = heatOpens = 1`).
- Throttled bandwidth ($B_{\text{eff}} = 4/\text{s}$ under $10/\text{s}$ supply) yields the same
  world state, `held = 6`, and two reused continuous `OUT(NONE)` stream IDs (`unhandledChIds.length = 2`)
  across $1 \times 1.0$, $2 \times 0.5$, $4 \times 0.25$, and interleaved $\Delta\tau = 0$ schedules.

> **Verified Example Proof**: [`OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact` → verification.md#proof-ex1](verification.md#proof-ex1)

### Scenario 2: Ballistic Projectile, Multi-Target Pierce, and Detonation

A ballistic fireball projectile receives a `PULSE(100)` quantum from its thresholded entry
node (`outChannelOpen` observes `flowKind = .pulse` and sets `bandwidth := .finite 10`). On each tick,
Core slices $10 \cdot \Delta\tau$, pre-splits `FLOW` to a continuous healing aura, and passes the
remaining budget to `outChannelStream` while tracking live position on the persistent `outLocus` fiber
($x_{\text{in}} \perp x_{\text{out}}$). On wall, enemy, or max-range impact, `shouldClose := true`
closes the carrier and unseals remaining buffered measure as a `PULSE` into `boom` (`outChannelPulse`),
`OUT(NONE)` (`outChannelPulse`), or a fresh self-loop `ballistic` channel.

Observed outcomes:
- Both the cascaded and single-node self-loop pierce topologies sustain `heal = 8` and
  `propel = 12`, deal `36` damage to Enemy 1 and `44` to Enemy 2 via `outChannelPulse`
  ($8 + 12 + 36 + 44 = 100$), and close at distance `40`.
- The bare projectile consumes `9` for propulsion, emits `4` sparks across one reused continuous
  `OUT(NONE)` stream (`sparksChIds.length = 1`), and releases `87` on wall impact via `outChannelPulse`
  ($9 + 4 + 87 = 100$), then finishes.
- Max-range and partial-detonation runs keep the flight buffer sealed while airborne and unseal
  the unspent pool upon channel closure.
- Feeding `cBallistic` directly without a `.lif` threshold delivers `flowKind = .continuous`
  (continuous flame jet, `flameJetDmg = 100`), whereas feeding through `.lif` delivers
  `flowKind = .pulse` (discrete ballistic fireball).

> **Verified Example Proof**: [`OGMR.Examples.Ex2.ex2b_piercing_verified` → verification.md#proof-ex2](verification.md#proof-ex2)

### Scenario 3: Held Escrow and Deferred Settlement

Two independent depositor `IN` entries merge into a shared thresholded escrow pool
($\Theta = 100$) that fires `PULSE(100)` into `escrow`. In `outChannelOpen`, `escrow` returns
`{ bandwidth := .finite 0 }` to hold the `100` balance sealed (so Core slices `budget = 0` on
every `outChannelStream`). When settled or cancelled on a $\Delta\tau = 0$ tick, `outChannelStream` returns
`shouldClose := true`, unsealing the full `100` balance atomically as a `PULSE` into `pay`
(`outChannelPulse`) or `OUT(NONE)` (`outChannelPulse`).

Observed outcomes:
- Both depositors' weights merge in a single `mergeLoci` call, keeping `held = 100` sealed with
  no payout while waiting.
- Closing with a match transfers all `100` to Recipient C via `outChannelPulse` and finishes the Execution.
- Closing without matches refunds `(60, 40)` proportionally to Depositors A and B via `outChannelPulse`.
- Closing entries below $\Theta$ flushes the unreachable `60` dead-state balance back to
  Depositor A via `outChannelPulse(conceptId = none)`.

> **Verified Example Proof**: [`OGMR.Examples.Ex3.ex3_all_three_scenarios_verified` → verification.md#proof-ex3](verification.md#proof-ex3)

### Scenario 4: Charge-and-Beam LIF Laser (FIXED vs EXACT_SUBSTEP)

A two-node graph (`N_Charge` with $\Theta = 30, \gamma = 0.1$ connected via a
finite-bandwidth internal pipe $B = 10$ to `N_Laser`) demonstrates automatic boundary derivation,
transitive topological bandwidth, stream persistence, and intra-step timing.

Observed outcomes:
- Compilation derives `topologyBandwidth = 10` for both `inChannelOpen` and `outChannelOpen`, while `inChannelStep`
  supplies `15/s` dynamically and `outChannelStream` consumes `info.budget`.
- Silencing the caster at Tick 4 closes `IN` while keeping the Execution `ACTIVE` until the
  internal pipe drains all `30` units through one persistent laser channel (`laserOpens = 1`),
  preserving stream identity across empty-and-refill boundaries.
- In `EXACT_SUBSTEP` mode, an intra-step threshold crossing at $\tau_0 \in (0, 1)$ propagates
  the remaining time $1 - \tau_0$ downstream ($0 < \text{emitted} < 10$), contrasting with
  `FIXED` mode ($\text{emitted} = 10$) while maintaining ledger balance.

> **Verified Example Proof**: [`OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified` → verification.md#proof-ex4](verification.md#proof-ex4)

### Scenario 5: Contractive Echo Loop and Dead-State Flush

An automatic `IN` router (`N_In`) feeds a contractive feedback splitter (`N_A`). Half of
`N_A`'s measure ($w = 1/2, B = +\infty$) routes to a pulse action node (`N_Pulse`), while the
other half ($w = 1/2, B = 20$) flows through a finite-bandwidth pipe into a zero-leak LIF
accumulator (`N_B`, $\Theta = 10, \gamma = 0$) that feeds back ($w = 1, B = +\infty$) to `N_A`.
Supplying `100` on Tick 1 (`dt = 1/2`, closing `BY_WORLD`) produces an initial `50` delivery via
`outChannelStream` followed by nine `5`-unit echoes from `N_B` via `outChannelPulse`.

Observed outcomes:
- The loop emits the sequence `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]` (`absorbed = 95`).
- Once the residual `5` units fall below $\Theta = 10$ with no live upstream source remaining,
  Stage 3 flushes the `5`-unit remainder to `OUT(NONE)` via `outChannelPulse` (`unhandled = 5`,
  `held = 0`) and finishes the Execution.

> **Verified Example Proof**: [`OGMR.Examples.Ex5.ex5_echo_feedback_verified` → verification.md#proof-ex5](verification.md#proof-ex5)

### Scenario 6: Reversible Shield, Shatter Recoil, and Cancellation

A reversible magical barrier (`arcane_shield`) declares `bandwidth := .finite 10` in `outChannelOpen`
so Core slices $\min(Q, 10 \cdot \Delta\tau)$ upkeep per tick from a `50` mana pool while active,
with a `REST` exit connected to a recoil shock node (`shatter_nova`).

Observed outcomes:
- Natural expiry pays `50` total upkeep across `outChannelStream`, closes with `outChannelClose(DEPLETED)`,
  reverts the shield state to inactive, and deals `0` recoil damage.
- Shattering at $t = 2$ (under both $\Delta\tau = 0$ and $\Delta\tau = 1$) with `consumed := 0`
  and `shouldClose := true` pays `20` upkeep, closes with `outChannelClose(BY_WORLD)`, reverts the
  shield state, and unseals the remaining `30` as a `PULSE` into `shatter_nova` (`outChannelPulse(30)`,
  `bossRecoilDmg = 30`).
- Explicit cancellation closes with `outChannelClose(CANCELLED)`, reverts the shield state, and emits
  `0` recoil with no `outChannelStream`/`outChannelPulse` calls or downstream cascades.

> **Verified Example Proof**: [`OGMR.Examples.Ex6.ex6_reversible_modulation_verified` → verification.md#proof-ex6](verification.md#proof-ex6)

### Scenario 7: Coincidence Gate and Single-Source Rate Limiting

Two distinct measure sources (`spirit` and `lifespan`) convert into a shared leaky
coincidence gate ($\Theta = 90, \gamma = 0.5$) feeding a `summon` action node. When the gate
crosses $\Theta$, it fires `PULSE(90)` into `summon`, which settles atomically via `outChannelPulse`.

Observed outcomes:
- Staggered arrival within the temporal window ($\Delta t = 0.5\text{ s}$) crosses $\Theta$ and
  fires `summon` via `outChannelPulse` (`energy = 90`, merged provenance `["spirit", "lifespan"]`),
  whereas arrival outside the window ($\Delta t = 5\text{ s}$) decays below threshold and does
  not fire.
- Repeated single-source `spirit` bursts remain below threshold (matching the continuous
  steady-state limit $I / \gamma < \Theta$), preventing a single source from activating `summon`.

> **Verified Example Proof**: [`OGMR.Examples.Ex7.ex7_coincidence_summon_verified` → verification.md#proof-ex7](verification.md#proof-ex7)

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`; axioms: `propext`, `Classical.choice`, `Quot.sound`).*
