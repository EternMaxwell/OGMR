# OGMR Runtime Semantics (v1.1)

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
- **Four-Stage Step (`Δτ ≥ 0`, Stages 0–3)**: **Stage 0** opens automatic `IN` channels on the first step, resets tick discharge counters ($D \leftarrow 0$) and available windows ($t_{\text{avail}}$), and resolves carried work and already-charged LIFs; **Stage 1** collects `IN` supplies (`CONTINUOUS`), applies `FIXED`-mode LIF decay ($\Delta\tau > 0$), and resolves the zero-latency input cascade; **Stage 2** advances finite-bandwidth pipes ($\Delta\tau > 0$) and `OUT(concept)` control volumes in causal wave order (while discrete `OUT(NONE)` spills dissipate immediately), resolves remaining cascades and `EXACT_SUBSTEP` tail LIF decay ($\Delta\tau > 0$), flushes coalesced continuous `OUT(NONE)` sinks, and checks the activation limit (`diagnostic`); **Stage 3** closes drained channels, checks keep-alive conditions, and flushes unreachable dead state on termination.

```text
┌────────────────────────────── Host World W (inLocus ⊥ outLocus) ──────────────────────────────┐
│                                                                                               │
│ Stage 0: Initialization & Preparation                                                         │
│   open auto-IN on first step (inChannelOpen, B_eff) -> tick reset (D <- 0, t_avail)           │
│   -> initial cascade for carried work & already-charged LIFs                                  │
│                                                                                               │
│ Stage 1: External Inflows & Input Cascade                                                     │
│   inChannelStep (CONTINUOUS supply in [0, budget]) -> FIXED-mode LIF decay (Δτ > 0)           │
│   -> zero-latency input cascade                                                               │
│                                                                                               │
│ Stage 2: Causal Wave, Settlement & Sink Flush                                                 │
│   condensation-DAG wave: IntBuf (Δτ > 0) & OUT(concept) sliced by t_avail / D                 │
│     -> outChannelPulse (PULSE, B_eff=+∞) or outChannelStream (CONTINUOUS / finite B_eff)      │
│     -> discrete OUT(NONE) dissipates immediately upon arrival (read-only outChannelPulse)     │
│   -> remaining cascades -> EXACT_SUBSTEP tail LIF decay (Δτ > 0)                              │
│   -> logical coalesced continuous OUT(NONE) flush (outChannelStream) -> diagnostic limit      │
│                                                                                               │
│ Stage 3: Drained Closure & Termination                                                        │
│   close drained OUT(concept) (DEPLETED; continuous only when Δτ > 0)                          │
│   -> retire empty OUT(NONE) sinks -> keep-alive check & dead-state flush -> FINISHED          │
└───────────────────────────────────────────────────────────────────────────────────────────────┘
```

### 1.1 Boundary Channel Roles

| Channel Role | Lifecycle & Behavior | Settlement & Closure |
|---|---|---|
| `IN` Supply Channel (conceptless, always `CONTINUOUS`) | Derived from conceptless zero-in-degree nodes; opens on the first step in canonical topological order via `inChannelOpen` (with `entryIndex`, `entryCount`, `topologyBandwidth`, and `inLocus`), and receives continuous external supply via `inChannelStep`. | Effective bandwidth $B_{\text{eff}} \in [0, +\infty]$ (default $+\infty$; $< 0$ clamps to $0$ with `BANDWIDTH_CLAMPED`) bounds step supply to `[0, budget]` (`0` at $\Delta\tau = 0$, else $B_{\text{eff}}\Delta\tau$; `SUPPLIED_CLAMPED`). Closes via `inChannelClose` (`BY_WORLD` or `CANCELLED`). |
| `OUT(concept)` Control-Volume Channel (concept-bearing) | Opens via `outChannelOpen` with graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) and isolated `inLocus`/`outLocus`. `CONTINUOUS` streams reuse their channel via `StreamKey`; `PULSE` deliveries always open an independent channel. | Slices $\Delta q = Q$ for $B_{\text{eff}} = +\infty$ and $\Delta q = \min(Q, \max(0, B_{\text{eff}} t_{\text{avail}} - D))$ for $B_{\text{eff}} < +\infty$ ($B_{\text{eff}} = 0$ holds $Q$ sealed; see §3.2), pre-splits `FLOW`, and settles `outChannelPulse` (`PULSE`, $B_{\text{eff}} = +\infty$) or `outChannelStream` with clamped `consumed` and normalized `MATCH` shares. Pairs `outChannelOpen` 1:1 with `outChannelClose` on drain (`DEPLETED`), close (`BY_WORLD`, unsealing $q_{\text{after}}$ on stream close or routing via `REST` on open rejection), and cancellation (`CANCELLED`). |
| Terminal `OUT(NONE)` Dissipation Sink (conceptless) | Collects sub-Markov deficit, conversion loss, LIF leakage, unconnected `MATCH`/`REST` spill, and Stage 3 dead-state flush. Never invokes `outChannelOpen` or `outChannelClose`. | Discrete sinks emit directly to `outChannelPulse`; continuous sinks perform one logical coalesced `outChannelStream` flush per stream origin per tick at the end of Stage 2. Read-only and unrefusable: cannot consume, route `MATCH`/`REST`, modify `outLocus`, or close. |

### 1.2 Continuous-to-Discrete Mapping

| Tier 0 Continuous Primitive | Tier 1 Discrete Realization | Exactness & Error Bounds |
|---|---|---|
| Conservative Transport Conduit ($B \in (0, +\infty]$) | Zero-latency edges ($B = +\infty$) resolve synchronously during causal cascades (Stages 0–2). Finite-bandwidth pipes (`IntBuf`, $B < +\infty$) advance in Stage 2. | Exact for constant inflow (`Refill-Then-Slice`), with $(I_{\max} - I_{\min})\Delta\tau$ deviation for varying inflow. Zero-latency cycles require strict contraction ($< 1$). |
| Open-System Boundary Inflow Flux $J_{\text{in}}(t)$ | Automatic `IN` channels derive from conceptless zero-in-degree nodes, open on the first step in canonical topological order as `CONTINUOUS` streams, and isolate `inLocus` from `outLocus` ($x_{\text{in}} \perp x_{\text{out}}$). | Conserves all injected supply across every step ($\Delta\tau \ge 0$). `inChannelOpen` sets $B_{\text{eff}} \in [0, +\infty]$ (default $+\infty$; $< 0$ clamps to $0$ with `BANDWIDTH_CLAMPED`) or closes immediately (`BY_WORLD`); `inChannelStep` clamps supply to `[0, budget]` (`0` at $\Delta\tau = 0$, else $B_{\text{eff}}\Delta\tau$; `SUPPLIED_CLAMPED`) and optionally closes (`BY_WORLD`). |
| Control-Volume 3-Exit Boundary Operator ($\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$) | `OUT(concept)` channels open via `outChannelOpen` with graph-derived `FlowKind` (`CONTINUOUS` or `PULSE`) and isolate `inLocus` from `outLocus`. Core slices $\Delta q = Q$ when $B_{\text{eff}} = +\infty$ and $\Delta q = \min(Q, \max(0, B_{\text{eff}} t_{\text{avail}} - D))$ when $B_{\text{eff}} < +\infty$ (over current available window $t_{\text{avail}} \le \Delta\tau$ and earlier current-tick discharge $D$, where later same-tick refills may extend $t_{\text{avail}}$ up to $\Delta\tau$; see §3.2), pre-splits `FLOW`, and dispatches `outChannelPulse` (`PULSE` with $B_{\text{eff}} = +\infty$, no $\Delta\tau$) or `outChannelStream` (`CONTINUOUS` or finite $B_{\text{eff}}$). | Conserves measure on every step for any clamped `consumed` in `[0, budget]` and normalized `MATCH` gains while enforcing aggregate per-tick discharge $D \le B_{\text{eff}} t_{\text{avail}} \le B_{\text{eff}} \Delta\tau$ for finite bandwidth ($B_{\text{eff}} < +\infty$; any later same-tick refill that extends $t_{\text{avail}}$ unlocks only the incremental margin $B_{\text{eff}} t_{\text{avail}} - D$); $B_{\text{eff}} = 0$ holds $Q$ sealed while open. Immediate `outChannelOpen` close routes through `REST` preserving `FlowKind`; closing via `outChannelStream` unseals any positive remainder $q_{\text{after}}$ into `MATCH` + `REST` as a `PULSE` distribution with an $O(\Delta\tau)$ closing bound. |
| Open-System Conservation Complement / Slack Flux $\Phi_{\text{diss}}(t)$ | Terminal `OUT(NONE)` dissipation sinks (conceptless) never invoke `outChannelOpen` or `outChannelClose`: discrete sinks emit directly to `outChannelPulse` and continuous sinks perform one logical coalesced `outChannelStream` flush per stream origin per tick at the end of Stage 2. | Closes global conservation with `held = 0` on `FINISHED`. The Adapter receives read-only `(inLocus, outLocus)` and cannot consume, refuse, add matches, mutate `outLocus`, or close. |
| Continuous LIF Accumulator ($\text{decay}(\gamma t)$ & first-passage $\tau_0$) | Core LIF nodes evolve under a pluggable positive monotone `DecayModel`, with `FIXED` or `EXACT_SUBSTEP` threshold crossing and scale-invariant `quantumEpsilon` dust flush. | Preserves non-negative conservation and monotone damping (4th-order local truncation bound $\le (\gamma\Delta\tau)^4 / 24$ for the rational reference `DecayModel`). Under `EXACT_SUBSTEP`, 32-step rational bisection brackets intra-step crossings to $\Delta\tau / 2^{32}$ when $\Delta\tau > 0, I > 0, \gamma > 0$ with a bracketed crossing (and resolves crossings analytically when $\gamma = 0, \Delta\tau > 0, I > 0$), propagating remaining window $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$. |
| Simultaneous Continuous Multi-Stage Coupling | Stage 2 schedules work in condensation-DAG causal wave order (`OutCh(u) < IntBuf(u→v) < OutCh(v)` along positive-weight edges connecting distinct SCCs). Finite pipes step at most once per positive tick, finite-bandwidth control volumes enforce cumulative discharge $\le B_{\text{eff}} t_{\text{avail}}$, and drained contractive cycles iterate synchronously. | Preserves two-stage constant-inflow pipe semigroup invariance and deterministic cycle bounds under `maxActivationsPerStep`. A zero-duration step ($\Delta\tau = 0$) provides zero finite-bandwidth transfer capacity (no internal pipe transfers), still delivers zero-budget steps to open `IN` channels and honors instantaneous work / explicit closure, and protects continuous `OUT(concept)` channels from ordinary Stage 3 depletion closure. |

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

- **Rejection of Non-Positive Internal Bandwidth**: Both structural graph validation and executable graph validation reject any flow graph containing
  an internal edge with non-positive finite bandwidth ($b \le 0$), ensuring every internal edge carries
  bandwidth $B \in (0, +\infty]$ and preventing stalled zero-capacity internal pipes.
- **Parameter Arity and Measure Whitelists**: Every validated graph satisfies $\Theta \ge 0$ and $\gamma \ge 0$ at every node. Nodes without a
  concept carry an empty parameter list. World-action nodes match their Lexicon concept's parameter
  count and use a measure accepted by that concept's whitelist.
- **Contractive Zero-Latency Subgraph**: Consider the zero-latency subgraph $G_0$ formed by positive-weight infinite-bandwidth edges
  leaving internal nodes or `FLOW` exits of world-action nodes. Static validation checks that every
  non-empty closed walk in $G_0$ has cumulative weight-times-conversion gain strictly below $1$,
  rejecting non-contractive (gain $\ge 1$) infinite-bandwidth loops at compile time. Whenever $G_0$
  is acyclic, this check accepts the graph and every directed walk in $G_0$ has length strictly
  below $|V|$.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-core_surface_graph](verification.md#proof-core_surface_graph)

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
  signature derived from graph structure, measures, concepts, weights, and bandwidths, breaking
  equal-signature ties deterministically by original node-insertion order. Under any graph
  isomorphism whose automatic `IN` entries have distinct signatures, the canonical entry list maps
  equivariantly, lowered entry measure sequences match, and Stage 0 opens `IN` channels in the same
  measure order for both graphs.
- **Lowering Under Parallel Infinite-Bandwidth Subdivision**: Subdividing an infinite-bandwidth edge into adjacent parallel edges with the same total weight
  produces the same lowered internal edges and edge identifiers. When the surface automatic `IN`
  order is unchanged, the lowered Core IR is identical, so every Adapter observes the same execution
  and callback trace (including weighted inputs to `mergeLoci`).

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-core_ir_lowering](verification.md#proof-core_ir_lowering)

### Transitive Topological Bandwidth

Compilation derives a read-only, unit-consistent topological bandwidth hint across stateless
routers and presents it to `inChannelOpen` and `outChannelOpen`. The Adapter sets effective boundary bandwidth
$B_{\text{eff}} \in [0, +\infty]$ at open (defaulting to $+\infty$; explicit $0$ creates a sealed
hold) and reports supply or consumption during `inChannelStep`, `outChannelPulse`, and `outChannelStream`.

- Entry `IN` node: the greatest fixed-point downstream drain capacity in $(0, +\infty]$. At each
  node it takes the minimum of $\min(B_e, D_{\text{down}}) / w_e$ over active outgoing edges,
  where $D_{\text{down}} = D(v) / R^*(m_u \to m_v)$ when target $v$ is a stateless router and
  $+\infty$ otherwise.
- Action `OUT` node: the minimum of its transitive upstream supply cap and its transitive `FLOW`
  drain cap in $[0, +\infty]$. Each incoming active edge from $u$ contributes at most
  $\min(B_e, w_e S(u)) \cdot R^*(m_u \to m_v)$, yielding $+\infty$ when unthrottled and $0$ on an
  unfed pure-router cycle.

**Key Properties**

- **Topological Bandwidth Bounds and Clamped Parameters**: Every validated graph lowers so that automatic `IN` entries carry strictly positive topological
  bandwidth ($> 0$ or $+\infty$), while world-action nodes carry non-negative topological bandwidth
  ($\ge 0$ or $+\infty$). World-action parameters match their concept's arity and lie within each
  parameter's validated Lexicon range.
- **Fixed-Point Soundness and Router Splice Invariance**: Topological bandwidth compilation satisfies fixed-point soundness and structural invariance.
  On any validated graph, the drain-capacity solver attains the greatest fixed point with strictly
  positive capacity at every slot, and the supply-capacity solver attains the greatest fixed point
  on acyclic router subgraphs while assigning zero supply to unfed router cycles. Splicing a
  stateless router with unit-weight, equal-measure edges preserves both drain and supply bottleneck
  capacities, and lowering a combined threshold-and-concept node preserves end-to-end topological
  bandwidths via a unit-weight infinite-bandwidth bridge from its LIF accumulator to its world-action
  node.
- **Parallel-Edge Linear Superposition**: Replacing two adjacent parallel outgoing edges of weights $w_1, w_2 \ge 0$ with a single
  merged edge of weight $w_1 + w_2$ preserves total allocated measure, the unallocated remainder,
  the `FLOW` allocation sum, and every sibling edge's share. The merged edge receives the sum of
  the two individual shares in both sub-Markovian ($\sum w \le 1$) and normalized ($\sum w > 1$)
  regimes.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-core_topo_bw](verification.md#proof-core_topo_bw)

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

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-adapter_channel_handle](verification.md#proof-adapter_channel_handle)

### World-Adapter Boundary and Graph Orthogonality

The `Adapter` defines the boundary between the pure OGMR Core and an arbitrary Target World $W$
with context space `Locus` ($x$). Every callback receives only channel-local metadata
(`channelId`, `entryIndex`/`entryCount` on `inChannelOpen`, `flowKind`, `measureId`, `conceptId`,
`params`, `topologyBandwidth`, `inLocus`, `outLocus`, and `sourceTag`), keeping the Target World
decoupled from internal graph structure. No Adapter callback exposes downstream exit weights
(`FLOW`, `MATCH`, or `REST`); `budget` already excludes the static `FLOW` share. Boundary clamping
and activation-limit notifications are delivered via the `diagnostic` callback.

- Explicit flow kind (`CONTINUOUS` vs `PULSE`): `IN` channels are always continuous; LIF
  accumulators fire discrete pulses; finite internal pipes smooth flow into continuous streams;
  and closing an `OUT(concept)` channel with unsealed remainder or pulse origin emits a pulse.
- Bandwidth-sliced boundary channels: `inChannelOpen` and `outChannelOpen` set an effective channel
  bandwidth $B_{\text{eff}} \in [0, +\infty]$ (defaulting to $+\infty$; explicit $0$ holds the
  buffer sealed), an optional output-locus update, or an immediate close request. On `IN`,
  `inChannelOpen` receives 0-based `entryIndex` and `entryCount`, and `inChannelStep` receives
  `budget = 0` when $\Delta\tau = 0$, else $B_{\text{eff}} \cdot \Delta\tau$ ($+\infty$ when
  unbounded). On `OUT(concept)`, let $t_{\text{avail}} \in [0, \Delta\tau]$ be the channel's
  available tick window (initialized to $\Delta\tau$ on tick reset for open channels carrying prior
  positive buffer, or $0$ otherwise, and extended on open or refill by each arriving token's
  clipped remaining tick duration $\max(t_{\text{avail}}, \min(t_{\text{rem}}, \Delta\tau))$) and
  let $D \ge 0$ be the channel's prior cumulative discharge in the current tick. The Core slices

  $$\Delta q = \begin{cases} Q & B_{\text{eff}} = +\infty, \\ \min(Q, \max(0, B_{\text{eff}} \cdot t_{\text{avail}} - D)) & B_{\text{eff}} < +\infty, \end{cases}$$

  pre-splits `FLOW` internally, and passes only the post-`FLOW`
  `budget` $= (1 - W_{\text{flow}})\,\Delta q$ to `outChannelPulse` (instantaneous `PULSE` with
  $B_{\text{eff}} = +\infty$, no $\Delta\tau$) or `outChannelStream` (continuous streams and
  finite-bandwidth carriers). At $\Delta\tau = 0$, finite-bandwidth transfer capacity is $0$, while
  unbounded instantaneous work and explicit host closure can still run. Any match gains returned in
  `matchList` are clamped to $[0, +\infty)$ and proportionally normalized if their sum exceeds $1$
  within that single `outChannelPulse` or `outChannelStream` settlement, never across multiple
  callbacks in a tick.
- Paired teardown on drain and cancellation: natural termination and explicit cancellation pair
  every opened `IN` and `OUT(concept)` channel 1:1 with `inChannelClose` and `outChannelClose`. On
  explicit cancellation, all positive held residual measure drains into the `cancelled` ledger
  column and notifies the optional topology-agnostic `cancelResidual` callback.
- Locus fiber separation ($x_{\text{in}} \perp x_{\text{out}}$): `inLocus` records upstream
  arrivals, while `outLocus` is a world-owned fiber that open and step replies may update via
  `newOutLocus`. Until explicitly set, `outLocus` defaults to `inLocus`; updates to `outLocus` stay
  on the output fiber and never modify `inLocus`. Terminal `OUT(NONE)` deliveries observe both
  fibers without modifying channel state.
- Unrefusable terminal dissipation: `OUT(NONE)` deliveries bypass `outChannelOpen` and
  `outChannelClose`, arriving directly at `outChannelPulse` (discrete spills) or `outChannelStream`
  (one logical coalesced flush per stream origin per tick for persistent continuous sinks) with no
  concept identifier; any reply fields returned by the Adapter are ignored.

**Key Properties**

- **Coupled Continuous World Semigroup Invariance**: Consider a continuous Target World $W$ evolving by a two-parameter semigroup flow coupled to an
  open bandwidth-sealed channel with stationary consumption fraction $c_{\text{ratio}} \in [0, 1]$
  and normalized match gains. Splitting any interval $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$
  preserves the final world state, final channel buffer, and cumulative `FLOW`, consumed, per-target
  `MATCH`, and `REST` totals, while maintaining per-substep bandwidth compliance
  ($\le b \cdot \Delta\tau_i$) and exact open-system conservation.
- **Joint Satisfiability of Core and World Contracts**: Static graph validation, lowered Core IR well-typedness, initial Execution and `ChannelId`
  invariants, symmetric scale-invariant locus merging, and unbound-concept dimensional soundness are
  jointly satisfiable.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-adapter_boundary](verification.md#proof-adapter_boundary)

### Context Locus Space and N-ary Merge Laws

When multiple measure streams merge into a shared scalar pool (a LIF accumulator, a
finite-bandwidth internal pipe, or the arrival fiber `inLocus` of a continuous `OUT` channel),
the Core invokes `mergeLoci` with positive scalar weights $\{(x_i, w_i)\}_{i=1}^N$.

Three distinct properties govern locus merging:

1. **Weight scale invariance (0-homogeneity)**: scaling all weights by any $\lambda > 0$ leaves
   the merged locus unchanged,
   $M((x_1, \lambda w_1), \dots, (x_N, \lambda w_N)) = M((x_1, w_1), \dots, (x_N, w_N))$. This
   property is required for whole-engine unit-rescaling homogeneity.
2. **Optional permutation symmetry**: a custom `mergeLoci` implementation may additionally be
   invariant under arbitrary reordering of its weighted inputs.
3. **Default first-maximum-weight selector**: when no custom `mergeLoci` callback is supplied, the
   Core uses the default first-maximum-weight selector, which chooses a maximum-weight entry and
   breaks equal-weight ties deterministically in favor of the first occurrence (scale-invariant,
   but dependent on input order when weights tie).

**Key Properties**

- **Default Maximum-Weight Locus Selection**: On any non-empty weighted locus list, the default first-maximum-weight selector returns an
  entry from the input list whose weight achieves the global maximum.
- **First-Occurrence Tie-Break**: Whenever the first entry attains the maximum weight across all entries, the default
  first-maximum-weight selector breaks ties deterministically in favor of that first occurrence.
- **N-ary mergeLoci Invocation Count**: Buffering inflows into a finite-bandwidth internal pipe appends raw weighted loci without
  invoking any Adapter callback. A pipe with zero discharge invokes no merge callback. On a positive
  discharge ($\Delta q > 0$), as well as on any pooled locus merge, zero or one positive-weight
  entry requires no callback, whereas two or more positive-weight entries invoke `mergeLoci` once
  with the list of positive weighted entries.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-adapter_locus](verification.md#proof-adapter_locus)

### Dimensional Soundness of Unbound Concepts

Concepts with an empty measure whitelist may be instantiated on nodes carrying any
user-defined measure and unit. To preserve physical consistency under unit rescaling
($m \mapsto \lambda m$, $\lambda > 0$), an Adapter implementing an unbound concept obeys
positive 1-homogeneity on scalar outputs:

- Scaling `topologyBandwidth` by $\lambda$ in `outChannelOpen` scales the chosen effective
  bandwidth by $\lambda$ while leaving world state, output-locus updates, and the close decision
  unchanged.
- Scaling `budget` by $\lambda$ in `outChannelPulse` or `outChannelStream` scales `consumed`
  linearly by $\lambda$ while keeping world state, output-locus updates, `matchList` hits and
  gains, and the close decision unchanged.

**Key Properties**

- **Satisfiability of Scale-Invariant Adapter Laws**: A linear passthrough Adapter using the default first-maximum-weight selector simultaneously
  satisfies both scale-invariant locus merging and positive 1-homogeneity for arbitrary unbound
  concepts and rational consumption fractions $k$.
- **Whole-Engine Unit-Rescaling Homogeneity**: Rescaling all measures uniformly by any $\lambda > 0$ ($m \mapsto \lambda m$) commutes with
  the entire runtime engine under both `FIXED` and `EXACT_SUBSTEP` modes. Relative dust thresholds
  (using dimensionless `quantumEpsilon`), edge allocation, and control-volume splits all scale
  linearly by $\lambda$. Any Adapter with scale-invariant locus merging pairs canonically with its
  $\lambda$-rescaled counterpart so that stepping, multi-tick schedules, and cancellation produce the
  same Target World state and the $\lambda$-rescaled Execution state.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-adapter_dimensional](verification.md#proof-adapter_dimensional)

---

## 4. Four-Stage Step Pipeline and Conservation Lifecycle

### Open-System Conservation Ledger and Execution Invariant

For every measure $m$ in a compiled Lexicon, the runtime maintains six cumulative
non-negative boundary and conversion columns (`inflow`, `convIn`, `convOut`, `absorbed`,
`unhandled`, and `cancelled`). The instantaneous held quantity (`held`) is computed directly as
the sum of measure residing in node accumulators, finite-bandwidth internal pipes, open output
channel buffers, and in-flight tokens:

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{cancelled}(m) + \text{convOut}(m)$$

Each Execution is parameterized by three abstract runtime configuration parameters:

- `StepMode` (`FIXED` or `EXACT_SUBSTEP`): selects whether LIF accumulation and decay evaluate
  once across the tick (`FIXED`) or advance chronologically across intra-step threshold crossings
  and continuous active-interval boundaries (`EXACT_SUBSTEP`).
- `quantumEpsilon` ($\varepsilon \ge 0$): a dimensionless relative dust-cutoff ratio used to flush
  sub-threshold cycle fragments (after at least $|V|$ zero-latency hops) and dead-upstream
  subthreshold LIF residues below $\varepsilon$ times their reference scale.
- `maxActivationsPerStep`: a per-tick activation-fuel bound capping synchronous cascade and
  Stage 2 dispatches; exhausting this fuel while work remains pauses the tick safely and emits
  the `ACTIVATION_LIMIT_HIT` diagnostic via `diagnostic` without breaking conservation.

**Key Properties**

- **Single-Step Execution Invariant Preservation**: Every Execution tick preserves the Execution invariant: exact per-measure open-system
  conservation against derived physical `held`, non-negativity across all accumulators, buffers,
  and pending dissipation channels, empty buffers on closed output channels, and strictly positive
  collision-free `ChannelId` allocation.
- **Global Thermodynamic Lyapunov Bound**: For every compiled Lexicon, lowered Core IR graph, Target World, arbitrary Adapter,
  configuration, and finite multi-tick schedule, the Lexicon's strictly positive Bellman-Ford
  valuation $V : M \to \mathbb{Q}_{>0}$ enforces the global thermodynamic Lyapunov inequality
  against derived physical `held`:
  $\sum_{m \in M} V(m)\,(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{cancelled}(m)) \le \sum_{m \in M} V(m)\,\text{inflow}(m)$.
  Total valuation-weighted measure inside and exiting the system therefore never exceeds total
  valuation-weighted inflow.
- **Cumulative Ledger Counter Monotonicity**: All five atomic ledger transitions (external inflow, terminal unhandled dissipation,
  cancellation residual drain, world-action settlement, and measure conversion) are monotonically
  non-decreasing across every cumulative counter (`inflow`, `absorbed`, `unhandled`, `cancelled`,
  `convIn`, and `convOut`).
- **Initial Execution State Before Tick 1**: Prior to Tick 1, an initialized Execution is in the `ACTIVE` state with no Adapter callbacks
  emitted and Target World state unchanged: automatic `IN` entries are not yet opened, no channels
  are open or buffered, the `ChannelId` allocation counter starts at `1`, its recorded `runId` and
  `sourceTag` are stored, and every measure ledger column starts at zero.
- **Zero-Residual Cancellation Conservation**: Cancelling an active Execution drains all physical held measure to zero and transfers it
  atomically into the `cancelled` ledger column while preserving all other ledger columns and
  closing the six-column conservation balance with zero physical residue.
- **Idempotent First-Tick Auto-IN Opening**: After initialization on the first tick, automatic-entry opening in Stage 0 is a no-op (emitting
  no additional `inChannelOpen` callbacks and leaving state unchanged); existing open `IN` channels
  continue to participate via `inChannelStep` on every tick.
- **Auto-IN Open Trace and Locus Isolation**: Opening each automatic `IN` entry emits one `inChannelOpen` callback carrying its 0-based
  canonical `entryIndex`, total `entryCount`, derived read-only `topologyBandwidth`, and initial
  `inLocus`. If the reply specifies a negative finite bandwidth, the runtime emits
  `BANDWIDTH_CLAMPED` via `diagnostic` (with `sourceTag`) and clamps the effective bandwidth to $0$.
  If immediate closure is requested, it emits `inChannelClose(BY_WORLD)` with the resolved output
  fiber and marks the channel closed. The created channel keeps its `inLocus` fixed at the initial
  locus, stores the clamped effective bandwidth, initializes its output fiber to `newOutLocus`
  (defaulting to `inLocus`), and increments the Execution's `ChannelId` counter by $1$.
- **Stage-1 IN Step Trace and Clamping**: Stepping an open `IN` channel at any duration $\Delta\tau \ge 0$ (including $\Delta\tau = 0$)
  emits one `inChannelStep` callback carrying its `inLocus`, `outLocus`, and bandwidth-sliced `budget`
  ($0$ when $\Delta\tau = 0$, else $B_{\text{eff}} \cdot \Delta\tau$ or $+\infty$ when unbounded). It
  then emits `SUPPLIED_CLAMPED` via `diagnostic` if and only if reported supply falls outside
  $[0, \text{budget}]$ (or is negative when unbounded), and `inChannelClose(BY_WORLD)` if and only if
  closure is requested. The measure's cumulative inflow increments by the clamped supply, while every
  channel's `inLocus` stays unchanged.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lifecycle_ledger](verification.md#proof-lifecycle_ledger)

### Four-Stage Tick Execution Pipeline

Each tick advances an active Execution through a four-stage pipeline over non-negative
duration $\Delta\tau \ge 0$:

- Stage 0 (Initialization and Preparation): If automatic `IN` entries have not yet been opened,
  opens them in canonical topological order via `inChannelOpen` (receiving optional effective
  bandwidth $B_{\text{eff}} \in [0, +\infty]$, optional initial `outLocus`, or immediate closure);
  once initialized, subsequent ticks skip automatic entry opening. Resets per-tick channel stepping
  flags, per-tick discharge counters ($D \leftarrow 0$), node decay clocks, and available channel
  windows $t_{\text{avail}} \in [0, \Delta\tau]$ (setting $t_{\text{avail}} = \Delta\tau$ for open
  positive-buffer `OUT(concept)` channels and positive-backlog internal pipes, and $0$ otherwise),
  clears pending `OUT(NONE)` accumulators, and caps any carried token's remaining time at
  $\Delta\tau$ (and its active span at that remaining time). Resolves the initial zero-latency
  cascade for carried work, firing already-charged LIF accumulators before pending tokens consume
  activation fuel.
- Stage 1 (External Inflows and Input Cascade): Steps every open `IN` channel via `inChannelStep`
  for any $\Delta\tau \ge 0$ (including $\Delta\tau = 0$, where `budget` is $0$). Clamps reported
  `supply` to $[0, \text{budget}]$ (or $[0, +\infty)$ when unbounded), injects positive external
  measure as a `CONTINUOUS` token into the entry node, and keeps upstream `inLocus` isolated from
  world-owned `outLocus`. Applies whole-tick LIF decay in `FIXED` mode when $\Delta\tau > 0$, then
  resolves the zero-latency input cascade.
- Stage 2 (Causal Wave, Bandwidth-Sliced Settlement, and Sink Flush): Advances ready
  finite-bandwidth internal pipes (only when $\Delta\tau > 0$) and open `OUT(concept)` channels
  with positive buffer in condensation-DAG causal rank order, resolving zero-latency cascades after
  each dispatch. Internal pipes accumulate weighted loci during refill and invoke `mergeLoci` once
  on positive discharge only when at least two entries have positive weight. Each `OUT(concept)`
  channel settles atomically by slicing $\Delta q$ from its buffer $Q$ using its effective
  bandwidth $B_{\text{eff}}$, available window $t_{\text{avail}} \in [0, \Delta\tau]$, and earlier
  current-tick discharge $D$ (per the World-Adapter boundary law), pre-splitting `FLOW`, and delivering
  the post-`FLOW` `budget` to `outChannelPulse` (instantaneous `PULSE` with $B_{\text{eff}} = +\infty$,
  no duration parameter, closing `DEPLETED`) or `outChannelStream` (continuous streams and
  finite-bandwidth carriers) while keeping `inLocus` and `outLocus` isolated. Held channels
  (remaining open with positive buffer after settlement) step at most once per tick, whereas
  drained channels remain eligible for contractive revisits within the same tick while unbounded
  ($B_{\text{eff}} = +\infty$) or while remaining available-window capacity
  $B_{\text{eff}} \cdot t_{\text{avail}} - D$ is positive, bounded by activation fuel and
  `quantumEpsilon`. A finite-bandwidth channel whose current available-window capacity is
  exhausted ($D > 0$ and $D \ge B_{\text{eff}} \cdot t_{\text{avail}}$) is skipped with zero
  additional debit while that window remains exhausted (keeping excess buffered), whereas a
  subsequent arrival with larger remaining time can extend $t_{\text{avail}}$ on a drained
  channel (preserving the separate single-step rule for channels held after settlement). Zero-time refusals and non-consuming `MATCH` deliveries record
  visited action nodes and loci to prevent zero-time livelocks. After the wave, resolves any
  remaining cascade, applies exact-substep tail LIF decay in `EXACT_SUBSTEP` mode when
  $\Delta\tau > 0$, performs one logical coalesced `outChannelStream` flush per stream origin per
  tick for every open persistent continuous `OUT(NONE)` sink with positive pending measure, and
  reports `ACTIVATION_LIMIT_HIT` via `diagnostic` if activation fuel reached zero while unfinished
  work remains.
- Stage 3 (Drained Closure and Termination): Closes drained discrete `OUT(concept)` channels with
  `outChannelClose(DEPLETED)` once empty. A drained continuous `OUT(concept)` channel closes via
  `outChannelClose(DEPLETED)` if and only if $\Delta\tau > 0$ and either no further feed is
  possible (no open `IN` channel, positive-backlog internal pipe, positive-buffer open
  `OUT(concept)` channel, or upstream truncation/pending work) or the channel was not fed during
  the current tick without upstream truncation (activation-limit hit, pending tokens, or ready LIF
  nodes); zero-duration steps ($\Delta\tau = 0$) therefore protect open continuous `OUT(concept)`
  channels from ordinary depletion closure. Empty persistent `OUT(NONE)` sinks retire internally
  without callbacks when no active source remains (including leaking charged LIF accumulators), or
  when $\Delta\tau > 0$ and unfed without upstream truncation. Finally, after drained closure and
  empty sink retirement, evaluates keep-alive liveness; when no live work remains, flushes any
  remaining non-leaking dead-state accumulator residue to terminal `OUT(NONE)` via
  `outChannelPulse` and transitions the Execution to `FINISHED`.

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
- **Zero-Duration Continuous Channel Preservation**: On a zero-duration step ($\Delta\tau = 0$), Stage 3 closes only empty discrete `OUT(concept)`
  channels via `outChannelClose(DEPLETED)`, protecting drained continuous `OUT(concept)` channels
  from ordinary depletion closure so every open continuous `OUT(concept)` channel remains open and
  unchanged. Empty persistent `OUT(NONE)` sinks emit no callbacks during Stage 3, remain preserved
  whenever any active source exists (an open `IN` channel, a remaining open `OUT(concept)` channel
  after discrete depletion closure, a non-empty internal pipe, activation fuel truncation, pending
  tokens, a ready LIF node, or a charged leaking LIF accumulator), and retire internally when no
  active source remains. If no open discrete
  `OUT(concept)` channel is empty and an active source exists, Stage 3 closure is a no-op emitting no
  callbacks.
- **Aggregate Per-Tick Finite-Bandwidth Compliance**: Across a full tick of duration $\Delta\tau \ge 0$ on an active Execution (including arbitrary
  Stage 2 contractive revisits and refills), every `OUT(concept)` channel with finite effective
  bandwidth $B_{\text{eff}} < +\infty$, available window $t_{\text{avail}} \in [0, \Delta\tau]$, and
  cumulative per-tick discharge $D$ satisfies
  $0 \le D \le B_{\text{eff}} \cdot t_{\text{avail}} \le B_{\text{eff}} \cdot \Delta\tau$. A
  finite-bandwidth channel whose current available-window capacity is exhausted ($D > 0$ and
  $D \ge B_{\text{eff}} \cdot t_{\text{avail}}$) is skipped by Stage 2 with zero additional debit
  while that window remains exhausted (keeping excess buffered), whereas a subsequent arrival with
  larger remaining time can extend $t_{\text{avail}}$ on a drained channel (preserving the separate
  single-step rule for channels held with positive buffer after settlement).

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lifecycle_tick](verification.md#proof-lifecycle_tick)

### Causal Wave Ordering, Queues, and Substep Precision

During Stage 2, ready internal finite-bandwidth pipes and open output channels advance in
deterministic causal rank order over the graph's condensed strongly connected components (SCCs):

1. Across every positive-weight edge $(u \to v)$ linking two distinct SCCs, topological rank
   strictly increases ($r(u) < r(v)$). An output channel at $u$ (rank $2r(u)$) therefore precedes
   the outgoing pipe $u \to v$ (rank $2r(u) + 1$), which in turn precedes any output channel or
   outgoing pipe at $v$ (rank $\ge 2r(v)$).
2. A finite-bandwidth internal pipe is eligible for Stage 2 dispatch if and only if $\Delta\tau > 0$,
   it has not previously been dispatched in the current tick, its buffer is positive ($q > 0$), and
   its available duration is positive ($t_{\text{avail}} > 0$). Ready candidates are assembled from
   eligible internal pipes (in pipe-list order, carrying key `(2r(u) + 1, 1)`) followed by ready
   open `OUT(concept)` channels (in channel-list order, carrying key `(2r(u), 0)`). Each Stage 2
   dispatch chooses the candidate with the lexicographically smallest `(rank, priority)` key,
   breaking equal `(rank, priority)` keys deterministically in favor of the first candidate in
   ready-list order.
3. In `EXACT_SUBSTEP` mode, pending LIF events advance chronologically by earliest event time
   (largest remaining tick duration). Equal-time ties break deterministically in favor of (a) nodes
   with no pending tokens at proper upstream nodes, (b) direct events (impulses or threshold
   crossings) over passive window-end boundaries, and (c) the first candidate in queue order; at a
   single LIF node with equal earliest start time, discrete impulses precede continuous streams.
4. For intra-step LIF threshold crossing under $\Delta\tau > 0$ and positive inflow $I > 0$: when
   $\gamma = 0$ and $\Theta \in [a_0, a_0 + I\Delta\tau]$, the linear crossing time is exact; when
   $\gamma > 0$ and the configured decay evaluator brackets $\Theta$ across the endpoints (strictly
   below $\Theta$ at $0$ and at least $\Theta$ at $\Delta\tau$), the exact-rational reference
   evaluator's 32-step rational bisection brackets $\tau_0 \in [0, \Delta\tau]$ within width
   $\Delta\tau / 2^{32}$.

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
- **Intra-Step LIF Crossing and 32-Step Bracketing**: In `EXACT_SUBSTEP` mode, for any duration $\Delta\tau \ge 0$, intra-step LIF threshold crossing
  computation returns a crossing time $\tau_0 \in [0, \Delta\tau]$. Under $\Delta\tau > 0$ and
  positive incoming continuous amount $A > 0$: when leak is zero ($\gamma = 0$) and
  $a_0 \le \Theta \le a_0 + A$, $\tau_0$ solves the exact linear crossing equation
  $a_0 + A \cdot (\tau_0 / \Delta\tau) = \Theta$ (requiring $\Delta\tau > 0$ for division by
  $\Delta\tau$); when $\gamma > 0$ and the configured decay evaluator brackets the crossing across
  the interval endpoints (strictly below $\Theta$ at $0$ and at least $\Theta$ at $\Delta\tau$),
  32-step rational bisection brackets the crossing point within width $\Delta\tau / 2^{32}$ inside
  $[0, \Delta\tau]$.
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
  its activation limit) provides zero finite-bandwidth transfer capacity and executes no internal
  finite-bandwidth pipe transfers. Instantaneous zero-latency work and explicit channel closure may
  still run during the step.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lifecycle_pipeline](verification.md#proof-lifecycle_pipeline)

### Termination, Keep-Alive, Sub-Epsilon Protection, and Cycle Cutoff

Whenever an active Execution finishes naturally (`FINISHED`), every boundary channel (`IN`,
`OUT(concept)`, and `OUT(NONE)`) is closed, all physical buffers and accumulators are empty
(`held = 0`), and the open-system ledger closes with zero residual for every measure $m$ in the
Lexicon (with $\text{cancelled}(m) = 0$ on uncancelled runs):

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{unhandled}(m) + \text{cancelled}(m) + \text{convOut}(m)$$

To terminate on graphs with zero-time loops without losing threshold crossings, OGMR separates
fresh (clean) charge from measure already rejected during a zero-time settlement. Routers and LIF
accumulators track each node's clean balance alongside its zero-time rejection history, so
rejected measure cannot spin indefinitely while new inflow still triggers normal firing.

**Key Properties**

- **Stage-3 Keep-Alive and Dead-State Flush**: During the final Stage 3 liveness check (after drained channel closure and empty `OUT(NONE)`
  sink retirement), whenever any keep-alive condition holds (an already-cancelled status, any open
  channel, non-empty internal pipe, leaking charged accumulator, or pending tokens and ready LIF
  nodes left after `ACTIVATION_LIMIT_HIT` fuel truncation), the liveness check makes no further state
  changes (keeping an active Execution active). Once all keep-alive conditions clear on an active
  Execution, this final check flushes any remaining non-leaking dead-state accumulators to
  `OUT(NONE)` and transitions to `FINISHED` with all channels closed, all accumulators at zero, and
  `held = 0`.
- **Sub-Epsilon LIF Protection Under Live Upstream**: Across a positive decay interval, a subthreshold leaky LIF accumulator with live upstream
  supply applies the decay-model loss even when its charge lies below the relative dust cutoff. When
  no live upstream supply remains and a positive relative cutoff is configured, any decayed
  remainder below the cutoff flushes to zero, updating the node's decay clock in both cases.
- **Dead-Upstream Dust Removal After Full Integration**: On a positive `EXACT_SUBSTEP` tick, the final decay pass flushes any leaky subthreshold LIF
  accumulator that falls below the relative dust cutoff with no live upstream supply, even if prior
  substeps already used the node's full decay allowance.
- **Cycle Dust Cutoff vs DAG Preservation**: On acyclic paths (fewer than $|V|$ zero-latency hops), the relative dust cutoff never
  triggers, preserving arbitrarily small slices on DAGs. Once a token reaches at least $|V|$
  zero-latency hops with positive `quantumEpsilon` ($\varepsilon > 0$) and amount strictly below
  $\varepsilon \cdot S_{\text{ref}}$ (relative to its reference scale $S_{\text{ref}}$), the router
  flushes the entire token to `OUT(NONE)` and removes it from the queue.
- **Local Clean Charge at the Firing Node**: Every positive LIF firing strictly decreases a positive clean-charge balance at the firing node
  (clamping to zero when the pulse exceeds that balance).
- **Rejection History Across a Threshold Bridge**: Once a LIF accumulator has no clean charge left, any pulse fired across a unit-weight
  infinite-bandwidth bridge inherits its zero-time rejection history, and emptying the accumulator
  clears that history.
- **Union of Rejection Histories**: When combining two positive inflows into a LIF accumulator, the merged rejection history is the
  exact union of both inputs' histories (whereas continuous `OUT` channel refill clears rejection
  history whenever either contribution has an empty rejection history, permitting another attempt).
- **Rejected Inflow Preserves Zero Clean Charge**: Integrating a previously rejected token into a LIF accumulator with zero clean charge keeps its
  clean balance at zero.
- **Global Clean Charge Across LIF Firing**: LIF firing never increases total clean charge on any measure, strips clean credit from emitted
  tokens whenever the pulse exceeds the node's clean balance, and strictly decreases total clean
  charge on mixed fresh-and-rejected pulses.
- **Clean Charge Through Routers**: Routing a token through a stateless router never increases total clean charge on any measure
  across edge splits, finite-bandwidth pipes, or cycle dust cutoffs.
- **Clean Charge Through LIF Integration**: Integrating a token into a LIF accumulator never increases total clean charge on any measure,
  and a token without clean credit leaves all clean balances unchanged.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lifecycle_termination](verification.md#proof-lifecycle_termination)

### Cancellation, Control-Volume Hold, and Closure Unsealing

Cancelling an active Execution transitions it to `CANCELLED` and closes every open `IN`,
`OUT(concept)`, and `OUT(NONE)` channel. Each previously open `IN` channel receives one
`inChannelClose(CANCELLED)` callback and each previously open `OUT(concept)` channel receives one
`outChannelClose(CANCELLED)` callback carrying its live `inLocus`, `outLocus`, and clamped concept
parameters, while persistent continuous `OUT(NONE)` sinks retire internally without calling
`outChannelClose`. Immediately afterward, the runtime drains all positive held measure in canonical
deterministic four-pass order (output channel buffers, node accumulators, finite-bandwidth internal
pipes, and pending tokens), emitting one logical `cancelResidual` event per positive residual slot
with its `(measureId, amount, locus, sourceTag)` payload, transferring the drained total into each
measure's `cancelled` ledger column, and zeroing every physical store (`held = 0`). No open, step,
`mergeLoci`, or `diagnostic` callbacks are emitted, and for every measure $m$ the sum of exact
residual drain amounts equals the pre-cancellation `held` total.

**Key Properties**

- **Control-Volume Hold Sealing and Closure Unsealing**: Settling a time-stepped active `OUT(concept)` channel (a continuous channel or a
  finite-bandwidth pulse carrier) obeys hold sealing and closure unsealing. When its
  bandwidth-sliced discharge is $\Delta q = 0$ (such as a zero-bandwidth hold $B_{\text{eff}} = 0$ or
  a zero available window $t_{\text{avail}} = 0$ under finite $B_{\text{eff}}$) and
  `outChannelStream` keeps the channel open with positive buffer, the channel remains open with its
  entire buffer sealed, all other Execution buffers and ledgers remain unchanged, and Stage 2 skips
  that channel for the remainder of the tick. When `outChannelStream` requests closure, the channel
  closes with zero remaining buffer and is skipped thereafter; if $\Delta q = 0$, zero measure is
  absorbed and the entire sealed buffer unseals directly into `MATCH` and `REST`.
- **Stage-2 Control-Volume OUT Settlement Trace**: Settling an active `OUT(concept)` channel over its available window
  $t_{\text{avail}} \in [0, \Delta\tau]$ with earlier current-tick discharge $D$ slices $\Delta q$ according to
  the channel's effective bandwidth $B_{\text{eff}}$ (with zero additional finite-bandwidth debit
  while current available-window capacity is exhausted, $D > 0$ and
  $D \ge B_{\text{eff}} \cdot t_{\text{avail}}$, though a subsequent arrival with larger remaining
  time can extend $t_{\text{avail}}$ on an unheld drained channel), pre-splits `FLOW` internally, and
  emits one concept step callback carrying only the post-`FLOW` `budget`, `inLocus`, and `outLocus`
  (exposing no downstream exit weights): `outChannelPulse` for an instantaneous `PULSE` channel with
  $B_{\text{eff}} = +\infty$ (without a duration parameter), or `outChannelStream` otherwise (passing
  $t_{\text{avail}}$). In order, this is followed by any clamping notifications via `diagnostic`
  (`CONSUMED_CLAMPED`, `MATCH_GAIN_CLAMPED`, carrying `sourceTag`), any terminal `OUT(NONE)` spill
  callbacks (with no nested concept steps), and `outChannelClose` when closing (always `DEPLETED` for
  `outChannelPulse`, or `BY_WORLD` for `outChannelStream` if and only if closure is requested). The
  channel's `inLocus` stays unchanged, its output fiber updates to `newOutLocus` when provided,
  cumulative absorbed measure increments by the clamped `consumed` amount, and its per-tick discharge
  counter $D$ increments by $\Delta q$.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lifecycle_cancel_wake](verification.md#proof-lifecycle_cancel_wake)

### Terminal Dissipation Sink, Status Guards, and Clamping

Continuous unhandled dissipation (LIF decay leakage, continuous conversion loss, or
unconnected continuous `MATCH` and `REST` spills) shares a persistent terminal `OUT(NONE)`
stream keyed by stream origin without invoking `outChannelOpen` or `outChannelClose`. This
includes unallocated `REST` spills from an immediately rejected continuous `OUT` delivery. Each
feed reuses the live `OUT(NONE)` channel ID and contributes its incoming active duration clipped to
the remaining tick window.

For an immediately rejected discrete pulse, a positive `REST` spill instead emits one logical
discrete dissipation event (`outChannelPulse`) for the positive spill amount with a fresh logical
`ChannelId`, directly and without invoking `outChannelOpen` or `outChannelClose`.

At the end of Stage 2, the runtime emits one logical coalesced flush per stream origin per tick
via `outChannelStream` for every open persistent `OUT(NONE)` stream with positive pending measure,
keeps all pending balances non-negative across ticks, and drains each flushed stream to zero
regardless of the Adapter's reply.

**Key Properties**

- **OUT(NONE) Reply Independence**: Terminal `OUT(NONE)` deliveries form an unrefusable dissipation sink. Regardless of what reply
  values (reported consumption, `newOutLocus`, match entries, or closure request) an Adapter returns
  during terminal `outChannelPulse` or `outChannelStream` dissipation, the resulting `ChannelId`
  counter and persistent `OUT(NONE)` sink accounting metadata are independent of adapter reply values
  (a discrete spill allocates one fresh logical `ChannelId`).
- **Discrete Unhandled Sink Trace**: Delivering a positive discrete unhandled spill emits one logical discrete dissipation event
  (`outChannelPulse`) for the positive spill amount with a fresh logical `ChannelId` (conceptless
  `OUT(NONE)`), without calling `outChannelOpen` or `outChannelClose`. It advances the logical
  `ChannelId` counter by $1$ and leaves persistent `OUT(NONE)` sinks untouched.
- **Persistent Sink Flush Independence and Trace**: Flushing persistent continuous `OUT(NONE)` sinks produces the same Execution state regardless of
  what reply values an Adapter returns (including negative numbers, locus changes, match reports, or
  closure requests). Each open persistent `OUT(NONE)` sink with positive pending measure performs one
  logical coalesced `outChannelStream` flush per stream origin per tick, with no `outChannelOpen`,
  `outChannelClose`, `mergeLoci`, or `diagnostic` callbacks.
- **Unhandled Accounting on Leak and Drop**: Both LIF decay leakage and dropping an unhandled or cycle-cutoff token increment the measure's
  cumulative `unhandled` ledger column by the dissipated amount.
- **Status Validation and Terminal Rejection**: Runtime stepping and cancellation validate duration and Execution status before mutating state
  or invoking any Adapter callback. A negative duration ($\Delta\tau < 0$) is rejected before any
  state mutation or callback dispatch, and stepping or cancelling a `FINISHED` or `CANCELLED`
  Execution is rejected while leaving Execution and Target World state untouched.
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
  calling `outChannelOpen`, while a positive impulse emits one logical discrete dissipation event
  (`outChannelPulse`) for the positive spill amount with a fresh logical `ChannelId`, without calling
  `outChannelOpen` or `outChannelClose`.
- **Blocked OUT Dispatch Before Dust Cutoff**: After ready-token promotion and parallel-edge coalescing, a blocked `OUT` token takes priority
  over the cycle dust cutoff and produces the same terminal `OUT(NONE)` trace as direct blocked
  feeding. It removes the token without opening or stepping any concept channel.
- **Locus Fiber Separation (inLocus vs outLocus)**: Opening or stepping an `IN` channel and settling an `OUT(concept)` channel leave every
  channel's upstream arrival fiber (`inLocus`) unchanged, regardless of any `newOutLocus` returned
  by the Adapter. Conversely, refilling a continuous `OUT(concept)` channel updates only `inLocus`
  and preserves the channel's world-owned output fiber (`outLocus`).
- **Match-Gain Normalization and Ratio Preservation**: Within a single `outChannelPulse` or `outChannelStream` settlement, clamping negative match
  gains to $0$ and normalizing preserves entry count and leaves non-negative gains unchanged whenever
  their sum is at most $1$. Whenever the positive gains reported in that single settlement sum to
  $> 1$, proportional normalization preserves pairwise ratios ($g_i' \cdot g_j = g_j' \cdot g_i$)
  across all non-negative entries.
- **Stage-1 IN Supply Clamping and Accounting**: Under any Adapter and at any non-negative duration $\Delta\tau \ge 0$, stepping an open `IN`
  channel computes its bandwidth-sliced budget ($0$ when $\Delta\tau = 0$, else
  $B_{\text{eff}} \cdot \Delta\tau$ or $+\infty$ when unbounded) and clamps `inChannelStep`'s
  reported `supply` to $[0, \text{budget}]$ (or $[0, +\infty)$ when unbounded). The measure's
  cumulative inflow increments by the clamped supply without altering other measures; a positive
  clamped supply injects one `CONTINUOUS` pending token at the channel's effective output locus,
  while zero clamped supply injects no token. Across all `IN` channels in an Execution, Stage 1 never
  decreases any measure's cumulative inflow.
- **BANDWIDTH_CLAMPED Diagnostic Condition**: In the exact-rational runtime model, during boundary channel opening (`inChannelOpen` for a new
  `IN` channel, or `outChannelOpen` when opening a fresh `OUT(concept)` channel rather than reusing
  an open continuous stream), `BANDWIDTH_CLAMPED` fires via `diagnostic` on the newly allocated
  `ChannelId` if and only if the Adapter returns a negative finite bandwidth $b < 0$, reporting $b$
  and clamping the channel's stored effective bandwidth $B_{\text{eff}}$ to $0$ (IEEE-754 `NaN` and
  $-\infty$ clamping at floating-point boundaries are defined in the clamping table below and
  Tier 3).
- **SUPPLIED_CLAMPED Diagnostic Condition**: In the exact-rational runtime model, during Stage 1 stepping of an open `IN` channel at any
  duration $\Delta\tau \ge 0$ (including $\Delta\tau = 0$, where the finite budget is $0$),
  `SUPPLIED_CLAMPED` fires via `diagnostic` if and only if the Adapter reports a negative `supply`
  under an unbounded budget (clamping to $0$), or a `supply` outside $[0, \text{budget}]$ under a
  finite budget (clamping into $[0, \text{budget}]$); non-finite IEEE-754 supplies at floating-point
  boundaries are defined in the clamping table below and Tier 3.
- **ACTIVATION_LIMIT_HIT Diagnostic Condition**: `ACTIVATION_LIMIT_HIT` fires via `diagnostic` (reporting the configured activation limit on
  absent channel `0`) if and only if per-tick activation fuel reaches zero while unfinished work
  still remains at the end of Stage 2.
- **OUT Step Clamping Diagnostics**: In the exact-rational runtime model, on every `OUT(concept)` channel settlement
  (`outChannelPulse` or `outChannelStream`), the runtime emits out-of-range clamping notifications
  via `diagnostic` in order: `CONSUMED_CLAMPED` when reported consumption falls outside
  $[0, \text{budget}]$ (against the post-`FLOW` `budget`), and `MATCH_GAIN_CLAMPED` when raw adapter
  replies contain any negative match gain (clamped to `0`) or when positive gains within that single
  output settlement sum to $> 1$ (proportionally normalized to sum to `1` while preserving pairwise
  ratios). Non-finite IEEE-754 values at floating-point boundaries are defined in the clamping table
  below and Tier 3.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lifecycle_clamping](verification.md#proof-lifecycle_clamping)

### Input Clamping and Diagnostics

| Input Source | Out-of-Range / Invalid Input | Mandatory Core Action | Diagnostic Event |
|---|---|---|---|
| `IN` `inChannelOpen` or `OUT(concept)` `outChannelOpen` bandwidth $B_{\text{eff}}$ | `NaN`, $-\infty$, or $< 0$ | Clamped to $0$ (sealed hold); $+\infty$ and default remain unbounded | `BANDWIDTH_CLAMPED` |
| `IN` `inChannelStep` supplied amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite or $< 0 \to 0$; $> \text{budget} \to \text{budget}$ ($0$ when $\Delta\tau = 0$) | `SUPPLIED_CLAMPED` |
| `OUT(concept)` `outChannelPulse` / `outChannelStream` consumed amount | `NaN`, $\pm\infty$, $< 0$, or $> \text{budget}$ | Non-finite or $< 0 \to 0$; $> \text{budget} \to \text{budget}$ | `CONSUMED_CLAMPED` |
| Gains appended during one output callback (`outChannelPulse` / `outChannelStream`) | Negative raw gain or $\sum g_k > 1$ within one output settlement | Clamp negative raw gains to `0`; proportionally normalize positive gains summing to $> 1$ within that settlement, preserving pairwise ratios | `MATCH_GAIN_CLAMPED` |
| Synchronous cascade and wave activations | Reaches `maxActivationsPerStep` with wave work remaining | Remaining ready tokens and LIF nodes preserved for the next step | `ACTIVATION_LIMIT_HIT` |
| Channel open or `OUT(NONE)` dispatch under locus-specialized `Adapter` | Classified `(LocusTag, MeasureId[, ConceptId])` matches no registered handler at runtime | On `OUT(concept)`, skips `open`/`close` and routes arriving measure to `REST` (preserving `FlowKind`) or directly to `OUT(NONE)` per `UnhandledLocusPolicy`; on `IN`, skips callbacks with `0` supply; on `OUT(NONE)`, records directly in `dissipated` ledger (`reported = LocusTag`, `clamped = 0`) | `UNHANDLED_LOCUS` |

---

## 5. World-Modeling Walkthroughs (Non-Normative)

### 5.1 Scenario Summary

| Scenario | Graph & Channel Mechanism | Verified Outcome |
|---|---|---|
| **Conversion Diamond & Throttled Sensor** | Three-measure lexicon (`mana`, `fire`, `ice`, APSP `fire → mana → ice`) over four unbounded internal edges ($B = +\infty$): `mana` entry feeds `sensor_wet` directly, routing `MATCH` to `shock` and `REST` to `heat` then `REST` to `nova`, with persistent `StreamKey` and open-time channel bandwidth throttling ($B_{\text{eff}} = 4$) on continuous `outChannelStream`. | Unbounded $B_{\text{eff}} = +\infty$ matches large finite $B_{\text{eff}} = 10^6$ on continuous `outChannelStream`, with substep invariance (`held = 6`) across $1\times 1, 2\times 0.5, 4\times 0.25$, and $\Delta\tau = 0$. |
| **Ballistic Carrier, Pierce & Pulse/Stream Duality** | Drives the same `ballistic` concept as a finite-rate `PULSE` fireball (`IN → LIF → ballistic`, $B_{\text{eff}} = 10$) or a `CONTINUOUS` flamethrower (`IN → ballistic`, $B_{\text{eff}} = +\infty$) with `FLOW` aura, `MATCH` pierce, `REST` detonation/self-loop, and isolated `outLocus`. | Conserves all $100$ units across bare flight, multi-target pierce, max-range expiry, partial threshold detonation, and same-concept pulse/continuous duality. |
| **Sealed Control-Volume Escrow** | Feeds a shared LIF pool ($\Theta = 100$) into an escrow control volume opened with zero bandwidth ($B_{\text{eff}} = 0$) to seal held measure until host-requested channel close. | Seals held funds with zero passive flux; host-requested close unseals `100` into `MATCH` settlement (`100`) or unconnected `REST` proportional refund `(60, 40)` (not execution `Cancel`), and underfunded pools flush `60` in Stage 3. |
| **Charge-and-Beam LIF Laser** | Chains a LIF node ($\Theta = 30, \gamma = 0.1$) into `IntBuf(B = 10)` and `OUT` under both `FIXED` and `EXACT_SUBSTEP` crossing modes. | Derives `topologyBandwidth = 10`, keeps the beam alive after `IN` closes, and reuses one persistent laser channel (`opens = 1`). |
| **Contractive Feedback Echo Loop** | Splits flow at router `N_A` ($w = 1/2$ to `N_Pulse`; $w = 1/2, B = 20$ to LIF `N_B` with $\Theta = 10, \gamma = 0$) feeding back to `N_A`. | Emits an initial continuous stream delivery of `50` (`outChannelStream`) followed by nine discrete pulse echoes of `5` (`outChannelPulse`, `absorbed = 95`), then flushes the remaining `5` in Stage 3 (`held = 0`). |
| **Reversible Upkeep Shield & Rollback** | Sets open-time $B_{\text{eff}} = 10$ slicing $\min(Q, 10 \cdot \Delta\tau)$ ($t_{\text{avail}} = \Delta\tau, D = 0$) for continuous upkeep with `REST` recoil on zero-consumption shatter close versus clean `Cancel` rollback with `cancelResidual` refund. | Distinguishes natural `DEPLETED` (`recoil = 0`), shatter close (`recoil = 30`), and `Cancel` rollback (`status = cancelled`, `upkeep = 20`, `recoil = 0`, `cancelled = 30`, `held = 0`). |
| **Dual-Stream Coincidence Gate** | Merges two sources (`spirit` and `lifespan`) into a shared leaky LIF node ($\Theta = 90, \gamma = 0.5$). | Under `FIXED` stepping, fires on `[0.5 s, 0.2 s]` coincidence (`1` summon of `90`) vs `[5 s, 1 s]` (`0` summons), and blocks repeated single-source 50-unit / 5 s input below threshold over arbitrary horizons (`summonCount = 0`). |

> **Related Universal Theorems & Example Proofs**: [verification.md#backing-examples](verification.md#backing-examples)

### Scenario 1: Conversion Diamond and Throttled Sensor

A three-measure lexicon (`mana`, `fire`, `ice`) with indirect conversion `fire → mana → ice`
drives a five-node graph. The graph contains four unbounded internal edges ($B = +\infty$): its
`mana` entry feeds the world sensor directly, the sensor routes `MATCH` to `shock` and `REST` to
`heat`, and `heat` routes `REST` to `nova`. Throttling is applied solely via the sensor's effective
channel bandwidth $B_{\text{eff}}$ chosen in `outChannelOpen`. Because the automatic `IN` stream is
continuous and no threshold node intervenes, both unbounded and finite-bandwidth runs deliver
continuously via `outChannelStream`, where the sensor reports zero consumption and a `7/10` match
gain while the Core slices by $B_{\text{eff}}$.

Observed outcomes:
- Under a `100`-unit single-tick supply closing on Tick 1, unbounded bandwidth
  ($B_{\text{eff}} = +\infty$) and large finite bandwidth ($B_{\text{eff}} = 10^6/\text{s}$) both
  deliver via `outChannelStream` and produce identical world effects (`shock = 56`, `heat = 14`,
  `nova = 3`, unhandled losses `21/2 mana`, `3 fire`, `1 ice`, and `held = 0`).
- Under ongoing continuous supply ($10 \cdot \Delta\tau$), persistent stream keys keep
  `sensor_wet`, `shock`, and `heat` open across ticks with each channel opening only once.
- Throttling the sensor to $B_{\text{eff}} = 4/\text{s}$ under a $10/\text{s}$ supply yields
  identical world state (`shock = 56/25`, `heat = 24/25`, unhandled `2/5 mana`), `held = 6`
  buffered at the sensor, and two reused persistent `OUT(NONE)` stream IDs across $1 \times 1.0$,
  $2 \times 0.5$, $4 \times 0.25$, and interleaved $\Delta\tau = 0$ schedules.

> **Verified example**: [Formal trace proof → verification.md#proof-ex1](verification.md#proof-ex1)

### Scenario 2: Ballistic Projectile, Multi-Target Pierce, and Detonation

A ballistic fireball projectile receives a `PULSE(100)` quantum from its thresholded entry
node: `outChannelOpen` observes the `PULSE` flow kind and sets finite effective bandwidth
$B_{\text{eff}} = 10/\text{s}$. On each tick, the Core slices up to $10 \cdot \Delta\tau$ from the
buffer, pre-splits `FLOW` to a continuous healing aura, and passes the remaining budget to
`outChannelStream` while tracking live position on the persistent `outLocus` fiber
($x_{\text{in}} \perp x_{\text{out}}$). On wall, enemy, or max-range impact, requesting channel
closure closes the carrier and unseals remaining buffered measure as a `PULSE` into `boom`
(`outChannelPulse`), `OUT(NONE)` (`outChannelPulse`), or a fresh self-loop `ballistic` channel.

Observed outcomes:
- Both the cascaded and single-node self-loop pierce topologies sustain `8` healing and `12`
  propulsion, deal `36` damage to Enemy 1 and `44` to Enemy 2 via `outChannelPulse`
  ($8 + 12 + 36 + 44 = 100$), and close at distance `40`.
- The bare projectile consumes `9` for propulsion, emits `4` sparks across one reused persistent
  `OUT(NONE)` stream, releases `87` on wall impact via `outChannelPulse` ($9 + 4 + 87 = 100$), and
  finishes.
- Max-range and partial-detonation runs keep the flight buffer sealed while airborne and unseal
  the unspent pool upon channel closure.
- Feeding the `ballistic` concept directly without a LIF threshold delivers `CONTINUOUS` flow
  (a continuous flame jet dealing `100` damage), whereas feeding through a LIF threshold delivers
  `PULSE` flow (a discrete ballistic fireball).

> **Verified example**: [Formal trace proof → verification.md#proof-ex2](verification.md#proof-ex2)

### Scenario 3: Held Escrow and Deferred Settlement

Two independent depositor `IN` entries merge into a shared thresholded escrow pool
($\Theta = 100$) that fires `PULSE(100)` into `escrow`. In `outChannelOpen`, `escrow` sets
effective bandwidth $B_{\text{eff}} = 0$ to hold the `100` balance sealed (so the Core slices
`budget = 0` on every `outChannelStream`). When the world later decides either to settle or to
abort the escrow on a $\Delta\tau = 0$ tick, `outChannelStream` requests host-initiated channel
closure (`BY_WORLD`), unsealing the full `100` balance atomically as a `PULSE`: with a match it
routes through `MATCH` into `pay` (`outChannelPulse`), and without a match it routes through the
unconnected `REST` exit to `OUT(NONE)` (`outChannelPulse`) for proportional refund (without
invoking Execution cancellation).

Observed outcomes:
- Both depositors' weights merge in a single `mergeLoci` call, keeping `held = 100` sealed with
  no payout while waiting.
- Host-requested closure (`BY_WORLD`) with a match transfers all `100` to Recipient C via
  `outChannelPulse` and finishes the Execution.
- Host-requested closure (`BY_WORLD`) without a match routes the unsealed balance through `REST`
  to `OUT(NONE)` (`outChannelPulse`), refunding `(60, 40)` proportionally to Depositors A and B
  and finishing the Execution.
- Closing both entries below $\Theta$ flushes the unreachable `60` dead-state balance back to
  Depositor A as `OUT(NONE)` via `outChannelPulse`.

> **Verified example**: [Formal trace proof → verification.md#proof-ex3](verification.md#proof-ex3)

### Scenario 4: Charge-and-Beam LIF Laser (FIXED vs EXACT_SUBSTEP)

A two-node graph (`N_Charge` with $\Theta = 30, \gamma = 0.1$ connected via a
finite-bandwidth internal pipe $B = 10$ to `N_Laser`) demonstrates automatic boundary derivation,
transitive topological bandwidth, stream persistence, and intra-step timing.

Observed outcomes:
- Compilation derives `topologyBandwidth = 10` for both `inChannelOpen` and `outChannelOpen`, while
  `inChannelStep` supplies `15/s` dynamically and `outChannelStream` consumes the full sliced budget.
- Silencing the caster at Tick 4 closes `IN` while keeping the Execution `ACTIVE` until the
  internal pipe drains all `30` units through one persistent laser channel (opened only once),
  and lossless drain-and-refill cycles preserve that same stream identity without reopening.
- In `EXACT_SUBSTEP` mode, an intra-step threshold crossing at $\tau_0 \in (0, 1)$ propagates
  the remaining tick duration $1 - \tau_0$ downstream ($0 < \text{emitted} < 10$), contrasting with
  `FIXED` mode ($\text{emitted} = 10$) while maintaining exact ledger conservation.

> **Verified example**: [Formal trace proof → verification.md#proof-ex4](verification.md#proof-ex4)

### Scenario 5: Contractive Echo Loop and Dead-State Flush

An automatic `IN` router (`N_In`) feeds a contractive feedback splitter (`N_A`). Half of
`N_A`'s measure ($w = 1/2, B = +\infty$) routes to an action node (`N_Pulse`), while the other
half ($w = 1/2, B = 20$) flows through a finite-bandwidth pipe into a zero-leak LIF accumulator
(`N_B`, $\Theta = 10, \gamma = 0$) that feeds back ($w = 1, B = +\infty$) to `N_A`. Supplying
`100` on Tick 1 ($\Delta\tau = 1/2$, closing `BY_WORLD`) and stepping across ten ticks of
$\Delta\tau = 1/2$ produces an initial `50`-unit continuous delivery via `outChannelStream`
followed by nine `5`-unit discrete echoes from `N_B` via `outChannelPulse`.

Observed outcomes:
- The loop emits the sequence `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]` (`absorbed = 95`).
- Once the residual `5` units fall below $\Theta = 10$ with no live upstream source remaining,
  Stage 3 flushes the `5`-unit remainder to `OUT(NONE)` via `outChannelPulse` (`unhandled = 5`,
  `held = 0`) and finishes the Execution.

> **Verified example**: [Formal trace proof → verification.md#proof-ex5](verification.md#proof-ex5)

### Scenario 6: Reversible Shield, Shatter Recoil, and Cancellation

A reversible magical barrier (`arcane_shield`) chooses finite effective bandwidth
$B_{\text{eff}} = 10/\text{s}$ in `outChannelOpen`, so with $t_{\text{avail}} = \Delta\tau$ and
earlier current-tick discharge $D = 0$ on each single-step upkeep tick, the Core slices
$\min(Q, 10 \cdot \Delta\tau)$ from the `50`-mana pool while active, with a `REST` exit
connected to a recoil shock node (`shatter_nova`).

Observed outcomes:
- Natural expiry pays `50` total upkeep across `outChannelStream`, closes with
  `outChannelClose(DEPLETED)`, reverts the shield state to inactive, and deals `0` recoil damage.
- Shattering at $t = 2$ (under both $\Delta\tau = 0$ and $\Delta\tau = 1$) by reporting zero
  consumption and requesting closure pays `20` upkeep, closes with `outChannelClose(BY_WORLD)`,
  reverts the shield state, and unseals the remaining `30` as a `PULSE` into `shatter_nova`
  (`outChannelPulse` delivering `30` recoil damage).
- Explicit cancellation closes with `outChannelClose(CANCELLED)`, reverts the shield state,
  delivers the `30` held mana residual through `cancelResidual` (`cancelled = 30` in the ledger,
  `held = 0`), and deals `0` recoil with no `outChannelStream`/`outChannelPulse` calls or
  downstream cascades.

> **Verified example**: [Formal trace proof → verification.md#proof-ex6](verification.md#proof-ex6)

### Scenario 7: Coincidence Gate and Single-Source Rate Limiting

Two distinct measure sources (`spirit` with $\Theta = 50$ converting at rate $1$, and
`lifespan` with $\Theta = 1$ converting at rate $50$) feed a shared leaky coincidence gate
(`ritual`, $\Theta = 90, \gamma = 0.5$) coupled to a `summon` action node. When the gate crosses
$\Theta$, it fires `PULSE(90)` into `summon`, which settles atomically via `outChannelPulse`.

Observed outcomes:
- Under `FIXED` stepping, supplying `spirit` on Tick 1 and `lifespan` on Tick 2 produces one
  `90`-unit `summon` via `outChannelPulse` (merged provenance `["spirit", "lifespan"]`) for the
  schedule `[0.5 s, 0.2 s]` and `0` summons for `[5 s, 1 s]`.
- Repeated single-source `50`-unit `spirit` pulses separated by `5` seconds remain bounded below
  threshold ($\le 59 < 90$ for arbitrarily many pulses), preventing a single source from
  activating `summon`.

> **Verified example**: [Formal trace proof → verification.md#proof-ex7](verification.md#proof-ex7)

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.1.0`).*
