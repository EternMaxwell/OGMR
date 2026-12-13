# OGMR — Open Game Magic Representation (v0.9.0)

> [!NOTE]
> **Normative Formal Specification — v0.9.0** (SemVer 2.0.0 unified baseline across specification, C11 ABI header, and formal verification suite). Strictly 1:1 isomorphic with the standalone **Lean 4.36.0 machine-checked kernel v0.9.0** (**`231` public theorems / `383` total theorems**, zero Mathlib, zero `sorry`, zero `ofReduceBool`, zero custom axioms) and the standardized **35-function C11 ABI v0.9.0**:
> - **Lean 4.36.0 Formal Verification Suite (`formal/`)**: [OGMR.lean](../formal/OGMR.lean) · [Field.lean](../formal/OGMR/Field.lean) · [Channel.lean](../formal/OGMR/Channel.lean) · [Continuity.lean](../formal/OGMR/Continuity.lean) · [Ledger.lean](../formal/OGMR/Ledger.lean) · [Lexicon.lean](../formal/OGMR/Lexicon.lean) · [Adapter.lean](../formal/OGMR/Adapter.lean) · [Graph.lean](../formal/OGMR/Graph.lean) · [Engine.lean](../formal/OGMR/Engine.lean) · [Examples.lean](../formal/OGMR/Examples.lean) · [Main.lean](../formal/Main.lean)
> - **Companion C11 API Specification (v0.9.0)**: [c-api.md](c-api.md)
> - **Standard C11 Header (v0.9.0, 35 functions)**: [ogmr.h](../native/include/ogmr/ogmr.h)
> - **Chinese Translation (zh-CN)**: [ogmr.zh-CN.md](ogmr.zh-CN.md)

---

## 1. Architecture: Unified Open Flow Network x Pure $G=(V,E)$ Two-Layer Modularity

```mermaid
flowchart LR
    subgraph Surface["Surface Authoring API (Modular, Cacheable, Generator-Friendly; Zero Ports, Zero WORLD Edges)"]
        Pat["OgmrPattern (nodes[], channels[B > 0])"]
        Comp["OgmrComposition (instances[], wires[])"]
        Pat -- "AddInstance + AddWire" --> Comp
    end

    subgraph Core["OGMR CoreIR Open FlowGraph"]
        InCh["Auto-Entry IN (conceptId == 0 && inDeg == 0)<br/>Opened on first ogmrRunStep; carries (instanceId, nodeId)"]
        Node["CoreNode Operators<br/>Router | Lif(Theta>0, gamma) | WorldOut(conceptId, params, topoB)"]
        IntCh["Internal Measure Channel CoreEdge (B > 0)<br/>Skorokhod Queue; Automatic APSP Measure Conversion"]
        OutCh["Boundary OUT (conceptId != 0 Action | conceptId == 0 Terminal Sink)<br/>Option P1 Bandwidth-Sealed: FLOW / MATCH / REST"]
        InCh --> Node --> IntCh --> Node --> OutCh
    end

    subgraph Dict["Unified OgmrLexicon (Zero Bridge Objects)"]
        Lex["Multi-Source Import; Separate Unique Namespaces (Measures / Concepts)<br/>O(|M|*|E|) Bellman-Ford Arbitrage Check + Lexicographic APSP"]
    end

    subgraph World["Arbitrary Target World W (Pure-Callback Paradigm A)"]
        Adapter["OgmrAdapter (Value OgmrChannelId; Scoped Open/StepContext)<br/>openChannel Authoritatively Returns B_eff; Stage-0 Payload-Free WakeChannel"]
    end

    Pat -- "Direct BuildGraph" --> Core
    Comp -- "Flattened BuildGraph" --> Core
    Lex -. "Sealed CompiledLexicon" .-> Core
    Core <-- "openChannel / stepChannel / closeChannel / mergeLoci" --> Adapter
```

- **Surface Authoring Layer (Pure $G=(V,E)$)**: Retains two-layer modularity (`Pattern` and `Composition`) for asset caching and procedural/generative synthesis (permitting $\Theta = 0,\; \gamma > 0$ on surface nodes without error), while eliminating `Port`, `Bridge`, and explicit `WORLD` edges: every node with `conceptId != 0` automatically acts on the world via an `OUT` channel; every node with `conceptId == 0` and total internal in-degree `0` automatically opens an entry `IN` channel when compiled into a `Graph`.
- **Algebraic Core IR (`CoreGraph`)**: Losslessly lowered at compile time (`lowerGraph`) into **three orthogonal operators**: `.router(m)` (pure linear router), `.lif(m, Theta > 0, gamma)` (pure scalar leaky integrate-and-fire accumulator), and `.worldOut(m, conceptId, clampedParams, topoB, origin)` (pure Option P1 three-exit world boundary operator; surface nodes with both $\Theta > 0$ and `conceptId != 0` lower automatically into `.lif ->(B=inf)-> .worldOut`), paired with inferred `InEntryDef` entries and internal `CoreEdge` pipes indexed by unique `edgeId`.

---

## 2. Mathematical Model, Formal Theorems, and Static/Dynamic Constraints

### 2.1 Target World $W$, Context State `Locus` $x$, and Sealed Arbitrage-Free `CompiledLexicon`

1. **Target World $W$**:
   - Underlying domain sum $\mathcal{E}_W = \bigsqcup_\alpha \mathcal{E}_\alpha$ (continuous spatial manifolds, discrete entities, relational product spaces $V \times V$, smart-contract or symbolic state spaces, etc.);
   - Evolving world state $w = (\{\rho_s\}, g_W, \mathcal{L}_W) \in \mathcal{S}_W$. World interactions may produce irreversible state increments $\Delta\rho_s$ as well as reversible generator perturbations $\Delta\mathcal{L}_m$ that are strictly established and reverted by paired channel `OPEN` / `CLOSE` lifecycles.
2. **Context State `Locus` $x \in \mathcal{X}_W$ and Core Byte-Span Laws**:
   - **Mathematical meaning**: $x \in \mathcal{X}_W \subseteq \mathcal{S}(\mathcal{A}_W)$ is a normalized positive functional over the world observable algebra (classically a probability measure $\mathcal{P}(\mathcal{E}_W)$ whose extreme points $\delta_e$ carry entity handles, coordinates, collision normals, multi-party contribution ledgers, and all domain-specific payload);
   - **Four opaque byte-span rules enforced by Core**:
     1. **Co-transported triple**: the atomic datum carried across every channel is always **`(x, m, mu)`**;
     2. **Lossless fan-out replication**: when a node splits flow across multiple outgoing edges, $x$ is replicated verbatim to each branch;
     3. **Unified weighted barycenter on stateful scalar pools (`mergeLoci`)**: whenever multiple flows merge into a stateful scalar pool whose existing balance is $> 0$ — **`.lif` ($\Theta > 0$) accumulators**, **finite-bandwidth internal pipes `IntBuf` ($B_e < \infty$)**, and **refills into open `OutCh` buffers with $q > 0$** — Core invokes `mergeLoci` to compute the weighted barycenter $x_{\text{merged}} = \operatorname{Bar}(\{(x_i, \mu_i)\})$ (falling back deterministically to the first maximum-weight entry when `mergeLoci == NULL` or `OgmrLocusSink` is left unwritten). By contrast, **`.router` ($\Theta = 0$) and independent $B = \infty$ pulses** preserve distinct stream identities (`StreamKey := inCh | intEdge | outFlow | lifPulse`), preventing channel thrashing across temporary `IntBuf` drain/refill boundaries and never collapsing two independent projectiles into a spurious midpoint;
     4. **In-callback polymorphic evolution**: the Adapter evolves $x(\tau)$ exclusively inside `openChannel` / `stepChannel` via `ogmrOpenContextSetLocus` / `ogmrStepContextSetLocus` (or assigns per-hit `hitLocus` contexts via `ogmrStepContextAddMatch`).
3. **Measure Basis $\mathcal{M}$, Separate Unique Namespaces, and Theorem 2 (IFF No-Arbitrage)**:
   - **Context-unique IDs and multi-source `Import`**: `OgmrMeasureId` and `OgmrConceptId` are globally unique within an `OgmrContext`; within each `OgmrLexicon`, measure names and concept names inhabit **two separate non-empty unique namespaces**; `Import` deduplicates diamond re-imports of identical IDs idempotently and rejects same-namespace name collisions across distinct IDs with `OGMR_STATUS_ALREADY_EXISTS`; cross-lexicon bridging is simply a merged `OgmrLexicon` (`Import` + `AddConversion`).
   - **Theorem 2 (Complete IFF Unit-Invariant No-Arbitrage Condition)**: Let each conversion edge $(u \to v,\; r_e > 0,\; \ell_e \in [0, 1))$ convert input $\mu$ of measure $u$ into $r_e\mu$ of measure $v$ while emitting $\ell_e\mu$ of original measure $u$ to the world as conversion byproduct. Counting both converted output and world-emitted byproduct toward total value, no arbitrage cycle exists **if and only if** there exists a strictly positive valuation $v: \mathcal{M} \to \mathbb{R}_{>0}$ such that $\ell_e v(u) + r_e v(v) \le v(u)$ on every edge, **if and only if** every directed cycle $C$ in the conversion graph $G_M$ satisfies:
     $$\prod_{e \in C} \frac{r_e}{1 - \ell_e} \le 1 \quad \Longleftrightarrow \quad \sum_{e \in C} \ln\frac{1 - \ell_e}{r_e} \ge 0$$
   - **Polynomial compilation and sealed `CompiledLexicon`**: At build time, Core checks cycle safety and constructs the global positive Lyapunov valuation $v(m) > 0$ via memoized dynamic-programming Bellman-Ford (`bfMemoVec`, $O(|\mathcal{M}|\cdot|E_M|)$, machine-proved sound and complete in `bfFast_eq_bf` and `validateConversions_sound`), then precomputes the unique canonical optimal conversion route $p^*$ via Floyd-Warshall under the 4-tuple lexicographic order (**1. maximize $\prod r_e$ -> 2. minimize total loss $1 - \prod(1 - \ell_e)$ -> 3. minimize hop count -> 4. lexicographically smallest `MeasureId` vertex sequence**, guaranteeing `Import`-order independence and parallel-edge determinism, proved in `compileApsp_complete_and_optimal` and `compileApsp_self_identity`). At runtime, conversion settles hop-by-hop along $p^*$: on each hop with $\ell > 0$, $\ell\mu_j$ is emitted in source measure $m_j$ to a terminal **`OUT(conceptId = NONE)`** sink while updating ledger columns $\text{convOut}[m_j] \mathrel{+}= (1-\ell)\mu_j$, $\text{unhandled}[m_j] \mathrel{+}= \ell\mu_j$, and $\text{convIn}[m_{j+1}] \mathrel{+}= r\mu_j$.

---

### 2.2 Open Information-Flow Graph $G = (V:\text{Node},\; E:\text{Channel})$ and Static Validation

#### A. Vertex `Node` (Single-Measure LIF Accumulator + Optional World Concept)

$$v = \big(m_v?,\; c_v?,\; \Theta_v \ge 0,\; \gamma_v \ge 0,\; \mathbf{p}_v\big)$$

- **Strict parameter arity contract and range clamping**: If $c_v = \text{NONE}$, $|\mathbf{p}_v|$ MUST equal $0$; if $c_v \neq \text{NONE}$, $|\mathbf{p}_v|$ MUST equal $|\text{paramRanges}(c_v)|$ (inheriting or matching the concept's bound measure when present). Core clamps finite arguments strictly into their lexicon `[min, max]` ranges.
- **Leaky Integrate-and-Fire (LIF) dynamics**:
  $$dA_v(\tau) = -\underbrace{\gamma_v A_v(\tau)\,d\tau}_{\text{persistent OUT(NONE) STEP}} + d\mu_{\text{in}, v}(\tau) + \sum_{e \to v} R^*(m_e \to m_v)\,d\mu_e(\tau) - \Theta_v\,dN_v(\tau)$$
  - **Exact continuous specification vs. target numeric realization**: Normatively, LIF nodes obey the exact continuous exponential differential equation above — under constant continuous inflow rate $I$ over interval $\Delta$, $A(\Delta) = A(0)e^{-\gamma_v\Delta} + \frac{I}{\gamma_v}(1-e^{-\gamma_v\Delta})$ with exact leaked measure $\mu_{\text{leak}} = A(0) + I\Delta - A(\Delta)$ routed to persistent `OUT(NONE)` and exact threshold-crossing time $\tau_0 = -\frac{1}{\gamma_v}\ln\frac{I - \gamma_v\Theta_v}{I - \gamma_v A(0)}$. Implementations realize this law in their target arithmetic domain (e.g., IEEE-754 `exp / expm1 / log` in C/C++, and the strictly monotone, positivity-preserving, L-stable rational Pade `[0/3]` instantiation of abstract `DecayModel` in Lean 4's exact rational kernel).

#### B. Internal `Channel` Edges and Unit-Consistent `topologyBandwidth`

$$e = \big(u \in V,\; v \in V,\; \text{exitKind},\; w_e \in [0, 1],\; B_e \in (0, \infty]\big)$$

- **Skorokhod queue slicing**: Over step $d\tau$, an internal edge slices $\Delta q = \min(Q, B_e\,d\tau)$ ($\Delta q = Q$ when $B_e = \infty$), denominated in the **source node's measure $m_u$**.
- **Automatic boundary inference and unit-consistent `topologyBandwidth`** (computed during `BuildGraph` once all internal edges are assembled):
  - **Auto-`OUT(concept)`** ($c_v \neq \text{NONE}$): converts all positive-weight incoming bandwidths into $m_v$ units via optimal conversion rate $R^*(m_u \to m_v) > 0$ and takes the minimum against outgoing positive-weight `FLOW` bottlenecks (empty sums and empty minima both evaluate to $+\infty$; when $\Theta_v > 0$ lowers into `.lif -> .worldOut`, this reflects the steady-state upstream throughput hint into the accumulator):
    $$B_{\text{topo}}^{\text{out}}(v) = \min\!\Big(\sum_{e=(u\to v) \in E^-(v),\, w_e > 0} R^*(m_u \to m_v)\,B_e,\;\; \min_{e \in E^+_{\text{flow}}(v),\, w_e > 0} \frac{B_e}{w_e}\Big) \in (0, \infty]$$
  - **Auto-`IN`** ($c_v = \text{NONE} \land \deg^-(v) = 0$):
    $$B_{\text{topo}}^{\text{in}}(v) = \min_{e \in E^+(v),\, w_e > 0} \frac{B_e}{w_e} \in (0, \infty]$$
  - **Authoritative boundary bandwidth**: Graphs declare zero boundary bandwidths at build time; the effective capacity $B_{\text{eff}} \in [0, \infty]$ of every boundary channel (`IN` and `OUT(concept)`) is returned authoritatively by the Adapter in `openChannel` given `(direction, instanceId, nodeId, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`.

#### C. Three Static Graph Validity Rules (`validateGraph`)

| Rule | Static Check |
|---|---|
| **1. Entry existence, measure reachability, and parameter arity** | Runnable `Graph`s MUST have at least 1 auto-`IN` node (`Pattern`s allow 0; disconnected `conceptId != NONE` or positive-in-degree islands are statically valid and remain quiescent at runtime); every node satisfies strict parameter arity and concept-measure agreement; every internal edge has $B_e > 0$ and reachable $R^*(m_u \to m_v)$ |
| **2. Sub-Markov weights and exit-kind discipline** | Edges from $c_u = \text{NONE}$ MUST use `exitKind = NONE` with $\sum w_e \le 1$; edges from $c_u \neq \text{NONE}$ MUST use `exitKind in {FLOW, MATCH, REST}` with each exit kind independently satisfying $\sum w \le 1$ |
| **3. Strictly contractive zero-latency feedback cycles (including `.lif` $B=\infty$ loops)** | On the zero-latency subgraph $G_0$ induced by all $B_e = \infty$ internal edges (covering `.router`, **instantaneous `.lif(Theta > 0)` threshold cascades**, and unconditional pre-split `.worldOut` `FLOW` edges; excluding world-stepped `MATCH / REST`), using Theorem 2's Lyapunov valuation $v(m) > 0$, every cyclic SCC MUST have effective valuation-scaled outgoing weight sum $\le 1$ at every vertex in the SCC and strictly $< 1$ at at least one vertex |

#### D. Boundary Channel Symmetry and `StreamKey` Instantiation

| Direction | `conceptId` | `(instanceId, nodeId)` Origin | Trigger Condition and Bandwidth / Settlement Rule |
|---|---|---|---|
| **`IN`** | Always `NONE` | `(0, nodeId)` on single Pattern; `(instId, nodeId)` on Composition | Opened on the **first `ogmrRunStep`** for each `conceptId == 0 && inDeg == 0` node; `openChannel` returns $B_{\text{eff}} \in [0, \infty]$, `stepChannel` returns finite supply $s \in [0, \text{budget}]$ |
| **`OUT`** | $c_v \neq \text{NONE}$ | `(0, nodeId)` on single Pattern; `(instId, nodeId)` on Composition | World action / carrier / modulation channel; `openChannel` returns $B_{\text{eff}} \in [0, \infty]$, `stepChannel` returns finite consumption $\text{consumed} \in [0, \text{budget}]$ |
| **`OUT`** | `NONE` | Always `(0, 0)` | **Irrefusable terminal unhandled dissipation sink** (continuous `leak`, continuous unwired remainder, and continuous conversion `loss` pool persistent channels via slot-isolated keys; discrete pulses execute one-shot `OPEN -> STEP -> CLOSE`); 100% accounted in `unhandled`; calling `SetLocus / Close / AddMatch / WakeChannel` is rejected |

---

### 2.3 Theorem 1 (Option P1): Unified Bandwidth-Sealed 3-Exit Equation and Concept-Orthogonal `AddMatch`

For **every** world-acting node $v$ and **every** $B_{\text{eff}} \in [0, \infty]$, let the post-refill pool be $Q = q(\tau^-) + I_{\text{step}} \ge 0$ and $W_{\text{flow}} = \sum_{e \in \text{FLOW}(v)} w_e \in [0, 1]$:

1. **Capacitated slice and sealed buffer**:
   $$\Delta q = \begin{cases} Q, & B_{\text{eff}} = \infty \\ \min(Q,\; B_{\text{eff}}\,d\tau), & B_{\text{eff}} < \infty \end{cases}, \qquad q_{\text{after}} = Q - \Delta q \ge 0$$
2. **Pre-world static `FLOW`**: $\mu_{\text{flow}} = W_{\text{flow}}\,\Delta q$, $\text{budget} = (1 - W_{\text{flow}})\,\Delta q$.
3. **World consumption**: Adapter returns $\text{consumed} \in [0, \text{budget}]$, leaving slice remainder $r_{\text{slice}} = \text{budget} - \text{consumed} \ge 0$.
4. **Concept-orthogonal dimensionless coupling `AddMatch` and Option P1 sealed distribution pool $P$**:
   - **Concept orthogonality**: Upstream concepts (e.g., `ballistic`) never assume what downstream concepts are wired to `MATCH` (damage, healing, freeze, or unwired `OUT(NONE)`) and cannot pierce the sealed buffer $q_{\text{after}}$ while open. The Adapter reports zero or more dimensionless non-negative coupling gains $(x'_i, g_i \ge 0)$ (when $G = \sum_i g_i > 1$, Core normalizes proportionally $\tilde{g}_i = g_i / G$ and emits `MATCH_GAIN_CLAMPED`; when $G \le 1$, $\tilde{g}_i = g_i, \tilde{G} = G$):
   $$P = \begin{cases} r_{\text{slice}}, & \text{while OPEN (}q_{\text{after}}\text{ is 100\% sealed)} \\ r_{\text{slice}} + q_{\text{after}}, & \text{on CLOSE (via ogmrOpenContextClose or ogmrStepContextClose)} \end{cases}$$
   $$\mu_{\text{match}, i} = \tilde{g}_i\,P, \qquad \mu_{\text{rest}} = (1 - \tilde{G})\,P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}}, & \text{while OPEN} \\ 0, & \text{on CLOSE} \end{cases}$$
   - **Unwired fallback**: Only when `MATCH` or `REST` is unwired (or its outgoing edge weights sum to $< 1$) does the unallocated remainder spill continuously to `OUT(NONE)` ($1 - W_{\text{flow}}$ is already assigned to `budget` and is never double-counted as unhandled).
   - **Machine-checked guarantees** ([Channel.lean](../formal/OGMR/Channel.lean) & [Continuity.lean](../formal/OGMR/Continuity.lean)): exact conservation (1A), component-wise non-negativity (1B), exact finite-$B$ equality with $B = \infty$ whenever $B_{\text{eff}}\,d\tau \ge Q$ (1C), Lipschitz continuity in bandwidth (1D), unconditional open-step bandwidth cap $\mu_{\text{flow}} + \text{consumed} + \sum \mu_{\text{match},i} + \mu_{\text{rest}} \equiv \Delta q \le B_{\text{eff}}\,d\tau$ (1G), and **strict time-step subdivision invariance** when coupled with any rate-homogeneous continuous world semigroup (`ContinuousWorldAdapter`).

---

### 2.4 Strengthened Runtime Invariant `RunInv`, 4-Stage `dTau` Pipeline, and Liveness/Termination Guarantees

1. **Four machine-checked runtime invariants `RunInv`** ([Engine.lean](../formal/OGMR/Engine.lean), established by `createRun` and preserved across arbitrary sequences of `stepRun / cancelRun` against arbitrary/adversarial Adapters):
   - **`LedgerBalanced` (exact open-system conservation)**: For every measure $m \in \mathcal{M}$,
     $$\mu_{\text{inflow}}(m) + \mu_{\text{conv,in}}(m) \;=\; \mu_{\text{absorbed}}(m) + \mu_{\text{held}}(m) + \mu_{\text{unhandled}}(m) + \mu_{\text{conv,out}}(m)$$
   - **`PhysicalHeldEq` (physical in-flight accounting)**: Ledger $\mu_{\text{held}}(m)$ equals identically the physical sum of measure $m$ across all `.lif` accumulators, internal `IntBuf` pipes, open `OutCh` buffers, and `pendingTokens`;
   - **`RunNonneg` (global state and ledger non-negativity)**: Every internal buffer and all 6 ledger columns remain $\ge 0$;
   - **`ClosedOutZeroQ` (zero stranded measure in closed channels)**: Whenever `status != CANCELLED`, every closed `OutCh` has $q = 0$.
2. **Deterministic `ogmrRunStep(run, dTau)` pipeline and exact `remDt` propagation**:
   - **First-step entry opening**: On the first `ogmrRunStep`, all auto-`IN` channels open in deterministic order (closing immediately via `closeChannel(BY_WORLD)` if `ogmrOpenContextClose` was called);
   - **Stage 0 (payload-free zero-duration wake drain)**: Processes active channels flagged by `ogmrRunWakeChannel` via `stepChannel(dTau = 0, budget = 0)` — forcing `budget = 0, supplied = 0` on `IN` (preventing double injection or double $\alpha\cdot\beta$ decay on infinite-bandwidth `IN` channels) while allowing pre-slice `SetLocus / AddMatch / Close` on `OUT(concept)`;
   - **Stage 1 (`IN` supply + `.lif` decay + zero-latency cascade and pigeonhole cycle-dust flush)**: Steps active `IN` channels (clamping non-finite returns even when `budget = +inf`), settles $\alpha/\beta$ decay and leakage on sub-threshold `.lif` nodes ($A_v < \Theta_v$, protecting deferred ready nodes $A_v \ge \Theta_v$ from spurious decay and gating sub-`quantumEpsilon` dust flush on `!upstreamLive` so 60-FPS active trickle inflows are never wiped), and drains zero-latency cascades within the shared per-step `maxActivationsPerStep` budget. On the zero-latency subgraph $G_0$ (covering both `.router` loops and pre-split `.worldOut` `FLOW` loops), tokens track consecutive zero-latency hops `zeroHops`: by the pigeonhole principle, sub-`quantumEpsilon` dust flushes to `OUT(NONE)` only when `zeroHops >= |V_core|` (confirming a cycle), guaranteeing finite-step convergence on all contractive zero-latency cycles with zero slice loss on acyclic DAGs;
   - **Stage 2 (unified causal wave: FIFO `IntBuf` -> diamond-convergent `OutCh(B_eff = inf)` -> finite-`B` `OutCh` + `EXACT_SUBSTEP` tail decay)**: Slices each `IntBuf`, settles each `B_eff = inf` (or `closedOnOpen`) `OutCh` (ensuring diamond branches merge via `mergeLoci` before single-step settlement, preserving Theorem 1C), and settles each finite-`B` `OutCh` in causal FIFO order at most once per tick, cascading outputs immediately (eliminating multi-stage `IntBuf_1 -> IntBuf_2 -> OutCh` pipeline lag so `1x1s == 2x0.5s == 4x0.25s` holds identically). Persistent `OUT(NONE)` keys isolate per-hit `matchIdx` slots and `(targetNode, fromM, toM)` conversion hops so no `OUT(NONE)` channel is ever double-stepped in one tick; idle open `OutCh` buffers ($q = 0$) reset `availDt = 0` at tick start to inherit exact mid-tick `remDt`; early-depleting finite-`B` `OutCh` channels ($Q < B_{\text{eff}}\cdot\text{availDt}$) receive exact active duration `dtActual = Q / B_eff` and propagate `availDt - dtActual` downstream; in `EXACT_SUBSTEP` mode, each `.lif` node tracks elapsed tick decay `nodeDecayedDt[v]` (making Stage-2 `IntBuf -> .lif` cross threshold at the exact same instant as direct `IN -> .lif`) and settles its exact remaining decay `dTau - nodeDecayedDt[v]` after the Stage-2 wave completes;
   - **Stage 3 (liveness guard, quiescent flush, clean cancellation, and terminal state rejection)**: When `maxActivationsPerStep` leaves ready `.lif` nodes ($A_v \ge \Theta_v$) or `pendingTokens` deferred, the `Run` **never** triggers premature quiescent flush or downstream channel closure, remaining `ACTIVE` to resume seamlessly on the next tick. Once all boundary channels are closed, all buffers and decaying `.lif` nodes reach zero, and no ready `.lif` nodes remain, stranded $0 < A_v < \Theta_v$ dead-state measure in non-leaking ($\gamma_v = 0$) nodes flushes via one-shot `OUT(NONE)` and transitions the `Run` to `FINISHED`. Calling `ogmrRunCancel` on an `ACTIVE` `Run` sends `CLOSE(CANCELLED)` to all open boundary channels with zero `stepChannel` calls and zero cascades, freezing in-flight `held` measure and transitioning to `CANCELLED`. Once in a terminal state (`FINISHED` or `CANCELLED`), any subsequent `ogmrRunStep`, `ogmrRunCancel`, or `ogmrRunWakeChannel` call fires zero callbacks and returns `OGMR_STATUS_INVALID_STATE` (`engine_terminal_state_rejects_invalid_state`).

---

## 3. Minimal Formal Grammar (v0.9.0: Pure $G=(V,E)$ x Standardized `ogmr.h` v0.9.0)

```text
/* ---- 1. Lexicon (Context-global IDs + 2 separate unique namespaces + multi-source Import; zero Bridge) ---- */
Lexicon {
  imports[]     : Lexicon[]     // Same Context; diamond identical-ID imports are idempotent; same-space distinct-ID name clash -> ALREADY_EXISTS
  measures[]    : { measureId, name }
                                // Non-empty, unique within measures namespace
  conversions[] : { fromMeasureId, toMeasureId, rate: f64, loss: f64 }
                                // rate > 0, 0 <= loss < 1; global cycle check prod(rate/(1-loss)) <= 1; APSP: (max rate, min loss, min hops, min MeasureId[])
  concepts[]    : { conceptId, name, measureId?, paramRanges: Range[] }
                                // Non-empty, unique within concepts namespace; min <= max
}

/* ---- 2. Surface Modularity (Pure G=(V,E), zero Ports, zero WORLD edges) ---- */
Pattern     { lexicon, nodes[], channels[] }   // Build as reusable subgraph (0 auto-IN allowed) or direct BuildGraph (>= 1 auto-IN required)
Composition { lexicon, instances[], wires[] }  // Wire = (fromInstanceId, fromNodeId, exitKind, toInstanceId, toNodeId, weight, bandwidth > 0)

/* ---- 3. Surface Nodes & Internal Channels (Strict parameter arity + inferred boundaries) ---- */
Node {
  measureId? : MeasureId        // May pass 0 to inherit when conceptId binds a measure; cross-measure incoming edges auto-convert via APSP
  conceptId  : ConceptId        // 0 = internal node (total in-degree == 0 auto-opens IN); != 0 = auto world-acting OUT node
  threshold  : f64              // Theta >= 0 (> 0 lowers to .lif; == 0 lowers to .router or .worldOut)
  leak       : f64              // gamma >= 0 (permitted > 0 when Theta == 0 for generator ergonomics; ignored on lowering)
  params[]   : f64              // Strict arity: conceptId == 0 -> empty; conceptId != 0 -> length == paramRangeCount, clamped to [min, max]
}

Channel {                       // 100% pure internal directed measure queue fromNodeId -> toNodeId (both != 0)
  fromNodeId : NodeId
  toNodeId   : NodeId
  exitKind   : NONE | FLOW | MATCH | REST // MUST be NONE when from.conceptId == 0; MUST be FLOW/MATCH/REST when from.conceptId != 0
  weight     : f64              // [0, 1]; outgoing weight sum per node (or per exitKind) <= 1
  bandwidth  : f64              // (0, +inf] (strictly > 0)
}

/* ---- 4. Algebraic Core IR (Generated by lowerGraph with origin provenance and unit-consistent topoB) ---- */
CoreNode := Router(measureId)
          | Lif(measureId, Theta > 0, gamma >= 0)
          | WorldOut(measureId, conceptId, clampedParams[], topoB, origin=(instanceId, nodeId))
InEntry  := { targetCoreNode, measureId, topoB, origin=(instanceId, nodeId) }
CoreEdge := { edgeId, fromCoreNode, exitKind, toCoreNode, weight, bandwidth }
```

### 3.1 JSON Interchange Schemas (`spec/schemas/`) and Conformance Test Vectors (`spec/vectors/`)

While Core `ogmr.h` exposes a pure programmatic C11 Builder API (zero built-in JSON parser dependency), OGMR `0.9.0` ships a self-contained, language-independent `spec/` bundle containing **JSON Schema Draft 2020-12** interchange formats under `spec/schemas/` and published cross-language conformance test vectors under `spec/vectors/`:

- **Asset Interchange Schemas (`spec/schemas/`)**:
  - [lexicon.schema.json](schemas/lexicon.schema.json) (`format: "ogmr-lexicon/0.9.0"`)
  - [pattern.schema.json](schemas/pattern.schema.json) (`format: "ogmr-pattern/0.9.0"`)
  - [composition.schema.json](schemas/composition.schema.json) (`format: "ogmr-composition/0.9.0"`)
- **Cross-Language Conformance Suite (`spec/vectors/`, validated by [vectors.schema.json](schemas/vectors.schema.json))**:
  - [lexicon.json](vectors/lexicon.json) (`format: "ogmr-vectors-lexicon/0.9.0"`): valid/invalid lexicons, diamond `Import`, Theorem 2 arbitrage cycles, and canonical 4-tuple APSP routes;
  - [graph.json](vectors/graph.json) (`format: "ogmr-vectors-graph/0.9.0"`): valid/invalid patterns & compositions, auto-`IN/OUT` inference, `(instanceId, nodeId)` provenance, unit-converted `topologyBandwidth`, and Perron-Frobenius zero-latency contractive cycle checks;
  - [runtime.json](vectors/runtime.json) (`format: "ogmr-vectors-runtime/0.9.0"`): 4-stage execution, Option P1 substep invariance, exact continuous exponential LIF (`exp / expm1 / log`) `FIXED` and `EXACT_SUBSTEP` modes, Stage-0 `WakeChannel`, `Cancel`, terminal `INVALID_STATE` rejection, slot-isolated `OUT(NONE)`, and all 5 `OgmrDiagnosticCode` clamps.
- **RFC-8259 JSON Encoding Conventions** (designed for zero-glue compatibility across C11 `yyjson`, `Ajv2020` `strict: true`, C++23 `std::optional<double>`, and Rust `Option<f64>`):
  1. **Unbounded bandwidth (`+INFINITY`)**: omit `"bandwidth"` or encode as `null`; finite bandwidth encodes as a JSON number `> 0`.
  2. **Unbounded parameter bounds (`-INFINITY` / `+INFINITY`)**: omit `"min"` / `"max"` or encode as `null`.
  3. **1-based positional IDs**: `nodes[0..N-1]` maps directly to 1-based `OgmrNodeId` `1..N`, and `instances[0..K-1]` maps directly to 1-based `OgmrInstanceId` `1..K`.

---

## 4. Seven Cross-Domain End-to-End Verification Scenarios (Machine-Checked in Lean 4)

> [!TIP]
> All 7 domain scenarios below are machine-checked over pure $G=(V,E)$ graphs via `decide +kernel` in [Examples.lean](../formal/OGMR/Examples.lean). For scenarios with positive continuous decay $\gamma > 0$ (2B under-threshold detonation, Scenario 4, Scenario 7), the prose cites exact analytic continuous-time exponential values alongside the Lean kernel's zero-imbalance rational Pade `[0/3]` verification.

### Scenario 1: Carrier-Free Amphibious Conditional Split ($B=\infty$ / $B=10^6$ / Throttled Continuous $B=4$) + Multi-Hop Conversion Loss
> - **Lexicon**: `mana->ice(0.8, 0.1)`, `mana->fire(0.8, 0.1)`, `fire->mana(0.5, 0.3)`. Theorem 2 cycle check: $\frac{0.8}{0.9}\times\frac{0.5}{0.7} = \frac{4}{6.3} \le 1$; APSP derives indirect route `fire->mana->ice` (net rate `0.4`).
> - **Pure $G=(V,E)$ graph**: `N1_In(mana, concept=NONE)` (in-degree 0 auto-`IN`) -> `N2_Sensor(mana, concept=wet_sensor)` (auto-`OUT`); `N2_Sensor` exits: `MATCH -> N3_Shock(ice, chill_shock)`, `REST -> N4_Heat(fire, heat_wave)`; `N4_Heat` exit: `REST -> N5_Nova(ice, frost_nova)`.
- **Discrete pulse `100 mana` ($B_{\text{eff}} = \infty$ and large finite $B_{\text{eff}} = 10^6$ produce bit-identical worlds)**: `N2_Sensor` observes wetness coupling `AddMatch(0.7)`, `consumed = 0` -> `MATCH = 70`, `REST = 30`; `N3_Shock` absorbs `56 ice` (emitting `7 mana` conversion loss to `OUT(NONE)`); `N4_Heat` absorbs `14 fire` (`3 mana` loss) and passes slice remainder `10 fire` via `REST` across two-hop `fire->mana->ice` (`3 fire + 0.5 mana` loss, yielding `4 ice`); `N5_Nova` absorbs `3 ice` and spills `1 ice` via unwired `REST -> OUT(NONE)`. Exact 3-measure conservation: `mana(105 == 105)`, `fire(24 == 24)`, `ice(60 == 60)`.
- **Option P1 throttled continuous sensor substep invariance (inflow `10 mana/s > B_eff = 4 mana/s`)**: Even with a naive memoryless Adapter reporting `AddMatch(0.7)` every tick, Option P1 bandwidth sealing and Stage-2 causal cascading yield **identical exact rationals** across `1x1.0s`, `2x0.5s`, and `4x0.25s` (`shock = 56/25`, `heat = 24/25`, `unhandledMana = 2/5`, `held = 6`), opening exactly **2** branch-isolated persistent `OUT(NONE)` byproduct channels (`mana->ice` and `mana->fire`, reused across all 4 ticks of `0.25s` without thrashing, `ex1_throttled_sensor_p1_substep_invariant`).

### Scenario 2: Continuous Ballistic Carrier (Dissipation Trail / Static `FLOW` / Unwired `MATCH` Explosion / Single-Node Self-Loop Pierce / LIF Detonation Threshold)
> - **Locus and parameters**: `x(tau) = {pos: 20*tau, dist: 20*tau, tag}`; `ballistic` declares 2 parameter ranges (`params = [speed=20, maxRange=60]`, `openChannel` returns $B_{\text{eff}} = 10/\text{s}$).
- **2A (Bare fireball with zero outgoing edges: `N1_In(fire, NONE) -> N2_Ball(fire, ballistic)`)**:
  - In flight, each step slices `dq = 10*dTau`, propulsion consumes `6*dTau`, and unconsumed `r_slice = 4*dTau` flows via unwired `REST` into **1 persistent `OUT(NONE)` channel** as a continuous spark trail; on wall impact at `1.5s` (`30m`), the callback invokes `AddMatch(x_wall, 1.0) + Close`:
  - **Fixed step `dTau = 0.5s` (`ex2a_bare_fireball_verified`)**: ticks 1-2 (`0..1.0s`) emit spark trail `2 + 2 = 4`; on tick 3 (`1.0..1.5s`) impact close releases $P = r_{\text{slice}}(2) + q_{\text{after}}(85) = 87$ into a one-shot unwired-`MATCH` `OUT(NONE)` explosion (`9 propulsion + 4 trail + 87 explosion = 100`);
  - **Continuous limit `dTau -> 0` (`theorem_collision_step_discretization_bound`)**: $r_{\text{slice}} \to 0$ at collision instant, converging linearly to `9 propulsion + 6 trail + 85 explosion = 100`.
- **2B / 2C (Static `FLOW(w=0.4) -> N3_Heal(heal_aura)` + `MATCH -> N4_Boom(boom)`)**: Core pre-splits **`4*dTau` to `FLOW`** for the continuous healing aura and passes `6*dTau` as `ballistic` budget:
  - **Full-propulsion pierce (2-stage DAG `Ex2B` and 1-node `REST -> N2_Ball` self-loop `Ex2C` produce identical worlds)**: grazing Enemy 1 at `1.0s` (`20m`, $q_{\text{after}} = 90$) calls `AddMatch(x_e1, 0.4) + Close` -> `MATCH` deals `36` to Enemy 1 while `REST` routes `54` into the continuation node or self-loop (`remDt = 0` on that tick, opening a fresh carrier channel on the next tick with zero double-stepping); hitting Enemy 2 squarely at `2.0s` (`40m`, $q_{\text{after}} = 44$) calls `AddMatch(x_e2, 1.0) + Close` -> deals `44`. Total: `8 heal + 12 propulsion + 36 enemy1 + 44 enemy2 = 100`;
  - **Max-range self-detonation (`REST -> N4_Boom`)**: reaching `60m` at `3.0s` calls `SetLocus(x_maxRange) + Close` (zero `AddMatch`) -> remaining `70` detonates via `REST` (`12 + 18 + 70 = 100`);
  - **Partial propulsion + downstream LIF detonation threshold (`N4_Boom(Theta=50, gamma=0.5)`, `consumed = 2*dTau`)**: in-flight `r_slice = 4*dTau` trickles into `N4_Boom`, whose steady-state asymptote $4 / 0.5 = 8 < 50$ never false-detonates (leaking harmless sparks, analytic `5.785`); `Close` at `3.0s` dumps `70`, pushing the accumulator across `50` (analytic `76.215`) to trigger one `50`-damage detonation while residual heat leaks cleanly to zero (`ex2b_partial_threshold_verified`, exact total `100`).

### Scenario 3: Economic Escrow Contract (`(instanceId, nodeId)` Multi-Entry Provenance + Dormant $B_{\text{eff}}=0$ + `mergeLoci` + Zero-`returned` Refund)
> - **Pure $G=(V,E)$ graph**: Two auto-`IN` entries `N1_InA(gold, NONE)` and `N2_InB(gold, NONE)` feed `N3_Pool(gold, Theta=100, gamma=0, NONE) -> N4_Escrow(gold, escrow)` (`openChannel` returns dormant $B_{\text{eff}} = 0$), with `N4_Escrow` wired solely on `MATCH -> N5_Pay(gold, pay)` (`REST` left unwired). In `openChannel`, the Adapter binds Buyer A / Buyer B contribution contexts directly via `info.nodeId` (`1` vs `2`) without guessing `channelId`.
- **Fulfilled deal**: Buyer A (`60`) and Buyer B (`40`) merge via `mergeLoci` at `N3_Pool(Theta=100)` into `{A:60, B:40}` and enter dormant `N4_Escrow` (idling across arbitrary ticks with zero calls and zero loss); when Seller C delivers, the host calls `ogmrRunWakeChannel(run, escrowChId)`, and the next tick's Stage-0 callback invokes `AddMatch(x_C, 1.0) + Close` -> `N5_Pay` pays Seller C `100 gold`;
- **Default / cancellation**: waking and calling `Close` alone routes `100 gold` with `{A:60, B:40}` via unwired `REST` into one-shot `OUT(NONE)`, allowing the Adapter to refund A (`60`) and B (`40`) pro-rata;
- **Underfunded crowdfund flush**: if Buyer A deposits `60` and both entries close, Stage-3 quiescent flush automatically returns the stranded `60 gold` with `x_A` via one-shot `OUT(NONE)` to Buyer A and transitions the `Run` to `FINISHED`.

### Scenario 4: Open Continuous Stream (`openChannel` Bandwidth Amplification + Internal Smoothing Pipe + `FIXED` vs `EXACT_SUBSTEP` + Post-`IN` Keep-Alive)
> - **Pure $G=(V,E)$ graph**: `N1_In(mana, NONE) -> N2_Charge(fire, Theta=30, gamma=0.1, NONE)` -> **finite-bandwidth internal edge `(B = 10/s)`** -> `N3_Laser(fire, fire_beam)` ($B_{\text{eff}} = \infty$). Although `N1_In` has `topologyBandwidth = +inf`, the caster Adapter returns actual supply rate $B_{\text{eff}} = 15/\text{s}$ in `openChannel` (`mana->fire` rate `1.0`).
- Analytic first threshold crossing $\tau_0 = 2.2314\text{s}$: under `dTau = 1.0s`, `FIXED` mode emits its first laser slice on tick 3, whereas `EXACT_SUBSTEP` splits $[2, 3)\text{s}$ at $\tau_0$ and immediately fires the remaining sub-interval $\Delta = 0.7686\text{s}$ for `7.686` emitted laser energy (analytic balance `45.000 == leak(3.903) + emit(7.686) + held_pipe(22.314) + held_lif(11.097)`; machine-checked over exact rationals in `ex4_n2_substep_fires_early_and_conserves`);
- **Stream stability and open keep-alive**: Finite-bandwidth `IntBuf(B=10/s)` smooths periodic threshold pulses into **1 unbroken continuous laser `OutCh`** (`laserOpens = 1`); after `IN` closes at `t = 4s`, the `Run` stays `ACTIVE` until internal pipe buffers and `.lif` residual heat drain completely (`FINISHED`).

### Scenario 5: Strictly Contractive Feedback Loop (Resonant Echo Delay Loop + Quiescent Dead-State Flush)
> - **Pure $G=(V,E)$ graph**: `N1_In(mana, NONE)` feeds router `N2_Split(mana, NONE)` splitting `w = 0.5, B = inf` to `N3_Pulse(mana, echo_pulse)` and `w = 0.5, B = 20/s` to `N4_Delay(mana, Theta=10, gamma=0, NONE)` wired back into `N2_Split`.
- Injecting `100 mana` at `dTau = 0.5s` emits `50` immediately on tick 1, followed by 9 resonant echoes of `5` each as the feedback pipe slices `10` per tick through `N4_Delay -> N2_Split`, finally flushing the sub-threshold `5 mana` trapped in `N4_Delay` via quiescent `OUT(NONE)` (`50 + 9*5 + 5 = 100`).

### Scenario 6: Reversible Modulation Field $\Delta\mathcal{L}_m$ (Arcane Shield: Guaranteed `closeChannel` Teardown + Stage-0 Shatter Recoil)
> - **Pure $G=(V,E)$ graph**: `N1_In(mana, NONE)` injects `50 mana` -> `N2_Shield(mana, arcane_shield)` (`openChannel` installs damage-reduction field $\Delta\mathcal{L}_{\text{shield}}$ and returns upkeep rate $B_{\text{eff}} = 10/\text{s}$), wired `REST -> N3_Recoil(mana, shatter_nova)`.
- **Natural expiry (`5.0s`)**: `stepChannel` consumes `10*dTau` upkeep per tick ($r_{\text{slice}} = 0$); upon depletion at `5.0s`, Core guarantees `closeChannel(DEPLETED)`, reverting $\Delta\mathcal{L}_{\text{shield}}$ (`50 absorbed`);
- **Mid-duration boss shatter (`2.0s`)**: after `20` upkeep consumed (`30` sealed in buffer), the host calls `ogmrRunWakeChannel(run, shieldChId)`, and Stage 0 invokes `SetLocus(x_shatter) + Close` -> Core fires `closeChannel(BY_WORLD)` to tear down the shield and routes the sealed `30 mana` with `x_shatter` along `REST` into `N3_Recoil` (`20 + 30 = 50`).

### Scenario 7: Multi-Source Heterogeneous LIF Coincidence Gate (`50 spirit + 1 lifespan -> summon`, Zero `minArrivals`)
> - **Lexicon**: `spirit -> ritual (rate = 1.0)`, `lifespan -> ritual (rate = 50.0)` (one-way into `ritual`, mutually non-interchangeable).
> - **Pure $G=(V,E)$ graph**: Dual auto-`IN` entries `N1_InSpirit(spirit, NONE)` ($B_{\text{eff}} = 10/\text{s}$ by `nodeId`) -> `N3_SpiritGate(spirit, Theta=50, gamma=0, NONE) -> N5_Summon(ritual, Theta=90, gamma=0.5, NONE) -> N6_Ritual(ritual, summon)` and `N2_InLife(lifespan, NONE)` ($B_{\text{eff}} = 0.2/\text{s}$) -> `N4_LifeGate(lifespan, Theta=1, gamma=0, NONE) -> N5_Summon`.
- **Single-source anti-spam bound**: Feeding either input alone produces at most one `50 ritual` pulse every $5.0\text{s}$; under $\gamma = 0.5/\text{s}$ leakage, `N5_Summon` peaks at $A_{\max} = \frac{50}{1 - e^{-2.5}} \approx 54.47 < 90$ (also strictly $< 90$ under rational Pade `[0/3]`, proved in `ex7_single_source_cheat_impossible`), making single-resource triggering mathematically impossible;
- **Coincidence firing**: When both pulses arrive within coincidence window $\Delta t \le \frac{1}{0.5}\ln\frac{50}{40} \approx 0.446\text{s}$, `mergeLoci` combines both sacrifice contexts as `N5_Summon` crosses `90` to trigger the summon, while pre-arrival and post-firing residual heat leaks cleanly to `OUT(NONE)` with exact 3-measure conservation (`ex7_coincidence_summon_verified`).

---

## 5. Verification Summary (v0.9.0 Formal Spec x Lean 4.36.0 `383` Theorems x `ogmr.h` v0.9.0 `35` Functions)

| Pillar | Locked Guarantee | Status |
|---|---|---|
| **Unified Lexicon & Measure Algebra** | Context-global IDs + **2 separate non-empty unique namespaces** + diamond-idempotent multi-source `Import` (zero `Bridge`) + $O(|\mathcal{M}|\cdot|E|)$ memoized Bellman-Ford Theorem 2 arbitrage check + complete canonical 4-tuple lexicographic APSP + sealed `CompiledLexicon` | Machine-checked in Lean 4 |
| **Pure $G=(V,E)$ & Static Soundness** | Zero `Port`, zero `WORLD` edges; `Pattern / Composition` flattening soundness + automatic `IN/OUT` inference + **`(instanceId, nodeId)` provenance** + **strict parameter arity** + unit-consistent `topologyBandwidth` + Perron-Frobenius contractive zero-latency cycle theorem | Machine-checked in Lean 4 |
| **Option P1 & Concept-Orthogonal Coupling** | Unified 3-exit equation across all $B_{\text{eff}} \in [0,\infty]$ + **dimensionless `AddMatch` `gain` with proportional normalization** + continuous Adapter semigroup substep invariance + unified causal wave zero-lag multi-stage `IntBuf` pipeline | Machine-checked in Lean 4 |
| **Runtime Invariants & C11 ABI** | `RunInv` + `ChannelIdInv` + exact terminal conservation + pigeonhole `zeroHops` cycle convergence + Stage-2 `EXACT_SUBSTEP` unification + 35-function `ogmr.h` v0.9.0 (`-std=c11 -Wall -Wextra -Wpedantic -Wshadow -Werror` + `_Static_assert`) | Dual-verified in Lean 4 & C11 |
