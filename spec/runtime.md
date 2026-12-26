# OGMR Operational Runtime and World-Adapter Guide (v0.9)

> Tier 1 (Highly Stable · Pure Kernel-Proved) — Discrete Execution Model, Channel Roles, Universal Runtime Proofs, and Illustrative Scenarios

This guide is written for **world designers, adapter authors, and runtime users**. It explains how the continuous core of [theory.md](theory.md) operates on finite discrete ticks $\Delta\tau$, and describes operational conventions. Kernel-checked `@[ogmr_prop]` theorems establish the displayed propositions under their hypotheses. The prose explains the specification and the audit checks theorem references and dependencies. Runtime coverage is limited to the formal statements. Section 5 provides seven non-normative illustrative walkthroughs.

For the language-agnostic abstract interface and extension rules, see [interface.md](interface.md); for the concrete native binary ABI binding, see [c-api.md](c-api.md).

## Table of Contents

- [1. Operational Mental Model and Theory-to-Runtime Correspondence](#1-operational-mental-model-and-theory-to-runtime-correspondence)
- [2. Surface Flow Graph Validation, Core IR Lowering, and Topological Bandwidth](#2-surface-flow-graph-validation-core-ir-lowering-and-topological-bandwidth)
- [3. Operational Channel Roles and World-Adapter Collaboration](#3-operational-channel-roles-and-world-adapter-collaboration)
- [4. Deterministic Four-Stage Tick Pipeline and Ledger Lifecycle](#4-deterministic-four-stage-tick-pipeline-and-ledger-lifecycle)
- [5. Non-Normative Illustrative World-Modeling Walkthroughs](#5-non-normative-illustrative-world-modeling-walkthroughs)

---

## 1. Operational Mental Model and Theory-to-Runtime Correspondence

This section summarizes how the continuous primitives of Tier 0 map onto discrete tick execution, channel roles, and the four-stage pipeline specified below.

```text
        ┌── Host World W
        │
        │  Stage 1: IN Supply (0 <= amt <= B_eff * dTau)
        ▼
  ┌ ··▶ ├── Core IR (.router / .lif / .worldOut)
  ·     │
  ·     ├── End of Stage 2 (coalesced per tick in Core) · OUT(NONE)
  ·     │     └──▶ Unrefusable Dissipation Sink (heat, sparks, overflow, refund)
  ·     │
  ·     └── Stage 2: Causal Wave · OUT(concept)
  ·           └──▶ World Actions / Reversible Modulations (open / step / match / close)
  ·                 │
  └·················┘  1-bit Wake (settled in Stage 0 of next tick, dTau = 0)
```

### 1.1 Continuous Theory to Discrete Runtime Correspondence

| Tier 0 Continuous Primitive | Tier 1 Operational Realization | Exactness vs Discretization Behavior | Formal Theorem / Gate Backing |
|---|---|---|---|
| Conservative Transport Conduit ($B \in (0, +\infty]$) | Zero-latency edges ($B = +\infty$) resolved synchronously in Stage 1; finite-bandwidth internal pipes (`IntBuf`, $B < +\infty$) advanced in Stage 2. | Exact for constant inflow (`Refill-Then-Slice`); $(I_{\max} - I_{\min})\Delta\tau$ bound for time-varying inflow; zero-latency cycles require strict contraction ($< 1$). | `bridge_skorokhod_refill_then_slice_exact`; `bridge_skorokhod_nonconstant_inflow_bound`; `validateGraph_zeroLatencyCycles_contractive`; `engine_stepOneIntBuf_exact_law` |
| Open-System Boundary Inflow Flux $J_{\text{in}}(t)$ | Automatic `IN` supply channels derived from concept-less zero-in-degree nodes, opened on Tick 1 in canonical topological order (isomorphism-equivariant when entry signatures are distinct; ties break stably by node index). | Adapter supplies finite measure $\le B_{\text{eff}}\Delta\tau$ per tick; $B_{\text{eff}} = 0$ closes immediately with `BY_WORLD` to prevent zombie runs. | `autoIn_canonical_order_iso_equivariant`; `engine_openAutoInStep_exact_trace`; `engine_immediateClose_and_zeroBwIn_sound`; `engine_stepInChannel_supply_cap_clamped` |
| Open-System 3-Exit Boundary Operator ($\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$) | `OUT(concept)` world-action channels carrying `(measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`, with sealed $q_{\text{after}}$ while open and dormant $B_{\text{eff}} = 0$ wake support. | Exact conservation on every tick; open-step buffer sealing eliminates jump discontinuities; on a finite-bandwidth closing step with bounded consumption ($0 \le c \le (1 - W_{\text{flow}})\,\text{sliceQty}$) and a single unit-gain collision ($g = 1$), the excess pool release satisfies $0 \le P - q_{\text{after}} \le (1 - W_{\text{flow}}) B\Delta\tau$ ($O(\Delta\tau)$ single-step boundary bound); early depletion settles at exact $Q/B$. | `theorem1_conservation`; `bridge_collision_close_discretization_bound`; `engine_out_early_depletion_exact_time`; `engine_dormant_zero_bw_out_and_wake` |
| Open-System Conservation Complement / Slack Flux $\Phi_{\text{diss}}(t)$ | Unrefusable terminal `OUT(NONE)` dissipation sinks (`conceptId = none`), coalesced per stream origin at the end of Stage 2 (at most 1 step per channel per tick). | Exact conservation closure (`held = 0` on `FINISHED`); Adapter observes and realizes waste/heat/overflow via `locus` but cannot refuse or delay delivery. | `persistent_unhandled_at_most_one_step_per_tick`; `engine_flushPersistentUnhandled_firewall_and_trace`; `engine_stepRunCore_finished_exact_conservation` |
| Continuous LIF Accumulator ($\text{decay}(\gamma t)$ & first-passage $\tau_0$) | Core IR `.lif` nodes parameterized by a `DecayModel` (analytical exponential $e^{-\gamma\Delta\tau}$ in floating-point implementations; exact-rational Padé `[0/3]` `defaultDecayModel` in Lean 4), with selectable `FIXED` or `EXACT_SUBSTEP` intra-step crossing mode and relative `quantumEpsilon` dust flush. | Padé `[0/3]` has positive, monotone damping on the positive real axis, tends to zero at infinity and has local one-step error $\le (\gamma\Delta\tau)^4 / 24$; `EXACT_SUBSTEP` solves crossing exactly for $\gamma \le 0$ and produces a 32-step rational evaluator endpoint bracket ($\Delta\tau / 2^{32}$ width on the configured `DecayModel`) when $\Delta\tau > 0$, $\text{amt} > 0$, $\gamma > 0$, and $\text{evalAt}(0) < \Theta \le \text{evalAt}(\Delta\tau)$, propagating $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$; dust flush is scale-invariant. | `bridge_pade03_local_error_and_damping`; `bisectLifCrossing_bounds_and_zero_leak_exact`; `engine_lif_trickle_protection_exact`; `engine_final_decay_dust`; `relative_quantumEpsilon_scale_invariant` |
| Simultaneous Continuous Multi-Stage Coupling | Condensation-DAG Stage-2 causal rank wave (`OutCh(u) < IntBuf(u→v) < OutCh(v)`) with single-step-per-tick scheduling on finite-bandwidth internal edges and finite-bandwidth `OUT(concept)` channels (subsequent arrivals on an already-stepped finite edge or channel buffer for the next tick; infinite-bandwidth `OUT(concept)` channels on contractive zero-latency feedback cycles iterate synchronously under `quantumEpsilon` and `maxActivationsPerStep`). | Exact two-stage constant-inflow pipe semigroup invariance and strict condensation-DAG minimum-key scheduling across inter-SCC edges; cyclic feedback advances deterministically with each finite-bandwidth edge and finite-bandwidth `OUT(concept)` channel stepping at most once per tick in ordinary Stage-2 delivery (in addition to any Stage-0 Wake) under `maxActivationsPerStep`. | `stage2_causal_rank_strict_order`; `two_stage_skorokhod_semigroup`; `engine_diag_activationLimitHit_iff` |

---

## 2. Surface Flow Graph Validation, Core IR Lowering, and Topological Bandwidth

This section presents the formal surface flow-graph definitions, validation predicates, 3-variant Core IR lowering, canonical entry ordering, and transitive topological bandwidth theorems below.

### Surface Flow Graph and Static Validation

Surface flow graphs are pure directed multigraphs $G = (V, E)$ with zero explicit port
declarations, zero sentinel `WORLD` edges, and zero boundary bandwidth fields.

- Each node carries `(measure, threshold Θ, leak γ, conceptId?, params[])`.
- Each internal channel `(fromNode, toNode, exit?, weight, B)` connects two internal nodes
  strictly within $V$.
- **Exit Discipline**: nodes without a concept (`conceptId = none`) emit edges with `exit = none`;
  nodes with a concept (`conceptId = some c`) partition outgoing edges across three disjoint exits:
  `flow` (static pre-split), `match_` (contact/target coupling), and `rest` (residual complement).

**Verified Properties (Lean 4 Theorems)**

- **Rejection of Non-Positive Internal Bandwidth** (`OGMR.validatePattern_rejects_nonpos_bandwidth`): Any `FlowGraph` containing an internal edge with non-positive finite bandwidth ($b \le 0$)
is universally rejected by both `validatePattern` and `validateGraph`, preventing internal zombie deadlocks.
- **Strict Parameter Arity and Bound-Concept Measure Agreement** (`OGMR.validatePattern_node_contracts_sound`): Whenever `validatePattern clex g = true`, every node satisfies $\Theta \ge 0$, $\gamma \ge 0$,
empty `params` on concept-less nodes, exact parameter arity matching the Lexicon on concept-bearing nodes,
and exact measure agreement whenever the concept binds a specific measure.
- **Contractive Zero-Latency Subgraph Guarantee** (`OGMR.validateGraph_zeroLatencyCycles_contractive`): Consider the zero-latency subgraph $G_0$ consisting of all positive-weight edges with
$B = +\infty$ leaving internal nodes (or `FLOW` exits of world-action nodes). Static validation
enforces via strongly connected component reachability and slack checks that:

1. **Strict per-walk contraction**: whenever `validateGraph clex g = true`, **every** non-empty
   closed walk $c$ in $G_0$ satisfies $\text{zeroWalkGain}(c) < 1$ (cumulative edge-weight $\times$
   conversion-rate product strictly below $1$), rejecting lossless infinite-bandwidth loops at
   compile time;
2. **Acyclic completeness & walk-length bound**: whenever $G_0$ is a DAG
   ($\forall u,\, \text{reach}_{G_0}(u, u) = \text{false}$), Rule 4 unconditionally accepts the
   graph and every directed walk in $G_0$ has strictly bounded length $< |V|$.

<details>
<summary>Formal Lean 4 Specification (structure <code>OGMR.FlowGraph</code> + 3 proved property theorems)</summary>

```lean
structure OGMR.FlowGraph (nM : Nat) (nC : Nat) (nV : Nat) where
  nodes : Fin nV → OGMR.NodeDef nM nC
  edges : List (OGMR.EdgeDef nV)
```

```lean
theorem OGMR.validatePattern_rejects_nonpos_bandwidth :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (e : OGMR.EdgeDef nV),
    e ∈ g.edges →
      ∀ (b : Rat),
        e.bandwidth = OGMR.Bandwidth.finite b →
          b ≤ 0 → OGMR.validatePattern clex g = false ∧ OGMR.validateGraph clex g = false
```

```lean
theorem OGMR.validatePattern_node_contracts_sound :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validatePattern clex g = true →
      ∀ (v : Fin nV),
        0 ≤ (g.nodes v).threshold ∧
          0 ≤ (g.nodes v).leak ∧
            ((g.nodes v).conceptId = none → (g.nodes v).params = []) ∧
              ∀ (c : Fin nC),
                (g.nodes v).conceptId = some c →
                  (g.nodes v).params.length = (clex.lexicon.concepts c).params.length ∧
                    ∀ (cm : Fin nM),
                      (clex.lexicon.concepts c).measure = some cm →
                        (g.nodes v).measure = cm
```

```lean
theorem OGMR.validateGraph_zeroLatencyCycles_contractive :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    (OGMR.validateGraph clex g = true →
        ∀ {u : Fin nV} (c : OGMR.ZeroWalk clex g u u),
          1 ≤ OGMR.zeroWalkLen c → OGMR.zeroWalkGain c < 1) ∧
      ((∀ (u : Fin nV), OGMR.rule4Reach (OGMR.rule4ZeroEdges clex g) u u = false) →
        OGMR.validateRule4ZeroLatencyCycles clex g = true ∧
          ∀ (u v : Fin nV) (w : OGMR.DirWalk (OGMR.rule4ZeroEdges clex g) u v),
            OGMR.dirWalkLen w < nV)
```

</details>

### Three-Variant Core IR and Deterministic Lowering

Compilation lowers every validated surface `FlowGraph` deterministically into an algebraically
pure 3-variant Core IR (`CoreGraph`), eliminating surface sugar before execution:

1. **`.router (measure)`**: stateless zero-threshold internal router (`Θ = 0`, no concept);
2. **`.lif (measure, threshold, leak)`**: stateful Leaky Integrate-and-Fire accumulator (`Θ > 0, γ ≥ 0`);
3. **`.worldOut (measure, conceptId, params, topoB)`**: zero-threshold external world action node
   carrying clamped parameters and derived topological bandwidth.

Any surface node combining both accumulation ($\Theta > 0$) and a world concept (`conceptId = some c`)
is lowered into two connected Core IR nodes: `.lif →(weight = 1, B = +∞) .worldOut`.

Parallel `B = +∞` edges with the same source, destination and exit sum their weights at the
first edge's position and ID. Finite-bandwidth pipes retain separate IDs and buffers.

**Verified Properties (Lean 4 Theorems)**

- **Well-Typed Lowering, Unique Edge IDs, and Sub-Markovian Weights** (`OGMR.lowerGraph_wellTyped`): Static graph validation guarantees that every lowered `CoreGraph` is well-typed and structurally
valid before any Run can be created:

1. Every internal edge has strictly positive bandwidth $B \in (0, +\infty]$, non-negative weight,
   and an APSP-reachable measure conversion route between its endpoint measures;
2. Every node's outgoing weight sum is sub-Markovian ($\le 1$, per exit kind on world-out nodes);
3. Every world-out node agrees with its concept's bound measure (if any) and carries exact-arity
   parameters clamped inside the Lexicon's `[lo, hi]` parameter ranges;
4. Every runnable graph has at least one automatic `IN` entry and strictly unique internal `edgeId`s.
- **Zero-Threshold Lowering to Stateless Router** (`OGMR.lowerGraph_zero_threshold_is_router`): Any concept-less node with $\Theta = 0$ (whether $\gamma = 0$ or $\gamma > 0$) lowers
deterministically to `.router (g.nodes v).measure`.
- **Isomorphism-Equivariant Automatic IN Entry Order** (`OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant`): Every concept-less node with total internal in-degree $0$ automatically becomes an entry `IN`
channel when compiling a runnable graph. Core sorts all automatic `IN` entries by a canonical
topological signature derived strictly from graph structure, measures, concepts, weights, and
bandwidths (entries with identical signatures retain stable insertion order). Under any graph
isomorphism $\pi : G_1 \cong G_2$ whose automatic `IN` entries have **distinct** topological
signatures (`((autoInNodes g1).map (topoSig clex g1 nV)).Nodup`):

1. `canonicalAutoInNodes` is strictly $\pi$-equivariant (`canonicalAutoInNodes clex g2 = (canonicalAutoInNodes clex g1).map π`);
2. The lowered `(lowerGraph clex g).inEntries` lists carry the **identically equal** sequence of
   entry measures;
3. On any fresh active Run created via `createRunCore` (`inEntriesOpened = false`), Stage 0
   (`vrEnsureInEntriesOpened`) opens `inChannels` in exact `inEntries` order, producing the
   identically equal opened measure sequence for `g1` and `g2`.
- **Exact Lowering Under Parallel Infinite-Bandwidth Subdivision** (`OGMR.lowerGraph_parallel_inf_merge`): Replacing one infinite-bandwidth edge by any nonempty adjacent list of parallel edges
with the same total weight preserves the internal edges and next ID exactly. If the surface
automatic `IN` order is unchanged, the entire Core IR is identical. Every adapter then observes
the same execution and callback trace, including the weighted lists passed to `mergeLoci`.

<details>
<summary>Formal Lean 4 Specification (inductive <code>OGMR.CoreNode</code> + 4 proved property theorems)</summary>

```lean
inductive OGMR.CoreNode (nM : Nat) (nC : Nat) : Type where
  | router : Fin nM → OGMR.CoreNode nM nC
  | lif : Fin nM → Rat → Rat → OGMR.CoreNode nM nC
  | worldOut : Fin nM → Fin nC → List Rat → OGMR.Bandwidth Rat → OGMR.CoreNode nM nC
```

```lean
theorem OGMR.lowerGraph_wellTyped :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      OGMR.CoreGraphWellTyped clex (OGMR.lowerGraph clex g)
```

```lean
theorem OGMR.lowerGraph_zero_threshold_is_router :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (v : Fin nV),
    (g.nodes v).conceptId = none →
      (g.nodes v).threshold = 0 →
        (OGMR.lowerGraph clex g).nodes ⟨↑v, ⋯⟩ = OGMR.CoreNode.router (g.nodes v).measure
```

```lean
theorem OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g1 g2 : OGMR.FlowGraph nM nC nV)
    (π : Fin nV → Fin nV),
    OGMR.FlowGraphIso g1 g2 π →
      (List.map (OGMR.topoSig clex g1 nV) (OGMR.autoInNodes g1)).Nodup →
        OGMR.canonicalAutoInNodes clex g2 =
            List.map π (OGMR.canonicalAutoInNodes clex g1) ∧
          List.map (fun x => x.measure) (OGMR.lowerGraph clex g2).inEntries =
              List.map (fun x => x.measure) (OGMR.lowerGraph clex g1).inEntries ∧
            ∀ {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w0 : W)
              (initLocus : Locus) (tag runId : Nat),
              List.map (fun x => x.measureId)
                    (OGMR.vrEnsureInEntriesOpened adp
                          (OGMR.createRunCore (OGMR.lowerGraph clex g2) w0 initLocus tag
                            runId)).run.inChannels =
                  List.map (fun x => x.measure) (OGMR.lowerGraph clex g2).inEntries ∧
                List.map (fun x => x.measureId)
                    (OGMR.vrEnsureInEntriesOpened adp
                          (OGMR.createRunCore (OGMR.lowerGraph clex g2) w0 initLocus tag
                            runId)).run.inChannels =
                  List.map (fun x => x.measureId)
                    (OGMR.vrEnsureInEntriesOpened adp
                          (OGMR.createRunCore (OGMR.lowerGraph clex g1) w0 initLocus tag
                            runId)).run.inChannels
```

```lean
theorem OGMR.lowerGraph_parallel_inf_merge :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (pre post : List (OGMR.EdgeDef nV)) (u v : Fin nV) (ex : Option OGMR.ExitKind)
    (w : Rat) (ws : List Rat),
    have edge := fun a => { fromNode := u, toNode := v, exit := ex, weight := a };
    have split :=
      { nodes := g.nodes, edges := pre ++ edge w :: (List.map edge ws ++ post) };
    have single := { nodes := g.nodes, edges := pre ++ edge (w + ws.sum) :: post };
    OGMR.lowerIntEdges split = OGMR.lowerIntEdges single ∧
      (OGMR.canonicalAutoInNodes clex split = OGMR.canonicalAutoInNodes clex single →
        OGMR.lowerGraph clex split = OGMR.lowerGraph clex single)
```

</details>

### Transitive Unit-Consistent Topological Bandwidth

Core derives a read-only, transitive, unit-consistent topological bottleneck bandwidth
`topologyBandwidth` across stateless routers and presents it as a hint to `openChannel`
(the Adapter retains full authority to return any effective bandwidth
$B_{\text{eff}} \in [0, +\infty]$):

- **Entry `IN` node**: $\in [0, +\infty]$, the exact greatest fixed-point downstream drain cap
  $\min$ over active outgoing edges of $B_e / w_e$ (recursively traversing stateless routers and
  scaling across measure conversions via the canonical APSP rate $R^*$).
- **Action `OUT` node**: $\in [0, +\infty]$, $\min(\text{transitive supply cap}, \text{transitive FLOW drain cap})$,
  where each active edge from $u$ is limited by its share of upstream supply $S(u)$ before conversion.
  The incoming cap is $\sum_{e=(u,v),\,w_e>0} \min(B_e,w_e S(u)) \cdot R^*(m_u \to m_v)$ (with $+\infty$ when unthrottled, and exact $0$ on a dead
  unfed pure-router cycle whose steady-state supply fixed point is $0$).

**Verified Properties (Lean 4 Theorems)**

- **Positivity/Non-Negativity of Derived Topological Bandwidth and Clamped Parameters** (`OGMR.lowerGraph_topoBandwidth_and_clamped_params`): Every validated `FlowGraph` lowers to a `CoreGraph` whose auto-`IN` entries carry strictly
positive `topologyBandwidth` ($> 0$ or $+\infty$), whose `.worldOut` nodes carry non-negative
`topologyBandwidth` ($\ge 0$ or $+\infty$), and whose `.worldOut` parameters have exact arity
and lie inside each concept's validated `ParamRange`.
- **Exact Fixed-Point Soundness and Stateless Router Splice Invariance** (`OGMR.MetaTheorems.stateless_router_splice_topoB_invariant`): Exact fixed-point topological bandwidth soundness and invariance under stateless router splicing
and combined-node lowering:

1. **General executable solver soundness**:
   - On **every** graph with edge weights $\le 1$ and positive internal bandwidths (in particular every
     validated `FlowGraph`), `coreDrainCapExact` unconditionally attains the **exact greatest fixed
     point** of `coreDrainCapStep` and is strictly positive (`> 0` or `+∞`) at every slot;
   - Whenever `coreSupplyCapExact` satisfies `coreSupplyCapStep S u = S u` on `activeRouters`, it
     satisfies the exact `coreSupplyCapStep` fixed-point equation at **all** `nCV` slots; and
     whenever `activeRoutersAcyclic` holds and the `activeRouters.length`-step fast path converges
     (`coreSupplyCapStep sN = sN` on `activeRouters`), `coreSupplyCapExact` attains the **exact
     greatest fixed point** of `coreSupplyCapStep`;
2. **Arbitrary-graph exact fixed-point router splice identities** (covering both acyclic and cyclic
   graphs with zero fuel shift): for any fixed points $D$ of `coreDrainCapStep` and $S$ of
   `coreSupplyCapStep` on any `CoreGraph` edge list, splicing a non-entry stateless `.router` $r$
   with singleton unit-weight incoming `[e1]` ($u \to r$) and outgoing `[e2]` ($r \to v$) of equal
   measure satisfies `bwMin e1.bandwidth (D r) = bwMin (bwMin e1.bandwidth e2.bandwidth) downV` and
   `bwMin e2.bandwidth (S r) = bwMin (bwMin e1.bandwidth e2.bandwidth) (S u)`;
3. **Arbitrary-graph threshold-and-concept lowering**: in any `FlowGraph` of any size, lowering a
   combined surface node `Node(Θ > 0, γ, concept c)` splits it into `.lif` at `vLif` and
   `.worldOut` at `vOut`, whose filtered incoming edge list in `cg.edges` is the **exact singleton**
   `[{ edgeId := eid, fromNode := vLif, toNode := vOut, exit := none, weight := 1, bandwidth := .infinite }]`;
4. **End-to-end acyclic, cyclic, and unfed-SCC verification**: the acyclic 3-node router-spliced
   conduit (`routerSplicedGraph` vs `directBridgeGraph` with `min(b₁, b₂)`), the combined
   `Node(Θ > 0, γ, c)` sugar (`m1eSugarGraph` vs `m1eExplicitGraph`), the finite-B and infinite-B
   fed contractive self-loop routers (`cyclicSelfLoopGraph`, `cyclicSelfLoopSplicedGraph`,
   `infLoopFedGraph` -> exact steady-state limit `1`), and the finite-B and infinite-B dead unfed
   contractive router SCCs (`unfedCyclicRouterGraph`, `infLoopUnfedGraph` -> exact steady-state
   supply `0`) all yield exact fixed-point `topoInBandwidth` and `topoOutBandwidth`.
- **Parallel-Edge Linear Superposition** (`OGMR.MetaTheorems.parallel_edge_superposition_equiv`): Inside **any** outgoing edge list `pre ++ [e1, e2] ++ suf`, replacing two parallel non-negative
edges `e1, e2` of weights $w_1, w_2 \ge 0$ by a single merged edge `eMerged` of weight $w_1 + w_2$
preserves the total allocated measure, the exact remainder, the `FLOW` allocation sum, every
sibling edge's allocated share in `pre` and `suf`, and satisfies exact linear superposition
(`d1 + d2`) across both sub-Markovian ($\sum w \le 1$) and normalized ($\sum w > 1$) regimes.

<details>
<summary>Formal Lean 4 Specification (def <code>OGMR.topoInBandwidth</code> + 3 proved property theorems)</summary>

```lean
def OGMR.topoInBandwidth :
  {nM nC nV : Nat} →
    OGMR.CompiledLexicon nM nC → OGMR.FlowGraph nM nC nV → Fin nV → OGMR.Bandwidth Rat
```

```lean
theorem OGMR.lowerGraph_topoBandwidth_and_clamped_params :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      have cg := OGMR.lowerGraph clex g;
      (∀ (e : OGMR.InEntryDef nM (2 * nV)),
          e ∈ cg.inEntries → OGMR.validInternalBandwidth e.topoB = true) ∧
        ∀ (v : Fin (2 * nV)),
          match cg.nodes v with
          | OGMR.CoreNode.worldOut measure c ps tb =>
            OGMR.validTopoBandwidth tb = true ∧
              ps.length = (clex.lexicon.concepts c).params.length ∧
                ∀ (pr : Rat × OGMR.ParamRange),
                  pr ∈ ps.zip (clex.lexicon.concepts c).params → pr.snd.contains pr.fst
          | x => True
```

```lean
theorem OGMR.MetaTheorems.stateless_router_splice_topoB_invariant :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC),
    (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
        (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (OGMR.CoreEdge nCV)),
        (∀ (ce : OGMR.CoreEdge nCV), ce ∈ edges → ce.weight ≤ 1) →
          (∀ (ce : OGMR.CoreEdge nCV),
              ce ∈ edges → OGMR.validInternalBandwidth ce.bandwidth = true) →
            have D :=
              OGMR.coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges;
            (∀ (u : Fin nCV),
                OGMR.coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges D u =
                  D u) ∧
              (∀ (X : Fin nCV → OGMR.Bandwidth Rat),
                  (∀ (u : Fin nCV),
                      OGMR.bwLe (X u)
                        (OGMR.coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot
                          edges X u)) →
                    ∀ (u : Fin nCV), OGMR.bwLe (X u) (D u)) ∧
                ∀ (u : Fin nCV), OGMR.validInternalBandwidth (D u) = true) ∧
      (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
          (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (OGMR.CoreEdge nCV)),
          have activeRouters :=
            List.filter
              (fun u =>
                isRouter u && !isEntrySlot u &&
                  !(List.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))
                        edges).isEmpty)
              (List.finRange nCV);
          have S := OGMR.coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges;
          ((∀ (u : Fin nCV),
                u ∈ activeRouters →
                  OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u =
                    S u) →
              ∀ (u : Fin nCV),
                OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u =
                  S u) ∧
            (OGMR.activeRoutersAcyclic edges activeRouters = true ∧
                (activeRouters.all fun u =>
                    decide
                      (OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges
                          (OGMR.coreSupplyCap clex slotMeasure isRouter isEntrySlot edges
                            activeRouters.length)
                          u =
                        OGMR.coreSupplyCap clex slotMeasure isRouter isEntrySlot edges
                          activeRouters.length u)) =
                  true →
              (∀ (u : Fin nCV),
                  OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u =
                    S u) ∧
                ∀ (X : Fin nCV → OGMR.Bandwidth Rat),
                  (∀ (u : Fin nCV),
                      OGMR.bwLe (X u)
                        (OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot
                          edges X u)) →
                    ∀ (u : Fin nCV), OGMR.bwLe (X u) (S u))) ∧
        (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
            (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
            (edges : List (OGMR.CoreEdge nCV)) (u r v : Fin nCV)
            (e1 e2 : OGMR.CoreEdge nCV) (D S : Fin nCV → OGMR.Bandwidth Rat),
            (∀ (x : Fin nCV),
                OGMR.coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges D x =
                  D x) →
              (∀ (x : Fin nCV),
                  OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S x =
                    S x) →
                isRouter r = true →
                  isEntrySlot r = false →
                    slotMeasure u = slotMeasure r →
                      slotMeasure r = slotMeasure v →
                        e1.fromNode = u →
                          e1.weight = 1 →
                            e2.toNode = v →
                              e2.weight = 1 →
                                List.filter
                                      (fun ce =>
                                        decide (ce.fromNode = r ∧ 0 < ce.weight) &&
                                          if isWorldOutSlot r = true then
                                            decide (ce.exit = some OGMR.ExitKind.flow)
                                          else true)
                                      edges =
                                    [e2] →
                                  List.filter
                                        (fun ce => decide (ce.toNode = r ∧ 0 < ce.weight))
                                        edges =
                                      [e1] →
                                    have downV :=
                                      if isRouter v = true then D v
                                      else OGMR.Bandwidth.infinite;
                                    OGMR.bwMin e1.bandwidth (D r) =
                                        OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth)
                                          downV ∧
                                      OGMR.bwMin e2.bandwidth (S r) =
                                        OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth)
                                          (S u)) ∧
          (∀ {nV : Nat} (g : OGMR.FlowGraph nM nC nV) (v : Fin nV) (c : Fin nC),
              (g.nodes v).threshold > 0 →
                (g.nodes v).conceptId = some c →
                  have cg := OGMR.lowerGraph clex g;
                  have vLif := ⟨↑v, ⋯⟩;
                  have vOut := ⟨nV + ↑v, ⋯⟩;
                  cg.nodes vLif =
                      OGMR.CoreNode.lif (g.nodes v).measure (g.nodes v).threshold
                        (g.nodes v).leak ∧
                    (∃ tb,
                        cg.nodes vOut =
                          OGMR.CoreNode.worldOut (g.nodes v).measure c
                            (OGMR.clampParams (clex.lexicon.concepts c).params
                              (g.nodes v).params)
                            tb) ∧
                      ∃ eid,
                        List.filter (fun ce => decide (ce.toNode = vOut)) cg.edges =
                          [{ edgeId := eid, fromNode := vLif, toNode := vOut }]) ∧
            (∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (b1 b2 : OGMR.Bandwidth Rat),
                OGMR.validInternalBandwidth b1 = true →
                  OGMR.validInternalBandwidth b2 = true →
                    OGMR.topoInBandwidth clex
                          (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
                        OGMR.topoInBandwidth clex
                          (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2))
                          ⟨0, ⋯⟩ ∧
                      OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨2, ⋯⟩ =
                          OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.directBridgeGraph m c ps
                              (OGMR.bwMin b1 b2))
                            ⟨1, ⋯⟩ ∧
                        OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
                          OGMR.bwMin b1 b2) ∧
              (∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (theta gamma : Rat),
                  0 < theta →
                    ∀ (bIn : OGMR.Bandwidth Rat),
                      OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.m1eSugarGraph m c ps theta gamma bIn)
                            ⟨0, ⋯⟩ =
                          OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.m1eExplicitGraph m c ps theta gamma bIn)
                            ⟨0, ⋯⟩ ∧
                        OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.m1eSugarGraph m c ps theta gamma bIn)
                            ⟨1, ⋯⟩ =
                          OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.m1eExplicitGraph m c ps theta gamma bIn)
                            ⟨2, ⋯⟩) ∧
                OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                      (OGMR.MetaTheorems.cyclicSelfLoopGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ []) =
                    true ∧
                  OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                        (OGMR.MetaTheorems.cyclicSelfLoopSplicedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ []) =
                      true ∧
                    OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                          (OGMR.MetaTheorems.cyclicSelfLoopGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ [])
                          ⟨2, ⋯⟩ =
                        OGMR.Bandwidth.finite 1 ∧
                      OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                            (OGMR.MetaTheorems.cyclicSelfLoopSplicedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                              [])
                            ⟨3, ⋯⟩ =
                          OGMR.Bandwidth.finite 1 ∧
                        OGMR.topoInBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                              (OGMR.MetaTheorems.cyclicSelfLoopGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ [])
                              ⟨0, ⋯⟩ =
                            OGMR.Bandwidth.finite 1 ∧
                          OGMR.topoInBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                                (OGMR.MetaTheorems.cyclicSelfLoopSplicedGraph ⟨0, ⋯⟩
                                  ⟨0, ⋯⟩ [])
                                ⟨0, ⋯⟩ =
                              OGMR.Bandwidth.finite 1 ∧
                            OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                                  (OGMR.MetaTheorems.unfedCyclicRouterGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                    []) =
                                true ∧
                              OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                                    (OGMR.MetaTheorems.unfedCyclicRouterGraph ⟨0, ⋯⟩
                                      ⟨0, ⋯⟩ [])
                                    ⟨2, ⋯⟩ =
                                  OGMR.Bandwidth.finite 0 ∧
                                OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                                      (OGMR.MetaTheorems.infLoopUnfedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                        []) =
                                    true ∧
                                  OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                                        (OGMR.MetaTheorems.infLoopUnfedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                          [])
                                        ⟨2, ⋯⟩ =
                                      OGMR.Bandwidth.finite 0 ∧
                                    OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                                          (OGMR.MetaTheorems.infLoopFedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                            []) =
                                        true ∧
                                      OGMR.topoOutBandwidth
                                          OGMR.MetaTheorems.cyclicSpliceClex
                                          (OGMR.MetaTheorems.infLoopFedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                            [])
                                          ⟨2, ⋯⟩ =
                                        OGMR.Bandwidth.finite 1
```

```lean
theorem OGMR.MetaTheorems.parallel_edge_superposition_equiv :
  ∀ {nCV : Nat} (pre suf : List (OGMR.CoreEdge nCV)) (e1 e2 eMerged : OGMR.CoreEdge nCV)
    (w1 w2 dq : Rat),
    0 ≤ w1 →
      0 ≤ w2 →
        e1.weight = w1 →
          e2.weight = w2 →
            eMerged.weight = w1 + w2 →
              have es1 := pre ++ [e1, e2] ++ suf;
              have es2 := pre ++ [eMerged] ++ suf;
              List.foldl (fun acc p => acc + p.snd) 0 (OGMR.allocateEdges es1 dq).fst =
                  List.foldl (fun acc p => acc + p.snd) 0
                    (OGMR.allocateEdges es2 dq).fst ∧
                (OGMR.allocateEdges es1 dq).snd = (OGMR.allocateEdges es2 dq).snd ∧
                  List.foldl (fun acc p => acc + p.snd) 0 (OGMR.allocateFlow es1 dq) =
                      List.foldl (fun acc p => acc + p.snd) 0 (OGMR.allocateFlow es2 dq) ∧
                    ∃ preA sufA d1 d2,
                      (OGMR.allocateEdges es1 dq).fst =
                          preA ++ [(e1, d1), (e2, d2)] ++ sufA ∧
                        (OGMR.allocateEdges es2 dq).fst =
                          preA ++ [(eMerged, d1 + d2)] ++ sufA
```

</details>

---

## 3. Operational Channel Roles and World-Adapter Collaboration

This section summarizes the three operational boundary channel roles (`IN`, `OUT(concept)`, and terminal `OUT(NONE)`) and the formal world-adapter theorems below.

### 3.1 Three Operational Boundary Channel Roles

| Channel Role | Lifecycle & Responsibility | Adapter Authority | Formal Theorem / Gate Backing |
|---|---|---|---|
| `IN` Supply Channel (`conceptId = none`) | Auto-opened on Tick 1 in canonical topological order; supplies external measure into the flow graph until closed. | Authoritatively sets $B_{\text{eff}} \in [0, +\infty]$ ($0$ closes immediately); supplies $[0, B_{\text{eff}}\Delta\tau]$; may update `locus`, wake, or close. | `engine_openAutoInStep_exact_trace`; `engine_stepInChannel_supply_cap_clamped`; `engine_wakeIn_exact_trace_and_clamp` |
| `OUT(concept)` Action Channel (`conceptId = some c`) | Opened when measure reaches a world-action node; persists across continuous ticks via `StreamKey`; drives irreversible transfers, reversible modulations, or dormant $B_{\text{eff}} = 0$ holds. | Sets $B_{\text{eff}} \in [0, +\infty]$; consumes $[0, \text{budget}]$; emits $0..N$ dimensionless `match` shares; may update `locus`, close (unsealing $q_{\text{after}}$), or wake via 1-bit signal. | `engine_streamKey_reuse_and_matchSlot_isolation`; `engine_out_openShouldClose_exact_trace_and_rest`; `engine_dormant_zero_bw_out_and_wake`; `engine_normalizeMatches_ratio_exact` |
| Terminal `OUT(NONE)` Dissipation Sink (`conceptId = none`) | Receives sub-Markovian deficit, conversion loss, LIF leakage, unconnected `MATCH`/`REST` spill, and dead-state flush; coalesced to $\le 1$ step per sink per tick. | Read-only observation and world realization (heat, sparks, overflow, refund); **cannot** set bandwidth, refuse, add matches, mutate locus, wake, or close. | `engine_unhandled_unrefusable_firewall`; `engine_emitUnhandled_discrete_exact_trace`; `engine_flushPersistentUnhandled_firewall_and_trace`; `isOpenWakeTarget_false_of_closed_or_unhandled` |

### First-Class Arena-Owned Channel Identity and Stream Persistence

First-class opaque boundary channel identity allocated inside its owning `Run` arena
(`(contextId, runId, slotId)`, with `none` denoting absence). Continuous output channels additionally carry a
stable `StreamKey` `(targetNode, parentChannelId, matchSlot)` so repeated continuous deliveries on the
same stream reuse an already-open channel instead of churning channel identities across ticks.

**Verified Properties (Lean 4 Theorems)**

- **Cross-Run Channel Handle Disjointness** (`OGMR.channelHandle_disjoint_across_runs`): Handles belonging to distinct concurrent Runs (`c1.getRun ≠ c2.getRun`) never collide even
when their local per-Run arena `slotId` indices coincide.
- **Continuous StreamKey Channel Reuse and Match-Slot Isolation** (`OGMR.engine_streamKey_reuse_and_matchSlot_isolation`): Continuous tokens matching `(nodeId, measureId, streamKey)` on an open `OUT` channel reuse
that channel with **zero** `openChannel` callbacks, incrementing `q` and setting `fedThisTick = true`;
closed or mismatched-key channels are never hijacked; and distinct match-slot indices $i \ne j$
produce strictly distinct `StreamKey.matchSlot` and `UnhandledKey.matchSpill` keys.

<details>
<summary>Formal Lean 4 Specification (structure <code>OGMR.ChannelHandle</code> + 2 proved property theorems)</summary>

```lean
structure OGMR.ChannelHandle where
  contextId : Nat
  runId : Nat
  slotId : Nat
```

```lean
theorem OGMR.channelHandle_disjoint_across_runs :
  ∀ (c1 c2 : OGMR.ChannelHandle), c1.getRun ≠ c2.getRun → c1 ≠ c2
```

```lean
theorem OGMR.engine_streamKey_reuse_and_matchSlot_isolation :
  ∀ {nM nC nCV : Nat} {W Locus : Type} [inst : DecidableEq Locus]
    (adp : OGMR.Adapter nM nC W Locus),
    (∀ (w : W) (tr : List (OGMR.CallbackEvent nM nC Locus)) (t : OGMR.Token nM nCV Locus)
        (tickDt : Rat) (c : OGMR.OutChState nM nC nCV Locus)
        (cs : List (OGMR.OutChState nM nC nCV Locus)),
        t.isContinuous = true →
          c.closed = false →
            c.nodeId = t.targetNode →
              c.measureId = t.measureId →
                c.streamKey = some t.streamKey →
                  ∃ w' tr' suf c',
                    OGMR.refillOutCh (OGMR.traceAdapter adp) (w, tr) t tickDt (c :: cs) =
                        some ((w', tr'), c' :: cs, c.channelId) ∧
                      tr' = tr ++ suf ∧
                        (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                            ev ∈ suf →
                              ev.isOpen = false ∧
                                ev.isStep = false ∧ ev.isClose = false) ∧
                          c'.channelId = c.channelId ∧
                            c'.q = c.q + t.amount ∧
                              c'.fedThisTick = true ∧ c'.closed = false) ∧
      (∀ (w : W) (t : OGMR.Token nM nCV Locus) (tickDt : Rat)
          (c : OGMR.OutChState nM nC nCV Locus)
          (cs : List (OGMR.OutChState nM nC nCV Locus)),
          c.closed = true ∨ c.streamKey ≠ some t.streamKey →
            OGMR.refillOutCh adp w t tickDt (c :: cs) =
              Option.map (fun p => (p.fst, c :: p.snd.fst, p.snd.snd))
                (OGMR.refillOutCh adp w t tickDt cs)) ∧
        ∀ (cid v i j : Nat) (sk : OGMR.StreamKey),
          i ≠ j →
            OGMR.StreamKey.matchSlot cid sk i ≠ OGMR.StreamKey.matchSlot cid sk j ∧
              OGMR.UnhandledKey.matchSpill v i sk ≠ OGMR.UnhandledKey.matchSpill v j sk
```

</details>

### Conceptual World-Adapter Boundary and Graph Orthogonality

Conceptual boundary interface coupling the pure OGMR Core to an arbitrary Target World $W$
and context space `Locus` ($x$). Every world interaction is parameterized strictly by
`(direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)` — independent of
graph topology, pattern instance IDs, or internal node IDs:

- **Irreversible Transfers**: permanent world effects (e.g., energy expenditure, damage, impulse)
  occur during `stepChannel` proportional to absorbed measure.
- **Paired Reversible Modulations**: ongoing state effects (e.g., barriers, buffs, fields) apply
  their modulation on `openChannel` / `stepChannel` and revert it upon `closeChannel` delivery
  (`DEPLETED`, `BY_WORLD`, or `CANCELLED`).
- **Irrefusable Terminal Dissipation**: channels with `conceptId = none` (`OUT(NONE)`) represent
  unhandled measure returning to the environment (heat, waste, overflow, refunds).

**Verified Properties (Lean 4 Theorems)**

- **Coupled Continuous World Semigroup Invariance** (`OGMR.theorem_coupled_continuous_system_invariance`): When an arbitrary continuous Target World $W$ evolves via a two-parameter semigroup flow
$\text{step}_W(\Delta\tau_1 + \Delta\tau_2, c_1 + c_2, w) = \text{step}_W(\Delta\tau_2, c_2, \text{step}_W(\Delta\tau_1, c_1, w))$
coupled to an open bandwidth-sealed channel with stationary consumption fraction $c_{\text{ratio}} \in [0, 1]$
and arbitrary normalized match gains, splitting any interval $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$
yields:

1. Identical final world state ($w_2 = w_T$) and identical final channel buffer ($q_2 = q_T$);
2. Identical cumulative `FLOW`, consumed measure, per-target `MATCH` vector, and `REST`;
3. Strict per-substep bandwidth compliance ($\le b \cdot \Delta\tau_i$) and exact open-system conservation.
- **Joint Constructive Consistency of Core and World Contracts** (`OGMR.MetaTheorems.contract_joint_satisfiability_witnesses`): A constructive satisfiability witness demonstrates that all static Lexicon and Graph rules
(`validateLexicon`, `validateGraph`, `CoreGraphValid`, `CoreGraphWellTyped`), dynamic runtime
invariants (`RunInv`, `ChannelIdInv`), and conceptual World-Adapter laws (`SymmetricMergeLoci`,
`ScaleInvariantMergeLoci`, `DimensionallySoundUnbound`) are simultaneously satisfiable, ruling out
vacuous or mutually contradictory requirements.

<details>
<summary>Formal Lean 4 Specification (structure <code>OGMR.Adapter</code> + 2 proved property theorems)</summary>

```lean
structure OGMR.Adapter (nM : Nat) (nC : Nat) (W : Type) (Locus : Type) where
  openChannel : W → OGMR.ChannelOpenInfo nM nC Locus → W × OGMR.OpenReply Locus
  stepChannel : W → OGMR.ChannelStepInfo nM nC Locus → W × OGMR.StepReply Locus
  closeChannel : W → OGMR.ChannelCloseInfo nM nC Locus → W
  mergeLoci : W → List (Locus × Rat) → W × Locus
  onDiagnostic : W → OGMR.Diagnostic → W
```

```lean
theorem OGMR.theorem_coupled_continuous_system_invariance :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {W : Type}
    (adp : OGMR.ContinuousWorldAdapter W α) (w0 : W) (Q0 I b w_flow dt₁ dt₂ : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero w_flow →
            OGMR.LinearOrderedField.le w_flow OGMR.LinearOrderedField.one →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
                  have r1 := OGMR.coupledContinuousStep adp I b w_flow dt₁ (w0, Q0);
                  have r2 :=
                    OGMR.coupledContinuousStep adp I b w_flow dt₂
                      (r1.fst, r1.snd.fst.q_next);
                  have rT :=
                    OGMR.coupledContinuousStep adp I b w_flow
                      (OGMR.LinearOrderedField.add dt₁ dt₂) (w0, Q0);
                  r2.fst = rT.fst ∧
                    r2.snd.fst.q_next = rT.snd.fst.q_next ∧
                      OGMR.LinearOrderedField.add r1.snd.fst.mu_flow r2.snd.fst.mu_flow =
                          rT.snd.fst.mu_flow ∧
                        OGMR.LinearOrderedField.add r1.snd.snd r2.snd.snd = rT.snd.snd ∧
                          List.zipWith (fun x1 x2 => OGMR.LinearOrderedField.add x1 x2)
                                r1.snd.fst.mu_matches r2.snd.fst.mu_matches =
                              rT.snd.fst.mu_matches ∧
                            OGMR.LinearOrderedField.add r1.snd.fst.mu_rest
                                  r2.snd.fst.mu_rest =
                                rT.snd.fst.mu_rest ∧
                              OGMR.LinearOrderedField.le
                                  (OGMR.LinearOrderedField.add
                                    (OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add r1.snd.fst.mu_flow
                                        r1.snd.snd)
                                      (OGMR.sumList r1.snd.fst.mu_matches))
                                    r1.snd.fst.mu_rest)
                                  (OGMR.LinearOrderedField.mul b dt₁) ∧
                                OGMR.LinearOrderedField.le
                                    (OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add r2.snd.fst.mu_flow
                                          r2.snd.snd)
                                        (OGMR.sumList r2.snd.fst.mu_matches))
                                      r2.snd.fst.mu_rest)
                                    (OGMR.LinearOrderedField.mul b dt₂) ∧
                                  OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add
                                          (OGMR.LinearOrderedField.add rT.snd.fst.mu_flow
                                            rT.snd.snd)
                                          (OGMR.sumList rT.snd.fst.mu_matches))
                                        rT.snd.fst.mu_rest)
                                      rT.snd.fst.q_next =
                                    OGMR.LinearOrderedField.add Q0
                                      (OGMR.LinearOrderedField.mul I
                                        (OGMR.LinearOrderedField.add dt₁ dt₂))
```

```lean
theorem OGMR.MetaTheorems.contract_joint_satisfiability_witnesses :
  ∃ clex g adp,
    OGMR.validateGraph clex g = true ∧
      OGMR.CoreGraphValid (OGMR.lowerGraph clex g) ∧
        OGMR.CoreGraphWellTyped clex (OGMR.lowerGraph clex g) ∧
          OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.createRun clex g () () 0 1).run ∧
            OGMR.ChannelIdInv (OGMR.createRun clex g () () 0 1).run ∧
              OGMR.SymmetricMergeLoci adp ∧
                OGMR.ScaleInvariantMergeLoci adp ∧
                  OGMR.DimensionallySoundUnbound
                    (fun c => (clex.lexicon.concepts c).measure) adp
```

</details>

### Convex Context Locus Space and N-ary Barycenter Laws

When multiple measure streams merge into a shared scalar pool (a thresholded `.lif` accumulator,
a finite-bandwidth internal pipe, or an active continuous `OUT` channel), the Core invokes the
Adapter's $N$-ary barycenter operator `mergeLoci` with raw positive scalar measure weights
$\{(x_i, w_i)\}_{i=1}^N$.

Well-behaved Adapters satisfy two convex-space laws:
1. **Permutation Symmetry (`SymmetricMergeLoci`)**: the merged locus is invariant under any
   reordering of incoming branches;
2. **Positive 1-Homogeneity (`ScaleInvariantMergeLoci`)**: scaling all weights by any $\lambda > 0$
   leaves the merged locus unchanged.

When no custom `mergeLoci` callback is provided, the Core uses `maxWeightLocus`.

**Verified Properties (Lean 4 Theorems)**

- **Default Maximum-Weight Locus Maximality** (`OGMR.maxWeightLocus_mem_and_max`): On any non-empty weighted locus list, `maxWeightLocus` always selects an element belonging to
the input list whose weight achieves the global maximum across all entries.
- **Deterministic First-Occurrence Tie-Break** (`OGMR.maxWeightLocus_first_tie_break`): Whenever the first entry `(loc0, w0)` attains the maximum weight across all entries
(`∀ p ∈ ps, p.2 ≤ w0`), `maxWeightLocus` deterministically breaks ties in favor of the first occurrence `loc0`.
- **Exact N-ary mergeLoci Invocation Count (0 vs 1)** (`OGMR.engine_resolvePoolLocus_exact_trace`): `addToIntBuf` accepts an unused adapter and appends raw weighted loci without
callbacks. A pipe with zero discharge makes no merge callback. For a positive
discharge (`dq > 0`), `stepOneIntBufList` uses the same rule as `resolvePoolLocus`.
Zero or one positive entry needs no callback. Two or more trigger exactly one
`mergeLoci` call with the complete list of positive weighted entries.

<details>
<summary>Formal Lean 4 Specification (def <code>OGMR.SymmetricMergeLoci</code> + 3 proved property theorems)</summary>

```lean
def OGMR.SymmetricMergeLoci :
  {nM nC : Nat} → {W Locus : Type} → OGMR.Adapter nM nC W Locus → Prop
```

```lean
theorem OGMR.maxWeightLocus_mem_and_max :
  ∀ {Locus : Type} (fallback : Locus) (p0 : Locus × Rat) (ps : List (Locus × Rat)),
    ∃ wBest,
      (OGMR.maxWeightLocus fallback (p0 :: ps), wBest) ∈ p0 :: ps ∧
        ∀ (p : Locus × Rat), p ∈ p0 :: ps → p.snd ≤ wBest
```

```lean
theorem OGMR.maxWeightLocus_first_tie_break :
  ∀ {Locus : Type} (fallback loc0 : Locus) (w0 : Rat) (ps : List (Locus × Rat)),
    (∀ (p : Locus × Rat), p ∈ ps → p.snd ≤ w0) →
      OGMR.maxWeightLocus fallback ((loc0, w0) :: ps) = loc0
```

```lean
theorem OGMR.engine_resolvePoolLocus_exact_trace :
  ∀ {nM nC nCV : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (tr : List (OGMR.CallbackEvent nM nC Locus)) (fb : Locus) (ex : Option (Locus × Rat))
    (inc : List (Locus × Rat)),
    have base :=
      match ex with
      | some (eloc, ew) => if decide (ew > 0) = true then [(eloc, ew)] else []
      | none => [];
    have pts := base ++ List.filter (fun p => decide (p.snd > 0)) inc;
    have res := OGMR.resolvePoolLocus (OGMR.traceAdapter adp) (w, tr) fb ex inc;
    (pts = [] → res = ((w, tr), fb)) ∧
      (∀ (loc : Locus) (wt : Rat), pts = [(loc, wt)] → res = ((w, tr), loc)) ∧
        (∀ (p1 p2 : Locus × Rat) (rest : List (Locus × Rat)),
            pts = p1 :: p2 :: rest →
              res =
                (((adp.mergeLoci w (p1 :: p2 :: rest)).fst,
                    tr ++ [OGMR.CallbackEvent.mergeLoci (p1 :: p2 :: rest)]),
                  (adp.mergeLoci w (p1 :: p2 :: rest)).snd)) ∧
          (∀ (edgeId : Nat) (m0 : Fin nM) (share : Rat) (loc : Locus) (remDt span : Rat)
              (bufs bufs' : List (OGMR.IntBuf nM nCV Locus))
              (w' : W × List (OGMR.CallbackEvent nM nC Locus)),
              OGMR.addToIntBuf (OGMR.traceAdapter adp) (w, tr) edgeId m0 share loc remDt
                    span bufs =
                  some (w', bufs') →
                w' = (w, tr)) ∧
            ∀ (b : OGMR.IntBuf nM nCV Locus) (bs : List (OGMR.IntBuf nM nCV Locus)),
              have dq := b.q * OGMR.pipeVolume (OGMR.pipeSchedule b);
              dq ≠ 0 →
                have rawPool :=
                  if b.pendingLoci.isEmpty = true then [(b.locus, b.q)]
                  else b.pendingLoci;
                have posPool := List.filter (fun p => decide (p.snd > 0)) rawPool;
                (posPool = [] →
                    (OGMR.stepOneIntBufList (OGMR.traceAdapter adp) (w, tr) b.edgeId
                          (b :: bs)).fst =
                      (w, tr)) ∧
                  (∀ (loc : Locus) (wt : Rat),
                      posPool = [(loc, wt)] →
                        (OGMR.stepOneIntBufList (OGMR.traceAdapter adp) (w, tr) b.edgeId
                              (b :: bs)).fst =
                          (w, tr)) ∧
                    ∀ (p1 p2 : Locus × Rat) (rest : List (Locus × Rat)),
                      posPool = p1 :: p2 :: rest →
                        (OGMR.stepOneIntBufList (OGMR.traceAdapter adp) (w, tr) b.edgeId
                                (b :: bs)).fst.snd =
                          tr ++ [OGMR.CallbackEvent.mergeLoci (p1 :: p2 :: rest)]
```

</details>

### Dimensional Soundness of Unbound Concepts

Concepts that do not bind a specific measure (`measure = none`) may be instantiated on nodes
carrying arbitrary user-defined measures and units. To preserve physical consistency across unit
rescalings ($m \mapsto \lambda m$, $\lambda > 0$), an Adapter implementing an unbound concept obeys
**positive 1-homogeneity**:

- `openChannel` returns effective bandwidth $0$, $+\infty$, or a multiple of `topologyBandwidth`
  scaling linearly with $\lambda$;
- `stepChannel` returns consumption $0$ or a fraction of `budget` scaling linearly with $\lambda$;
- `matchList` gains and locus/close decisions remain invariant under $\lambda$-scaling.

**Verified Properties (Lean 4 Theorems)**

- **Constructive Witness for Scale-Invariant Merge and Unbound Concepts** (`OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant`): Constructive witness showing that `dimensionlessUnboundAdapter` (using default `maxWeightLocus`)
simultaneously satisfies both `ScaleInvariantMergeLoci` and `DimensionallySoundUnbound` for arbitrary
measure-unbound concept signatures and rational passthrough fractions $k$.
- **Whole-Engine Positive 1-Homogeneity and Scale-Invariant Dust Termination** (`OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant`): Under any uniform positive rational unit-rescaling factor $\lambda > 0$ ($m \mapsto \lambda m$),
Core's relative dust threshold, allocation/boundary operators (`allocateEdges`, `allocateFlow`,
`channelStep`), canonical rescaled adapter bridge (`scaleAdapter_pair`), and executable runtime
operations (`cancelRunCore`, `stepRunCore`, and multi-tick `runStepsCore`) are positively
1-homogeneous:

1. **Scale-invariant relative dust termination**: dimensionless `quantumEpsilon` thresholds
   ($\text{amount} < \varepsilon \cdot \text{refScale}$ for zero-latency cycles and
   $\text{rem} < \varepsilon \cdot \Theta_v$ for sub-threshold LIF decay tails) are strictly
   invariant under multiplying both sides by $\lambda > 0$;
2. **Core allocation and boundary operator 1-homogeneity**: `allocateEdges`, `allocateFlow`, and
   `channelStep` scale linearly by $\lambda$;
3. **Universal unit-rescaled adapter bridge**: any `ScaleInvariantMergeLoci` adapter forms a
   valid `AdapterScalePair` with its canonical rescaled counterpart `scaleAdapter λ adp`;
4. **Full-engine commutation (`cancelRunCore`, `stepRunCore`, `runStepsCore`)**: for any compiled
   lexicon, `CoreGraph`, `RunConfig` (both `FIXED` and `EXACT_SUBSTEP`), `AdapterScalePair adp1 adp2 λ`,
   equal initial worlds (`vr2.world = vr1.world`), $\lambda$-scaled initial run state
   (`vr2.run = scaleRunState λ vr1.run`), and any common duration $\Delta\tau$ or multi-tick
   schedule of `(worldUpdate, wakeList, dTau)`, executing `cancelRunCore`, `stepRunCore`, and
   `runStepsCore` on `scaleCoreGraph λ cg` yields the **identically equal** final `World` and
   **identically equal** $\lambda$-rescaled `RunState`.

<details>
<summary>Formal Lean 4 Specification (def <code>OGMR.DimensionallySoundUnbound</code> + 2 proved property theorems)</summary>

```lean
def OGMR.DimensionallySoundUnbound :
  {nM nC : Nat} →
    {W Locus : Type} → (Fin nC → Option (Fin nM)) → OGMR.Adapter nM nC W Locus → Prop
```

```lean
theorem OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant :
  ∀ {nM nC : Nat} {Locus : Type} (concepts : Fin nC → Option (Fin nM)) (fallback : Locus)
    (k : Rat),
    OGMR.ScaleInvariantMergeLoci
        (OGMR.MetaTheorems.dimensionlessUnboundAdapter fallback k) ∧
      OGMR.DimensionallySoundUnbound concepts
        (OGMR.MetaTheorems.dimensionlessUnboundAdapter fallback k)
```

```lean
theorem OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant :
  ∀ (lam : Rat),
    0 < lam →
      (∀ (a refScale qEps : Rat),
          lam * a < qEps * (lam * refScale) ↔ a < qEps * refScale) ∧
        (∀ {nCV : Nat} (es : List (OGMR.CoreEdge nCV)) (amt : Rat),
            (OGMR.allocateEdges es (lam * amt)).fst =
                List.map (fun p => (p.fst, lam * p.snd)) (OGMR.allocateEdges es amt).fst ∧
              (OGMR.allocateEdges es (lam * amt)).snd =
                  lam * (OGMR.allocateEdges es amt).snd ∧
                OGMR.allocateFlow es (lam * amt) =
                  List.map (fun p => (p.fst, lam * p.snd)) (OGMR.allocateFlow es amt)) ∧
          (∀ (Q dt w_flow consumed : Rat) (gains : List Rat) (B : OGMR.Bandwidth Rat)
              (closing : Bool),
              have out := OGMR.channelStep Q dt w_flow consumed gains B closing;
              have outS :=
                OGMR.channelStep (lam * Q) dt w_flow (lam * consumed) gains
                  (OGMR.Bandwidth.scale lam B) closing;
              outS.dq = lam * out.dq ∧
                outS.q_after = lam * out.q_after ∧
                  outS.mu_flow = lam * out.mu_flow ∧
                    outS.budget = lam * out.budget ∧
                      outS.r_slice = lam * out.r_slice ∧
                        outS.mu_matches = List.map (fun x => lam * x) out.mu_matches ∧
                          outS.mu_rest = lam * out.mu_rest ∧
                            outS.q_next = lam * out.q_next) ∧
            (∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus),
                OGMR.ScaleInvariantMergeLoci adp →
                  OGMR.AdapterScalePair adp (OGMR.scaleAdapter lam adp) lam) ∧
              ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC)
                (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
                [inst : DecidableEq Locus] (adp1 adp2 : OGMR.Adapter nM nC W Locus)
                (cfg : OGMR.RunConfig),
                OGMR.AdapterScalePair adp1 adp2 lam →
                  ∀ (vr1 : OGMR.VerifiedRun cg W Locus)
                    (vr2 : OGMR.VerifiedRun (OGMR.scaleCoreGraph lam cg) W Locus),
                    vr2.world = vr1.world →
                      vr2.run = OGMR.scaleRunState lam vr1.run →
                        ((OGMR.cancelRunCore (OGMR.scaleCoreGraph lam cg) adp2
                                  vr2).world =
                              (OGMR.cancelRunCore cg adp1 vr1).world ∧
                            (OGMR.cancelRunCore (OGMR.scaleCoreGraph lam cg) adp2
                                  vr2).run =
                              OGMR.scaleRunState lam
                                (OGMR.cancelRunCore cg adp1 vr1).run) ∧
                          (∀ (dTau : Rat),
                              (OGMR.stepRunCore clex (OGMR.scaleCoreGraph lam cg) adp2 cfg
                                      vr2 dTau).world =
                                  (OGMR.stepRunCore clex cg adp1 cfg vr1 dTau).world ∧
                                (OGMR.stepRunCore clex (OGMR.scaleCoreGraph lam cg) adp2
                                      cfg vr2 dTau).run =
                                  OGMR.scaleRunState lam
                                    (OGMR.stepRunCore clex cg adp1 cfg vr1 dTau).run) ∧
                            ∀ (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
                              (OGMR.runStepsCore clex (OGMR.scaleCoreGraph lam cg) adp2
                                      cfg vr2 schedule).world =
                                  (OGMR.runStepsCore clex cg adp1 cfg vr1
                                      schedule).world ∧
                                (OGMR.runStepsCore clex (OGMR.scaleCoreGraph lam cg) adp2
                                      cfg vr2 schedule).run =
                                  OGMR.scaleRunState lam
                                    (OGMR.runStepsCore clex cg adp1 cfg vr1 schedule).run
```

</details>

---

## 4. Deterministic Four-Stage Tick Pipeline and Ledger Lifecycle

This section specifies the open-system conservation ledger, the deterministic four-stage tick pipeline (`stepRunCore`), and kernel-proved lifecycle, causal-wave, termination, cancellation, and firewall theorems.

### Open-System Conservation Ledger and Inductive Run Invariant

For every measure $m$ in a compiled Lexicon, the runtime tracks five cumulative non-negative
boundary and conversion columns (`inflow`, `convIn`, `convOut`, `absorbed`, `unhandled`).
The instantaneous `held` quantity is **never** duplicated as an independent mutable counter; instead,
it is derived directly as the exact sum of measure currently residing in node accumulators, internal
finite-bandwidth buffers, open external output buffers, and in-flight tokens:

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

**Verified Properties (Lean 4 Theorems)**

- **Inductive RunInv Preservation Across Steps** (`OGMR.engine_stepRun_preserves_inv`): Every `stepRun` tick inductively preserves the unified runtime invariant `RunInv`:
exact per-measure open-system conservation against derived physical `held`, universal non-negativity
(including `UnhandledNonneg`), `ClosedOutZeroQ`, and 1-based collision-free `ChannelIdInv`.
- **End-to-End Global Thermodynamic Lyapunov Bound** (`OGMR.engine_runStepsCore_global_lyapunov_bound`): End-to-End Global Thermodynamic Lyapunov Bound on the executable OGMR engine:
For **every** compiled Lexicon `clex`, **every** lowered Core IR graph `cg`, **every** World $W$,
**every** (even adversarial) Adapter `adp`, **every** `RunConfig`, and **every** finite multi-tick
execution schedule (and therefore every prefix by reapplication), the Lexicon's strictly positive
Bellman-Ford valuation $V : M \to \mathbb{Q}_{>0}$ enforces the universal global Lyapunov inequality
at the resulting final state against the derived physical `held`:

$$\sum_{m \in M} V(m)\,\Big(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m)\Big) \;\le\; \sum_{m \in M} V(m)\,\text{inflow}(m)$$

directly instantiating Tier 0's `OGMR.Theory.continuous_global_lyapunov_bound` on the executable runtime.
- **Cumulative Ledger Counter Monotonicity** (`OGMR.ledger_primitives_monotone`): All four atomic ledger mutation primitives (`ledgerInflow`, `ledgerUnhandled`,
`ledgerWorldSettle`, and `ledgerConvertHop`) are monotonically non-decreasing across every
cumulative counter (`inflow`, `absorbed`, `unhandled`, `convIn`, `convOut`).
- **Zero-Callback Run Creation and Initial State** (`OGMR.engine_createRunCore_zero_callbacks`): Creating a fresh Run via `createRunCore` invokes zero Adapter callbacks (`world = w0`),
initializes `status = .active`, `inEntriesOpened = false`, `nextChannelId = 1`, records `runId`
and `sourceTag`, and sets every measure's ledger to `zeroLedger`.
- **Idempotent First-Tick Auto-IN Opening (Zero Reopen)** (`OGMR.engine_autoIn_reopen_zero_callbacks`): Once automatic `IN` entries have been opened on the first tick (`inEntriesOpened = true`),
all subsequent invocations of `vrEnsureInEntriesOpened` are strict no-ops emitting **zero**
Adapter callbacks.
- **Exact Canonical Auto-IN Open Trace and Zero-Bandwidth Closure** (`OGMR.engine_openAutoInStep_exact_trace`): Per-entry observable callback trace of `openAutoInStep`: emits exact 1 `openChannel` with
canonical `ChannelOpenInfo`, `BANDWIDTH_CLAMPED` iff `effectiveB = .finite b` with `b < 0`,
immediate `closeChannel(BY_WORLD)` iff `shouldClose || clampBandwidth effectiveB = .finite 0`,
and **zero** `stepChannel` callbacks.

<details>
<summary>Formal Lean 4 Specification (structure <code>OGMR.MeasureLedger</code> + 6 proved property theorems)</summary>

```lean
structure OGMR.MeasureLedger (α : Type) where
  inflow : α
  convIn : α
  convOut : α
  absorbed : α
  unhandled : α
```

```lean
theorem OGMR.engine_stepRun_preserves_inv :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun (OGMR.lowerGraph clex g) W Locus)
    (dTau : Rat),
    OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.stepRun clex g adp cfg vr dTau).run
```

```lean
theorem OGMR.engine_runStepsCore_global_lyapunov_bound :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (sched : List ((W → W) × List OGMR.ChannelHandle × Rat)),
    have V := OGMR.bf clex.lexicon.converts nM;
    have r :=
      (OGMR.runStepsCore clex cg adp cfg
          (OGMR.createRunCore cg w0 initLocus sourceTag runId) sched).run;
    (∀ (m : Fin nM), 0 < V m) ∧
      (OGMR.Theory.sumFin fun m =>
          V m *
            ((r.ledger m).absorbed + OGMR.physicalHeld cg r m + (r.ledger m).unhandled)) ≤
        OGMR.Theory.sumFin fun m => V m * (r.ledger m).inflow
```

```lean
theorem OGMR.ledger_primitives_monotone :
  ∀ {nM : Nat} (L : Fin nM → OGMR.MeasureLedger Rat) (m u v : Fin nM)
    (a b rate loss mu : Rat),
    0 ≤ a →
      0 ≤ b →
        0 ≤ rate →
          0 ≤ loss →
            loss ≤ 1 →
              0 ≤ mu →
                (∀ (k : Fin nM), OGMR.LedgerMono (L k) (OGMR.ledgerInflow L m a k)) ∧
                  (∀ (k : Fin nM), OGMR.LedgerMono (L k) (OGMR.ledgerUnhandled L m a k)) ∧
                    (∀ (k : Fin nM),
                        OGMR.LedgerMono (L k) (OGMR.ledgerWorldSettle L m a b k)) ∧
                      ∀ (k : Fin nM),
                        OGMR.LedgerMono (L k) (OGMR.ledgerConvertHop L u v rate loss mu k)
```

```lean
theorem OGMR.engine_createRunCore_zero_callbacks :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type} (w0 : W)
    (initLocus : Locus) (tag : optParam Nat 0) (runId : optParam Nat 1),
    have vr0 := OGMR.createRunCore cg w0 initLocus tag runId;
    vr0.world = w0 ∧
      vr0.run.runId = runId ∧
        vr0.run.status = OGMR.RunStatus.active ∧
          vr0.run.inEntriesOpened = false ∧
            vr0.run.nextChannelId = 1 ∧
              vr0.run.sourceTag = tag ∧ ∀ (m : Fin nM), vr0.run.ledger m = OGMR.zeroLedger
```

```lean
theorem OGMR.engine_autoIn_reopen_zero_callbacks :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus),
    vr.run.inEntriesOpened = true →
      OGMR.vrEnsureInEntriesOpened (OGMR.traceAdapter adp) vr = vr ∧
        (OGMR.vrEnsureInEntriesOpened (OGMR.traceAdapter adp) vr).world.snd = vr.world.snd
```

```lean
theorem OGMR.engine_openAutoInStep_exact_trace :
  ∀ {nM nC nCV : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus)
    (ctxId rId srcTag : Nat) (initLoc : Locus) (w : W)
    (tr : List (OGMR.CallbackEvent nM nC Locus))
    (chs : List (OGMR.InChState nM nCV Locus)) (cid : Nat) (p : OGMR.InEntryDef nM nCV),
    have openInfo :=
      { channel := OGMR.mkCh ctxId rId cid, direction := OGMR.ChannelDirection.inp,
        measureId := p.measure, conceptId := none, params := [],
        topologyBandwidth := p.topoB, locus := initLoc, sourceTag := srcTag };
    have rep := (adp.openChannel w openInfo).snd;
    have diagEvs :=
      match rep.effectiveB with
      | OGMR.Bandwidth.finite b =>
        if b < 0 then
          [OGMR.CallbackEvent.diag
              { code := OGMR.DiagnosticCode.bandwidthClamped,
                channel := some (OGMR.mkCh ctxId rId cid), reported := b }]
        else []
      | OGMR.Bandwidth.infinite => [];
    have closed0 :=
      rep.shouldClose ||
        decide (OGMR.clampBandwidth rep.effectiveB = OGMR.Bandwidth.finite 0);
    have closeEvs :=
      if closed0 = true then
        [OGMR.CallbackEvent.closeCh
            { channel := OGMR.mkCh ctxId rId cid, direction := OGMR.ChannelDirection.inp,
              measureId := p.measure, conceptId := none,
              reason := OGMR.CloseReason.byWorld, locus := rep.newLocus.getD initLoc,
              sourceTag := srcTag }]
      else [];
    have res :=
      OGMR.openAutoInStep (OGMR.traceAdapter adp) ctxId rId srcTag initLoc
        ((w, tr), chs, cid) p;
    res.fst.snd = tr ++ ([OGMR.CallbackEvent.openCh openInfo] ++ diagEvs ++ closeEvs) ∧
      (∀ (ev : OGMR.CallbackEvent nM nC Locus),
          ev ∈ [OGMR.CallbackEvent.openCh openInfo] ++ diagEvs ++ closeEvs →
            ev.isStep = false) ∧
        res.snd.snd = cid + 1
```

</details>

### Deterministic Four-Stage Tick Execution Pipeline

Executable operational reference semantics of `OGMR.stepRunCore` (defined in
`formal/OGMR/Runtime/Engine/Step.lean`; kernel-proved universal guarantees appear under
**Verified Properties** below and in the subsequent Stage-2, termination, cancellation, and
firewall subsections).

Each tick advances an active Run through wakes (`stepRunStage0`), inflows (`stepRunStage1`),
cascades and channel transfers (`stepRunStage2`), drained-channel closure, and termination. A
carried token's remaining time is capped at the new tick duration, and its active span is capped at
that remaining time. Ready LIF nodes fire before pending tokens consume activation fuel.

In `EXACT_SUBSTEP`, a continuous token is active on `[tickDt - remDt, tickDt - remDt + spanDt]`. An
impulse has zero span. The earliest eligible event has the largest remaining time. Events include
subthreshold impulses, crossings, and boundaries where an input starts or ends. Ties favor nodes
without a strictly upstream pending token, then direct events over passive boundaries.

A pipe stores the weighted loci during refill. It calls `mergeLoci` once only when discharge is
positive (`dq > 0`) and at least two entries have positive weights. OUT relays preserve each
discharge interval for FLOW. MATCH and REST preserve the same intervals while open and when a
stream closes with no backlog. A finite relay that starts a tick with stream balance `Q > 0`,
bandwidth `b > 0` and no new arrivals serves `[0, min(tickDt, Q/b)]`. If the stream drains early,
all three exits start at the tick boundary. A closing finite relay that flushes a remaining balance
or an impulse timestamps MATCH and REST at the end of the final discharge interval. For continuous
MATCH and REST spills, terminal `dTau` is the total active discharge time, excluding gaps, even on
closure. The remaining window at closure schedules downstream tokens.

If `openChannel` rejects an OUT immediately, the adapter receives `closeChannel` before any spill
and no concept step. REST keeps the incoming stream interval clipped to the available window. A
positive unallocated continuous remainder opens or reuses a persistent `OUT(NONE)` channel for the
same node, stream origin and measure. The tick flush uses the clipped active span, taking the
maximum across coalesced feeds. A routed impulse has zero span. Its positive terminal remainder
emits `openCh`, `stepCh` with `dTau = avail0`, and `closeCh(.depleted)` immediately.

A zero-time refusal marks the action node. When a zero-time settlement consumes nothing and MATCH
has positive output, every positive FLOW, MATCH and REST share carries the prior visits plus the
action node paired with each of three loci, deduplicated. These are the pre-open incoming locus
before `openChannel` can replace it, the pre-step channel locus and the post-step final locus.
Refilling an empty channel refreshes the incoming locus. A return to a marked node or a previously
visited node and locus spills to `OUT(NONE)`. Different nodes or new loci can still make progress.
Fresh and returning tokens stay separate through accumulation, with a shared crossing time for
simultaneous streams. Returning histories combine by union. Positive fresh charge permits a retry,
and draining a node clears its history. A positive clean refill also permits a fresh attempt.

During a positive decay interval, `decayVisit` applies the model loss `rawDelta` to a charged,
subthreshold leaky LIF whenever `upstreamLiveFor` holds. With no live upstream supply and a
positive relative cutoff, a remainder below the cutoff triggers a full flush.

**Verified Properties (Lean 4 Theorems)**

- **Multi-Step RunInv Preservation Across Arbitrary Schedules** (`OGMR.engine_runSteps_preserves_inv`): Executing any finite multi-step schedule via `runSteps` inductively preserves `RunInv` across
all ticks, external world mutations, and interleaved channel wakeups.
- **ChannelIdInv Preservation Across Wake, Step, and Cancel** (`OGMR.engine_lifecycle_preserves_channelIdInv`): All three core runtime lifecycle transitions (`wakeChannelCore`, `stepRunCore`, and
`cancelRunCore`) unconditionally preserve the 1-based bounded collision-free channel identifier
invariant `ChannelIdInv` (all allocated channel IDs lie in `1 ≤ id < nextChannelId` and are pairwise distinct).

<details>
<summary>Formal Lean 4 Specification (def <code>OGMR.stepRunCore</code> + 2 proved property theorems)</summary>

```lean
def OGMR.stepRunCore :
  {nM nC nCV : Nat} →
    OGMR.CompiledLexicon nM nC →
      (cg : OGMR.CoreGraph nM nC nCV) →
        {W Locus : Type} →
          [DecidableEq Locus] →
            OGMR.Adapter nM nC W Locus →
              OGMR.RunConfig →
                OGMR.VerifiedRun cg W Locus → Rat → OGMR.VerifiedRun cg W Locus
```

```lean
theorem OGMR.engine_runSteps_preserves_inv :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun (OGMR.lowerGraph clex g) W Locus)
    (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
    OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.runSteps clex g adp cfg vr schedule).run
```

```lean
theorem OGMR.engine_lifecycle_preserves_channelIdInv :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat)
    (ch : OGMR.ChannelHandle),
    OGMR.ChannelIdInv (OGMR.wakeChannelCore vr ch).run ∧
      OGMR.ChannelIdInv (OGMR.stepRunCore clex cg adp cfg vr dTau).run ∧
        OGMR.ChannelIdInv (OGMR.cancelRunCore cg adp vr).run
```

</details>

### Causal Wave Ordering, Internal Queues, and Substep Precision

During Stage 2, ready internal buffers (`IntBuf`) and open output channels (`OutCh`) advance in
strict **condensation-DAG causal rank order**:

1. **Strict inter-SCC rank increase**: across every positive-weight inter-SCC edge $(u \to v)$
   of any `CoreGraph` (`coreReach cg v u = false`), `coreTopoRank` strictly increases ($r(u) < r(v)$),
   so
   $$\text{rank}(\text{OutCh}(u)) = 2\,r(u) \;<\; \text{rank}(\text{IntBuf}(u \to v)) = 2\,r(u) + 1 \;<\; \text{rank}(\text{OutCh}(v)) = 2\,r(v)$$
   and every downstream edge from $v$ strictly follows $\text{IntBuf}(u \to v)$;
2. **Global minimum-key executable selection**: whenever `pickNextStage2Item` returns `some chosen`,
   `chosen` belongs to `stage2Candidates` and no other ready candidate has a strictly smaller
   `(rank, priority)` key, so ready upstream items strictly precede ready downstream items.

*Primary Theorem: `OGMR.MetaTheorems.stage2_causal_rank_strict_order`*

**Verified Properties (Lean 4 Theorems)**

- **Cascaded Multi-Stage Pipe Semigroup Invariance** (`OGMR.MetaTheorems.two_stage_skorokhod_semigroup`): Cascading two finite-bandwidth Skorokhod pipes $Q_1(b_1) \to Q_2(b_2)$ under constant inflow $I$
obeys exact two-stage semigroup invariance across any time subdivision $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$:
the cumulative downstream output and both final buffer states after $(\Delta\tau_1, \Delta\tau_2)$
equal identically those of a single step of duration $\Delta\tau_1 + \Delta\tau_2$.
- **Stage-2 Internal Queue Exact Slicing Law** (`OGMR.engine_stepOneIntBuf_exact_law`): Each finite pipe integrates carry and arrivals over successive constant-rate intervals.
Discharge can split at a backlog drain time. The pipe resolves its pooled locus once for
nonzero output, emits the scheduled pieces, debits their volume and retires the tick's
arrival list. Reset grants a full window only to prior backlog.
- **Intra-Step LIF Crossing Precision and 32-Step Bracketing** (`OGMR.bisectLifCrossing_bounds_and_zero_leak_exact`): Precision, interval bounds, and bracketing contract for `bisectLifCrossing` (`StepMode.exactSubstep`):
1. **Universal interval safety**: For **every** `decay, availDecay, theta, gamma, a0, amt, dTau`,
   the computed crossing time satisfies $0 \le \tau_0 \le \max(0, \Delta\tau)$;
2. **Exact rational crossing for zero leak ($\gamma \le 0$)**: Whenever $\Delta\tau > 0$,
   $\text{amt} > 0$, $\gamma \le 0$, and $a_0 \le \Theta \le a_0 + \text{amt}$, $\tau_0$ solves
   the exact linear crossing equation $a_0 + \text{amt} \cdot (\tau_0 / \Delta\tau) = \Theta$;
3. **32-step rational bisection evaluator bracket for leaky nodes ($\gamma > 0$)**: For **every**
   `DecayModel` evaluator (`bisectLifEval`), whenever $\Delta\tau > 0$, $\text{amt} > 0$,
   $\gamma > 0$, and $\text{evalAt}(0) < \Theta \le \text{evalAt}(\Delta\tau)$, $\tau_0$ is the
   upper endpoint of a valid evaluator endpoint bracket $[\text{lo}, \tau_0] \subseteq [0, \Delta\tau]$
   of exact width $\tau_0 - \text{lo} = \Delta\tau / 2^{32}$ with
   $\text{evalAt}(\text{lo}) < \Theta \le \text{evalAt}(\tau_0)$ (a discrete `DecayModel` endpoint
   bracket rather than a continuous first-crossing or analytical $e^{-\gamma t}$ exactness claim).
- **Exact Substep Head-Token Splitting** (`OGMR.engine_splitHeadToken_exact`): Splitting a head token $t$ at any $0 \le \text{amt}_1 \le t.\text{amount}$ assigns exact
`amount = amt1` and `remDt = tau0` to the first piece. Its continuous span is `tau0`.
The split omits any zero residual when $\text{amt}_1 = t.\text{amount}$,
and otherwise preserves exact sum `t1.amount + t2.amount = t.amount` with `t2.remDt = remDt2`.
A continuous suffix retains only the unconsumed active duration. Impulses have zero span.
- **Parallel-Edge Token Coalescing Exactness** (`OGMR.engine_coalesceHeadTokens_exact`): Coalescing compatible parallel-edge head tokens preserves `targetNode`, `measureId`, and
`isContinuous`, sums all matched amounts into the head token, and takes the maxima of `remDt` and `spanDt`
across the head and all matched tokens. Continuous LIF inputs must share both endpoints and agree on whether their histories are empty.
- **World OUT Coalescing Preserves the Cycle Boundary and Reference Scale** (`OGMR.engine_worldOut_coalesce_dust`): At a `.worldOut` node, only tokens on the same side of the `zeroHops ≥ nCV` boundary
can coalesce. A head with `zeroHops < nCV` stays exempt from the cycle dust cutoff.
The combined `refScale` is the maximum over the head and all matching tokens. Splitting
a share across parallel edges that carry the same reference scale leaves it unchanged.
- **Early Depletion Exact Duration (Q / B) and Remaining Close Window** (`OGMR.engine_out_early_depletion_exact_time`): An impulse opens a finite-bandwidth `OUT(concept)` channel with `streamKey = none`.
When $b > 0$ and $0 < Q < b \cdot \Delta\tau$, `vrSettleOutChAt`
(1) computes exact active duration $\Delta\tau_{\text{actual}} = Q / b \in (0, \Delta\tau)$, exact
slice $\Delta q = Q$ ($q_{\text{after}} = 0$), and exact strictly positive remaining window
$\Delta\tau_{\text{close}} = \Delta\tau - Q / b > 0$;
(2) invokes `adp.stepChannel` with exact `dTau = Q / b` and `budget = (1 - W_flow) * Q`, and emits
`closeChannel` (`BY_WORLD` if `shouldClose`, else `DEPLETED`);
(3) updates the settled channel in `outChannels` to `q = 0`, `locus = finalLoc`, `closed = true`, `steppedThisTick = true`, `woken = false`; and
(4) decomposes `res.run.pendingTokens` positionally as `restToks ++ matchToks ++ flowToks ++ vr.run.pendingTokens`,
where every `FLOW` token targets a `.flow` exit with `remDt = dt`, `spanDt = dtActual` and `streamKey = ch.flowStreamKey`,
every `MATCH` token targets a `.match_` exit with `remDt = dtClose` and `StreamKey.matchSlot ch.channelId ch.flowStreamKey k`, and
every `REST` token targets a `.rest` exit with `remDt = dtClose` and `streamKey = ch.flowStreamKey`.
- **Early Depletion of Continuous OUT Carry** (`OGMR.engine_out_stream_carry_early_depletion`): For a stream with no new arrivals and $0 < Q < b \cdot dt$, the finite relay
serves the whole balance in one interval $[0, Q/b]$. Its normalized amount is one.
The active duration and the service time both equal $Q/b$. The remaining time
$dt - Q/b$ marks the end of service. FLOW, MATCH and REST use the same interval
when the stream drains completely.
- **Zero-Time-Step Channel Preservation and Zero Finite Drain** (`OGMR.engine_dt_zero_preserves_channels`): When $\Delta\tau \le 0$: (1) if `canFeedMore = true`, zero `OUT` channels qualify for Stage-3
drain-closure; (2) if `anyActiveSource = true`, zero `OUT(NONE)` channels close; and (3) for **any**
Run whose open `IN` channels all carry finite bandwidths, `vrStepInChannels` emits 0 callbacks and
0 inflow while preserving every channel's open/closed status and locus and clearing `woken := false` on open channels.
- **Zero-Time Resumption After Activation Truncation** (`OGMR.engine_zero_step_no_internal_transfer`): A zero-duration step from any active Run, including one suspended at its
activation limit, executes no internal pipe transfer. The complete Stage 2
wave records no stepped edges and each finite pipe has zero slice capacity.
Instantaneous routing may still enqueue measure during the step.

<details>
<summary>Formal Lean 4 Proof (main theorem <code>OGMR.MetaTheorems.stage2_causal_rank_strict_order</code> + 10 attached property theorems)</summary>

```lean
theorem OGMR.MetaTheorems.stage2_causal_rank_strict_order :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV),
    (∀ (ce1 ce2 : OGMR.CoreEdge nCV),
        ce1 ∈ cg.edges →
          0 < ce1.weight →
            OGMR.coreReach cg ce1.toNode ce1.fromNode = false →
              ce2.fromNode = ce1.toNode →
                OGMR.coreTopoRank cg ce1.fromNode < OGMR.coreTopoRank cg ce1.toNode ∧
                  OGMR.coreNodeStage2Rank cg ce1.fromNode <
                      OGMR.coreEdgeStage2Rank cg ce1 ∧
                    OGMR.coreEdgeStage2Rank cg ce1 <
                        OGMR.coreNodeStage2Rank cg ce1.toNode ∧
                      OGMR.coreEdgeStage2Rank cg ce1 < OGMR.coreEdgeStage2Rank cg ce2) ∧
      ∀ {Locus : Type} (r : OGMR.RunState nM nC nCV Locus) (steppedEdges : List Nat)
        (chosen : OGMR.Stage2Choice),
        OGMR.pickNextStage2Item cg r steppedEdges = some chosen →
          ∃ kChosen,
            (kChosen, chosen) ∈ OGMR.stage2Candidates cg r steppedEdges ∧
              ∀ (kOther : Nat × Nat) (other : OGMR.Stage2Choice),
                (kOther, other) ∈ OGMR.stage2Candidates cg r steppedEdges →
                  OGMR.stage2KeyLt kOther kChosen = false
```

```lean
theorem OGMR.MetaTheorems.two_stage_skorokhod_semigroup :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q1 Q2 I b1 b2 dt1 dt2 : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q1 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q2 →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b1 →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b2 →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt1 →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt2 →
                  have s1 := OGMR.MetaTheorems.twoStageSkorokhodStep Q1 Q2 I b1 b2 dt1;
                  have s2 :=
                    OGMR.MetaTheorems.twoStageSkorokhodStep s1.fst s1.snd.fst I b1 b2 dt2;
                  have st :=
                    OGMR.MetaTheorems.twoStageSkorokhodStep Q1 Q2 I b1 b2
                      (OGMR.LinearOrderedField.add dt1 dt2);
                  OGMR.LinearOrderedField.add s1.snd.snd s2.snd.snd = st.snd.snd ∧
                    s2.fst = st.fst ∧ s2.snd.fst = st.snd.fst
```

```lean
theorem OGMR.engine_stepOneIntBuf_exact_law :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (w : W) (b : OGMR.IntBuf nM nCV Locus)
    (rest : List (OGMR.IntBuf nM nCV Locus)) (vr : OGMR.VerifiedRun cg W Locus)
    (tickDt : Rat),
    have dq := b.q * OGMR.pipeVolume (OGMR.pipeSchedule b);
    have q' := b.q - dq;
    have res := OGMR.stepOneIntBufList adp w b.edgeId (b :: rest);
    have rawPool :=
      if b.pendingLoci.isEmpty = true then [(b.locus, b.q)] else b.pendingLoci;
    have posPool := List.filter (fun p => decide (p.snd > 0)) rawPool;
    have pLoc := OGMR.resolvePoolLocus adp w b.locus none posPool;
    (dq = 0 →
        res =
          (w,
            { edgeId := b.edgeId, targetNode := b.targetNode, measureId := b.measureId,
                bandwidth := b.bandwidth, q := q', locus := b.locus,
                pendingLoci := b.pendingLoci } ::
              rest,
            [])) ∧
      (dq ≠ 0 →
          res =
            (pLoc.fst,
              { edgeId := b.edgeId, targetNode := b.targetNode, measureId := b.measureId,
                  bandwidth := b.bandwidth, q := q', locus := pLoc.snd,
                  pendingLoci := if q' > 0 then [(pLoc.snd, q')] else [] } ::
                rest,
              List.map (OGMR.pipeToken b pLoc.snd) (OGMR.pipeSchedule b))) ∧
        ∀ (ib : OGMR.IntBuf nM nCV Locus),
          ib ∈ (OGMR.vrResetTickFlags vr tickDt).run.intBufs →
            (ib.q ≤ 0 → ib.availDt = 0) ∧ (ib.q > 0 → ib.availDt = tickDt)
```

```lean
theorem OGMR.bisectLifCrossing_bounds_and_zero_leak_exact :
  ∀ (decay : OGMR.DecayModel) (availDecay theta gamma a0 amt dTau : Rat),
    (0 ≤ OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau ∧
        OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau ≤
          OGMR.clampNonneg dTau) ∧
      (0 < dTau →
          0 < amt →
            gamma ≤ 0 →
              a0 ≤ theta →
                theta ≤ a0 + amt →
                  a0 +
                      amt *
                        (OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau /
                          dTau) =
                    theta) ∧
        (0 < dTau →
          0 < amt →
            0 < gamma →
              OGMR.bisectLifEval decay availDecay gamma a0 amt dTau 0 < theta →
                theta ≤ OGMR.bisectLifEval decay availDecay gamma a0 amt dTau dTau →
                  ∃ lo,
                    0 ≤ lo ∧
                      lo ≤
                          OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt
                            dTau ∧
                        OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau ≤
                            dTau ∧
                          OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt
                                  dTau -
                                lo =
                              dTau / 2 ^ 32 ∧
                            OGMR.bisectLifEval decay availDecay gamma a0 amt dTau lo <
                                theta ∧
                              theta ≤
                                OGMR.bisectLifEval decay availDecay gamma a0 amt dTau
                                  (OGMR.bisectLifCrossing decay availDecay theta gamma a0
                                    amt dTau))
```

```lean
theorem OGMR.engine_splitHeadToken_exact :
  ∀ {nM nCV : Nat} {Locus : Type} (t : OGMR.Token nM nCV Locus)
    (ts : List (OGMR.Token nM nCV Locus)) (amt1 tau0 remDt2 : Rat),
    0 ≤ amt1 →
      amt1 ≤ t.amount →
        have t1 := OGMR.splitHeadTokenFirst t amt1 tau0;
        have tail := OGMR.splitHeadTokenTail t ts amt1 remDt2;
        t1.amount = amt1 ∧
          t1.remDt = tau0 ∧
            (t1.spanDt = if t.isContinuous = true then tau0 else 0) ∧
              (amt1 = t.amount → tail = ts) ∧
                (amt1 < t.amount →
                  ∃ t2,
                    tail = t2 :: ts ∧
                      t2.amount = t.amount - amt1 ∧
                        t2.remDt = remDt2 ∧
                          t2.spanDt = t.tailSpan remDt2 ∧
                            t1.amount + t2.amount = t.amount)
```

```lean
theorem OGMR.engine_coalesceHeadTokens_exact :
  ∀ {nM nC nCV : Nat} {Locus : Type} [inst : DecidableEq Locus]
    (cg : OGMR.CoreGraph nM nC nCV) (t : OGMR.Token nM nCV Locus)
    (ts : List (OGMR.Token nM nCV Locus)),
    have res := OGMR.coalesceHeadTokens cg t ts;
    have matched := (OGMR.splitCoalesce (OGMR.canCoalesceToken cg t) ts).fst;
    res.fst.targetNode = t.targetNode ∧
      res.fst.measureId = t.measureId ∧
        res.fst.isContinuous = t.isContinuous ∧
          res.fst.amount = t.amount + List.foldl (fun acc x => acc + x.amount) 0 matched ∧
            res.fst.remDt = List.foldl (fun a x => OGMR.fmax a x.remDt) t.remDt matched ∧
              res.fst.spanDt =
                List.foldl (fun a x => OGMR.fmax a x.spanDt) t.spanDt matched
```

```lean
theorem OGMR.engine_worldOut_coalesce_dust :
  ∀ {nM nC nCV : Nat} {Locus : Type} [inst : DecidableEq Locus]
    (cg : OGMR.CoreGraph nM nC nCV) (t : OGMR.Token nM nCV Locus)
    (ts : List (OGMR.Token nM nCV Locus)),
    (cg.nodes t.targetNode).isWorldOut = true →
      have head := (OGMR.coalesceHeadTokens cg t ts).fst;
      have matched := List.filter (OGMR.canCoalesceToken cg t) ts;
      (∀ (x : OGMR.Token nM nCV Locus),
          x ∈ matched → (x.zeroHops < nCV ↔ t.zeroHops < nCV)) ∧
        (t.zeroHops < nCV → head.zeroHops < nCV) ∧
          head.refScale =
              List.foldl (fun a x => OGMR.fmax a x.refScale) t.refScale matched ∧
            ∀ (r : Rat),
              t.refScale = r →
                (∀ (x : OGMR.Token nM nCV Locus), x ∈ matched → x.refScale = r) →
                  head.refScale = r
```

```lean
theorem OGMR.engine_out_early_depletion_exact_time :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus)
    (targetChId : Nat) (pre : List (OGMR.OutChState nM nC nCV Locus))
    (ch : OGMR.OutChState nM nC nCV Locus) (suf : List (OGMR.OutChState nM nC nCV Locus))
    (b dTau : Rat) (forceCloseIfEmpty : Bool),
    OGMR.splitActiveOutCh targetChId vr.run.outChannels = some (pre, ch, suf) →
      ch.effB = OGMR.Bandwidth.finite b →
        0 < b →
          0 < ch.q →
            ch.q < b * OGMR.clampNonneg dTau →
              ch.streamKey = none →
                have dt := OGMR.clampNonneg dTau;
                have dtActual := ch.q / b;
                have dq := OGMR.sliceQty ch.q dtActual (OGMR.Bandwidth.finite b);
                have dtClose := OGMR.clampNonneg (dt - dtActual);
                have W_flow :=
                  OGMR.fclamp
                    (OGMR.cleanWeightSum
                      (OGMR.coreExitEdges cg ch.nodeId OGMR.ExitKind.flow))
                    0 1;
                have stepInfo :=
                  { channel := OGMR.mkCh vr.run.contextId vr.run.runId ch.channelId,
                    direction := OGMR.ChannelDirection.out, measureId := ch.measureId,
                    conceptId := some ch.conceptId, params := ch.params, dTau := dtActual,
                    budget := OGMR.Bandwidth.finite ((1 - W_flow) * ch.q),
                    locus := ch.locus, sourceTag := vr.run.sourceTag };
                have stepRep := (adp.stepChannel vr.world.fst stepInfo).snd;
                have finalLoc := stepRep.newLocus.getD ch.locus;
                have closeInfo :=
                  { channel := OGMR.mkCh vr.run.contextId vr.run.runId ch.channelId,
                    direction := OGMR.ChannelDirection.out, measureId := ch.measureId,
                    conceptId := some ch.conceptId,
                    reason :=
                      if stepRep.shouldClose = true then OGMR.CloseReason.byWorld
                      else OGMR.CloseReason.depleted,
                    params := ch.params, locus := finalLoc,
                    sourceTag := vr.run.sourceTag };
                have res :=
                  OGMR.vrSettleOutChAt (OGMR.traceAdapter adp) vr targetChId dTau
                    forceCloseIfEmpty;
                0 < dtActual ∧
                  dtActual < dt ∧
                    dq = ch.q ∧
                      ch.q - dq = 0 ∧
                        dtClose = dt - dtActual ∧
                          0 < dtClose ∧
                            (∃ sufTr,
                                res.world.snd = vr.world.snd ++ sufTr ∧
                                  OGMR.CallbackEvent.stepCh stepInfo ∈ sufTr ∧
                                    OGMR.CallbackEvent.closeCh closeInfo ∈ sufTr) ∧
                              res.run.outChannels =
                                  pre ++
                                    { channelId := ch.channelId, nodeId := ch.nodeId,
                                        measureId := ch.measureId,
                                        conceptId := ch.conceptId, params := ch.params,
                                        effB := ch.effB, q := 0, refScale := ch.refScale,
                                        openLocus := ch.openLocus, locus := finalLoc,
                                        streamKey := ch.streamKey,
                                        flowStreamKey := ch.flowStreamKey,
                                        fedThisTick := ch.fedThisTick,
                                        steppedThisTick := true, closed := true,
                                        availDt := ch.availDt,
                                        activeSpan := ch.activeSpan,
                                        zeroHops := ch.zeroHops } ::
                                      suf ∧
                                ∃ restToks matchToks flowToks,
                                  res.run.pendingTokens =
                                      restToks ++ matchToks ++ flowToks ++
                                        vr.run.pendingTokens ∧
                                    (∀ (t : OGMR.Token nM nCV Locus),
                                        t ∈ flowToks →
                                          t.remDt = dt ∧
                                            t.spanDt = dtActual ∧
                                              t.streamKey = ch.flowStreamKey ∧
                                                ∃ e,
                                                  e ∈
                                                      OGMR.coreExitEdges cg ch.nodeId
                                                        OGMR.ExitKind.flow ∧
                                                    t.targetNode = e.toNode) ∧
                                      (∀ (t : OGMR.Token nM nCV Locus),
                                          t ∈ matchToks →
                                            t.remDt = dtClose ∧
                                              (∃ k,
                                                  t.streamKey =
                                                    OGMR.StreamKey.matchSlot ch.channelId
                                                      ch.flowStreamKey k) ∧
                                                ∃ e,
                                                  e ∈
                                                      OGMR.coreExitEdges cg ch.nodeId
                                                        OGMR.ExitKind.match_ ∧
                                                    t.targetNode = e.toNode) ∧
                                        ∀ (t : OGMR.Token nM nCV Locus),
                                          t ∈ restToks →
                                            t.remDt = dtClose ∧
                                              t.streamKey = ch.flowStreamKey ∧
                                                ∃ e,
                                                  e ∈
                                                      OGMR.coreExitEdges cg ch.nodeId
                                                        OGMR.ExitKind.rest ∧
                                                    t.targetNode = e.toNode
```

```lean
theorem OGMR.engine_out_stream_carry_early_depletion :
  ∀ {nM nC nCV : Nat} {L : Type} (ch : OGMR.OutChState nM nC nCV L) (sk : OGMR.StreamKey)
    (b dt : Rat),
    ch.streamKey = some sk →
      ch.arrivals = [] →
        0 < b →
          0 < ch.q →
            ch.q < b * dt →
              have pieces := OGMR.outSupport ch dt (OGMR.Bandwidth.finite b);
              have active := OGMR.activeDuration pieces dt;
              have service :=
                OGMR.serviceDuration pieces (OGMR.Bandwidth.finite b) ch.q active;
              pieces = [{ remDt := dt, spanDt := ch.q / b, amount := 1 }] ∧
                active = ch.q / b ∧
                  service = ch.q / b ∧
                    OGMR.sliceQty ch.q service (OGMR.Bandwidth.finite b) = ch.q ∧
                      OGMR.lastEndRem pieces dt = dt - ch.q / b
```

```lean
theorem OGMR.engine_dt_zero_preserves_channels :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat),
    dt ≤ 0 →
      (∀ (outChs : List (OGMR.OutChState nM nC nCV Locus)) (truncatedUpstream : Bool),
          List.filterMap
              (fun c =>
                if
                    (!c.closed) = true ∧
                      c.q = 0 ∧
                        (!true ||
                            decide (dt > 0) && !c.fedThisTick && !truncatedUpstream) =
                          true then
                  some c.channelId
                else none)
              outChs =
            []) ∧
        (∀ (ctxId runId sourceTag : Nat) (truncated1 : Bool) (w : W)
            (acc : List (OGMR.UnhandledChState nM Locus))
            (u : OGMR.UnhandledChState nM Locus),
            OGMR.closeUnhandledStep adp ctxId runId sourceTag true (decide (dt > 0))
                truncated1 (w, acc) u =
              (w, acc ++ [u])) ∧
          ((∀ (c : OGMR.InChState nM nCV Locus),
              c ∈ vr.run.inChannels →
                c.closed = false → ∃ b, c.effB = OGMR.Bandwidth.finite b) →
            have vrT := { world := (vr.world, []), run := vr.run, inv := ⋯ };
            (OGMR.vrStepInChannels (OGMR.traceAdapter adp) vrT dt).world =
                (vr.world, []) ∧
              (OGMR.vrStepInChannels (OGMR.traceAdapter adp) vrT dt).run.ledger =
                  vr.run.ledger ∧
                (OGMR.vrStepInChannels (OGMR.traceAdapter adp) vrT dt).run.inChannels =
                  List.map
                    (fun c =>
                      if (!c.closed) = true then
                        { channelId := c.channelId, targetNode := c.targetNode,
                          measureId := c.measureId, effB := c.effB, locus := c.locus,
                          closed := c.closed }
                      else c)
                    vr.run.inChannels)
```

```lean
theorem OGMR.engine_zero_step_no_internal_transfer :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (clex : OGMR.CompiledLexicon nM nC)
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg W Locus),
    vr.run.status = OGMR.RunStatus.active →
      have p := OGMR.stepRunStage1 clex adp cfg (OGMR.stepRunStage0 clex adp cfg vr 0) 0;
      have wave :=
        OGMR.vrRunStage2Wave clex adp cfg p.fst 0 [] p.snd
          (p.fst.run.intBufs.length + cg.edges.length + p.snd + 16);
      have after := OGMR.vrResolveCascade clex adp cfg wave.fst 0 wave.snd.fst;
      have flushed :=
        OGMR.vrFlushPersistentUnhandled adp
          (match cfg.stepMode with
          | OGMR.StepMode.fixed => after.fst
          | OGMR.StepMode.exactSubstep => OGMR.vrDecayAllNodes adp cfg after.fst 0 true);
      have st := OGMR.vrEmitMaxActDiag adp cfg [] after.snd flushed;
      wave.snd.snd = [] ∧
        (∀ (ib : OGMR.IntBuf nM nCV Locus),
            ib ∈ p.fst.run.intBufs →
              ∀ (b : Rat),
                ib.bandwidth = OGMR.Bandwidth.finite b →
                  OGMR.sliceQty ib.q 0 (OGMR.clampBandwidth ib.bandwidth) = 0) ∧
          OGMR.stepRunCore clex cg adp cfg vr 0 =
            OGMR.vrCheckTerminationAndFlush adp
              (OGMR.vrCloseDrainedChannels adp st.fst 0 st.snd)
```

</details>

### Normal Termination, Keep-Alive, Trickle Protection, and Cycle Cutoff

Whenever an active Run finishes naturally (`status = .finished`), **every** boundary channel
(`IN`, `OUT(concept)`, and `OUT(NONE)`) is closed, all physical buffers and accumulators are
strictly empty (`held = 0`), and the open-system ledger closes with zero residual:

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

for every measure $m$ in the Lexicon.

*Primary Theorem: `OGMR.engine_stepRunCore_finished_exact_conservation`*

**Verified Properties (Lean 4 Theorems)**

- **Stage-3 Keep-Alive (Fuel-Truncation Safe) and Dead-State Flush** (`OGMR.engine_stage3_keepAlive_and_flush`): Stage-3 termination and keep-alive law: whenever any keep-alive condition holds (including
unprocessed `pendingTokens` or ready LIF nodes left by `ACTIVATION_LIMIT_HIT` fuel truncation),
`vrCheckTerminationAndFlush` is an exact no-op; once all keep-alive conditions are false on an
active Run, it flushes all non-leaking dead-state accumulators to `OUT(NONE)` and finishes with
`AllBoundaryClosed`, `physicalHeld = 0`, and `∀ v, nodeAcc v = 0`.
- **Sub-Epsilon LIF Trickle Protection Under Live Upstream** (`OGMR.engine_lif_trickle_protection_exact`): On a positive decay interval, a subthreshold leaky LIF with live upstream supply
uses the exact model loss `rawDelta` in `decayVisit`, even below the relative dust cutoff.
With no live upstream supply, a positive cutoff flushes the full charge when the
remainder is below it. Both cases include the update of the node's decay clock.
- **Dead-Upstream Dust Removal After Full Integration** (`OGMR.engine_final_decay_dust`): On a positive exact-substep tick, a leaky subthreshold accumulator below the
relative epsilon cutoff with no live upstream supply is flushed by the final decay
pass even if integration has already used its entire decay allowance.
- **Contractive-Cycle Dust Cutoff vs Acyclic DAG Tiny-Slice Preservation** (`OGMR.engine_quantumEpsilon_cycle_vs_dag`): Relative dust cutoff vs acyclic DAG protection: while `t.zeroHops < nCV`, `vrRouteHeadInternal`
never triggers `quantumEpsilon` regardless of how small `t.amount` is (preserving tiny slices on
acyclic DAGs); once `t.zeroHops ≥ nCV`, `qEps > 0`, and `t.amount < qEps * t.refScale`, it flushes
`t` cleanly to `OUT(NONE)` and pops it from `pendingTokens`.
- **Local Clean Charge at the Firing Node** (`OGMR.engine_clean_firing_progress`): A positive firing strictly reduces the firing node's own positive clean
balance, including when the balance is smaller than the pulse.
- **Rejection History Across a Threshold Bridge** (`OGMR.engine_bridge_rejection_history`): Once fresh charge is exhausted, the pulse inherits the exact rejection list.
Emptying the accumulator retires the history.
- **Union of Rejection Histories** (`OGMR.engine_mergeRejections_mem_iff`): Merging two positive rejected contributions preserves exactly the visits
from either branch, even when the histories are disjoint.
- **Rejected Inflow Preserves Zero Clean Charge** (`OGMR.engine_accumulate_rejected_clean_zero`): A rejected token adds no fresh charge to a LIF accumulator with zero clean charge.
- **Global Clean Charge Across LIF Firing** (`OGMR.engine_fire_totalCleanCharge`): Firing cannot increase clean charge on any measure, counting every accumulator
and pending token. A mixed pulse strictly reduces the total on its measure.
Whenever the clean balance falls short, every newly emitted token lacks credit.
- **Clean Charge Through Routers** (`OGMR.engine_route_totalCleanCharge`): Routing preserves the global upper bound on clean charge, including the
dust cutoff, arbitrary edge splits and transfers into finite pipes.
- **Clean Charge Through LIF Integration** (`OGMR.engine_accumulate_totalCleanCharge`): LIF integration never increases global clean charge. A token without credit
leaves every clean accumulator unchanged even when its visit history is empty.

<details>
<summary>Formal Lean 4 Proof (main theorem <code>OGMR.engine_stepRunCore_finished_exact_conservation</code> + 11 attached property theorems)</summary>

```lean
theorem OGMR.engine_stepRunCore_finished_exact_conservation :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat),
    vr.run.status = OGMR.RunStatus.active →
      (OGMR.stepRunCore clex cg adp cfg vr dTau).run.status = OGMR.RunStatus.finished →
        have res := OGMR.stepRunCore clex cg adp cfg vr dTau;
        OGMR.AllBoundaryClosed res.run ∧
          ∀ (m : Fin nM),
            OGMR.physicalHeld cg res.run m = 0 ∧
              (res.run.ledger m).inflow + (res.run.ledger m).convIn =
                (res.run.ledger m).absorbed + (res.run.ledger m).unhandled +
                  (res.run.ledger m).convOut
```

```lean
theorem OGMR.engine_stage3_keepAlive_and_flush :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    have isCancelled := decide (vr.run.status = OGMR.RunStatus.cancelled);
    have hasOpenIn := vr.run.inChannels.any fun c => !c.closed;
    have hasOpenOut := vr.run.outChannels.any fun c => !c.closed;
    have hasOpenUnh := vr.run.unhandledChs.any fun c => !c.closed;
    have hasIntBuf := vr.run.intBufs.any fun b => decide (b.q > 0);
    have hasPending := !vr.run.pendingTokens.isEmpty;
    have hasReadyLif := OGMR.hasReadyLifNode cg vr.run;
    have hasLeaking :=
      (List.finRange nCV).any fun v =>
        match cg.nodes v with
        | OGMR.CoreNode.lif measure threshold gamma =>
          decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
        | x => false;
    have keepAlive :=
      isCancelled || hasOpenIn || hasOpenOut || hasOpenUnh || hasIntBuf || hasPending ||
          hasReadyLif ||
        hasLeaking;
    (keepAlive = true → OGMR.vrCheckTerminationAndFlush adp vr = vr) ∧
      (vr.run.status = OGMR.RunStatus.active →
        keepAlive = false →
          have res := OGMR.vrCheckTerminationAndFlush adp vr;
          res.run.status = OGMR.RunStatus.finished ∧
            OGMR.AllBoundaryClosed res.run ∧
              (∀ (m : Fin nM), OGMR.physicalHeld cg res.run m = 0) ∧
                ∀ (v : Fin nCV), res.run.nodeAcc v = 0)
```

```lean
theorem OGMR.engine_lif_trickle_protection_exact :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (dTau : Rat)
    (useRemaining : Bool) (cur : OGMR.VerifiedRun cg W Locus) (v : Fin nCV) (m : Fin nM)
    (theta gamma : Rat),
    cg.nodes v = OGMR.CoreNode.lif m theta gamma →
      gamma > 0 ∧ cur.run.nodeAcc v > 0 ∧ cur.run.nodeAcc v < theta →
        (0 <
            if useRemaining = true then OGMR.clampNonneg (dTau - cur.run.nodeDecayedDt v)
            else dTau) →
          have effDt :=
            if useRemaining = true then OGMR.clampNonneg (dTau - cur.run.nodeDecayedDt v)
            else dTau;
          have curA := cur.run.nodeAcc v;
          have rawDelta :=
            (1 - OGMR.fclamp (cfg.decayModel.eval gamma effDt).fst 0 1) * curA;
          have qEps := OGMR.clampNonneg cfg.quantumEpsilon;
          have afterLeak := fun delta =>
            have leaked := OGMR.vrLeakNode adp cur v delta effDt true;
            OGMR.vrSetNodeDecayedDt leaked fun u =>
              if u = v then dTau else leaked.run.nodeDecayedDt u;
          (OGMR.upstreamLiveFor cg cur.run v = true →
              OGMR.decayVisit adp cfg dTau useRemaining cur v = afterLeak rawDelta) ∧
            (OGMR.upstreamLiveFor cg cur.run v = false →
              qEps > 0 →
                curA - rawDelta < qEps * theta →
                  OGMR.decayVisit adp cfg dTau useRemaining cur v = afterLeak curA)
```

```lean
theorem OGMR.engine_final_decay_dust :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (cfg : OGMR.RunConfig) (dt : Rat)
    (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV) (m : Fin nM) (th gm : Rat),
    0 < dt →
      cg.nodes v = OGMR.CoreNode.lif m th gm →
        0 < gm →
          0 < vr.run.nodeAcc v →
            vr.run.nodeAcc v < th →
              OGMR.upstreamLiveFor cg vr.run v = false →
                0 < OGMR.clampNonneg cfg.quantumEpsilon →
                  vr.run.nodeAcc v < OGMR.clampNonneg cfg.quantumEpsilon * th →
                    vr.run.nodeDecayedDt v = dt →
                      (OGMR.vrDecayAllNodes adp cfg vr dt true).run.nodeAcc v = 0
```

```lean
theorem OGMR.engine_quantumEpsilon_cycle_vs_dag :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus)
    (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
    (ht : vr.run.pendingTokens = t :: ts) (dTau qEps : Rat),
    (t.zeroHops < nCV →
        have res := OGMR.vrRouteHeadInternal adp vr dTau qEps ⋯;
        have rem := (OGMR.allocateEdges (OGMR.coreOutEdges cg t.targetNode) t.amount).snd;
        (res.run.ledger t.measureId).unhandled =
          (vr.run.ledger t.measureId).unhandled + rem) ∧
      (t.zeroHops ≥ nCV →
        qEps > 0 →
          t.amount < qEps * t.refScale →
            have res := OGMR.vrRouteHeadInternal adp vr dTau qEps ⋯;
            res.run.pendingTokens = ts ∧
              (res.run.ledger t.measureId).unhandled =
                (vr.run.ledger t.measureId).unhandled + t.amount)
```

```lean
theorem OGMR.engine_clean_firing_progress :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV)
    (amt dt : Rat) (loc : L) (es : List (OGMR.CoreEdge nCV)) (ha : 0 < amt)
    (hle : amt ≤ vr.run.nodeAcc v),
    0 < vr.run.nodeCleanAcc v →
      (OGMR.vrFireFromNode adp vr v amt dt loc es ⋯).run.nodeCleanAcc v <
        vr.run.nodeCleanAcc v
```

```lean
theorem OGMR.engine_bridge_rejection_history :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV)
    (amt dt : Rat) (loc : L) (e : OGMR.CoreEdge nCV),
    e.weight = 1 →
      e.bandwidth = OGMR.Bandwidth.infinite →
        ∀ (ha : 0 < amt) (hle : amt ≤ vr.run.nodeAcc v),
          vr.run.nodeCleanAcc v = 0 →
            have res := OGMR.vrFireFromNode adp vr v amt dt loc [e] ⋯;
            (∃ t,
                res.run.pendingTokens = t :: vr.run.pendingTokens ∧
                  t.targetNode = e.toNode ∧
                    t.amount = amt ∧
                      t.zeroRejected = vr.run.nodeZeroRejected v ∧
                        (OGMR.ZeroVisit.node e.toNode ∈ vr.run.nodeZeroRejected v →
                          OGMR.ZeroVisit.node t.targetNode ∈ t.zeroRejected)) ∧
              res.run.nodeZeroRejected v =
                if vr.run.nodeAcc v - amt = 0 then [] else vr.run.nodeZeroRejected v
```

```lean
theorem OGMR.engine_mergeRejections_mem_iff :
  ∀ {α : Type} [inst : DecidableEq α] (old incoming : List α) (a k : Rat),
    0 < a →
      0 < k →
        ∀ (x : α), x ∈ OGMR.mergeRejections a k old incoming ↔ x ∈ old ∨ x ∈ incoming
```

```lean
theorem OGMR.engine_accumulate_rejected_clean_zero :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (adp : OGMR.Adapter nM nC W L) (decay : OGMR.DecayModel)
    (vr : OGMR.VerifiedRun cg W L) (gamma : Rat) (t : OGMR.Token nM nCV L)
    (ts : List (OGMR.Token nM nCV L)) (ht : vr.run.pendingTokens = t :: ts)
    (hm : t.measureId = (cg.nodes t.targetNode).measure),
    t.zeroRejected.isEmpty = false →
      vr.run.nodeCleanAcc t.targetNode = 0 →
        (OGMR.vrAccumulateHeadToNode adp decay vr gamma ⋯).run.nodeCleanAcc t.targetNode =
          0
```

```lean
theorem OGMR.engine_fire_totalCleanCharge :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV)
    (amt dt : Rat) (loc : L) (es : List (OGMR.CoreEdge nCV))
    (ha : 0 ≤ amt ∧ amt ≤ vr.run.nodeAcc v),
    have r := (OGMR.vrFireFromNode adp vr v amt dt loc es ha).run;
    have m0 := (cg.nodes v).measure;
    (∀ (m : Fin nM), OGMR.totalCleanCharge cg r m ≤ OGMR.totalCleanCharge cg vr.run m) ∧
      (0 < vr.run.nodeCleanAcc v →
          vr.run.nodeCleanAcc v < amt →
            OGMR.totalCleanCharge cg r m0 < OGMR.totalCleanCharge cg vr.run m0) ∧
        (vr.run.nodeCleanAcc v < amt →
          ∃ added,
            r.pendingTokens = added ++ vr.run.pendingTokens ∧
              ∀ (t : OGMR.Token nM nCV L), t ∈ added → t.cleanCredit = false)
```

```lean
theorem OGMR.engine_route_totalCleanCharge :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (dt eps : Rat)
    (ht : ∃ t ts, vr.run.pendingTokens = t :: ts) (m : Fin nM),
    OGMR.totalCleanCharge cg (OGMR.vrRouteHeadInternal adp vr dt eps ht).run m ≤
      OGMR.totalCleanCharge cg vr.run m
```

```lean
theorem OGMR.engine_accumulate_totalCleanCharge :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (adp : OGMR.Adapter nM nC W L) (decay : OGMR.DecayModel)
    (vr : OGMR.VerifiedRun cg W L) (gamma : Rat) (t : OGMR.Token nM nCV L)
    (ts : List (OGMR.Token nM nCV L)) (ht : vr.run.pendingTokens = t :: ts)
    (hm : t.measureId = (cg.nodes t.targetNode).measure),
    have r := (OGMR.vrAccumulateHeadToNode adp decay vr gamma ⋯).run;
    (∀ (m : Fin nM), OGMR.totalCleanCharge cg r m ≤ OGMR.totalCleanCharge cg vr.run m) ∧
      (t.cleanCredit = false → r.nodeCleanAcc = vr.run.nodeCleanAcc)
```

</details>

### Immediate Cancellation, Dormant Hold, Wake, and Immediate Open Rejection

Cancelling any active Run transitions immediately to `CANCELLED`, closes every boundary channel
(`AllBoundaryClosed`), emits **exact-once** `closeChannel(CANCELLED)` with each channel's live locus
and clamped parameters for every previously open `IN`, `OUT(concept)`, and `OUT(NONE)` channel,
emits **zero** `openChannel`, `stepChannel`, `mergeLoci`, or `onDiagnostic` callbacks, and leaves
`ledger`, `nodeAcc`, `intBufs`, `pendingTokens`, `outChannels.map (·.q)`, and `physicalHeld` frozen.

*Primary Theorem: `OGMR.engine_cancelRun_exact_trace`*

**Verified Properties (Lean 4 Theorems)**

- **Immediate OUT Rejection on Open and Zero-Bandwidth IN Closure** (`OGMR.engine_immediateClose_and_zeroBwIn_sound`): Two immediate-close boundary rules prevent unnecessary callbacks and zombie liveness stalls:

1. **Immediate Close on `OUT(concept)` Open**: If the Adapter closes a fresh `OUT(concept)` channel
   inside `openChannel`, Core marks the channel closed (`closed = true`, `q = 0`, `steppedThisTick = true`,
   `streamKey = none`), leaves `(ledger m).absorbed` unchanged, and strictly skips Stage-2 `stepChannel`
   (`pickNextStage2Item ≠ some (.outCh cid)` and `vrSettleOutChAt` is a strict no-op).
2. **Immediate Closure of Zero-Bandwidth `IN` Entries**: Every individual automatic `IN` entry receiving
   effective bandwidth $B_{\text{eff}} = 0$ (including clamped negative returns) is immediately closed
   (`closed = true`); if every automatic `IN` entry has $B_{\text{eff}} = 0$, the first `stepRunCore`
   tick immediately terminates cleanly in `FINISHED` with `AllBoundaryClosed` and zero ledger activity.
- **Exact Open-Close Trace and REST Routing on Immediate OUT Rejection** (`OGMR.engine_out_openShouldClose_exact_trace_and_rest`): Whenever `vrFeedHeadToOutCh` opens a fresh `OUT(concept)` channel (`refillOutCh = none`) and
the Adapter returns `shouldClose = true`, the observable trace strictly follows the exact order
`sPre ++ [.openCh openInfo] ++ sDiag ++ [.closeCh closeInfo] ++ sUnh` with **zero**
`stepChannel` callbacks on the concept channel and **zero** callbacks during `REST` routing
(`sRest = []`), where `sPre` contains only optional pre-open `mergeLoci` events,
`sDiag` contains only optional clamping diagnostics. A nonpositive REST remainder gives
an empty suffix. A positive discrete remainder gives `[openCh, stepCh, closeCh(.depleted)]`
immediately with `dTau = avail0`. A positive continuous remainder opens or reuses the
persistent `OUT(NONE)` channel keyed by node, stream origin and measure. Only an existing
positive pending amount triggers a merge. The tick flush steps the same ID with the
clipped active span `min(t.effSpan, avail0)`, taking the maximum across coalesced feeds.
The rejected concept channel closes with `q = 0` and `streamKey = none`. Absorption stays
unchanged and `ledger.unhandled` increases by the exact unallocated REST remainder.
- **Dormant Zero-Bandwidth OUT Exclusion from Stage-2 Wave** (`OGMR.engine_dormant_zero_bw_out_and_wake`): Any dormant `OUT` channel with `effB = .finite 0` is strictly excluded from Stage-2
`stage2Candidates` (never stepped passively), and `vrWakeOutChannels` is an exact no-op emitting
zero callbacks whenever no open `OUT` channel has `woken = true`.
- **Stage-0 Zero-Budget IN Wake Trace and Supply Clamping** (`OGMR.engine_wakeIn_exact_trace_and_clamp`): Stage-0 `vrWakeInChannels` steps only open woken `IN` channels at strictly `dTau = 0, budget = .finite 0`,
emits `SUPPLIED_CLAMPED` iff `rep.amount ≠ 0`, emits `closeChannel(BY_WORLD)` iff `rep.shouldClose`,
clears `woken := false`, and leaves `ledger`, `nodeAcc`, `intBufs`, `outChannels`, `pendingTokens`,
and `unhandledChs` identically unchanged.

<details>
<summary>Formal Lean 4 Proof (main theorem <code>OGMR.engine_cancelRun_exact_trace</code> + 4 attached property theorems)</summary>

```lean
theorem OGMR.engine_cancelRun_exact_trace :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus),
    vr.run.status = OGMR.RunStatus.active →
      have res := OGMR.cancelRunCore cg (OGMR.traceAdapter adp) vr;
      have expectedCloses :=
        OGMR.cancelInCloseEvents vr.run.contextId vr.run.runId vr.run.sourceTag
              vr.run.inChannels ++
            OGMR.cancelOutCloseEvents vr.run.contextId vr.run.runId vr.run.sourceTag
              vr.run.outChannels ++
          OGMR.cancelUnhCloseEvents vr.run.contextId vr.run.runId vr.run.sourceTag
            vr.run.unhandledChs;
      res.run.status = OGMR.RunStatus.cancelled ∧
        OGMR.AllBoundaryClosed res.run ∧
          res.world.snd = vr.world.snd ++ expectedCloses ∧
            (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                ev ∈ expectedCloses →
                  ev.isClose = true ∧
                    ev.isOpen = false ∧
                      ev.isStep = false ∧
                        ev.isMergeLoci = false ∧ ev.isDiagnostic = false) ∧
              res.run.ledger = vr.run.ledger ∧
                res.run.nodeAcc = vr.run.nodeAcc ∧
                  res.run.intBufs = vr.run.intBufs ∧
                    res.run.pendingTokens = vr.run.pendingTokens ∧
                      List.map (fun x => x.q) res.run.outChannels =
                          List.map (fun x => x.q) vr.run.outChannels ∧
                        ∀ (m : Fin nM),
                          OGMR.physicalHeld cg res.run m = OGMR.physicalHeld cg vr.run m
```

```lean
theorem OGMR.engine_immediateClose_and_zeroBwIn_sound :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig),
    (∀ (vr : OGMR.VerifiedRun cg W Locus) (t : OGMR.Token nM nCV Locus)
        (ts : List (OGMR.Token nM nCV Locus)) (htok : vr.run.pendingTokens = t :: ts)
        (conceptId : Fin nC) (params : List Rat) (topoB : OGMR.Bandwidth Rat)
        (tickDt : Rat),
        t.blockedAt t.targetNode = false →
          OGMR.refillOutCh adp vr.world t tickDt vr.run.outChannels = none →
            (have cid := vr.run.nextChannelId;
              have pLoc :=
                OGMR.resolvePoolLocus adp vr.world t.locus none
                  (OGMR.tokenWeightedLoci t);
              have openInfo :=
                { channel := OGMR.mkCh vr.run.contextId vr.run.runId cid,
                  direction := OGMR.ChannelDirection.out, measureId := t.measureId,
                  conceptId := some conceptId, params := params,
                  topologyBandwidth := topoB, locus := pLoc.snd,
                  sourceTag := vr.run.sourceTag };
              (adp.openChannel pLoc.fst openInfo).snd.shouldClose = true) →
              have res := OGMR.vrFeedHeadToOutCh adp vr ⋯ conceptId params topoB tickDt;
              have cid := vr.run.nextChannelId;
              (∃ closedCh,
                  closedCh ∈ res.run.outChannels ∧
                    closedCh.channelId = cid ∧
                      closedCh.closed = true ∧
                        closedCh.q = 0 ∧
                          closedCh.steppedThisTick = true ∧ closedCh.streamKey = none) ∧
                (∀ (se : List Nat),
                    OGMR.pickNextStage2Item cg res.run se ≠
                      some (OGMR.Stage2Choice.outCh cid)) ∧
                  (∀ (dTau : Rat) (fc wz : Bool) (crd : Rat),
                      OGMR.vrSettleOutChAt adp res cid dTau fc wz crd = res) ∧
                    ∀ (m : Fin nM),
                      (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed) ∧
      (∀ (vr : OGMR.VerifiedRun cg W Locus),
          vr.run.inEntriesOpened = false →
            ∀ (c : OGMR.InChState nM nCV Locus),
              c ∈ (OGMR.vrEnsureInEntriesOpened adp vr).run.inChannels →
                c.effB = OGMR.Bandwidth.finite 0 → c.closed = true) ∧
        ∀ (w0 : W) (initLocus : Locus) (sourceTag runId : Nat) (dTau : Rat),
          (∀ (w : W) (info : OGMR.ChannelOpenInfo nM nC Locus),
              info.direction = OGMR.ChannelDirection.inp →
                OGMR.clampBandwidth (adp.openChannel w info).snd.effectiveB =
                  OGMR.Bandwidth.finite 0) →
            have res :=
              OGMR.stepRunCore clex cg adp cfg
                (OGMR.createRunCore cg w0 initLocus sourceTag runId) dTau;
            res.run.status = OGMR.RunStatus.finished ∧
              OGMR.AllBoundaryClosed res.run ∧
                ∀ (m : Fin nM), res.run.ledger m = OGMR.zeroLedger
```

```lean
theorem OGMR.engine_out_openShouldClose_exact_trace_and_rest :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus)
    (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
    (ht : vr.run.pendingTokens = t :: ts) (conceptId : Fin nC) (params : List Rat)
    (topoB : OGMR.Bandwidth Rat) (tickDt : Rat),
    t.blockedAt t.targetNode = false →
      OGMR.refillOutCh (OGMR.traceAdapter adp) vr.world t tickDt vr.run.outChannels =
          none →
        (have pLoc :=
            OGMR.resolvePoolLocus (OGMR.traceAdapter adp) vr.world t.locus none
              (OGMR.tokenWeightedLoci t);
          have openInfo :=
            { channel := OGMR.mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId,
              direction := OGMR.ChannelDirection.out, measureId := t.measureId,
              conceptId := some conceptId, params := params, topologyBandwidth := topoB,
              locus := pLoc.snd, sourceTag := vr.run.sourceTag };
          (adp.openChannel pLoc.fst.fst openInfo).snd.shouldClose = true) →
          have res :=
            OGMR.vrFeedHeadToOutCh (OGMR.traceAdapter adp) vr ⋯ conceptId params topoB
              tickDt;
          have pLoc :=
            OGMR.resolvePoolLocus (OGMR.traceAdapter adp) vr.world t.locus none
              (OGMR.tokenWeightedLoci t);
          have cid := vr.run.nextChannelId;
          have openInfo :=
            { channel := OGMR.mkCh vr.run.contextId vr.run.runId cid,
              direction := OGMR.ChannelDirection.out, measureId := t.measureId,
              conceptId := some conceptId, params := params, topologyBandwidth := topoB,
              locus := pLoc.snd, sourceTag := vr.run.sourceTag };
          have rep := (adp.openChannel pLoc.fst.fst openInfo).snd;
          have loc1 := rep.newLocus.getD pLoc.snd;
          have closeInfo :=
            { channel := OGMR.mkCh vr.run.contextId vr.run.runId cid,
              direction := OGMR.ChannelDirection.out, measureId := t.measureId,
              conceptId := some conceptId, reason := OGMR.CloseReason.byWorld,
              params := params, locus := loc1, sourceTag := vr.run.sourceTag };
          have rem :=
            (OGMR.allocateEdges (OGMR.coreExitEdges cg t.targetNode OGMR.ExitKind.rest)
                t.amount).snd;
          have avail0 := OGMR.clampNonneg (OGMR.fmin t.remDt tickDt);
          have restSpan :=
            if t.isContinuous = true then OGMR.fmin t.effSpan avail0 else 0;
          have fsk :=
            if t.isContinuous = true then t.streamKey else OGMR.StreamKey.outFlow cid;
          (∃ sPre sDiag sRest sUnh,
              res.world.snd =
                  vr.world.snd ++ sPre ++ [OGMR.CallbackEvent.openCh openInfo] ++ sDiag ++
                        [OGMR.CallbackEvent.closeCh closeInfo] ++
                      sRest ++
                    sUnh ∧
                (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                    ev ∈ sPre → ev.isMergeLoci = true) ∧
                  (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                      ev ∈ sDiag → ev.isDiagnostic = true) ∧
                    sRest = [] ∧
                      OGMR.RejectedRestTrace vr.run.unhandledChs (cid + 1)
                        vr.run.contextId vr.run.runId vr.run.sourceTag t.measureId loc1
                        rem avail0 restSpan t.isContinuous
                        (OGMR.UnhandledKey.restSpill (↑t.targetNode) fsk) sUnh
                        res.run.nextChannelId res.run.unhandledChs) ∧
            (∀ (m : Fin nM), (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed) ∧
              (res.run.ledger t.measureId).unhandled =
                  (vr.run.ledger t.measureId).unhandled + rem ∧
                ∃ closedCh,
                  closedCh ∈ res.run.outChannels ∧
                    closedCh.channelId = cid ∧
                      closedCh.closed = true ∧ closedCh.q = 0 ∧ closedCh.streamKey = none
```

```lean
theorem OGMR.engine_dormant_zero_bw_out_and_wake :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus),
    (∀ (r : OGMR.RunState nM nC nCV Locus) (se : List Nat) (cid : Nat),
        (∀ (c : OGMR.OutChState nM nC nCV Locus),
            c ∈ r.outChannels → c.channelId = cid → c.effB = OGMR.Bandwidth.finite 0) →
          ∀ (rk prio : Nat),
            ¬((rk, prio), OGMR.Stage2Choice.outCh cid) ∈ OGMR.stage2Candidates cg r se) ∧
      ∀ (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat),
        (∀ (c : OGMR.OutChState nM nC nCV Locus),
            c ∈ vr.run.outChannels → c.closed = true ∨ c.woken = false) →
          OGMR.vrWakeOutChannels adp vr dt = vr
```

```lean
theorem OGMR.engine_wakeIn_exact_trace_and_clamp :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus),
    have res := OGMR.vrWakeInChannels (OGMR.traceAdapter adp) vr;
    res.run.ledger = vr.run.ledger ∧
      res.run.nodeAcc = vr.run.nodeAcc ∧
        res.run.intBufs = vr.run.intBufs ∧
          res.run.outChannels = vr.run.outChannels ∧
            res.run.pendingTokens = vr.run.pendingTokens ∧
              res.run.unhandledChs = vr.run.unhandledChs ∧
                ∃ suf,
                  res.world.snd = vr.world.snd ++ suf ∧
                    ∀ (ev : OGMR.CallbackEvent nM nC Locus),
                      ev ∈ suf →
                        match ev with
                        | OGMR.CallbackEvent.stepCh info =>
                          info.direction = OGMR.ChannelDirection.inp ∧
                            info.conceptId = none ∧
                              info.dTau = 0 ∧ info.budget = OGMR.Bandwidth.finite 0
                        | OGMR.CallbackEvent.diag d =>
                          d.code = OGMR.DiagnosticCode.suppliedClamped ∧ d.clamped = 0
                        | OGMR.CallbackEvent.closeCh info =>
                          info.direction = OGMR.ChannelDirection.inp ∧
                            info.conceptId = none ∧ info.reason = OGMR.CloseReason.byWorld
                        | x => False
```

</details>

### Unrefusable Terminal Dissipation Sink, Status Guards, and Adversarial Clamping

Continuous unhandled dissipation (such as LIF decay leakage, continuous conversion loss, or
unconnected continuous `MATCH`/`REST` spill) shares a persistent terminal `OUT(NONE)` channel keyed
by stream origin. This includes the unallocated REST of an immediately rejected continuous OUT.
A feed reuses its live channel ID and contributes the incoming active span clipped to the
available window. For an immediately rejected impulse, a positive REST spill instead emits
`openCh`, `stepCh` with the available window, and `closeCh(.depleted)` immediately.
At the end of Stage 2, `vrFlushPersistentUnhandled` steps each distinct open
positive-pending persistent channel **at most once per tick**
(`(flushedUnhandledChannels vr.run).Nodup`), preserves non-negativity across ticks, and drains every
open persistent channel to **exact zero** (`u.pendingAmt = 0`), regardless of the Adapter's `stepChannel` reply.

*Primary Theorem: `OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick`*

**Verified Properties (Lean 4 Theorems)**

- **Unrefusable emitUnhandled Reply Independence** (`OGMR.engine_unhandled_unrefusable_firewall`): Terminal `OUT(NONE)` channels (`conceptId = none`) form an unrefusable dissipation firewall:
regardless of what raw bandwidth, amount, locus update, match reports, or close requests any two
Adapters return during `emitUnhandled`, the Core's channel slot counter and `unhandledChs` state
(IDs, keys, measures, closed flags, and pending amounts) are identically invariant.
- **Exact Discrete 3-Event Unhandled Sink Trace** (`OGMR.engine_emitUnhandled_discrete_exact_trace`): Exact discrete 3-event trace of `emitUnhandled` when `persistKey = none` and `amt > 0`:
emits `[openCh(OUT(NONE), B=∞), stepCh(OUT(NONE), budget=.finite amt), closeCh(OUT(NONE), DEPLETED)]`
in strict order, advancing `nextChannelId` by 1 without polluting persistent `unhandledChs`.
- **Exact Persistent Sink Coalesced Flush Firewall and Trace** (`OGMR.engine_flushPersistentUnhandled_firewall_and_trace`): Complete persistent `OUT(NONE)` flush firewall and exact trace:
1. Regardless of what `StepReply` (negative amount, locus change, `shouldClose = true`, or match
   reports) any two Adapters return, `vrFlushPersistentUnhandled` produces the **identically equal**
   `RunState`;
2. Under `traceAdapter`, `vrFlushPersistentUnhandled` emits **exact 1 `stepChannel`** per open
   persistent `OUT(NONE)` channel with `pendingAmt > 0` (coalesced once per tick), and **zero**
   `openChannel`, `closeChannel`, `mergeLoci`, or `onDiagnostic` callbacks.
- **Exact Unhandled Ledger Accounting on Leak and Drop** (`OGMR.engine_unhandled_entry_ledger_exact`): Both `vrLeakNode` (clamped positive LIF decay leak $d > 0$) and `vrDropHeadUnhandled`
(dropping an unhandled or cycle-cutoff token) increment `(ledger m).unhandled` by the exact
dissipated measure amount.
- **Runtime Status Validation and Terminal-Run Rejection** (`OGMR.engine_status_checks_exact`): Runtime entry points enforce strict status discrimination before mutating any state or invoking
any Adapter callback:

- Passing a negative time increment ($\Delta\tau < 0$) to `stepRunChecked`, or passing `none`, a
  sentinel-zero `slotId = 0`, or a different Run's handle in the same context to `wakeChannelChecked`,
  returns `INVALID_ARGUMENT`.
- A nonzero slot from another context returns `INVALID_STATE`, even if the Run and slot numbers coincide.
- The applicable `REENTRANT_CALL` and `INVALID_ARGUMENT` checks take precedence. With valid
  arguments and no reentrancy, `stepRunChecked`, `cancelRunChecked`, and `wakeChannelChecked`
  return `INVALID_STATE` without side effects on a `FINISHED` or `CANCELLED` Run.
- For a matching context, Run and nonzero slot, `wakeChannelChecked` on an `ACTIVE` Run
  succeeds exactly when `isOpenWakeTarget` holds. Otherwise it returns `INVALID_STATE`.
- **Active Support of Conversion Losses** (`OGMR.engine_conversion_terminal_trace`): Each conversion hop reports its own loss. For continuous input the persistent
sink records the smaller of active support and the available window. Its flush
reports that duration, extended only by a longer pending feed on the same sink.
- **Active Support of Router Deficits and Dust** (`OGMR.engine_router_terminal_trace`): A router sends its deficit, or the entire head at the dust cutoff, to the
same stream key. Continuous feeds contribute only their clipped active span
to the maximum pending duration reported at flush.
- **Blocked OUT Feed and Terminal Channel Reuse** (`OGMR.engine_blocked_feed_trace`): A blocked OUT feed consumes the head without a concept callback. A positive
continuous return opens or reuses its REST sink and contributes the clipped
active span. A positive impulse emits the immediate terminal open, step and
close with the clamped available window.
- **Blocked OUT Dispatch Before Dust Cutoff** (`OGMR.engine_blocked_pending_trace`): After promotion and coalescing, dispatch of a blocked OUT head has the same
terminal trace as direct feeding, including priority over dust cutoff. It
removes the head without opening or stepping a concept channel.
- **Closed and Terminal-Sink Channel Wake Exclusion** (`OGMR.isOpenWakeTarget_false_of_closed_or_unhandled`): Under `ChannelIdInv`, any closed `IN` channel, any closed `OUT(concept)` channel, and **any**
terminal `OUT(NONE)` channel (whether open or closed) satisfies `isOpenWakeTarget r cid = false`,
guaranteeing strict rejection by `Channel.Wake`.
- **Proportional Match-Gain Normalization and Pairwise Ratio Preservation** (`OGMR.engine_normalizeMatches_ratio_exact`): `normalizeMatches` preserves list length, leaves non-negative gains untouched whenever their
sum is $\le 1$, and preserves exact pairwise ratios ($g_i' \cdot g_j = g_j' \cdot g_i$) across all
pairs of non-negative entries even when proportional rescaling triggers ($\sum g > 1$).
- **Stage-1 IN Supply Bandwidth-Cap Clamping** (`OGMR.engine_stepInChannel_supply_cap_clamped`): Under any arbitrary or adversarial Adapter, stepping **any** multi-channel Run whose open `IN`
channels for measure $m$ carry finite non-negative bandwidths increments `(ledger m).inflow` by an
amount strictly clamped inside $[0,\; \sum_{c \in \text{open}_m} b_c \cdot \max(0, \Delta\tau)]$.
- **Exact BANDWIDTH_CLAMPED Diagnostic Condition on OUT Open** (`OGMR.engine_diag_bandwidthClamped_on_outOpen`): Universal exact firing characterization for `BANDWIDTH_CLAMPED` on `OUT(concept)` open:
emits `{ code := .bandwidthClamped, channel := some chHandle, reported := b, clamped := 0 }`
if and only if `openChannel` returns `.finite b` with `b < 0`.
- **Exact SUPPLIED_CLAMPED Diagnostic Condition on IN Step** (`OGMR.engine_diag_suppliedClamped_on_inStep`): Universal exact firing characterization for `SUPPLIED_CLAMPED` on Stage-1 `vrStepInChannels`:
for a single open `IN` channel, `SUPPLIED_CLAMPED` fires iff `effB = .infinite ∧ rep.amount < 0`
or `effB = .finite b ∧ b * dt > 0 ∧ (rep.amount < 0 ∨ rep.amount > b * dt)`.
- **Exact SUPPLIED_CLAMPED Diagnostic Condition on IN Wake** (`OGMR.engine_diag_suppliedClamped_on_inWake`): Universal exact firing characterization for `SUPPLIED_CLAMPED` on `IN` wake (`budget = 0`):
when a single open woken `IN` channel is woken at Stage 0, `SUPPLIED_CLAMPED` fires iff `rep.amount ≠ 0`.
- **Exact ACTIVATION_LIMIT_HIT Diagnostic Condition** (`OGMR.engine_diag_activationLimitHit_iff`): Universal exact firing characterization for `ACTIVATION_LIMIT_HIT` (`vrEmitMaxActDiag`):
emits `{ code := .activationLimitHit, channel := none, reported := lim, clamped := lim }`
if and only if `fuelFinal = 0` AND unfinished wave work remains (`hitLimit = true`).
- **Exact CONSUMED_CLAMPED and MATCH_GAIN_CLAMPED Diagnostic Conditions** (`OGMR.engine_diag_outStep_consumed_and_matchGain_exact`): Universal exact firing characterization for `CONSUMED_CLAMPED` and `MATCH_GAIN_CLAMPED`
directly over `vrCallOutStep` (for any active `OUT(concept)` step with `isWakeAtZero = true ∨ dq > 0`).

<details>
<summary>Formal Lean 4 Proof (main theorem <code>OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick</code> + 17 attached property theorems)</summary>

```lean
theorem OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg W Locus),
    (OGMR.MetaTheorems.flushedUnhandledChannels vr.run).Nodup ∧
      (∀ (w0 : W) (initLocus : Locus) (tag runId : Nat),
          OGMR.UnhandledNonneg (OGMR.createRunCore cg w0 initLocus tag runId).run) ∧
        (OGMR.UnhandledNonneg (OGMR.vrFlushPersistentUnhandled adp vr).run ∧
            ∀ (u : OGMR.UnhandledChState nM Locus),
              u ∈ (OGMR.vrFlushPersistentUnhandled adp vr).run.unhandledChs →
                (!u.closed) = true → u.pendingAmt = 0) ∧
          ∀ (clex : OGMR.CompiledLexicon nM nC) (cfg : OGMR.RunConfig) (dTau : Rat),
            OGMR.UnhandledNonneg (OGMR.stepRunCore clex cg adp cfg vr dTau).run
```

```lean
theorem OGMR.engine_unhandled_unrefusable_firewall :
  ∀ {nM nC : Nat} {W1 W2 Locus : Type} (adp1 : OGMR.Adapter nM nC W1 Locus) (w1 : W1)
    (adp2 : OGMR.Adapter nM nC W2 Locus) (w2 : W2) (nextId : Nat)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat)
    (locus : Locus) (persistKey : Option OGMR.UnhandledKey)
    (srcTag ctxId : optParam Nat 0) (runId : optParam Nat 1),
    have r1 :=
      OGMR.emitUnhandled adp1 w1 nextId chs m dTau amt locus persistKey srcTag ctxId
        runId;
    have r2 :=
      OGMR.emitUnhandled adp2 w2 nextId chs m dTau amt locus persistKey srcTag ctxId
        runId;
    r1.snd.fst = r2.snd.fst ∧
      List.map
          (fun u =>
            (u.channelId, u.key, u.measureId, u.fedThisTick, u.closed, u.pendingAmt,
              u.pendingDt))
          r1.snd.snd =
        List.map
          (fun u =>
            (u.channelId, u.key, u.measureId, u.fedThisTick, u.closed, u.pendingAmt,
              u.pendingDt))
          r2.snd.snd
```

```lean
theorem OGMR.engine_emitUnhandled_discrete_exact_trace :
  ∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (tr : List (OGMR.CallbackEvent nM nC Locus)) (nextId : Nat)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat),
    0 < amt →
      ∀ (locus : Locus) (srcTag ctxId runId : Nat),
        have ch := OGMR.mkCh ctxId runId nextId;
        have eu :=
          OGMR.emitUnhandled (OGMR.traceAdapter adp) (w, tr) nextId chs m dTau amt locus
            none srcTag ctxId runId;
        eu.fst.snd =
            tr ++
              [OGMR.CallbackEvent.openCh
                  { channel := ch, direction := OGMR.ChannelDirection.out, measureId := m,
                    conceptId := none, params := [],
                    topologyBandwidth := OGMR.Bandwidth.infinite, locus := locus,
                    sourceTag := srcTag },
                OGMR.CallbackEvent.stepCh
                  { channel := ch, direction := OGMR.ChannelDirection.out, measureId := m,
                    conceptId := none, dTau := dTau, budget := OGMR.Bandwidth.finite amt,
                    locus := locus, sourceTag := srcTag },
                OGMR.CallbackEvent.closeCh
                  { channel := ch, direction := OGMR.ChannelDirection.out, measureId := m,
                    conceptId := none, reason := OGMR.CloseReason.depleted,
                    locus := locus, sourceTag := srcTag }] ∧
          eu.snd.fst = nextId + 1 ∧ eu.snd.snd = chs
```

```lean
theorem OGMR.engine_flushPersistentUnhandled_firewall_and_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W1 W2 Locus : Type}
    (adp1 : OGMR.Adapter nM nC W1 Locus) (vr1 : OGMR.VerifiedRun cg W1 Locus)
    (adp2 : OGMR.Adapter nM nC W2 Locus) (vr2 : OGMR.VerifiedRun cg W2 Locus),
    vr1.run = vr2.run →
      ∀ (adpT : OGMR.Adapter nM nC W1 Locus)
        (vrT : OGMR.VerifiedRun cg (W1 × List (OGMR.CallbackEvent nM nC Locus)) Locus),
        (OGMR.vrFlushPersistentUnhandled adp1 vr1).run =
            (OGMR.vrFlushPersistentUnhandled adp2 vr2).run ∧
          (OGMR.vrFlushPersistentUnhandled (OGMR.traceAdapter adpT) vrT).world.snd =
              vrT.world.snd ++
                OGMR.flushUnhandledStepEvents vrT.run.contextId vrT.run.runId
                  vrT.run.sourceTag vrT.run.unhandledChs ∧
            ∀ (ev : OGMR.CallbackEvent nM nC Locus),
              ev ∈
                  OGMR.flushUnhandledStepEvents vrT.run.contextId vrT.run.runId
                    vrT.run.sourceTag vrT.run.unhandledChs →
                ev.isStep = true ∧
                  ev.isOpen = false ∧ ev.isClose = false ∧ ev.isConceptStep = false
```

```lean
theorem OGMR.engine_unhandled_entry_ledger_exact :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    (∀ (v : Fin nCV) (delta dTau : Rat) (isCont : Bool),
        have d := OGMR.fclamp delta 0 (vr.run.nodeAcc v);
        0 < d →
          ((OGMR.vrLeakNode adp vr v delta dTau isCont).run.ledger
                (cg.nodes v).measure).unhandled =
            (vr.run.ledger (cg.nodes v).measure).unhandled + d) ∧
      ∀ (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
        (ht : vr.run.pendingTokens = t :: ts) (dTau : Rat)
        (pKey : Option OGMR.UnhandledKey),
        ((OGMR.vrDropHeadUnhandled adp vr t ts ht dTau pKey).run.ledger
              t.measureId).unhandled =
          (vr.run.ledger t.measureId).unhandled + t.amount
```

```lean
theorem OGMR.engine_status_checks_exact :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus),
    (∀ (dTau : Rat),
        dTau < 0 →
          OGMR.stepRunChecked clex cg adp cfg vr dTau =
            Except.error OGMR.ApiStatus.invalidArgument) ∧
      (vr.run.status = OGMR.RunStatus.active →
          ∀ (dTau : Rat),
            0 ≤ dTau →
              OGMR.stepRunChecked clex cg adp cfg vr dTau =
                Except.ok (OGMR.stepRunCore clex cg adp cfg vr dTau)) ∧
        (vr.run.status = OGMR.RunStatus.active →
            OGMR.cancelRunChecked cg adp vr = Except.ok (OGMR.cancelRunCore cg adp vr)) ∧
          (vr.run.status ≠ OGMR.RunStatus.active →
              (∀ (dTau : Rat),
                  0 ≤ dTau →
                    OGMR.stepRunChecked clex cg adp cfg vr dTau =
                      Except.error OGMR.ApiStatus.invalidState) ∧
                OGMR.cancelRunChecked cg adp vr =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  ∀ (ch : OGMR.ChannelHandle),
                    ch.slotId ≠ 0 →
                      ch.runId = vr.run.runId →
                        OGMR.wakeChannelChecked vr (some ch) =
                          Except.error OGMR.ApiStatus.invalidState) ∧
            OGMR.wakeChannelChecked vr none =
                Except.error OGMR.ApiStatus.invalidArgument ∧
              (∀ (ch : OGMR.ChannelHandle),
                  ch.slotId = 0 ∨
                      ch.contextId = vr.run.contextId ∧ ch.runId ≠ vr.run.runId →
                    OGMR.wakeChannelChecked vr (some ch) =
                      Except.error OGMR.ApiStatus.invalidArgument) ∧
                (vr.run.status = OGMR.RunStatus.active →
                  ∀ (ch : OGMR.ChannelHandle),
                    ch.slotId ≠ 0 →
                      ch.contextId = vr.run.contextId →
                        ch.runId = vr.run.runId →
                          OGMR.wakeChannelChecked vr (some ch) =
                            if OGMR.isOpenWakeTarget vr.run ch.slotId = true then
                              Except.ok (OGMR.wakeChannelCore vr ch)
                            else Except.error OGMR.ApiStatus.invalidState)
```

```lean
theorem OGMR.engine_conversion_terminal_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L)
    (t : OGMR.Token nM nCV L) (ts : List (OGMR.Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (e : OGMR.ConvEdge nM Rat)
    (hm : t.measureId = e.u) (avail : Rat),
    OGMR.TokenTerminalTrace adp vr
      (OGMR.vrConvertHeadHop (OGMR.traceAdapter adp) vr e avail ⋯) t avail
      (OGMR.fclamp e.loss 0 1 * t.amount)
      (OGMR.UnhandledKey.convLoss (↑t.targetNode) (↑e.u) (↑e.v) t.streamKey)
```

```lean
theorem OGMR.engine_router_terminal_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L)
    (t : OGMR.Token nM nCV L) (ts : List (OGMR.Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (avail eps : Rat),
    have dust :=
      decide (t.zeroHops ≥ nCV) && decide (eps > 0) &&
        decide (t.amount < eps * t.refScale);
    have spill :=
      if dust = true then t.amount
      else (OGMR.allocateEdges (OGMR.coreOutEdges cg t.targetNode) t.amount).snd;
    OGMR.TokenTerminalTrace adp vr
      (OGMR.vrRouteHeadInternal (OGMR.traceAdapter adp) vr avail eps ⋯) t avail spill
      (OGMR.UnhandledKey.routerSpill (↑t.targetNode) t.streamKey)
```

```lean
theorem OGMR.engine_blocked_feed_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (adp : OGMR.Adapter nM nC W L)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L)
    (t : OGMR.Token nM nCV L) (ts : List (OGMR.Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (cid : Fin nC) (ps : List Rat)
    (bw : OGMR.Bandwidth Rat) (tick : Rat),
    t.blockedAt t.targetNode = true →
      have res := OGMR.vrFeedHeadToOutCh (OGMR.traceAdapter adp) vr ⋯ cid ps bw tick;
      res = OGMR.vrDropBlockedOutHead (OGMR.traceAdapter adp) vr t ts ht tick ∧
        res.run.outChannels = vr.run.outChannels ∧
          res.run.pendingTokens = ts ∧
            OGMR.TokenTerminalTrace adp vr res t (OGMR.fmin t.remDt tick) t.amount
              (OGMR.UnhandledKey.restSpill (↑t.targetNode) t.streamKey)
```

```lean
theorem OGMR.engine_blocked_pending_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (clex : OGMR.CompiledLexicon nM nC) (adp : OGMR.Adapter nM nC W L)
    (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L) (tick : Rat)
    (fuel : Nat) (defer : Option (List Nat)) (t : OGMR.Token nM nCV L)
    (ts : List (OGMR.Token nM nCV L))
    (ht : (OGMR.vrPromoteCascadeReady cg cfg defer tick vr).run.pendingTokens = t :: ts)
    (cid : Fin nC) (ps : List Rat) (bw : OGMR.Bandwidth Rat),
    cg.nodes t.targetNode = OGMR.CoreNode.worldOut t.measureId cid ps bw →
      (OGMR.coalesceHeadTokens cg t ts).fst.blockedAt t.targetNode = true →
        let vp := OGMR.vrPromoteCascadeReady cg cfg defer tick vr;
        have vc := OGMR.vrCoalesceWithHead cg vp t ts ht;
        have x := (OGMR.coalesceHeadTokens cg t ts).fst;
        have xs := (OGMR.coalesceHeadTokens cg t ts).snd;
        ∃ res,
          OGMR.vrResolvePendingStep clex (OGMR.traceAdapter adp) cfg vr tick fuel defer =
              Sum.inr (res, fuel) ∧
            res.run.outChannels = vc.run.outChannels ∧
              res.run.pendingTokens = xs ∧
                OGMR.TokenTerminalTrace adp vc res x (OGMR.fmin x.remDt tick) x.amount
                  (OGMR.UnhandledKey.restSpill (↑t.targetNode) x.streamKey)
```

```lean
theorem OGMR.isOpenWakeTarget_false_of_closed_or_unhandled :
  ∀ {nM nC nCV : Nat} {Locus : Type} (r : OGMR.RunState nM nC nCV Locus),
    OGMR.ChannelIdInv r →
      (∀ (c : OGMR.InChState nM nCV Locus),
          c ∈ r.inChannels →
            c.closed = true → OGMR.isOpenWakeTarget r c.channelId = false) ∧
        (∀ (c : OGMR.OutChState nM nC nCV Locus),
            c ∈ r.outChannels →
              c.closed = true → OGMR.isOpenWakeTarget r c.channelId = false) ∧
          ∀ (u : OGMR.UnhandledChState nM Locus),
            u ∈ r.unhandledChs → OGMR.isOpenWakeTarget r u.channelId = false
```

```lean
theorem OGMR.engine_normalizeMatches_ratio_exact :
  ∀ {Locus : Type} (ms : List (OGMR.MatchReport Locus)),
    (OGMR.normalizeMatches ms).length = ms.length ∧
      (OGMR.sumList (List.map (fun r => OGMR.clampNonneg r.gain) ms) ≤ 1 →
          ∀ (i : Nat) (hi : i < ms.length),
            (OGMR.normalizeMatches ms)[i].gain = OGMR.clampNonneg ms[i].gain) ∧
        ∀ (i j : Nat) (hi : i < ms.length) (hj : j < ms.length),
          0 ≤ ms[i].gain →
            0 ≤ ms[j].gain →
              (OGMR.normalizeMatches ms)[i].gain * ms[j].gain =
                (OGMR.normalizeMatches ms)[j].gain * ms[i].gain
```

```lean
theorem OGMR.engine_stepInChannel_supply_cap_clamped :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus) (m : Fin nM)
    (dTau : Rat),
    (∀ (c : OGMR.InChState nM nCV Locus),
        c ∈ vr.run.inChannels →
          c.closed = false →
            c.measureId = m → ∃ b, c.effB = OGMR.Bandwidth.finite b ∧ 0 ≤ b) →
      have res := OGMR.vrStepInChannels adp vr dTau;
      have delta := (res.run.ledger m).inflow - (vr.run.ledger m).inflow;
      0 ≤ delta ∧ delta ≤ OGMR.openFiniteInCapSum vr.run.inChannels m dTau
```

```lean
theorem OGMR.engine_diag_bandwidthClamped_on_outOpen :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus)
    (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus)),
    vr.world = (w, []) →
      ∀ (conceptId : Fin nC) (params : List Rat) (topoB : OGMR.Bandwidth Rat)
        (tickDt : Rat),
        OGMR.refillOutCh (OGMR.diagRecorderAdapter adp) vr.world t tickDt
              vr.run.outChannels =
            none →
          (have pLoc :=
              OGMR.resolvePoolLocus adp w t.locus none (OGMR.tokenWeightedLoci t);
            have openInfo :=
              { channel := OGMR.mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId,
                direction := OGMR.ChannelDirection.out, measureId := t.measureId,
                conceptId := some conceptId, params := params, topologyBandwidth := topoB,
                locus := pLoc.snd, sourceTag := vr.run.sourceTag };
            (adp.openChannel pLoc.fst openInfo).snd.shouldClose = false) →
            have pLoc :=
              OGMR.resolvePoolLocus adp w t.locus none (OGMR.tokenWeightedLoci t);
            have chHandle := OGMR.mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId;
            have openInfo :=
              { channel := chHandle, direction := OGMR.ChannelDirection.out,
                measureId := t.measureId, conceptId := some conceptId, params := params,
                topologyBandwidth := topoB, locus := pLoc.snd,
                sourceTag := vr.run.sourceTag };
            have rep := (adp.openChannel pLoc.fst openInfo).snd;
            have diags :=
              (OGMR.vrFeedHeadToOutChWorldRun (OGMR.diagRecorderAdapter adp) vr t ts
                    conceptId params topoB tickDt).fst.snd;
            diags =
              match rep.effectiveB with
              | OGMR.Bandwidth.finite b =>
                if b < 0 then
                  [{ code := OGMR.DiagnosticCode.bandwidthClamped,
                      channel := some chHandle, reported := b }]
                else []
              | OGMR.Bandwidth.infinite => []
```

```lean
theorem OGMR.engine_diag_suppliedClamped_on_inStep :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus)
    (ch : OGMR.InChState nM nCV Locus) (dTau : Rat),
    vr.world = (w, []) →
      vr.run.inChannels = [ch] →
        ch.closed = false →
          have chHandle := OGMR.mkCh vr.run.contextId vr.run.runId ch.channelId;
          have dt := OGMR.clampNonneg dTau;
          (OGMR.vrStepInChannels (OGMR.diagRecorderAdapter adp) vr dTau).world.snd =
            match ch.effB with
            | OGMR.Bandwidth.infinite =>
              have rep :=
                (adp.stepChannel w
                    { channel := chHandle, direction := OGMR.ChannelDirection.inp,
                      measureId := ch.measureId, conceptId := none, dTau := dt,
                      budget := OGMR.Bandwidth.infinite, locus := ch.locus,
                      sourceTag := vr.run.sourceTag }).snd;
              if rep.amount < 0 then
                [{ code := OGMR.DiagnosticCode.suppliedClamped, channel := some chHandle,
                    reported := rep.amount }]
              else []
            | OGMR.Bandwidth.finite b =>
              have cap := b * dt;
              if cap > 0 then
                have rep :=
                  (adp.stepChannel w
                      { channel := chHandle, direction := OGMR.ChannelDirection.inp,
                        measureId := ch.measureId, conceptId := none, dTau := dt,
                        budget := OGMR.Bandwidth.finite cap, locus := ch.locus,
                        sourceTag := vr.run.sourceTag }).snd;
                if rep.amount < 0 ∨ rep.amount > cap then
                  [{ code := OGMR.DiagnosticCode.suppliedClamped,
                      channel := some chHandle, reported := rep.amount,
                      clamped := OGMR.fclamp rep.amount 0 cap }]
                else []
              else []
```

```lean
theorem OGMR.engine_diag_suppliedClamped_on_inWake :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus)
    (ch : OGMR.InChState nM nCV Locus),
    vr.world = (w, []) →
      vr.run.inChannels = [ch] →
        ch.closed = false →
          ch.woken = true →
            have chHandle := OGMR.mkCh vr.run.contextId vr.run.runId ch.channelId;
            have rep :=
              (adp.stepChannel w
                  { channel := chHandle, direction := OGMR.ChannelDirection.inp,
                    measureId := ch.measureId, conceptId := none, dTau := 0,
                    budget := OGMR.Bandwidth.finite 0, locus := ch.locus,
                    sourceTag := vr.run.sourceTag }).snd;
            (OGMR.vrWakeInChannels (OGMR.diagRecorderAdapter adp) vr).world.snd =
              if rep.amount ≠ 0 then
                [{ code := OGMR.DiagnosticCode.suppliedClamped, channel := some chHandle,
                    reported := rep.amount }]
              else []
```

```lean
theorem OGMR.engine_diag_activationLimitHit_iff :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (se : List Nat) (ff : Nat)
    (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus),
    have res := OGMR.vrEmitMaxActDiag (OGMR.diagRecorderAdapter adp) cfg se ff vr;
    have lim := ↑cfg.maxActivationsPerStep;
    have hit := ff = 0 ∧ OGMR.hasUnfinishedWork cg vr.run se = true;
    (res.snd = true ↔ hit) ∧
      (res.fst.world.snd =
            vr.world.snd ++
              [{ code := OGMR.DiagnosticCode.activationLimitHit, reported := lim,
                  clamped := lim }] ↔
          hit) ∧
        (res.snd = false → res.fst.world.snd = vr.world.snd)
```

```lean
theorem OGMR.engine_diag_outStep_consumed_and_matchGain_exact :
  ∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (isWakeAtZero : Bool) (ctxId runId cid : Nat) (m0 : Fin nM) (cId : Fin nC)
    (params : List Rat) (dtActual dq budget : Rat) (loc : Locus) (srcTag : Nat),
    isWakeAtZero = true ∨ dq > 0 →
      have chHandle := OGMR.mkCh ctxId runId cid;
      have stepInfo :=
        { channel := chHandle, direction := OGMR.ChannelDirection.out, measureId := m0,
          conceptId := some cId, params := params, dTau := dtActual,
          budget := OGMR.Bandwidth.finite budget, locus := loc, sourceTag := srcTag };
      have rep := (adp.stepChannel w stepInfo).snd;
      have matchHasNeg := rep.matchList.any fun r => decide (r.gain < 0);
      have matchPosSum :=
        OGMR.sumList (List.map (fun r => OGMR.clampNonneg r.gain) rep.matchList);
      have dCons :=
        if (decide (rep.amount < 0) || decide (rep.amount > budget)) = true then
          [{ code := OGMR.DiagnosticCode.consumedClamped, channel := some chHandle,
              reported := rep.amount, clamped := OGMR.fclamp rep.amount 0 budget }]
        else [];
      have dMatch :=
        if (matchHasNeg || decide (matchPosSum > 1)) = true then
          [{ code := OGMR.DiagnosticCode.matchGainClamped, channel := some chHandle,
              reported := matchPosSum, clamped := OGMR.fclamp matchPosSum 0 1 }]
        else [];
      (OGMR.vrCallOutStep (OGMR.diagRecorderAdapter adp) (w, []) isWakeAtZero ctxId runId
              cid m0 cId params dtActual dq budget loc srcTag).fst.snd =
        dCons ++ dMatch
```

</details>

---

## 5. Non-Normative Illustrative World-Modeling Walkthroughs

Seven machine-checked end-to-end walkthroughs illustrate idiomatic world modeling in OGMR — from multi-measure conversion and ballistic carriers to dormant escrow, reversible shields, and coincidence gates.

> **Non-Normative Illustrative Examples**: The seven scenarios in this section are strictly pedagogical walkthroughs and NEVER serve as sole backing for any normative requirement. Each concrete scenario outcome in Section 5.1 is proved directly by the corresponding `Examples.lean` theorems below, while the rightmost column cross-references related universal Tier 0–1 theorems from Sections 1–4 (audited by `SpecGen` for module provenance, tier cap, and axiom purity).

### 5.1 Illustrative Walkthroughs and Related Universal Theorems

| Walkthrough | Graph & Channel Mechanism | Scenario Outcome (Proved in `Examples.lean`) | Related Universal Theorems Illustrated |
|---|---|---|---|
| **Conversion Diamond & Throttled Sensor** | Canonical APSP `fire → mana → ice`, persistent `StreamKey`, finite $B < I$ | `B = +∞` equals `B = 10⁶`; substep invariance across $1\times 1, 2\times 0.5, 4\times 0.25$ and $\Delta\tau = 0$. | `compileApsp_canonical_optimal_and_invariant`, `theorem1_capacity_continuity_and_lipschitz`, `engine_dt_zero_preserves_channels` |
| **Ballistic Carrier, Pierce & Detonation** | Finite-bandwidth flight channel (`FLOW` aura, `MATCH` pierce, `REST` detonation / self-loop) | Exact $100$-unit conservation across bare flight, multi-target pierce, max-range, and partial threshold detonation. | `theorem1_conservation`, `engine_out_early_depletion_exact_time`, `engine_streamKey_reuse_and_matchSlot_isolation` |
| **Dormant Escrow & Payload-Free Wake** | Shared LIF pool ($\Theta = 100$) → dormant $B_{\text{eff}} = 0$ action woken by 1-bit `Wake` | Zero idle polling ticks; exact settlement (`100`), proportional refund `(60, 40)`, and underfunded dead-state flush (`60`). | `engine_dormant_zero_bw_out_and_wake`, `engine_stage3_keepAlive_and_flush`, `engine_wakeIn_exact_trace_and_clamp` |
| **Charge-and-Beam LIF Laser** | `.lif` ($\Theta = 30, \gamma = 0.1$) → `IntBuf(B = 10)` → `OUT` (`FIXED` vs `EXACT_SUBSTEP`) | Derived `topologyBandwidth = 10`; keep-alive after `IN` close; single persistent laser channel (`opens = 1`). | `lowerGraph_topoBandwidth_and_clamped_params`, `bisectLifCrossing_bounds_and_zero_leak_exact`, `engine_stage3_keepAlive_and_flush` |
| **Contractive Feedback Echo Loop** | Router splitter `N_A` ($w = 1/2$ to `N_Pulse`, $w = 1/2, B = 20$ to LIF `N_B` ($\Theta = 10, \gamma = 0$) feeding back to `N_A`) | Deterministic echo train `[50, 5, 5, ..., 5]` (`absorbed = 95`), automatic Stage-3 dead-state flush (`unhandled = 5`, `held = 0`). | `validateGraph_zeroLatencyCycles_contractive`, `engine_stepOneIntBuf_exact_law`, `engine_stepRunCore_finished_exact_conservation` |
| **Reversible Upkeep Shield & Rollback** | Continuous upkeep (`10/s`) + `REST` recoil on shatter vs `Cancel` rollback | Natural `DEPLETED` (`recoil = 0`), `Wake` shatter (`recoil = 30`), and `Cancel` rollback (`status = cancelled`, `shieldActive = false`, `upkeep = 20`, `recoil = 0`, `reason = cancelled`). | `engine_cancelRun_exact_trace`, `engine_out_openShouldClose_exact_trace_and_rest` |
| **Dual-Stream Coincidence Gate** | Two sources (`spirit` + `lifespan`) → shared leaky LIF ($\Theta = 90, \gamma = 0.5$) | Discrete recurrence bound prevents single-source spam (`0`, matching continuous $I/\gamma < \Theta$ intuition); staggered window $\Delta t = 0.5$ fires (`90`), $\Delta t = 5$ leaks (`0`). | `continuous_lif_properties`, `bridge_pade03_local_error_and_damping`, `engine_lif_trickle_protection_exact` |

### Scenario 1: Multi-Measure Conversion Diamond and Throttled Sensor

**Topology & Mechanics**: A three-measure magic lexicon (`mana`, `fire`, `ice`) with indirect
conversion `fire → mana → ice` (via APSP) feeds a `mana` entry into a world sensor node: the
sensor's `MATCH` exit drives `shock`, the sensor's `REST` exit drives `heat`, and `heat`'s
downstream `REST` exit drives `nova`.

**Illustrative Outcomes**:
- Discrete execution at $B = +\infty$ produces **identically equal** world effects (`shock = 56`,
  `heat = 14`, `nova = 3`, `unhandled = (21/2 mana, 3 fire, 1 ice)`) and `held = 0` as large
  finite bandwidth $B = 10^6$ (representative theorem below);
- Companion theorem `Ex1.ex1_continuous_2a1_verified`: continuous execution ($B_{\text{in}} = 10$)
  maintains single persistent channels across ticks without close/reopen churn;
- Companion theorems `Ex1.ex1_throttled_sensor_p1_substep_invariant` and
  `Ex1.ex1_dt_zero_preserves_continuous_channels`: throttled continuous execution
  ($B_{\text{sensor}} = 4 < I = 10$) yields identical world state and `held = 6` across
  $1\times 1.0$, $2\times 0.5$, $4\times 0.25$, and interleaved $\Delta\tau = 0$ schedules.

<details>
<summary>Illustrative Lean 4 Proof (theorem <code>OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact</code>)</summary>

```lean
theorem OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact :
  have resInf := OGMR.Examples.Ex1.runDiscrete OGMR.Bandwidth.infinite;
  have resBig := OGMR.Examples.Ex1.runDiscrete (OGMR.Bandwidth.finite 1000000);
  resInf.world = resBig.world ∧
    resInf.run.status = OGMR.RunStatus.finished ∧
      resBig.run.status = OGMR.RunStatus.finished ∧
        resInf.world.shockDmg = 56 ∧
          resInf.world.heatDmg = 14 ∧
            resInf.world.novaDmg = 3 ∧
              resInf.world.unhandledMana = 21 / 2 ∧
                resInf.world.unhandledFire = 3 ∧
                  resInf.world.unhandledIce = 1 ∧
                    (resInf.run.ledger OGMR.Examples.Ex1.mMana).inflow = 100 ∧
                      (resInf.run.ledger OGMR.Examples.Ex1.mMana).convIn = 5 ∧
                        (resInf.run.ledger OGMR.Examples.Ex1.mFire).convIn = 24 ∧
                          (resInf.run.ledger OGMR.Examples.Ex1.mIce).convIn = 60 ∧
                            resInf.held OGMR.Examples.Ex1.mMana = 0 ∧
                              resInf.held OGMR.Examples.Ex1.mFire = 0 ∧
                                resInf.held OGMR.Examples.Ex1.mIce = 0
```

</details>

### Scenario 2: Ballistic Projectile Carrier, Multi-Target Pierce, and Detonation

**Topology & Mechanics**: A ballistic fireball projectile is modeled by a finite-bandwidth
flight channel (`propel`) whose `FLOW` exit powers a continuous healing aura, `MATCH` exit routes
impact energy to pierced enemies, and `REST` exit triggers residual detonation or self-loop continuation.

**Illustrative Outcomes**:
- **Multi-target pierce** (representative theorem below, plus companion `Ex2.ex2c_selfloop_piercing_verified`
  for the 1-node self-loop): sustains `heal = 8`, `propel = 12`, deals `36` to Enemy 1 and `44` to
  Enemy 2 (`8 + 12 + 36 + 44 = 100`);
- **Bare projectile** (companion `Ex2.ex2a_bare_fireball_verified`): consumes `9` for propulsion,
  emits `4` sparks via persistent `OUT(NONE)`, and releases `87` on wall impact (`9 + 4 + 87 = 100`, `status = FINISHED`);
- **Max-range & partial threshold detonation** (companions `Ex2.ex2b_maxrange_verified`,
  `Ex2.ex2b_partial_threshold_verified`): respects the sealed-buffer law while in flight and
  releases the full unspent pool cleanly upon channel close.

<details>
<summary>Illustrative Lean 4 Proof (theorem <code>OGMR.Examples.Ex2.ex2b_piercing_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex2.ex2b_piercing_verified :
  have res := OGMR.Examples.Ex2.run2B_pierce;
  res.run.status = OGMR.RunStatus.finished ∧
    res.world.ballClosed = 2 ∧
      res.world.healTotal = 8 ∧
        res.world.propConsumed = 12 ∧
          res.world.enemy1Dmg = 36 ∧
            res.world.enemy2Dmg = 44 ∧
              res.world.healTotal + res.world.propConsumed + res.world.enemy1Dmg +
                  res.world.enemy2Dmg =
                100
```

</details>

### Scenario 3: Dormant Escrow ($B_{\text{eff}} = 0$) and Payload-Free Channel Wake

**Topology & Mechanics**: Two independent depositor `IN` entries merge into a shared thresholded
escrow pool ($\Theta = 100$) feeding an `escrow` action node with effective bandwidth $B_{\text{eff}} = 0$
(dormant hold). Because $B_{\text{eff}} = 0$, the channel executes **zero** `stepChannel` ticks while
waiting and wakes strictly via a payload-free `Wake` signal.

**Illustrative Outcomes**:
- Merged loci carry both depositors' weights in a single `mergeLoci` call (`mergeCalls = 1`, `escrowStepCalls = 0` while waiting);
- **Deal settled**: waking and matching transfers all `100` to Recipient C (`status = FINISHED`);
- **Cancelled deal**: waking and closing returns `(60, 40)` proportionally to Depositors A and B;
- **Underfunded failure**: closing entries below $\Theta$ flushes the unreachable `60` dead-state balance back to Depositor A.

<details>
<summary>Illustrative Lean 4 Proof (theorem <code>OGMR.Examples.Ex3.ex3_all_three_scenarios_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex3.ex3_all_three_scenarios_verified :
  OGMR.Examples.Ex3.runFunded.world.mergeCalls = 1 ∧
    OGMR.Examples.Ex3.runFunded.world.escrowStepCalls = 0 ∧
      OGMR.Examples.Ex3.runDeal.run.status = OGMR.RunStatus.finished ∧
        OGMR.Examples.Ex3.runDeal.world.paidC = 100 ∧
          OGMR.Examples.Ex3.runDeal.world.refundA = 0 ∧
            OGMR.Examples.Ex3.runDeal.world.refundB = 0 ∧
              OGMR.Examples.Ex3.runCancel.run.status = OGMR.RunStatus.finished ∧
                OGMR.Examples.Ex3.runCancel.world.paidC = 0 ∧
                  OGMR.Examples.Ex3.runCancel.world.refundA = 60 ∧
                    OGMR.Examples.Ex3.runCancel.world.refundB = 40 ∧
                      OGMR.Examples.Ex3.runCrowdfundFail.run.status =
                          OGMR.RunStatus.finished ∧
                        OGMR.Examples.Ex3.runCrowdfundFail.world.refundA = 60 ∧
                          OGMR.Examples.Ex3.runCrowdfundFail.world.paidC = 0
```

</details>

### Scenario 4: Charge-and-Beam LIF Laser (FIXED vs EXACT_SUBSTEP)

**Topology & Mechanics**: A minimal 2-node graph (`N_Charge` with $\Theta = 30, \gamma = 0.1$
connected via a finite-bandwidth internal pipe $B = 10$ to `N_Laser`) demonstrates automatic
boundary deduction, transitive `topologyBandwidth`, stream persistence, and intra-step timing.

**Illustrative Outcomes**:
- Core derives `topologyBandwidth = 10` for both entry `IN` and `N_Laser`, while the Adapter
  authoritatively sets $B_{\text{in}} = 15$ (representative theorem below);
- Silencing the caster at Tick 4 closes `IN` while keeping the Run `ACTIVE` until the internal pipe
  fully drains all `30` units (`laserOpens = 1`, zero channel thrash across empty/refill boundaries);
- Companion theorem `Ex4.ex4_n2_substep_fires_early_and_conserves`: in `EXACT_SUBSTEP` mode,
  intra-step threshold crossing at $\tau_0 \in (0, 1)$ propagates exact `remDt = 1 - τ₀` downstream
  (`0 < emitted < 10`), contrasting with `FIXED` mode (`emitted = 10`), while preserving exact ledger balance.

<details>
<summary>Illustrative Lean 4 Proof (theorem <code>OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified :
  OGMR.Examples.Ex4.runEx4_t7.world.seenInTopoB = some (OGMR.Bandwidth.finite 10) ∧
    OGMR.Examples.Ex4.runEx4_t7.world.seenLaserTopoB = some (OGMR.Bandwidth.finite 10) ∧
      Option.map (fun c => (c.effB, c.closed))
            OGMR.Examples.Ex4.runEx4_t4.run.inChannels.head? =
          some (OGMR.Bandwidth.finite 15, true) ∧
        OGMR.Examples.Ex4.runEx4_t4.run.status = OGMR.RunStatus.active ∧
          OGMR.Examples.Ex4.runEx4_t7.world.laserOpens = 1 ∧
            OGMR.Examples.Ex4.runEx4_t7.world.laserEmitted = 30 ∧
              (OGMR.Examples.Ex4.runEx4_t7.run.ledger OGMR.Examples.Ex4.mFire).inflow =
                  45 ∧
                (OGMR.Examples.Ex4.runEx4_t7.run.ledger
                      OGMR.Examples.Ex4.mFire).absorbed =
                  30
```

</details>

### Scenario 5: Contractive Feedback Echo Loop and Dead-State Flush

**Topology & Mechanics**: An auto-`IN` router (`N_In`) feeds a contractive feedback splitter
(`N_A`), which splits half its measure (`w = 1/2, B = +∞`) to a pulse action node (`N_Pulse`,
`concept = pulse`) and half (`w = 1/2, B = 20`) through a finite-bandwidth pipe into a zero-leak
LIF accumulator (`N_B`, $\Theta = 10, \gamma = 0$) that feeds back (`w = 1, B = +∞`) to `N_A`,
producing a decaying train of echoes from an initial `100` mana pulse.

**Illustrative Outcomes**:
- Emits deterministic pulses `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]` (`absorbed = 95`);
- Once the remaining sub-threshold energy (`5` units, below $\Theta = 10$ after the final firing)
  can no longer fire and no upstream source remains live, Stage 3 flushes the dead-state remainder
  (`unhandled = 5`, `held = 0`) and terminates cleanly (`status = FINISHED`).

<details>
<summary>Illustrative Lean 4 Proof (theorem <code>OGMR.Examples.Ex5.ex5_echo_feedback_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex5.ex5_echo_feedback_verified :
  OGMR.Examples.Ex5.runEx5.run.status = OGMR.RunStatus.finished ∧
    OGMR.Examples.Ex5.runEx5.world.pulses = [50, 5, 5, 5, 5, 5, 5, 5, 5, 5] ∧
      OGMR.Examples.Ex5.runEx5.world.flushed = 5 ∧
        (OGMR.Examples.Ex5.runEx5.run.ledger OGMR.Examples.Ex5.mMana).absorbed = 95 ∧
          (OGMR.Examples.Ex5.runEx5.run.ledger OGMR.Examples.Ex5.mMana).unhandled = 5 ∧
            OGMR.Examples.Ex5.runEx5.held OGMR.Examples.Ex5.mMana = 0
```

</details>

### Scenario 6: Reversible Upkeep Shield, Shatter Recoil, and Cancellation Rollback

**Topology & Mechanics**: A reversible magical barrier (`shield`) consumes continuous upkeep
(`10/s`) from a `50` mana pool while active, with a `REST` exit connected to a recoil shock node.

**Illustrative Outcomes**:
- **Natural expiry**: pays `50` total upkeep, closes with `DEPLETED`, reverts `shieldActive = false`,
  and deals `0` recoil damage;
- **External shatter via `Wake`**: waking at $t = 2$ (both at $\Delta\tau = 0$ and
  $\Delta\tau = 1$) pays `20` upkeep, closes with `BY_WORLD`, reverts `shieldActive = false`, and
  routes the sealed `30` remainder into `bossRecoilDmg = 30`;
- **Explicit `Cancel`**: immediately closes with `CANCELLED`, reverts `shieldActive = false`,
  and triggers `0` recoil (zero `stepChannel` calls, zero downstream cascades).

<details>
<summary>Illustrative Lean 4 Proof (theorem <code>OGMR.Examples.Ex6.ex6_reversible_modulation_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex6.ex6_reversible_modulation_verified :
  OGMR.Examples.Ex6.runEx6_t2.world.shieldActive = true ∧
    OGMR.Examples.Ex6.runEx6_t2.world.upkeepPaid = 20 ∧
      OGMR.Examples.Ex6.runEx6_naturalExpiry.run.status = OGMR.RunStatus.finished ∧
        OGMR.Examples.Ex6.runEx6_naturalExpiry.world.shieldActive = false ∧
          OGMR.Examples.Ex6.runEx6_naturalExpiry.world.upkeepPaid = 50 ∧
            OGMR.Examples.Ex6.runEx6_naturalExpiry.world.bossRecoilDmg = 0 ∧
              OGMR.Examples.Ex6.runEx6_naturalExpiry.world.closeReasons =
                  [OGMR.CloseReason.depleted] ∧
                OGMR.Examples.Ex6.runEx6_shattered.run.status = OGMR.RunStatus.finished ∧
                  OGMR.Examples.Ex6.runEx6_shattered.world.shieldActive = false ∧
                    OGMR.Examples.Ex6.runEx6_shattered.world.upkeepPaid = 20 ∧
                      OGMR.Examples.Ex6.runEx6_shattered.world.bossRecoilDmg = 30 ∧
                        OGMR.Examples.Ex6.runEx6_shattered.world.closeReasons =
                            [OGMR.CloseReason.byWorld] ∧
                          OGMR.Examples.Ex6.runEx6_shattered_dt1.run.status =
                              OGMR.RunStatus.finished ∧
                            OGMR.Examples.Ex6.runEx6_shattered_dt1.world.shieldActive =
                                false ∧
                              OGMR.Examples.Ex6.runEx6_shattered_dt1.world.upkeepPaid =
                                  20 ∧
                                OGMR.Examples.Ex6.runEx6_shattered_dt1.world.bossRecoilDmg =
                                    30 ∧
                                  OGMR.Examples.Ex6.runEx6_shattered_dt1.world.closeReasons =
                                      [OGMR.CloseReason.byWorld] ∧
                                    OGMR.Examples.Ex6.runEx6_cancelled.run.status =
                                        OGMR.RunStatus.cancelled ∧
                                      OGMR.Examples.Ex6.runEx6_cancelled.world.shieldActive =
                                          false ∧
                                        OGMR.Examples.Ex6.runEx6_cancelled.world.upkeepPaid =
                                            20 ∧
                                          OGMR.Examples.Ex6.runEx6_cancelled.world.bossRecoilDmg =
                                              0 ∧
                                            OGMR.Examples.Ex6.runEx6_cancelled.world.closeReasons =
                                              [OGMR.CloseReason.cancelled]
```

</details>

### Scenario 7: Coincidence Gate, Anti-Spam Leak, and Dual-Stream Activation

**Topology & Mechanics**: Two distinct measure sources (`spirit` and `lifespan`) convert into a
shared leaky coincidence gate ($\Theta = 90, \gamma = 0.5$) feeding a `summon` action node.

**Illustrative Outcomes**:
- **Dual-stream coincidence window** (representative theorem below): staggered arrival within the temporal window ($\Delta t = 0.5\text{ s}$)
  crosses $\Theta$ and fires `summon` (`energy = 90`, merged provenance `["spirit", "lifespan"]`),
  whereas arrival outside the window ($\Delta t = 5\text{ s}$) leaks below threshold (`summonCount = 0`);
- **Anti-spam resistance** (companions `Ex7.ex7_coincidence_join_verified`, `Ex7.ex7_single_source_cheat_impossible`):
  the executable discrete recurrence bound (`pulseIterate ≤ 59 < 90` for all `k : Nat`, matching the continuous
  steady-state intuition $I / \gamma < \Theta$) prevents single-source `spirit` pulses from ever reaching $\Theta$ (`summonCount = 0`).

<details>
<summary>Illustrative Lean 4 Proof (theorem <code>OGMR.Examples.Ex7.ex7_coincidence_summon_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex7.ex7_coincidence_summon_verified :
  OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonCount = 1 ∧
    OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonEnergy = 90 ∧
      OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonTags = ["spirit", "lifespan"] ∧
        OGMR.Examples.Ex7.runStaggerOutsideWindow.world.summonCount = 0
```

</details>

---

*Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v0.9.0`). (Foundational Axioms Used: `propext`, `Classical.choice`, `Quot.sound`.)*
