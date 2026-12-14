# OGMR Operational Runtime and World-Adapter Guide (v0.9.0)

> Tier 1 (User & World-Author Facing) — Discrete Execution Model, Channel Roles, Theory-to-Runtime Map, and Verified Patterns

This guide is written for **world designers, adapter authors, and runtime users**. It explains how the continuous core of [theory.md](theory.md) operates on finite discrete ticks $\Delta\tau$, clarifies where discrete execution matches continuous ideals vs introduces operational conventions, and shows how host worlds collaborate safely with the engine.

For the language-agnostic abstract interface and extension rules, see [interface.md](interface.md); for the C11 header binding, see [c-api.md](c-api.md).

## Table of Contents

- [1. Operational Mental Model and Theory-to-Runtime Correspondence](#1-operational-mental-model-and-theory-to-runtime-correspondence)
- [2. Core IR Lowering, Auto-Boundary Deduction, and Topological Bandwidth](#2-core-ir-lowering-auto-boundary-deduction-and-topological-bandwidth)
- [3. Operational Channel Roles and World-Adapter Collaboration](#3-operational-channel-roles-and-world-adapter-collaboration)
- [4. Deterministic Four-Stage Tick Pipeline and Ledger Lifecycle](#4-deterministic-four-stage-tick-pipeline-and-ledger-lifecycle)
- [5. Reference World-Modeling Patterns (7 Verified Scenarios)](#5-reference-world-modeling-patterns-7-verified-scenarios)

---

## 1. Operational Mental Model and Theory-to-Runtime Correspondence

Real simulations advance in finite ticks $\Delta\tau$ where world events (hits, shatters, cancellations) arrive on frame boundaries. To make world integration intuitive and transparent about discrete approximations, the runtime unfolds the two mathematical primitives of Tier 0 into concrete channel roles and a deterministic four-stage pipeline.

```text
        ┌── Host World W
        │
        │  Stage 1: IN Supply (0 <= amt <= B_eff * dTau)
        ▼
  ┌ ··▶ ├── Core IR (.router / .lif / .worldOut)
  ·     │
  ·     ├── End of Stage 2 (coalesced <= 1/tick) · OUT(NONE)
  ·     │     └──▶ Unrefusable Dissipation Sink (heat, sparks, overflow, refund)
  ·     │
  ·     └── Stage 2: Causal Wave · OUT(concept)
  ·           └──▶ World Actions / Reversible Modulations (open / step / match / close)
  ·                 │
  └·················┘  1-bit Wake (settled in Stage 0 of next tick, dTau = 0)
```

### 1.1 Continuous Theory to Discrete Runtime Correspondence

| Tier 0 Continuous Primitive | Tier 1 Operational Realization | Exactness vs Discretization Behavior |
|---|---|---|
| Conservative Transport Conduit ($B \in (0, +\infty]$) | Zero-latency edges ($B = +\infty$) resolved synchronously in Stage 1; finite-bandwidth internal pipes (`IntBuf`, $B < +\infty$) advanced in Stage 2. | Exact for constant inflow (`Refill-Then-Slice`); $(I_{\max} - I_{\min})\Delta\tau$ bound for time-varying inflow; zero-latency cycles require strict contraction ($< 1$). |
| Open-System Boundary Inflow Flux $J_{\text{in}}(t)$ | Automatic `IN` supply channels derived from concept-less zero-in-degree nodes, opened in canonical isomorphism-equivariant order on Tick 1. | Adapter supplies finite measure $\le B_{\text{eff}}\Delta\tau$ per tick; $B_{\text{eff}} = 0$ closes immediately with `BY_WORLD` to prevent zombie runs. |
| Open-System 3-Exit Boundary Operator ($\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$) | `OUT(concept)` world-action channels carrying `(measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`, with sealed $q_{\text{after}}$ while open and dormant $B_{\text{eff}} = 0$ wake support. | Exact conservation on every tick; open-step buffer sealing eliminates jump discontinuities; mid-flight collision close converges as $O(\Delta\tau)$. |
| Open-System Conservation Complement / Slack Flux $\Phi_{\text{diss}}(t)$ | Unrefusable terminal `OUT(NONE)` dissipation sinks (`conceptId = none`), coalesced per stream origin at the end of Stage 2 (at most 1 step per channel per tick). | Exact conservation closure (`held = 0` on `FINISHED`); Adapter observes and realizes waste/heat/overflow via `locus` but cannot refuse or delay delivery. |
| Continuous LIF Accumulator ($\text{decay}(\gamma t)$ & first-passage $\tau_0$) | Core IR `.lif` nodes using exact-rational Padé `[0/3]` decay kernel, selectable `FIXED` or `EXACT_SUBSTEP` intra-step crossing mode, and relative `quantumEpsilon` dust flush. | Padé `[0/3]` is L-stable with universal error $\le (\gamma\Delta\tau)^4 / 24$; `EXACT_SUBSTEP` solves crossing exactly for $\gamma \le 0$ and produces a 32-step rational evaluator endpoint bracket ($\Delta\tau / 2^{32}$ width on the configured `DecayModel`) when $\Delta\tau > 0$, $\text{amt} > 0$, $\gamma > 0$, and $\text{evalAt}(0) < \Theta \le \text{evalAt}(\Delta\tau)$, propagating $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$; dust flush is scale-invariant. |
| Simultaneous Continuous Multi-Stage Coupling | Condensation-DAG Stage-2 causal rank wave (`OutCh(u) < IntBuf(u→v) < OutCh(v)`) with double-buffered strongly connected feedback cycles and `maxActivationsPerStep` DoS cap. | Exact two-stage constant-inflow pipe semigroup invariance and strict condensation-DAG minimum-key scheduling across inter-SCC edges; cyclic feedback advances deterministically under `maxActivationsPerStep`. |

---

## 2. Core IR Lowering, Auto-Boundary Deduction, and Topological Bandwidth

Compilation lowers every validated pure flow graph into a 3-variant Core IR, deduces automatic entry and exit boundaries deterministically, and computes transitive unit-consistent topological bottleneck bandwidths.

### Algebraically Pure Core IR and Deterministic Lowering

Compilation lowers every validated surface `FlowGraph` deterministically into an algebraically
pure 3-variant Core IR (`CoreGraph`), eliminating surface sugar before execution:

1. **`.router (measure)`**: stateless zero-threshold internal router (`Θ = 0`, no concept);
2. **`.lif (measure, threshold, leak)`**: stateful Leaky Integrate-and-Fire accumulator (`Θ > 0, γ ≥ 0`);
3. **`.worldOut (measure, conceptId, params, topoB)`**: zero-threshold external world action node
   carrying clamped parameters and derived topological bandwidth.

Any surface node combining both accumulation ($\Theta > 0$) and a world concept (`conceptId = some c`)
is lowered cleanly into two connected Core IR nodes: `.lif →(weight = 1, B = +∞) .worldOut`.

<details>
<summary>Formal Lean 4 Declaration (inductive <code>OGMR.CoreNode</code>)</summary>

```lean
inductive OGMR.CoreNode (nM : Nat) (nC : Nat) : Type where
  | router : Fin nM → OGMR.CoreNode nM nC
  | lif : Fin nM → Rat → Rat → OGMR.CoreNode nM nC
  | worldOut : Fin nM → Fin nC → List Rat → OGMR.Bandwidth Rat → OGMR.CoreNode nM nC
```

</details>

### Static Validation and Well-Typed Lowering Soundness

Static graph validation guarantees that every lowered `CoreGraph` is well-typed and structurally
valid before any Run can be created:

1. Every internal edge has strictly positive bandwidth $B \in (0, +\infty]$, non-negative weight,
   and an APSP-reachable measure conversion route between its endpoint measures;
2. Every node's outgoing weight sum is sub-Markovian ($\le 1$, per exit kind on world-out nodes);
3. Every world-out node agrees with its concept's bound measure (if any) and carries exact-arity
   parameters clamped inside the Lexicon's `[lo, hi]` parameter ranges;
4. Every runnable graph has at least one automatic `IN` entry and strictly unique internal `edgeId`s.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.lowerGraph_wellTyped</code>)</summary>

```lean
theorem OGMR.lowerGraph_wellTyped :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      OGMR.CoreGraphWellTyped clex (OGMR.lowerGraph clex g)
```

</details>

### Automatic Entry Deduction and Canonical Opening Order

Every concept-less node with total internal in-degree $0$ automatically becomes an entry `IN`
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

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant</code>)</summary>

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

</details>

### Transitive Unit-Consistent Topological Bandwidth

Core derives a read-only, transitive, unit-consistent topological bottleneck bandwidth
`topologyBandwidth` $\in (0, +\infty]$ across stateless routers and presents it as a hint to
`openChannel` (the Adapter retains full authority to return any effective bandwidth
$B_{\text{eff}} \in [0, +\infty]$):

- **Entry `IN` node**: $\min$ over active outgoing edges of $B_e / w_e$ (recursively traversing
  stateless routers and scaling across measure conversions via the canonical APSP rate $R^*$).
- **Action `OUT` node**: $\min(\text{transitive supply cap}, \text{transitive FLOW drain cap})$,
  where supply sums incoming active edge capacities converted into the node's own measure units
  $\sum B_e \cdot R^*(m_u \to m_v)$ (with $+\infty$ when unthrottled).

<details>
<summary>Formal Lean 4 Declaration (def <code>OGMR.topoInBandwidth</code>)</summary>

```lean
def OGMR.topoInBandwidth :
  {nM nC nV : Nat} →
    OGMR.CompiledLexicon nM nC → OGMR.FlowGraph nM nC nV → Fin nV → OGMR.Bandwidth Rat
```

</details>

### Topological Bandwidth Invariance Under Structural Refactoring

Local capacity identities and structural lowering invariants for Core-derived topological
bandwidths:

1. **Arbitrary-graph filtered local router capacity identities**: on any `CoreGraph` edge list,
   for any non-entry stateless `.router` node $r$ whose filtered incoming and outgoing positive-weight
   edges are singletons `[e1]` ($u \to r$, $w = 1$) and `[e2]` ($r \to v$, $w = 1$) with equal
   measures, `bwMin e1.bandwidth (coreDrainCap ... (k + 1) r)` equals
   `bwMin (bwMin e1.bandwidth e2.bandwidth) downV` and
   `bwMin e2.bandwidth (coreSupplyCap ... (k + 1) r)` equals
   `bwMin (bwMin e1.bandwidth e2.bandwidth) (coreSupplyCap ... k u)` (accounting for one hop of
   recursion fuel over the same edge list);
2. **Arbitrary-graph threshold-and-concept lowering**: in any `FlowGraph` of any size, lowering a
   combined surface node `Node(Θ > 0, γ, concept c)` splits it into `.lif` at `vLif` and
   `.worldOut` at `vOut`, whose filtered incoming edge list in `cg.edges` is the **exact singleton**
   `[{ edgeId := eid, fromNode := vLif, toNode := vOut, exit := none, weight := 1, bandwidth := .infinite }]`;
3. **End-to-end `topoInBandwidth` / `topoOutBandwidth` invariance on canonical graph families**:
   both the parameterized 3-node router-spliced conduit (`routerSplicedGraph` vs
   `directBridgeGraph` with `min(b₁, b₂)`) and the combined `Node(Θ > 0, γ, c)` sugar
   (`m1eSugarGraph` vs explicit `m1eExplicitGraph`) yield identically equal `topoInBandwidth` and
   `topoOutBandwidth`.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.stateless_router_splice_topoB_invariant</code>)</summary>

```lean
theorem OGMR.MetaTheorems.stateless_router_splice_topoB_invariant :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC),
    (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
        (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
        (edges : List (OGMR.CoreEdge nCV)) (u r v : Fin nCV) (e1 e2 : OGMR.CoreEdge nCV)
        (k : Nat),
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
                          List.filter (fun ce => decide (ce.toNode = r ∧ 0 < ce.weight))
                                edges =
                              [e1] →
                            have downV :=
                              if isRouter v = true then
                                OGMR.coreDrainCap clex slotMeasure isRouter isWorldOutSlot
                                  edges k v
                              else OGMR.Bandwidth.infinite;
                            OGMR.bwMin e1.bandwidth
                                  (OGMR.coreDrainCap clex slotMeasure isRouter
                                    isWorldOutSlot edges (k + 1) r) =
                                OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth) downV ∧
                              OGMR.bwMin e2.bandwidth
                                  (OGMR.coreSupplyCap clex slotMeasure isRouter
                                    isEntrySlot edges (k + 1) r) =
                                OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth)
                                  (OGMR.coreSupplyCap clex slotMeasure isRouter
                                    isEntrySlot edges k u)) ∧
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
            OGMR.topoInBandwidth clex (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2)
                  ⟨0, ⋯⟩ =
                OGMR.topoInBandwidth clex
                  (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2)) ⟨0, ⋯⟩ ∧
              OGMR.topoOutBandwidth clex
                    (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨2, ⋯⟩ =
                  OGMR.topoOutBandwidth clex
                    (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2))
                    ⟨1, ⋯⟩ ∧
                OGMR.topoInBandwidth clex
                    (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
                  OGMR.bwMin b1 b2) ∧
          ∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (theta gamma : Rat),
            0 < theta →
              ∀ (bIn : OGMR.Bandwidth Rat),
                OGMR.topoInBandwidth clex
                      (OGMR.MetaTheorems.m1eSugarGraph m c ps theta gamma bIn) ⟨0, ⋯⟩ =
                    OGMR.topoInBandwidth clex
                      (OGMR.MetaTheorems.m1eExplicitGraph m c ps theta gamma bIn) ⟨0, ⋯⟩ ∧
                  OGMR.topoOutBandwidth clex
                      (OGMR.MetaTheorems.m1eSugarGraph m c ps theta gamma bIn) ⟨1, ⋯⟩ =
                    OGMR.topoOutBandwidth clex
                      (OGMR.MetaTheorems.m1eExplicitGraph m c ps theta gamma bIn) ⟨2, ⋯⟩
```

</details>

### Parallel-Edge Linear Superposition

Inside **any** outgoing edge list `pre ++ [e1, e2] ++ suf`, replacing two parallel non-negative
edges `e1, e2` of weights $w_1, w_2 \ge 0$ by a single merged edge `eMerged` of weight $w_1 + w_2$
preserves the total allocated measure, the exact remainder, the `FLOW` allocation sum, every
sibling edge's allocated share in `pre` and `suf`, and satisfies exact linear superposition
(`d1 + d2`) across both sub-Markovian ($\sum w \le 1$) and normalized ($\sum w > 1$) regimes.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.parallel_edge_superposition_equiv</code>)</summary>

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

For practical world integration, every boundary channel belongs to one of three clear operational roles: `IN` supply channels, `OUT(concept)` world-action channels, or unrefusable terminal `OUT(NONE)` dissipation sinks. Adapters remain completely graph-orthogonal and act solely on local channel metadata.

### 3.1 Three Operational Boundary Channel Roles

| Channel Role | Lifecycle & Responsibility | Adapter Authority |
|---|---|---|
| `IN` Supply Channel (`conceptId = none`) | Auto-opened on Tick 1 in canonical topological order; supplies external measure into the flow graph until closed. | Authoritatively sets $B_{\text{eff}} \in [0, +\infty]$ ($0$ closes immediately); supplies $[0, B_{\text{eff}}\Delta\tau]$; may update `locus` or close. |
| `OUT(concept)` Action Channel (`conceptId = some c`) | Opened when measure reaches a world-action node; persists across continuous ticks via `StreamKey`; drives irreversible transfers, reversible modulations, or dormant $B_{\text{eff}} = 0$ holds. | Sets $B_{\text{eff}} \in [0, +\infty]$; consumes $[0, \text{budget}]$; emits $0..N$ dimensionless `match` shares; may update `locus`, close (unsealing $q_{\text{after}}$), or wake via 1-bit signal. |
| Terminal `OUT(NONE)` Dissipation Sink (`conceptId = none`) | Receives sub-Markovian deficit, conversion loss, LIF leakage, unconnected `MATCH`/`REST` spill, and dead-state flush; coalesced to $\le 1$ step per sink per tick. | Read-only observation and world realization (heat, sparks, overflow, refund); **cannot** set bandwidth, refuse, add matches, mutate locus, wake, or close. |

### Continuous Stream Identity and Channel Persistence

Every continuous measure stream carries an algebraic `StreamKey` distinguishing its causal
origin: an open entry `IN` channel (`inCh`), a finite-bandwidth internal pipe (`intEdge`), a
world-out `FLOW` stream (`outFlow`), a discrete LIF threshold pulse (`lifPulse`), or an isolated
simultaneous `MATCH` hit slot (`matchSlot`).

Continuous tokens sharing `(nodeId, measureId, streamKey)` automatically refill the same active
`OUT` channel across ticks without spurious close/re-open churn (even if an upstream internal
buffer drains to zero and refills on a later pulse), while distinct `MATCH` hits emitted in the
same step receive independent downstream channels.

<details>
<summary>Formal Lean 4 Declaration (inductive <code>OGMR.StreamKey</code>)</summary>

```lean
inductive OGMR.StreamKey : Type where
  | inCh : Nat → OGMR.StreamKey
  | intEdge : Nat → OGMR.StreamKey
  | outFlow : Nat → OGMR.StreamKey
  | lifPulse : Nat → OGMR.StreamKey
  | matchSlot : Nat → OGMR.StreamKey → Nat → OGMR.StreamKey
```

</details>

### Conceptual World-Adapter Boundary and Graph Orthogonality

Conceptual boundary interface coupling the pure OGMR Core to an arbitrary Target World $W$
and context space `Locus` ($x$). The Core never exposes graph topology, pattern instance IDs,
or node IDs to the Adapter; every world interaction is determined solely by
`(direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`.

- **Irreversible Transfers**: permanent world effects (e.g., energy expenditure, damage, impulse)
  occur during `stepChannel` proportional to absorbed measure.
- **Paired Reversible Modulations**: ongoing state effects (e.g., barriers, buffs, fields) apply
  their modulation on `openChannel` / `stepChannel` and cleanly revert it upon guaranteed `closeChannel`
  delivery (whether closed by `DEPLETED`, `BY_WORLD`, or `CANCELLED`).
- **Irrefusable Terminal Dissipation**: channels with `conceptId = none` (`OUT(NONE)`) represent
  unhandled measure returning to the environment (heat, waste, overflow, refunds); the Adapter
  observes and realizes the effect according to `locus`, but cannot refuse or delay delivery.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.Adapter</code>)</summary>

```lean
structure OGMR.Adapter (nM : Nat) (nC : Nat) (W : Type) (Locus : Type) where
  openChannel : W → OGMR.ChannelOpenInfo nM nC Locus → W × OGMR.OpenReply Locus
  stepChannel : W → OGMR.ChannelStepInfo nM nC Locus → W × OGMR.StepReply Locus
  closeChannel : W → OGMR.ChannelCloseInfo nM nC Locus → W
  mergeLoci : W → List (Locus × Rat) → W × Locus
  onDiagnostic : W → OGMR.Diagnostic → W
```

</details>

### Convex Context Locus Space and Barycenter Laws

When multiple measure streams merge into a shared scalar pool (a thresholded `.lif` accumulator,
a finite-bandwidth internal pipe, or an active continuous `OUT` channel), the Core invokes the
Adapter's $N$-ary barycenter operator `mergeLoci` with raw positive scalar measure weights
$\{(x_i, w_i)\}_{i=1}^N$.

Well-behaved Adapters should satisfy two convex-space laws:
1. **Permutation Symmetry (`SymmetricMergeLoci`)**: the merged locus is invariant under any
   reordering of incoming branches;
2. **Positive 1-Homogeneity (`ScaleInvariantMergeLoci`)**: scaling all weights by any $\lambda > 0$
   leaves the merged locus unchanged.

When no custom `mergeLoci` callback is provided, the Core uses `maxWeightLocus` (selecting the
branch with maximum weight, breaking ties deterministically), which is itself provably invariant
under positive weight scaling.

<details>
<summary>Formal Lean 4 Declaration (def <code>OGMR.SymmetricMergeLoci</code>)</summary>

```lean
def OGMR.SymmetricMergeLoci :
  {nM nC : Nat} → {W Locus : Type} → OGMR.Adapter nM nC W Locus → Prop
```

</details>

### Dimensional Soundness of Unbound Concepts

Concepts that do not bind a specific measure (`measure = none`) may be instantiated on nodes
carrying arbitrary user-defined measures and units. To preserve physical consistency across unit
rescalings ($m \mapsto \lambda m$, $\lambda > 0$), any Adapter implementing an unbound concept MUST
treat it as a **dimensionless / positively 1-homogeneous operator**:

- `openChannel` returns effective bandwidth $0$, $+\infty$, or a multiple of `topologyBandwidth`
  that scales linearly with $\lambda$;
- `stepChannel` returns consumption $0$ or a fraction of `budget` that scales linearly with $\lambda$;
- `matchList` gains and locus/close decisions remain invariant under $\lambda$-scaling.

<details>
<summary>Formal Lean 4 Declaration (def <code>OGMR.DimensionallySoundUnbound</code>)</summary>

```lean
def OGMR.DimensionallySoundUnbound :
  {nM nC : Nat} →
    {W Locus : Type} → (Fin nC → Option (Fin nM)) → OGMR.Adapter nM nC W Locus → Prop
```

</details>

### Coupled Continuous World Semigroup Invariance

When an arbitrary continuous Target World $W$ evolves via a two-parameter semigroup flow
$\text{step}_W(\Delta\tau_1 + \Delta\tau_2, c_1 + c_2, w) = \text{step}_W(\Delta\tau_2, c_2, \text{step}_W(\Delta\tau_1, c_1, w))$
coupled to an open bandwidth-sealed channel with stationary consumption fraction $c_{\text{ratio}} \in [0, 1]$
and arbitrary normalized match gains, splitting any interval $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$
yields:

1. Identical final world state ($w_2 = w_T$) and identical final channel buffer ($q_2 = q_T$);
2. Identical cumulative `FLOW`, consumed measure, per-target `MATCH` vector, and `REST`;
3. Strict per-substep bandwidth compliance ($\le b \cdot \Delta\tau_i$) and exact open-system conservation.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.theorem_coupled_continuous_system_invariance</code>)</summary>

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

</details>

### Joint Constructive Consistency of Core and World Contracts

A constructive satisfiability witness demonstrates that all static Lexicon and Graph rules
(`validateLexicon`, `validateGraph`, `CoreGraphValid`, `CoreGraphWellTyped`), dynamic runtime
invariants (`RunInv`, `ChannelIdInv`), and conceptual World-Adapter laws (`SymmetricMergeLoci`,
`ScaleInvariantMergeLoci`, `DimensionallySoundUnbound`) are simultaneously satisfiable, ruling out
vacuous or mutually contradictory requirements.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.contract_joint_satisfiability_witnesses</code>)</summary>

```lean
theorem OGMR.MetaTheorems.contract_joint_satisfiability_witnesses :
  ∃ clex g adp,
    OGMR.validateGraph clex g = true ∧
      OGMR.CoreGraphValid (OGMR.lowerGraph clex g) ∧
        OGMR.CoreGraphWellTyped clex (OGMR.lowerGraph clex g) ∧
          OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.createRun clex g () ()).run ∧
            OGMR.ChannelIdInv (OGMR.createRun clex g () ()).run ∧
              OGMR.SymmetricMergeLoci adp ∧
                OGMR.ScaleInvariantMergeLoci adp ∧
                  OGMR.DimensionallySoundUnbound
                    (fun c => (clex.lexicon.concepts c).measure) adp
```

</details>

---

## 4. Deterministic Four-Stage Tick Pipeline and Ledger Lifecycle

Each tick advances an active Run deterministically through Stages 0..3 — handling wakes, inflows, synchronous cascades, condensation-DAG causal waves, coalesced terminal dissipation, and clean termination while preserving exact open-system balance against derived physical `held`.

### Open-System Conservation Ledger

For every measure $m$ in a compiled Lexicon, the runtime tracks five cumulative non-negative
boundary and conversion columns (`inflow`, `convIn`, `convOut`, `absorbed`, `unhandled`).
The instantaneous `held` quantity is **never** duplicated as an independent mutable counter; instead,
it is derived directly as the exact sum of measure currently residing in node accumulators, internal
finite-bandwidth buffers, open external output buffers, and in-flight tokens:

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

This conservation identity holds inductively after every atomic transition (inflow, conversion hop,
leakage, routing, world settlement, and termination).

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.MeasureLedger</code>)</summary>

```lean
structure OGMR.MeasureLedger (α : Type) where
  inflow : α
  convIn : α
  convOut : α
  absorbed : α
  unhandled : α
```

</details>

### Four-Stage Deterministic Step Pipeline and Inductive Invariant

Every runtime step advances an active Run deterministically through a 4-stage pipeline:

- **Stage 0 (Open, Reset & Wake)**: On the first step, opens all automatic `IN` channels in
  canonical order. Resets per-tick flags, settles any woken `IN`/`OUT` channels at
  $\Delta\tau = 0, \text{budget} = 0$, and resolves any immediate cascades.
- **Stage 1 (Inflow & Synchronous Cascade)**: Steps open `IN` channels enforcing
  $0 \le \text{supplied} \le B_{\text{eff}} \cdot \Delta\tau$, decays sub-threshold LIF nodes
  (in `FIXED` mode), and resolves zero-latency conversions, routers, and threshold fires.
- **Stage 2 (Condensation-DAG Causal Wave & Terminal Flush)**: Advances ready internal buffers and
  open `OUT` channels in condensation-DAG causal rank order (at most once per item per tick),
  applies remaining sub-interval decay (in `EXACT_SUBSTEP` mode), and flushes coalesced persistent
  `OUT(NONE)` sinks.
- **Stage 3 (Drain Close & Termination)**: Closes genuinely depleted boundary channels; if no open
  channels, buffered measure, ready LIF nodes, or active decaying accumulators remain, flushes any
  unreachable non-leaking dead-state accumulators to `OUT(NONE)` and transitions to `FINISHED`.

Every primitive and stage inductively preserves the complete unified `RunInv`: exact open-system
ledger conservation against derived physical `held`, universal non-negativity, `ClosedOutZeroQ`,
and 1-based monotonic collision-free channel slot allocation (`ChannelIdInv`).

<details>
<summary>Formal Lean 4 Declaration (def <code>OGMR.RunInv</code>)</summary>

```lean
def OGMR.RunInv :
  {nM nC nCV : Nat} →
    {Locus : Type} → OGMR.CoreGraph nM nC nCV → OGMR.RunState nM nC nCV Locus → Prop
```

</details>

### End-to-End Engine Global Thermodynamic Lyapunov Bound

End-to-End Global Thermodynamic Lyapunov Bound on the executable OGMR engine:
For **every** compiled Lexicon `clex`, **every** lowered Core IR graph `cg`, **every** World $W$,
**every** (even adversarial) Adapter `adp`, **every** `RunConfig`, and **every** finite multi-tick
execution schedule (and therefore every prefix by reapplication), the Lexicon's strictly positive
Bellman-Ford valuation $V : M \to \mathbb{Q}_{>0}$ enforces the universal global Lyapunov inequality
at the resulting final state against the derived physical `held`:

$$\sum_{m \in M} V(m)\,\Big(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m)\Big) \;\le\; \sum_{m \in M} V(m)\,\text{inflow}(m)$$

directly instantiating Tier 0's `OGMR.Theory.continuous_global_lyapunov_bound` on the executable runtime.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.engine_runStepsCore_global_lyapunov_bound</code>)</summary>

```lean
theorem OGMR.engine_runStepsCore_global_lyapunov_bound :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (w0 : W)
    (initLocus : Locus) (sourceTag runId : Nat)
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

</details>

### Cascaded Multi-Stage Pipe Semigroup

Cascading two finite-bandwidth Skorokhod pipes $Q_1(b_1) \to Q_2(b_2)$ under constant inflow $I$
obeys exact two-stage semigroup invariance across any time subdivision $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$:
the cumulative downstream output and both final buffer states after $(\Delta\tau_1, \Delta\tau_2)$
equal identically those of a single step of duration $\Delta\tau_1 + \Delta\tau_2$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.two_stage_skorokhod_semigroup</code>)</summary>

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

</details>

### Condensation-DAG Causal Wave Ordering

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

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.stage2_causal_rank_strict_order</code>)</summary>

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
            (kChosen, chosen) ∈ OGMR.MetaTheorems.stage2Candidates cg r steppedEdges ∧
              ∀ (kOther : Nat × Nat) (other : OGMR.Stage2Choice),
                (kOther, other) ∈ OGMR.MetaTheorems.stage2Candidates cg r steppedEdges →
                  OGMR.stage2KeyLt kOther kChosen = false
```

</details>

### Intra-Step LIF Crossing Precision and Bracketing

Precision, interval bounds, and bracketing contract for `bisectLifCrossing` (`StepMode.exactSubstep`):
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

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.bisectLifCrossing_bounds_and_zero_leak_exact</code>)</summary>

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

</details>

### Normal Termination, Dead-State Flush, and Zero Held Measure

Whenever an active Run finishes naturally (`status = .finished`), **every** boundary channel
(`IN`, `OUT(concept)`, and `OUT(NONE)`) is closed, all physical buffers and accumulators are
strictly empty (`held = 0`), and the open-system ledger closes with zero residual:

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

for every measure $m$ in the Lexicon.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.engine_stepRunCore_finished_exact_conservation</code>)</summary>

```lean
theorem OGMR.engine_stepRunCore_finished_exact_conservation :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat),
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

</details>

### Immediate Cancellation and Reversible Rollback

Explicitly cancelling an active Run transitions it immediately to `CANCELLED` and delivers
`closeChannel(CANCELLED)` with each channel's live locus to **every** open `IN`, `OUT(concept)`,
and `OUT(NONE)` channel. Cancellation executes zero `stepChannel` callbacks and zero downstream
cascades, allowing paired reversible world modulations to roll back cleanly while preserving exact
accounting of any frozen held measure.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.engine_cancelRun_all_closed</code>)</summary>

```lean
theorem OGMR.engine_cancelRun_all_closed :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    vr.run.status = OGMR.RunStatus.active →
      (OGMR.cancelRunCore cg adp vr).run.status = OGMR.RunStatus.cancelled ∧
        OGMR.AllBoundaryClosed (OGMR.cancelRunCore cg adp vr).run
```

</details>

### Immediate Rejection on Open and Zero-Bandwidth Entry Closure

Two immediate-close boundary rules prevent unnecessary callbacks and zombie liveness stalls:

1. **Immediate Close on `OUT(concept)` Open**: If the Adapter closes a fresh `OUT(concept)` channel
   inside `openChannel`, Core marks the channel closed (`closed = true`, `q = 0`, `steppedThisTick = true`,
   `streamKey = none`), leaves `(ledger m).absorbed` unchanged, and strictly skips Stage-2 `stepChannel`
   (`pickNextStage2Item ≠ some (.outCh cid)` and `vrSettleOutChAt` is a strict no-op).
2. **Immediate Closure of Zero-Bandwidth `IN` Entries**: Every individual automatic `IN` entry receiving
   effective bandwidth $B_{\text{eff}} = 0$ (including clamped negative returns) is immediately closed
   (`closed = true`); if every automatic `IN` entry has $B_{\text{eff}} = 0$, the first `stepRunCore`
   tick immediately terminates cleanly in `FINISHED` with `AllBoundaryClosed` and zero ledger activity.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.engine_immediateClose_and_zeroBwIn_sound</code>)</summary>

```lean
theorem OGMR.engine_immediateClose_and_zeroBwIn_sound :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig),
    (∀ (vr : OGMR.VerifiedRun cg W Locus) (t : OGMR.Token nM nCV Locus)
        (ts : List (OGMR.Token nM nCV Locus)) (htok : vr.run.pendingTokens = t :: ts)
        (conceptId : Fin nC) (params : List Rat) (topoB : OGMR.Bandwidth Rat)
        (tickDt : Rat),
        OGMR.refillOutCh adp vr.world t tickDt vr.run.outChannels = none →
          (have cid := vr.run.nextChannelId;
            have pLoc :=
              OGMR.resolvePoolLocus adp vr.world t.locus none (OGMR.tokenWeightedLoci t);
            have openInfo :=
              { channel := OGMR.mkCh vr.run.runId cid,
                direction := OGMR.ChannelDirection.out, measureId := t.measureId,
                conceptId := some conceptId, params := params, topologyBandwidth := topoB,
                locus := pLoc.snd, sourceTag := vr.run.sourceTag };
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

</details>

### Unrefusable Terminal Dissipation Sink and Per-Tick Coalescing

Continuous unhandled dissipation (such as LIF decay leakage, continuous conversion loss, or
unconnected continuous `MATCH`/`REST` spill) shares a persistent terminal `OUT(NONE)` channel keyed
by stream origin. At the end of Stage 2, `vrFlushPersistentUnhandled` steps each distinct open
positive-pending persistent channel **at most once per tick**
(`(flushedUnhandledChannels vr.run).Nodup`). Under `UnhandledNonneg vr.run` — which holds initially
on `createRunCore` and is inductively preserved across ticks by `stepRunCore` —
`vrFlushPersistentUnhandled` preserves `UnhandledNonneg` and drains every open persistent channel
to **exact zero** (`u.pendingAmt = 0`), regardless of the Adapter's `stepChannel` reply.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick</code>)</summary>

```lean
theorem OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    (OGMR.MetaTheorems.flushedUnhandledChannels vr.run).Nodup ∧
      (∀ (w0 : W) (initLocus : Locus) (tag runId : Nat),
          OGMR.UnhandledNonneg (OGMR.createRunCore cg w0 initLocus tag runId).run) ∧
        (OGMR.UnhandledNonneg vr.run →
            OGMR.UnhandledNonneg (OGMR.vrFlushPersistentUnhandled adp vr).run ∧
              ∀ (u : OGMR.UnhandledChState nM Locus),
                u ∈ (OGMR.vrFlushPersistentUnhandled adp vr).run.unhandledChs →
                  (!u.closed) = true → u.pendingAmt = 0) ∧
          ∀ (clex : OGMR.CompiledLexicon nM nC) (cfg : OGMR.RunConfig) (dTau : Rat),
            OGMR.UnhandledNonneg vr.run →
              OGMR.UnhandledNonneg (OGMR.stepRunCore clex cg adp cfg vr dTau).run
```

</details>

### Multi-Measure Unit-Rescaling Homogeneity and Scale-Invariant Dust Termination

Under any uniform positive rational unit-rescaling factor $\lambda > 0$ ($m \mapsto \lambda m$),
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
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant</code>)</summary>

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
                (adp1 adp2 : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig),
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

## 5. Reference World-Modeling Patterns (7 Verified Scenarios)

Seven machine-verified end-to-end scenarios illustrate idiomatic world modeling in OGMR — from multi-measure conversion and ballistic carriers to dormant escrow, reversible shields, and coincidence gates.

### 5.1 World-Modeling Pattern Quick Reference

| World Pattern | Graph & Channel Mechanism | Verified Runtime Outcome |
|---|---|---|
| **Conversion Diamond & Throttled Sensor** | Canonical APSP `fire → mana → ice`, persistent `StreamKey`, finite $B < I$ | `B = +∞` equals `B = 10⁶`; substep invariance across $1\times 1, 2\times 0.5, 4\times 0.25$ and $\Delta\tau = 0$. |
| **Ballistic Carrier, Pierce & Detonation** | Finite-bandwidth flight channel (`FLOW` aura, `MATCH` pierce, `REST` detonation / self-loop) | Exact $100$-unit conservation across bare flight, multi-target pierce, max-range, and partial threshold detonation. |
| **Dormant Escrow & Payload-Free Wake** | Shared LIF pool ($\Theta = 100$) → dormant $B_{\text{eff}} = 0$ action woken by 1-bit `Wake` | Zero idle polling ticks; exact settlement (`100`), proportional refund `(60, 40)`, and underfunded dead-state flush (`60`). |
| **Charge-and-Beam LIF Laser** | `.lif` ($\Theta = 30, \gamma = 0.1$) → `IntBuf(B = 10)` → `OUT` (`FIXED` vs `EXACT_SUBSTEP`) | Derived `topologyBandwidth = 10`; keep-alive after `IN` close; single persistent laser channel (`opens = 1`). |
| **Contractive Feedback Echo Loop** | Router splitter `N_A` ($w = 1/2$ to `N_Pulse`, $w = 1/2, B = 20$ to LIF `N_B` ($\Theta = 10, \gamma = 0$) feeding back to `N_A`) | Deterministic echo train `[50, 5, 5, ..., 5]` (`absorbed = 95`), automatic Stage-3 dead-state flush (`unhandled = 5`, `held = 0`). |
| **Reversible Upkeep Shield & Rollback** | Continuous upkeep (`10/s`) + `REST` recoil on shatter vs `Cancel` rollback | Natural `DEPLETED` (`recoil = 0`), `Wake` shatter (`recoil = 30`), and `Cancel` clean rollback (`recoil = 0`, zero step/cascade). |
| **Dual-Stream Coincidence Gate** | Two sources (`spirit` + `lifespan`) → shared leaky LIF ($\Theta = 90, \gamma = 0.5$) | Single-source steady state $I/\gamma < \Theta$ prevents spam (`0`); staggered window $\Delta t = 0.5$ fires (`90`), $\Delta t = 5$ leaks (`0`). |

### Scenario 1: Multi-Measure Conversion Diamond and Throttled Sensor

**Topology & Mechanics**: A three-measure magic lexicon (`mana`, `fire`, `ice`) with indirect
conversion `fire → mana → ice` (via APSP) feeds a `mana` entry into a world sensor node whose
`FLOW`, `MATCH`, and `REST` exits drive shock, fire-heat, and ice-nova downstream actions.

**Verified Properties**:
- Discrete execution at $B = +\infty$ produces **identically equal** world effects (`shock = 56`,
  `heat = 14`, `nova = 3`, `unhandled = (21/2 mana, 3 fire, 1 ice)`) and `held = 0` as large
  finite bandwidth $B = 10^6$;
- Continuous execution ($B_{\text{in}} = 10$) maintains single persistent channels across ticks
  without close/reopen churn;
- Throttled continuous execution ($B_{\text{sensor}} = 4 < I = 10$) yields identical world state
  and `held = 6` across $1\times 1.0$, $2\times 0.5$, $4\times 0.25$, and interleaved $\Delta\tau = 0$ schedules.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact</code>)</summary>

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

**Verified Properties**:
- **Bare projectile**: consumes `9` for propulsion, emits `4` sparks via persistent `OUT(NONE)`, and
  releases `87` on wall impact (`9 + 4 + 87 = 100`, `status = FINISHED`);
- **Multi-target pierce (explicit chain & 1-node self-loop)**: sustains `heal = 8`, `propel = 12`,
  deals `36` to Enemy 1 and `44` to Enemy 2 (`8 + 12 + 36 + 44 = 100`);
- **Max-range & partial threshold detonation**: respects the sealed-buffer law while in flight and
  releases the full unspent pool cleanly upon channel close.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Examples.Ex2.ex2b_piercing_verified</code>)</summary>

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

**Verified Properties**:
- Merged loci carry both depositors' weights in a single `mergeLoci` call (`mergeCalls = 1`, `escrowStepCalls = 0` while waiting);
- **Deal settled**: waking and matching transfers all `100` to Recipient C (`status = FINISHED`);
- **Cancelled deal**: waking and closing returns `(60, 40)` proportionally to Depositors A and B;
- **Underfunded failure**: closing entries below $\Theta$ flushes the unreachable `60` dead-state balance back to Depositor A.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Examples.Ex3.ex3_all_three_scenarios_verified</code>)</summary>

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

**Verified Properties**:
- Core derives `topologyBandwidth = 10` for both entry `IN` and `N_Laser`, while the Adapter
  authoritatively sets $B_{\text{in}} = 15$;
- Silencing the caster at Tick 4 closes `IN` while keeping the Run `ACTIVE` until the internal pipe
  fully drains all `30` units (`laserOpens = 1`, zero channel thrash across empty/refill boundaries);
- In `EXACT_SUBSTEP` mode, intra-step threshold crossing at $\tau_0 \in (0, 1)$ propagates exact
  `remDt = 1 - τ₀` downstream (`0 < emitted < 10`), contrasting with `FIXED` mode (`emitted = 10`),
  while preserving exact ledger balance.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified</code>)</summary>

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

**Verified Properties**:
- Emits deterministic pulses `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]` (`absorbed = 95`);
- Once the remaining sub-threshold energy (`5` units, below $\Theta = 10$ after the final firing)
  can no longer fire and no upstream source remains live, Stage 3 flushes the dead-state remainder
  (`unhandled = 5`, `held = 0`) and terminates cleanly (`status = FINISHED`).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Examples.Ex5.ex5_echo_feedback_verified</code>)</summary>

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

**Verified Properties**:
- **Natural expiry**: pays `50` total upkeep, closes with `DEPLETED`, reverts `shieldActive = false`,
  and deals `0` recoil damage;
- **External shatter via `Wake`**: waking at $t = 2$ (both at $\Delta\tau = 0$ and
  $\Delta\tau = 1$) pays `20` upkeep, closes with `BY_WORLD`, reverts `shieldActive = false`, and
  routes the sealed `30` remainder into `bossRecoilDmg = 30`;
- **Explicit `Cancel`**: immediately closes with `CANCELLED`, reverts `shieldActive = false`,
  and triggers `0` recoil (zero `stepChannel` calls, zero downstream cascades).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Examples.Ex6.ex6_reversible_modulation_verified</code>)</summary>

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

**Verified Properties**:
- **Anti-spam resistance**: feeding only `spirit` repeatedly cannot reach $\Theta$ because its
  steady-state limit $I / \gamma$ remains strictly below $\Theta$ (`summonCount = 0`);
- **Dual-stream coincidence window**: staggered arrival within the temporal window ($\Delta t = 0.5\text{ s}$)
  crosses $\Theta$ and fires `summon` (`energy = 90`, merged provenance `["spirit", "lifespan"]`),
  whereas arrival outside the window ($\Delta t = 5\text{ s}$) leaks below threshold (`summonCount = 0`).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Examples.Ex7.ex7_coincidence_summon_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex7.ex7_coincidence_summon_verified :
  OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonCount = 1 ∧
    OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonEnergy = 90 ∧
      OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonTags = ["spirit", "lifespan"] ∧
        OGMR.Examples.Ex7.runStaggerOutsideWindow.world.summonCount = 0
```

</details>

---

*Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`). (Foundational Axioms Used: `propext`, `Classical.choice`, `Quot.sound`.)*
