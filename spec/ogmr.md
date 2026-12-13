# OGMR Core Protocol & Mathematical Specification (v0.9.0)

> Open Graph Measure Runtime — Authoritative Protocol Algebra, Boundary Coupling, and Conceptual World Model

OGMR is an **open-system continuous and discrete measure-flow runtime** that cleanly separates world-agnostic conservative flow-graph algebra from arbitrary external physics, magic, economy, or simulation worlds. This specification is structured into four self-contained parts: **Part I** defines the pure Core Engine algebra and internal dynamics; **Part II** defines Core-to-World boundary coupling, the unified three-exit equation, and the deterministic stepping runtime; **Part III** defines the conceptual World and Adapter mathematical model; and **Part IV** presents formally verified end-to-end reference scenarios alongside JSON interchange conventions.

Concrete C11 function signatures, memory ownership, verified 64-bit binary struct layouts, and **API-level Adapter callback restrictions** are specified in the companion document [c-api.md](c-api.md).

## Table of Contents

- [Formal Verification Summary](#formal-verification-summary)
- [Architectural Boundary Overview](#architectural-boundary-overview)
- [Part I: Pure Core-Engine Algebra and Internal Dynamics](#part-i-pure-core-engine-algebra-and-internal-dynamics)
  - [1.1 Lexicon Algebra and Canonical Conversion Routing](#11-lexicon-algebra-and-canonical-conversion-routing)
  - [1.2 Pure Surface Graph, Core IR Lowering, and Structural Invariants](#12-pure-surface-graph-core-ir-lowering-and-structural-invariants)
  - [1.3 Continuous Internal Dynamics and Causal Wave Ordering](#13-continuous-internal-dynamics-and-causal-wave-ordering)
- [Part II: Core-to-World Boundary Coupling and Runtime Semantics](#part-ii-core-to-world-boundary-coupling-and-runtime-semantics)
  - [2.1 Boundary Derivation, Topological Bandwidth, and Stream Continuity](#21-boundary-derivation-topological-bandwidth-and-stream-continuity)
  - [2.2 Unified Three-Exit Equation and Adversarial Safety Firewall](#22-unified-three-exit-equation-and-adversarial-safety-firewall)
  - [2.3 Open-System Conservation Ledger and Deterministic Runtime Lifecycle](#23-open-system-conservation-ledger-and-deterministic-runtime-lifecycle)
- [Part III: Conceptual World and Adapter Model](#part-iii-conceptual-world-and-adapter-model)
  - [3.1 Conceptual Adapter Contract, Convex Locus Space, and Coupled Continuity](#31-conceptual-adapter-contract-convex-locus-space-and-coupled-continuity)
- [Part IV: Reference Scenarios and JSON Interchange Conventions](#part-iv-reference-scenarios-and-json-interchange-conventions)
  - [4.1 Formally Verified End-to-End Scenarios](#41-formally-verified-end-to-end-scenarios)
  - [4.2 JSON Interchange Schemas and Conformance Test Suite](#42-json-interchange-schemas-and-conformance-test-suite)

## Formal Verification Summary

| Verification Dimension | Kernel-Reflected Result |
|---|---|
| Normative Declarations (`@[ogmr_spec]`) | `53` (`39` theorems) |
| Proved User Theorems (Public / Total) | `435` / `550` |
| Foundational Axioms Used | `propext`, `Classical.choice`, `Quot.sound` |
| JSON Schemas & Conformance Suite | 4 Draft 2020-12 schemas, 63 conformance vectors (15 lexicon + 19 graph + 29 runtime) |
| C11 Binary ABI Conformance | 38 function signatures, 7 32-bit enums, and 16 64-bit struct layouts locked by `_Static_assert` |

## Architectural Boundary Overview

The specification draws a strict boundary across three concerns: **pure Core internals** (completely independent of any external world), **Core-to-World boundary coupling** (unidirectional measure channels, the unified three-exit equation, and the open-system conservation ledger), and the **conceptual World-Adapter model** (convex locus geometry, dimensional soundness, and continuous world semigroups).

```mermaid
flowchart LR
  subgraph Core["Part I: Pure Core Engine Internals"]
    Lex["Lexicon Algebra & Canonical APSP"]
    IR["Surface Graph -> Core IR Lowering"]
    Dyn["Skorokhod Pipes & LIF Dynamics"]
    Lex --> IR --> Dyn
  end
  subgraph Coupling["Part II: Core-to-World Boundary Coupling"]
    Bnd["Auto-IN Derivation & Topo Bandwidth"]
    Exit["Three-Exit Equation & Safety Firewall"]
    Run["Conservation Ledger & Stage 0..3 Runtime"]
    Bnd --> Exit --> Run
  end
  subgraph World["Part III: Conceptual World & Adapter Model"]
    Adp["Graph-Orthogonal Adapter"]
    Loc["Convex Locus Space & Barycenter Merge"]
    Cont["Continuous World Semigroup Coupling"]
    Adp --- Loc --- Cont
  end
  Core <--> Coupling <--> World
```

> **Separation from the C11 API Specification**: This document specifies host-language-independent protocol invariants, mathematics, and conceptual world semantics. Concrete C11 handle lifetimes, callback stack-frame scope rejection codes, per-Run non-reentrancy status codes, and IEEE-754 sanitization diagnostics live in [c-api.md](c-api.md).

---

## Part I: Pure Core-Engine Algebra and Internal Dynamics

This part specifies every purely internal mathematical structure of the OGMR kernel without referencing any external world or adapter behavior: closed measure lexicons, pure directed flow graphs lowered into Core IR, and continuous semigroup dynamics of finite-bandwidth pipes and leaky integrate-and-fire (LIF) accumulators.

### 1.1 Lexicon Algebra and Canonical Conversion Routing

A Lexicon fixes the closed set of scalar measures, concept signatures, and directed lossy conversion edges, statically rejecting all arbitrage cycles at build time.

#### Parameter Ranges and Clamping

Concept parameter domains are closed, non-empty intervals $[\text{lo}, \text{hi}] \subseteq [-\infty, +\infty]$
allowing single-sided or double-sided unbounded endpoints (`none` denotes $-\infty$ on `lo` and $+\infty$
on `hi`, matching `-INFINITY` / `+INFINITY` in C11 and `null` / omitted bounds in JSON).
Whenever a graph node supplies finite parameter values, Core clamps each parameter into its
concept's validated `ParamRange` during graph compilation.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.ParamRange</code>)</summary>

```lean
structure OGMR.ParamRange where
  lo : Option Rat
  hi : Option Rat
```

</details>

#### Measures, Concepts, and Conversion Edges

A Lexicon defines the closed vocabulary of scalar **Measures** (each with a unique non-empty
UTF-8 name within the Measure namespace), **Concepts** (each with a unique non-empty UTF-8 name
within the separate Concept namespace, an optional bound Measure, and an ordered list of parameter
ranges), and directed **Conversions** `(u → v, rate > 0, 0 ≤ loss < 1)`.

When a conversion hop transfers $\mu$ units of $u$ to $v$:
- $(1 - \text{loss}) \cdot \mu$ leaves $u$ via `convOut(u)`;
- $\text{loss} \cdot \mu$ dissipates directly as unhandled measure of $u$ (`unhandled(u)`);
- $\text{rate} \cdot \mu$ enters $v$ via `convIn(v)`.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.Lexicon</code>)</summary>

```lean
structure OGMR.Lexicon (nM : Nat) (nC : Nat) where
  measureNames : Fin nM → String
  converts : List (OGMR.ConvEdge nM Rat)
  concepts : Fin nC → OGMR.ConceptDef nM
```

</details>

#### Multi-Source Import and Symbol Resolution

Cross-domain Lexicon composition works by importing existing Lexicons from the same Context
into a merged Lexicon builder and adding bridge conversions:

- **Diamond Idempotency**: importing the same Lexicon (and therefore the same Context-unique
  Measure/Concept IDs) through multiple diamond branches is an exact idempotent merge.
- **Namespace Conflict Rejection**: distinct Context IDs colliding on the same name within the
  Measure namespace or within the Concept namespace are rejected atomically (`ALREADY_EXISTS`),
  leaving the builder unmodified.
- **Exact Name Resolution**: because names are unique per namespace, exact UTF-8 symbol lookups
  (`ogmrLexiconFindMeasure` / `ogmrLexiconFindConcept`) uniquely resolve every registered symbol.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.lexiconBuilderImport_diamond_idempotent</code>)</summary>

```lean
theorem OGMR.lexiconBuilderImport_diamond_idempotent :
  ∀ (dst base merged : OGMR.LexiconBuilderState),
    OGMR.lexiconBuilderImport dst base = Except.ok merged →
      OGMR.WellFormedBuilder merged →
        (∀ (m1 : OGMR.RawMeasureDef),
            m1 ∈ merged.measures →
              ∀ (m2 : OGMR.RawMeasureDef),
                m2 ∈ base.measures → m1.id = m2.id → m1.name = m2.name) →
          (∀ (c1 : OGMR.RawConceptDef),
              c1 ∈ merged.concepts →
                ∀ (c2 : OGMR.RawConceptDef),
                  c2 ∈ base.concepts → c1.id = c2.id → c1.name = c2.name) →
            OGMR.lexiconBuilderImport merged base = Except.ok merged
```

</details>

#### Global No-Arbitrage Equivalence

**Global No-Arbitrage Equivalence**: A Lexicon's conversion graph admits a strictly positive
unit-consistent measure valuation $V : M \to \mathbb{R}_{>0}$ satisfying
$V(v) \cdot \text{rate}(e) \le (1 - \text{loss}(e)) \cdot V(u)$ on every directed conversion edge
$e = (u \to v)$ (with $\text{rate}(e) > 0$ and $0 \le \text{loss}(e) < 1$) **if and only if**
every directed cycle $c$ satisfies:

$$\prod_{e \in c} \frac{\text{rate}(e)}{1 - \text{loss}(e)} \le 1$$

Because every factor $1 - \text{loss}(e) \in (0, 1]$, this implies $\prod_{e \in c} \text{rate}(e) \le \prod_{e \in c} (1 - \text{loss}(e)) \le 1$,
so no cyclic sequence of conversions can create measure out of nothing. Core decides this condition
globally at Lexicon build time via Bellman-Ford relaxation.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.theorem2_no_arbitrage_iff</code>)</summary>

```lean
theorem OGMR.theorem2_no_arbitrage_iff :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {n : Nat}
    (edges : List (OGMR.ConvEdge n α)),
    (∀ (e : OGMR.ConvEdge n α), e ∈ edges → OGMR.ValidEdge e) →
      ((∃ val, OGMR.IsValidValuation edges val) ↔
        ∀ {s : Fin n} (c : OGMR.Walk edges s s),
          OGMR.LinearOrderedField.le (OGMR.walkGain c) OGMR.LinearOrderedField.one)
```

</details>

#### Multi-Hop Conversion Lyapunov Monotonicity

Along any valid multi-hop measure conversion path $p : s \leadsto t$, the sum of the
valued cumulative conversion waste across intermediate hops plus the valued output quantity at $t$
never exceeds the initial valued input at $s$:

$$\text{waste}_V(p, \mu) + V(t) \cdot \mu_{\text{out}} \le V(s) \cdot \mu$$

Thus measure conversions act as a strict Lyapunov monotone functional over the Lexicon.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.theorem2_multihop_lyapunov_monotone</code>)</summary>

```lean
theorem OGMR.theorem2_multihop_lyapunov_monotone :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {n : Nat}
    {edges : List (OGMR.ConvEdge n α)} {val : Fin n → α},
    OGMR.IsValidValuation edges val →
      ∀ {s t : Fin n} (p : OGMR.Walk edges s t) (mu : α),
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero mu →
          (∀ (e : OGMR.ConvEdge n α), e ∈ edges → OGMR.ValidEdge e) →
            OGMR.LinearOrderedField.le
              (OGMR.LinearOrderedField.add (OGMR.hopWasteVal val p mu)
                (OGMR.LinearOrderedField.mul (val t) (OGMR.hopFinalMu p mu)))
              (OGMR.LinearOrderedField.mul (val s) mu)
```

</details>

#### Canonical 4-Tuple All-Pairs Conversion Routing

Once a Lexicon passes the global no-arbitrage check, Core precomputes a canonical optimal
conversion route between every reachable ordered pair of measures $(u, v)$ by maximizing the
4-tuple lexicographic objective over all directed walks:

1. **Maximum cumulative conversion rate** $\prod_e \text{rate}(e)$ (primary);
2. **Minimum total dissipation loss** — equivalently, maximum cumulative retention $\prod_e (1 - \text{loss}(e))$;
3. **Minimum hop count** $|w|$;
4. **Lexicographically smallest measure-ID vertex sequence** (guaranteeing import-order-independent
   determinism when metrics tie).

Self-routes $(m, m)$ are always the zero-hop identity (`rateProd = 1`, `retentionProd = 1`, `hops = 0`).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.compileApsp_complete_and_optimal</code>)</summary>

```lean
theorem OGMR.compileApsp_complete_and_optimal :
  ∀ {nM : Nat} (edges : List (OGMR.ConvEdge nM Rat)),
    OGMR.validateConversions edges = true →
      ∀ (u v : Fin nM),
        ((OGMR.compileApsp edges u v).isSome = true ↔ Nonempty (OGMR.Walk edges u v)) ∧
          ∀ (w : OGMR.Walk edges u v),
            ∃ rt,
              OGMR.compileApsp edges u v = some rt ∧
                OGMR.routeBetter (OGMR.routeOfWalk w) rt = false
```

</details>

### 1.2 Pure Surface Graph, Core IR Lowering, and Structural Invariants

Authors express flow topologies as pure directed multigraphs $G = (V, E)$; the compiler losslessly lowers them into three orthogonal Core IR node variants and proves every zero-latency cycle strictly contractive.

#### Pure G = (V, E) Graph Surface and Exit Discipline

Surface flow graphs are pure directed multigraphs $G = (V, E)$ with zero explicit port
declarations, zero sentinel `WORLD` edges, and zero boundary bandwidth fields.

- Each node carries `(measure, threshold Θ ≥ 0, leak γ ≥ 0, conceptId?, params[])`.
- Each internal channel `(fromNode, toNode, exit?, weight ∈ [0, 1], B ∈ (0, +∞])` connects two
  internal nodes strictly within $V$ with strictly positive bandwidth $B > 0$.
- **Exit Discipline**: nodes without a concept (`conceptId = none`) emit edges with `exit = none`;
  nodes with a concept (`conceptId = some c`) partition outgoing edges across three disjoint exits:
  `flow` (static pre-split), `match_` (contact/target coupling), and `rest` (residual complement).

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.FlowGraph</code>)</summary>

```lean
structure OGMR.FlowGraph (nM : Nat) (nC : Nat) (nV : Nat) where
  nodes : Fin nV → OGMR.NodeDef nM nC
  edges : List (OGMR.EdgeDef nV)
```

</details>

#### Algebraically Pure Core IR and Deterministic Lowering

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

#### Static Validation and Well-Typed Lowering Soundness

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

#### Contractive Zero-Latency Subgraph Guarantee

Consider the zero-latency subgraph $G_0$ consisting of all positive-weight edges with
$B = +\infty$ leaving internal nodes (or `FLOW` exits of world-action nodes). Static validation
enforces via strongly connected component spectral analysis that **every** non-empty directed cycle
in $G_0$ is strictly contractive (cumulative weight $\times$ conversion-rate product strictly $< 1$).
Consequently, lossless infinite-bandwidth feedback loops are rejected at compile time, and all
permitted zero-latency feedback cycles converge geometrically to zero.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.validateGraph_zeroLatencyCycles_contractive</code>)</summary>

```lean
theorem OGMR.validateGraph_zeroLatencyCycles_contractive :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      ∀ {u : Fin nV} (c : OGMR.ZeroWalk clex g u u),
        1 ≤ OGMR.zeroWalkLen c → OGMR.zeroWalkGain c < 1
```

</details>

#### Modular Pattern and Composition Flattening Transparency

Reusable modular subgraphs (`Pattern`, permitting zero auto-`IN` entries) and multi-instance
`Composition`s flatten losslessly into a single pure Core IR graph with zero runtime overhead and
zero origin-ID leakage. Wrapping any standalone Pattern in a single-instance wire-free Composition
produces the identically equal Core IR and identically equal `(world, run)` trajectories across
every World, Adapter, configuration, and execution schedule.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.composition_single_instance_runtime_equiv</code>)</summary>

```lean
theorem OGMR.MetaTheorems.composition_single_instance_runtime_equiv :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (p : OGMR.Pattern nM nC nV),
    OGMR.validateGraph clex p.toFlowGraph = true →
      ∀ {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
        (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
        (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
        have comp := { instances := [{ nV := nV, pattern := p }], wires := [] };
        ∀ (cg : OGMR.CoreGraph nM nC (2 * OGMR.compTotalNodes comp.instances)),
          OGMR.compileComposition clex comp = some cg →
            have rComp :=
              OGMR.runStepsCore clex cg adp cfg
                (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
            have rDir :=
              OGMR.runStepsCore clex (OGMR.lowerGraph clex p.toFlowGraph) adp cfg
                (OGMR.createRunCore (OGMR.lowerGraph clex p.toFlowGraph) w0 initLocus
                  sourceTag runId)
                schedule;
            rComp.world = rDir.world
```

</details>

#### Parallel-Edge Linear Superposition

For any non-negative sub-Markovian weights $w_1, w_2 \ge 0$ with $w_1 + w_2 \le 1$, splitting
flow across parallel internal edges $(w_1, w_2)$ produces the exact same total allocated measure
$(w_1 + w_2) \cdot \Delta q$ and exact same remainder $(1 - (w_1 + w_2)) \cdot \Delta q$ as a single
merged edge of weight $w_1 + w_2$ in both internal edge allocation and `FLOW` pre-splitting.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.parallel_edge_superposition_equiv</code>)</summary>

```lean
theorem OGMR.MetaTheorems.parallel_edge_superposition_equiv :
  ∀ {nCV : Nat} (e1 e2 eMerged : OGMR.CoreEdge nCV) (w1 w2 dq : Rat),
    0 ≤ w1 →
      0 ≤ w2 →
        w1 + w2 ≤ 1 →
          e1.weight = w1 →
            e2.weight = w2 →
              eMerged.weight = w1 + w2 →
                List.foldl (fun acc p => acc + p.snd) 0
                      (OGMR.allocateEdges [e1, e2] dq).fst =
                    List.foldl (fun acc p => acc + p.snd) 0
                      (OGMR.allocateEdges [eMerged] dq).fst ∧
                  (OGMR.allocateEdges [e1, e2] dq).snd =
                      (OGMR.allocateEdges [eMerged] dq).snd ∧
                    List.foldl (fun acc p => acc + p.snd) 0
                        (OGMR.allocateFlow [e1, e2] dq) =
                      List.foldl (fun acc p => acc + p.snd) 0
                        (OGMR.allocateFlow [eMerged] dq)
```

</details>

### 1.3 Continuous Internal Dynamics and Causal Wave Ordering

Finite-bandwidth internal pipes and threshold accumulators share a continuous-time semigroup foundation guaranteeing exact step-subdivision invariance and non-oscillatory numerical stability.

#### Skorokhod Finite-Bandwidth Queue Semigroup

For every continuously fed finite-bandwidth Skorokhod pipe (arbitrary initial buffer $Q_0 \ge 0$,
constant inflow rate $I \ge 0$, finite bandwidth $b \ge 0$, covering both saturated $I \ge b$ and
draining $I < b$ regimes), executing **Refill-Then-Slice** ($Q_{\text{in}} = Q + I \cdot \Delta\tau$,
$\Delta q = \min(Q_{\text{in}}, b \cdot \Delta\tau)$, $q' = Q_{\text{in}} - \Delta q$) across any
two-part subdivision $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ yields the **exact** same cumulative
emitted measure ($\Delta q_1 + \Delta q_2 = \Delta q_T$) and final buffer ($q_2 = q_T$) as a single
step of duration $\Delta\tau_1 + \Delta\tau_2$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Continuity.theorem_open_queue_semigroup_invariance</code>)</summary>

```lean
theorem OGMR.Continuity.theorem_open_queue_semigroup_invariance :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 I b dt₁ dt₂ : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
              have Q1in :=
                OGMR.LinearOrderedField.add Q0 (OGMR.LinearOrderedField.mul I dt₁);
              have dq1 := OGMR.sliceQty Q1in dt₁ (OGMR.Bandwidth.finite b);
              have q1 := OGMR.LinearOrderedField.sub Q1in dq1;
              have Q2in :=
                OGMR.LinearOrderedField.add q1 (OGMR.LinearOrderedField.mul I dt₂);
              have dq2 := OGMR.sliceQty Q2in dt₂ (OGMR.Bandwidth.finite b);
              have q2 := OGMR.LinearOrderedField.sub Q2in dq2;
              have QTin :=
                OGMR.LinearOrderedField.add Q0
                  (OGMR.LinearOrderedField.mul I (OGMR.LinearOrderedField.add dt₁ dt₂));
              have dqTot :=
                OGMR.sliceQty QTin (OGMR.LinearOrderedField.add dt₁ dt₂)
                  (OGMR.Bandwidth.finite b);
              have qTot := OGMR.LinearOrderedField.sub QTin dqTot;
              OGMR.LinearOrderedField.add dq1 dq2 = dqTot ∧ q2 = qTot
```

</details>

#### Cascaded Multi-Stage Pipe Semigroup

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

#### Continuous Leaky Integrate-and-Fire (LIF) Dynamics

Sub-threshold accumulator nodes with threshold $\Theta > 0$ and leak rate $\gamma \ge 0$ obey
the continuous Leaky Integrate-and-Fire (LIF) differential equation:

$$\frac{dA}{d\tau} = I - \gamma A, \qquad A(\Delta\tau) = \alpha(\gamma\Delta\tau)\,A(0) + \beta(\gamma\Delta\tau)\,I\,\Delta\tau$$

where $\alpha(x) = e^{-x}$ and $\beta(x) = \frac{1 - \alpha(x)}{x}$ (with $\alpha(0) = \beta(0) = 1$).
For any multiplicative decay factors $\alpha_1 \cdot \alpha_2 = \alpha_{1+2}$, the state update and
integrated leak satisfy exact semigroup invariance across $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$.
In `EXACT_SUBSTEP` mode, whenever continuous inflow causes $A(\tau)$ to cross $\Theta$ intra-step at
$\tau_0 \in [0, \Delta\tau]$, the engine splits the interval at $\tau_0$, emits the discrete pulse $\Theta$
with exact remaining duration $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$, and preserves exact
conservation across both sub-intervals.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Continuity.theorem_lif_semigroup_invariance</code>)</summary>

```lean
theorem OGMR.Continuity.theorem_lif_semigroup_invariance :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (gamma I A0 dt₁ dt₂ a1 a2 : α),
    gamma ≠ OGMR.LinearOrderedField.zero →
      have A1 := OGMR.Continuity.lifNext gamma I A0 a1;
      have A2 := OGMR.Continuity.lifNext gamma I A1 a2;
      have L1 := OGMR.Continuity.lifLeak gamma I A0 dt₁ a1;
      have L2 := OGMR.Continuity.lifLeak gamma I A1 dt₂ a2;
      have AT := OGMR.Continuity.lifNext gamma I A0 (OGMR.LinearOrderedField.mul a1 a2);
      have LT :=
        OGMR.Continuity.lifLeak gamma I A0 (OGMR.LinearOrderedField.add dt₁ dt₂)
          (OGMR.LinearOrderedField.mul a1 a2);
      A2 = AT ∧ OGMR.LinearOrderedField.add L1 L2 = LT
```

</details>

#### Monotone L-Stable Padé [0/3] Decay Kernel

The default exact-rational LIF decay kernel uses the `[0/3]` Padé approximant to $e^{-x}$:

$$\alpha(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}, \qquad \beta(x) = \frac{1 - \alpha(x)}{x} = \frac{1 + \frac{x}{2} + \frac{x^2}{6}}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$$

For every $x = \gamma\Delta\tau > 0$, both $\alpha(x)$ and $\beta(x)$ lie strictly in $(0, 1)$,
are strictly decreasing in $x$, and satisfy the L-stability bound $\alpha(x) < \frac{1}{1+x} \to 0$
as $x \to +\infty$ with zero oscillation or sign-flip rebound.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.pade03_l_stable</code>)</summary>

```lean
theorem OGMR.pade03_l_stable :
  ∀ {x : Rat}, 0 < x → OGMR.pade03Alpha x < 1 / (1 + x)
```

</details>

#### Condensation-DAG Causal Wave Ordering

During Stage 2, ready internal buffers (`IntBuf`) and open output channels (`OutCh`) advance in
strict **condensation-DAG causal rank order**:

$$\text{rank}(\text{OutCh}(u)) = 2\,r(u) \;<\; \text{rank}(\text{IntBuf}(u \to v)) = 2\,r(u) + 1 \;<\; \text{rank}(\text{OutCh}(v)) = 2\,r(v)$$

across every inter-SCC edge $(u \to v)$. Upstream stages therefore refill downstream buffers before
downstream stages slice within the same tick, achieving multi-tick time-step invariance while
preserving double-buffering across strongly connected feedback cycles.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.stage2_causal_rank_strict_order</code>)</summary>

```lean
theorem OGMR.MetaTheorems.stage2_causal_rank_strict_order :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) (ce1 ce2 : OGMR.CoreEdge nCV),
    OGMR.coreTopoRank cg ce1.fromNode < OGMR.coreTopoRank cg ce1.toNode →
      ce2.fromNode = ce1.toNode →
        OGMR.coreNodeStage2Rank cg ce1.fromNode < OGMR.coreEdgeStage2Rank cg ce1 ∧
          OGMR.coreEdgeStage2Rank cg ce1 < OGMR.coreNodeStage2Rank cg ce1.toNode ∧
            OGMR.coreEdgeStage2Rank cg ce1 < OGMR.coreEdgeStage2Rank cg ce2
```

</details>

---

## Part II: Core-to-World Boundary Coupling and Runtime Semantics

This part defines how a compiled Core graph exchanges scalar measure with an external world through unidirectional boundary channels: automatic boundary derivation, stream continuity, the unified three-exit equation, adversarial safety clamping, the global open-system ledger, and the deterministic four-stage step pipeline.

### 2.1 Boundary Derivation, Topological Bandwidth, and Stream Continuity

Boundary channels require zero manual port declarations: automatic `IN` entries and transitive topological bandwidth hints are derived deterministically from graph structure, while algebraic `StreamKey` identity prevents open/close chattering across continuous steps.

#### Automatic Entry Deduction and Canonical Opening Order

Every concept-less node with total internal in-degree $0$ automatically becomes an entry `IN`
channel when compiling a runnable graph. To ensure deterministic, authoring-order-independent
opening on Tick 1, Core sorts all automatic `IN` entries by a canonical topological signature
derived strictly from graph structure, measures, concepts, weights, and bandwidths. Under any graph
isomorphism $\pi : G_1 \cong G_2$ with distinct entry signatures, the opened entry sequence is
strictly equivariant ($\text{entries}(G_2) = \pi(\text{entries}(G_1))$) and opens the exact same
sequence of entry measures.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant</code>)</summary>

```lean
theorem OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g1 g2 : OGMR.FlowGraph nM nC nV)
    (π : Fin nV → Fin nV),
    OGMR.FlowGraphIso g1 g2 π →
      (List.map (OGMR.topoSig clex g1 nV) (OGMR.autoInNodes g1)).Nodup →
        OGMR.canonicalAutoInNodes clex g2 = List.map π (OGMR.canonicalAutoInNodes clex g1)
```

</details>

#### Transitive Unit-Consistent Topological Bandwidth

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

#### Topological Bandwidth Invariance Under Structural Refactoring

Structural refactorings that do not change effective capacity leave Core-derived
`topologyBandwidth` strictly invariant:

- Splicing a stateless `.router` node between an entry and a world-action node (`b₁` followed by
  `b₂`) yields the exact same `topoInBandwidth` and `topoOutBandwidth` (`min(b₁, b₂)`) as a single
  direct edge of bandwidth `min(b₁, b₂)`.
- Authoring a combined threshold-and-concept surface node `Node(Θ > 0, γ, concept c)` yields the
  exact same entry and exit `topologyBandwidth` as the explicit two-node form
  `Lif(Θ > 0, γ) →(B = +∞) WorldOut(c)`.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.stateless_router_splice_topoB_invariant</code>)</summary>

```lean
theorem OGMR.MetaTheorems.stateless_router_splice_topoB_invariant :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC) (m : Fin nM) (c : Fin nC)
    (ps : List Rat) (b1 b2 : OGMR.Bandwidth Rat),
    OGMR.topoInBandwidth clex (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
        OGMR.topoInBandwidth clex
          (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2)) ⟨0, ⋯⟩ ∧
      OGMR.topoOutBandwidth clex (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2)
            ⟨2, ⋯⟩ =
          OGMR.topoOutBandwidth clex
            (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2)) ⟨1, ⋯⟩ ∧
        OGMR.topoInBandwidth clex (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2)
            ⟨0, ⋯⟩ =
          OGMR.bwMin b1 b2
```

</details>

#### Continuous Stream Identity and Channel Persistence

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
  | matchSlot : OGMR.StreamKey → Nat → OGMR.StreamKey
```

</details>

### 2.2 Unified Three-Exit Equation and Adversarial Safety Firewall

Every active boundary channel settles `FLOW`, absorption, `MATCH`, `REST`, and sealed buffered measure $q_{\text{after}}$ through a single closed-form equation guarded by unconditional sanitization against arbitrary external inputs.

#### Unified 3-Exit Equation and Sealed-Buffer Law

For any buffered measure $Q \ge 0$, time increment $\Delta\tau \ge 0$, static pre-split fraction
$W_{\text{flow}} \in [0, 1]$, consumed amount $c \in [0, (1 - W_{\text{flow}})\Delta q]$,
normalized match gains $g_k \ge 0$ ($\sum_k g_k \le 1$), effective bandwidth $B \in [0, +\infty]$,
and close flag $\text{closing} \in \{\text{false}, \text{true}\}$, a single boundary channel step
computes:

$$\Delta q = \begin{cases} \min(Q, B \cdot \Delta\tau) & B < +\infty \\ Q & B = +\infty \end{cases}, \qquad q_{\text{after}} = Q - \Delta q$$
$$\mu_{\text{flow}} = W_{\text{flow}} \cdot \Delta q, \qquad \text{budget} = (1 - W_{\text{flow}}) \cdot \Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{if } \neg\text{closing}\; (q_{\text{after}} \text{ remains sealed}) \\ r_{\text{slice}} + q_{\text{after}} & \text{if } \text{closing}\; (q_{\text{next}} = 0) \end{cases}$$
$$\mu_{\text{match}, k} = g_k \cdot P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) \cdot P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{if } \neg\text{closing} \\ 0 & \text{if } \text{closing} \end{cases}$$

While the channel remains open, the remaining buffer $q_{\text{after}}$ is unconditionally sealed
from the Adapter and downstream exits; only on channel close is $q_{\text{after}}$ released into the
exit pool $P$.

<details>
<summary>Formal Lean 4 Declaration (def <code>OGMR.channelStep</code>)</summary>

```lean
def OGMR.channelStep :
  {α : Type} →
    [F : OGMR.LinearOrderedField α] →
      α → α → α → α → List α → OGMR.Bandwidth α → Bool → OGMR.ChannelStepOut α
```

</details>

#### Exact Single-Step Conservation and Unconnected Routing

Every step of the unified 3-exit equation conserves buffered measure identically for both
open steps and terminal close steps:

$$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$$

Furthermore, any sub-Markovian unallocated weight on outgoing `MATCH` or `REST` edges
($1 - W_{\text{match}}$ or $1 - W_{\text{rest}}$) routes directly to terminal unhandled dissipation
without altering `FLOW` allocation or double-spending measure.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.theorem1_conservation</code>)</summary>

```lean
theorem OGMR.theorem1_conservation :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt w_flow consumed : α) (gains : List α)
    (B : OGMR.Bandwidth α) (closing : Bool),
    have out := OGMR.channelStep Q dt w_flow consumed gains B closing;
    OGMR.LinearOrderedField.add
        (OGMR.LinearOrderedField.add
          (OGMR.LinearOrderedField.add (OGMR.LinearOrderedField.add out.mu_flow consumed)
            (OGMR.sumList out.mu_matches))
          out.mu_rest)
        out.q_next =
      Q
```

</details>

#### Finite-to-Infinite Bandwidth Continuity and Lipschitz Stability

Finite and infinite bandwidths form a single continuous family with no semantic chasm:
whenever a finite bandwidth satisfies $b \cdot \Delta\tau \ge Q$, `channelStep` with finite
bandwidth $b$ produces the **exact** same outputs as $B = +\infty$. For smaller finite bandwidths,
the sliced quantity $\Delta q(b)$ is monotonically non-decreasing and Lipschitz continuous in $b$
with $|\Delta q(b_2) - \Delta q(b_1)| \le |b_2 - b_1| \cdot \Delta\tau$. Moreover, unconditional
open-step sealing of $q_{\text{after}}$ prevents threshold jump discontinuities at $b = Q / \Delta\tau$
that would arise from conditional branching on $q_{\text{after}} = 0$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.theorem1_exact_limit_at_large_B</code>)</summary>

```lean
theorem OGMR.theorem1_exact_limit_at_large_B :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt w_flow consumed : α) (gains : List α)
    (b : α) (closing : Bool),
    OGMR.LinearOrderedField.le Q (OGMR.LinearOrderedField.mul b dt) →
      OGMR.channelStep Q dt w_flow consumed gains (OGMR.Bandwidth.finite b) closing =
        OGMR.channelStep Q dt w_flow consumed gains OGMR.Bandwidth.infinite closing
```

</details>

#### Adversarial Safety and Proportional Gain Normalization

Even when an arbitrary or misbehaving Adapter returns out-of-range bandwidths, negative or
excessive consumption, or match gains whose sum exceeds $1$, Core sanitization (clamping $b \ge 0$,
$\Delta\tau \ge 0$, $W_{\text{flow}} \in [0, 1]$, $c \in [0, \text{budget}]$, and proportionally
normalizing match gains whenever $\sum_k \max(0, g_k) > 1$ while preserving pairwise ratios)
unconditionally guarantees:

1. Non-negativity of every output component ($\mu_{\text{flow}}, c', \mu_{\text{match}, k}, \mu_{\text{rest}}, q_{\text{next}} \ge 0$);
2. Exact measure conservation ($\mu_{\text{flow}} + c' + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$);
3. Strict open-step bandwidth cap: total measure emitted during an open step never exceeds
   $\max(0, b) \cdot \max(0, \Delta\tau)$ and $q_{\text{next}} = q_{\text{after}}$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.theorem1_adversarial_open_safety</code>)</summary>

```lean
theorem OGMR.theorem1_adversarial_open_safety :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt rawWFlow rawConsumed b : α)
    (rawGains : List α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q →
      have res :=
        OGMR.sanitizedChannelStep Q dt rawWFlow rawConsumed rawGains
          (OGMR.Bandwidth.finite b) false;
      have out := res.fst;
      have c' := res.snd;
      have cap :=
        OGMR.LinearOrderedField.mul (OGMR.fclampNonneg b) (OGMR.fclampNonneg dt);
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_flow ∧
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero c' ∧
          (∀ (m : α),
              m ∈ out.mu_matches →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero m) ∧
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_rest ∧
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.q_next ∧
                OGMR.LinearOrderedField.le
                    (OGMR.LinearOrderedField.add
                      (OGMR.LinearOrderedField.add
                        (OGMR.LinearOrderedField.add out.mu_flow c')
                        (OGMR.sumList out.mu_matches))
                      out.mu_rest)
                    cap ∧
                  OGMR.LinearOrderedField.add
                        (OGMR.LinearOrderedField.add
                          (OGMR.LinearOrderedField.add
                            (OGMR.LinearOrderedField.add out.mu_flow c')
                            (OGMR.sumList out.mu_matches))
                          out.mu_rest)
                        out.q_next =
                      Q ∧
                    out.q_next = out.q_after
```

</details>

#### Collision-Close Discretization Convergence

When an open finite-bandwidth channel closes mid-flight upon an external collision event
(`closing = true`, $g = 1$), the excess measure released into the collision pool $P = r_{\text{slice}} + q_{\text{after}}$
above the instantaneous remaining buffer $q_{\text{after}}$ satisfies:

$$0 \le P - q_{\text{after}} \le (1 - W_{\text{flow}}) \cdot b \cdot \Delta\tau$$

guaranteeing $O(\Delta\tau) \to 0$ convergence to the continuous collision limit as $\Delta\tau \to 0$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Continuity.theorem_collision_step_discretization_bound</code>)</summary>

```lean
theorem OGMR.Continuity.theorem_collision_step_discretization_bound :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q b dt w_flow consumed : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
          OGMR.LinearOrderedField.le w_flow OGMR.LinearOrderedField.one →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero consumed →
              OGMR.LinearOrderedField.le consumed
                  (OGMR.LinearOrderedField.mul
                    (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one w_flow)
                    (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b))) →
                have out :=
                  OGMR.channelStep Q dt w_flow consumed [OGMR.LinearOrderedField.one]
                    (OGMR.Bandwidth.finite b) true;
                have P := OGMR.LinearOrderedField.add out.r_slice out.q_after;
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero
                    (OGMR.LinearOrderedField.sub P out.q_after) ∧
                  OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.sub P out.q_after)
                    (OGMR.LinearOrderedField.mul
                      (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one w_flow)
                      (OGMR.LinearOrderedField.mul b dt))
```

</details>

### 2.3 Open-System Conservation Ledger and Deterministic Runtime Lifecycle

The runtime anchors exact open-system conservation using live physical held mass (`held`) and drives inflow, synchronous cascades, condensation-DAG causal waves, coalesced persistent dissipation sinks, and clean termination across Stages 0..3.

#### Open-System Conservation Ledger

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

#### Four-Stage Deterministic Step Pipeline and Inductive Invariant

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

#### Normal Termination, Dead-State Flush, and Zero Held Measure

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

#### Immediate Cancellation and Reversible Rollback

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

#### Immediate Rejection on Open and Zero-Bandwidth Entry Closure

Two immediate-close boundary rules prevent unnecessary callbacks and zombie liveness stalls:

1. **Immediate Close on `OUT(concept)` Open**: If the Adapter closes a channel inside `openChannel`
   (e.g., an invalid target or full resistance), Core skips `stepChannel` completely (zero `FLOW`,
   zero absorption), routes the arriving measure $Q$ directly through `REST` (or terminal dissipation
   if unconnected), and immediately invokes `closeChannel(BY_WORLD)`.
2. **Immediate Closure of Zero-Bandwidth `IN` Entries**: If `openChannel` returns effective bandwidth
   $B_{\text{eff}} = 0$ (including clamped negative or `NaN` returns) for an automatic `IN` entry,
   Core immediately closes that `IN` channel with `BY_WORLD` so a zero-capacity source never leaves
   the Run stranded in `ACTIVE` forever. (Returning $B_{\text{eff}} = +\infty$ without closing keeps
   an entry stream open as a continuous supply.)

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.engine_openClose_skips_concept_step</code>)</summary>

```lean
theorem OGMR.engine_openClose_skips_concept_step :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts) (conceptId : Fin nC)
    (params : List Rat) (topoB : OGMR.Bandwidth Rat) (tickDt : Rat),
    have res := OGMR.vrFeedHeadToOutCh adp vr htok conceptId params topoB tickDt;
    have resNoStep :=
      OGMR.vrFeedHeadToOutCh (OGMR.adapterNoConceptStep adp) vr htok conceptId params
        topoB tickDt;
    res.world = resNoStep.world ∧
      res.run = resNoStep.run ∧
        ∀ (m : Fin nM), (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed
```

</details>

#### Unrefusable Terminal Dissipation Sink and Per-Tick Coalescing

Continuous unhandled dissipation (such as LIF decay leakage, continuous conversion loss, or
unconnected continuous `MATCH`/`REST` spill) shares a persistent terminal `OUT(NONE)` channel keyed
by stream origin. All chunks arriving at the same persistent sink within a tick coalesce via
`mergeLoci` and flush in **at most one `stepChannel` invocation per channel per tick** at the end
of Stage 2, leaving zero un-flushed backlog and never allowing the Adapter to refuse delivery.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick</code>)</summary>

```lean
theorem OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    (OGMR.MetaTheorems.flushedUnhandledChannels vr.run).Nodup ∧
      ∀ (u : OGMR.UnhandledChState nM Locus),
        u ∈ (OGMR.vrFlushPersistentUnhandled adp vr).run.unhandledChs →
          (!u.closed) = true → u.pendingAmt ≤ 0
```

</details>

#### Multi-Measure Unit-Rescaling Homogeneity and Scale-Invariant Dust Termination

Every Core numerical operator is positively 1-homogeneous with respect to arbitrary unit
rescaling $m \mapsto \lambda m$ ($\lambda > 0$): `sliceQty`, `channelStep`, `allocateEdges`, and
`allocateFlow` all scale linearly by $\lambda$. Furthermore, dust termination thresholds are
purely dimensionless relative ratios (`quantumEpsilon` $\varepsilon \ge 0$):

- **Contractive zero-latency cycles**: flush when $\text{amount} < \varepsilon \cdot \text{refScale}$;
- **Sub-threshold LIF decay tail** (when no upstream source can reach node $v$): flush when
  $\text{rem} < \varepsilon \cdot \Theta_v$.

Because both sides scale linearly by $\lambda$, dust termination is strictly invariant under unit
rescaling across arbitrarily disparate physical scales (e.g., Joules vs micro-Joules).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant</code>)</summary>

```lean
theorem OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant :
  ∀ (lam a refScale qEps : Rat),
    0 < lam → (lam * a < qEps * (lam * refScale) ↔ a < qEps * refScale)
```

</details>

---

## Part III: Conceptual World and Adapter Model

This part characterizes the target world $W$, convex context space `Locus`, and conceptual Adapter responsibilities from a pure mathematical standpoint. Concrete C11 callback signatures, scoped context tokens, and API-level restrictions are documented in [c-api.md](c-api.md).

### 3.1 Conceptual Adapter Contract, Convex Locus Space, and Coupled Continuity

A conceptual Adapter translates local boundary channel metadata into world effects without observing internal graph topology; well-behaved adapters coupled to continuous world semigroups inherit exact whole-system step-subdivision invariance.

#### Conceptual World-Adapter Boundary and Graph Orthogonality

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

#### Convex Context Locus Space and Barycenter Laws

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

#### Dimensional Soundness of Unbound Concepts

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

#### Coupled Continuous World Semigroup Invariance

When an arbitrary continuous Target World $W$ evolves via a two-parameter semigroup flow
$\text{step}_W(\Delta\tau_1 + \Delta\tau_2, c_1 + c_2, w) = \text{step}_W(\Delta\tau_2, c_2, \text{step}_W(\Delta\tau_1, c_1, w))$
coupled to an open bandwidth-sealed channel with stationary consumption fraction $c_{\text{ratio}} \in [0, 1]$
and arbitrary normalized match gains, splitting any interval $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$
yields:

1. Identical final world state ($w_2 = w_T$) and identical final channel buffer ($q_2 = q_T$);
2. Identical cumulative `FLOW`, consumed measure, per-target `MATCH` vector, and `REST`;
3. Strict per-substep bandwidth compliance ($\le b \cdot \Delta\tau_i$) and exact open-system conservation.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Continuity.theorem_coupled_continuous_system_invariance</code>)</summary>

```lean
theorem OGMR.Continuity.theorem_coupled_continuous_system_invariance :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {W : Type}
    (adp : OGMR.Continuity.ContinuousWorldAdapter W α) (w0 : W)
    (Q0 I b w_flow dt₁ dt₂ : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero w_flow →
            OGMR.LinearOrderedField.le w_flow OGMR.LinearOrderedField.one →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
                  have r1 :=
                    OGMR.Continuity.coupledContinuousStep adp I b w_flow dt₁ (w0, Q0);
                  have r2 :=
                    OGMR.Continuity.coupledContinuousStep adp I b w_flow dt₂
                      (r1.fst, r1.snd.fst.q_next);
                  have rT :=
                    OGMR.Continuity.coupledContinuousStep adp I b w_flow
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

#### Joint Constructive Consistency of Core and World Contracts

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

## Part IV: Reference Scenarios and JSON Interchange Conventions

This part summarizes seven end-to-end scenarios formally verified in the Lean 4 kernel alongside the Draft 2020-12 JSON schemas and conformance test vectors.

### 4.1 Formally Verified End-to-End Scenarios

Each scenario below constructs a complete lexicon, graph, conceptual adapter, and multi-step schedule inside Lean 4 and proves exact numerical outputs, channel lifecycles, and zero-residual ledger closure.

#### Scenario 1: Multi-Measure Conversion Diamond and Throttled Sensor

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

#### Scenario 2: Ballistic Projectile Carrier, Multi-Target Pierce, and Detonation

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

#### Scenario 3: Dormant Escrow (B_eff = 0) and Payload-Free Channel Wake

**Topology & Mechanics**: Two independent depositor `IN` entries merge into a shared thresholded
escrow pool ($\Theta = 100$) feeding an `escrow` action node with effective bandwidth $B_{\text{eff}} = 0$
(dormant hold). Because $B_{\text{eff}} = 0$, the channel executes **zero** `stepChannel` ticks while
waiting and wakes strictly via a payload-free `ogmrChannelWake` signal.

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

#### Scenario 4: Charge-and-Beam LIF Laser (FIXED vs EXACT_SUBSTEP)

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

#### Scenario 5: Contractive Feedback Echo Loop and Dead-State Flush

**Topology & Mechanics**: A contractive feedback loop routes an action node's `REST` exit back
through an internal finite-bandwidth pipe into a thresholded accumulator ($\Theta = 5$), creating a
train of decaying echoes from an initial `100` mana pulse.

**Verified Properties**:
- Emits deterministic pulses `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]` (`absorbed = 95`);
- Once the remaining sub-threshold energy (`5` units, below $\Theta$ after final pulse) can no longer
  fire and no upstream source remains live, Stage 3 flushes the dead-state remainder (`unhandled = 5`,
  `held = 0`) and terminates cleanly (`status = FINISHED`).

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

#### Scenario 6: Reversible Upkeep Shield, Shatter Recoil, and Cancellation Rollback

**Topology & Mechanics**: A reversible magical barrier (`shield`) consumes continuous upkeep
(`10/s`) from a `50` mana pool while active, with a `REST` exit connected to a recoil shock node.

**Verified Properties**:
- **Natural expiry**: pays `50` total upkeep, closes with `DEPLETED`, reverts `shieldActive = false`,
  and deals `0` recoil damage;
- **External shatter via `ogmrChannelWake`**: waking at $t = 2$ (both at $\Delta\tau = 0$ and
  $\Delta\tau = 1$) pays `20` upkeep, closes with `BY_WORLD`, reverts `shieldActive = false`, and
  routes the sealed `30` remainder into `bossRecoilDmg = 30`;
- **Explicit `ogmrRunCancel`**: immediately closes with `CANCELLED`, reverts `shieldActive = false`,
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

#### Scenario 7: Coincidence Gate, Anti-Spam Leak, and Dual-Stream Activation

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

### 4.2 JSON Interchange Schemas and Conformance Test Suite

OGMR ships four Draft 2020-12 JSON schemas (`spec/schemas/`) and three conformance vector suites totaling **63 test cases** (`spec/vectors/`) for independent cross-language verification:

| Artifact Path | Schema `$id` / Coverage | Scope & Case Count |
|---|---|---|
| `spec/schemas/lexicon.schema.json` | `urn:ogmr:schema:lexicon:0.9.0` | Measures, concepts (with parameter ranges), and directed conversions |
| `spec/schemas/pattern.schema.json` | `urn:ogmr:schema:pattern:0.9.0` | Reusable pure subgraph $G = (V, E)$ (zero auto-`IN` permitted) |
| `spec/schemas/composition.schema.json` | `urn:ogmr:schema:composition:0.9.0` | Multi-instance pattern composition and inter-instance wires |
| `spec/schemas/vectors.schema.json` | `urn:ogmr:schema:vectors:0.9.0` | Meta-schema validating conformance vector suites |
| `spec/vectors/lexicon.json` | Static lexicon validation & canonical APSP routing | 15 vectors (6 valid + 9 invalid) |
| `spec/vectors/graph.json` | Pattern, composition, lowering, topo bandwidth & spectral checks | 19 vectors (7 valid + 12 invalid) |
| `spec/vectors/runtime.json` | Three-exit equation, LIF decay, causal waves, wake & cancel | 29 vectors |

**JSON Numerical Conventions**:
- In `ParamRange`, omitting `lo`/`hi` or setting them to `null` denotes $-\infty$ and $+\infty$, respectively;
- On internal channels and composition wires, `bandwidth: null` denotes infinite bandwidth $B = +\infty$, while finite values MUST satisfy $B > 0$;
- All JSON numeric fields require finite decimal numbers (`NaN` and non-standard literals are forbidden).

---

*Generated directly from the compiled Lean 4 kernel environment and `OGMR.AbiSpec` by `formal/SpecGen.lean` (`ogmr_spec_gen`).*
