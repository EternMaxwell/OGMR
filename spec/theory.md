# OGMR Pure Continuous Core Theory (v0.9.0)

> Tier 0 (Frozen at 1.0) — Continuous Measure-Flow Algebra, Skorokhod Reflection, Continuous LIF, and Discretization Bridge

This document defines the **pure continuous mathematical essence** of OGMR. All core laws are stated and proved in continuous time $t \ge 0$ over any linearly ordered field first; Section 5 then establishes exact sampling and quantitative convergence bounds for discrete tick simulation.

For operational channel roles (`IN` / `OUT(concept)` / `OUT(NONE)`), discrete tick scheduling, and world-adapter design patterns, see [runtime.md](runtime.md).

> **Minimal Mathematical Primitives**: At the pure theory layer, OGMR consists solely of two irreducible primitives — the **Conservative Transport Conduit** (Skorokhod capacity reflection + arbitrage-free Lexicon conversion) and the **Open-System 3-Exit Boundary Operator** (external flux injection and 3-exit conservative partition). Operational channel taxonomy (`IN`, `OUT(concept)`, `OUT(NONE)`, `StreamKey`, `Stage 0..3`) and authoring conveniences (`Pattern`, `Composition`, `Import`) intentionally live in downstream tiers.

## Table of Contents

- [1. Closed Measure Lexicon and Lyapunov Valuation Theory](#1-closed-measure-lexicon-and-lyapunov-valuation-theory)
- [2. Pure Flow Network and Continuous Conservative Conduit](#2-pure-flow-network-and-continuous-conservative-conduit)
- [3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics](#3-continuous-leaky-integrate-and-fire-lif-dynamics)
- [4. Open-System 3-Exit Boundary Operator and Global Thermodynamic Law](#4-open-system-3-exit-boundary-operator-and-global-thermodynamic-law)
- [5. Continuous-to-Discrete Exactness and Convergence Bridge](#5-continuous-to-discrete-exactness-and-convergence-bridge)

---

## 1. Closed Measure Lexicon and Lyapunov Valuation Theory

A closed Lexicon defines scalar measures and directed lossy conversion edges, proving a global no-arbitrage iff characterization that makes multi-hop conversion strictly Lyapunov-monotone and selects unique canonical optimal routes.

### Measures, Concepts, and Conversion Edges

A Lexicon defines the closed vocabulary of scalar **Measures** (each with a unique non-empty
UTF-8 name within the Measure namespace), **Concepts** (each with a unique non-empty UTF-8 name
within the separate Concept namespace, an optional bound Measure, and an ordered list of parameter
ranges), and directed **Conversions** `(u → v, rate > 0, 0 ≤ loss < 1)`.

When a conversion hop transfers $\mu$ units of $u$ to $v$:
- $(1 - \text{loss}) \cdot \mu$ leaves $u$ via `convOut(u)`;
- $\text{loss} \cdot \mu$ dissipates directly as open-system slack/dissipation of $u$ (`diss(u)`);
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

### Global No-Arbitrage Equivalence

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

### Multi-Hop Conversion Lyapunov Monotonicity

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

### Canonical 4-Tuple All-Pairs Conversion Routing

For every valid conversion graph (`validateConversions edges = true`), the exact-rational
All-Pairs Shortest-Path compiler `compileApsp` guarantees:

1. **Completeness & Global 4-Tuple Optimality**: a route exists from $u$ to $v$ iff a directed walk
   exists, and the selected route is globally optimal under the 4-tuple lexicographic objective:
   (1) max $\prod \text{rate}$, (2) max $\prod (1 - \text{loss})$, (3) min hops, (4) lexicographically
   smallest measure-ID vertex sequence;
2. **Full Canonical Uniqueness**: any two globally optimal walks between $(u, v)$ produce the
   **identically equal** `ConvRoute` (including exact edge list, even under parallel edges);
3. **Exact Self-Identity**: every self-route $(u, u)$ is the zero-hop identity (`rateProd = 1`,
   `retentionProd = 1`, `hops = 0`, `edges = []`);
4. **Edge-Order Permutation Invariance**: any permutation of `edges` passes validation identically
   and compiles to the **identically equal** routing table.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.compileApsp_canonical_optimal_and_invariant</code>)</summary>

```lean
theorem OGMR.compileApsp_canonical_optimal_and_invariant :
  ∀ {nM : Nat} (edges : List (OGMR.ConvEdge nM Rat)),
    OGMR.validateConversions edges = true →
      (∀ (u v : Fin nM),
          ((OGMR.compileApsp edges u v).isSome = true ↔ Nonempty (OGMR.Walk edges u v)) ∧
            ∀ (w : OGMR.Walk edges u v),
              ∃ rt,
                OGMR.compileApsp edges u v = some rt ∧
                  OGMR.routeBetter (OGMR.routeOfWalk w) rt = false) ∧
        (∀ {u v : Fin nM} (w1 w2 : OGMR.Walk edges u v),
            (∀ (w : OGMR.Walk edges u v),
                OGMR.routeBetter (OGMR.routeOfWalk w) (OGMR.routeOfWalk w1) = false) →
              (∀ (w : OGMR.Walk edges u v),
                  OGMR.routeBetter (OGMR.routeOfWalk w) (OGMR.routeOfWalk w2) = false) →
                OGMR.routeOfWalk w1 = OGMR.routeOfWalk w2) ∧
          (∀ (u : Fin nM),
              OGMR.compileApsp edges u u =
                some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] }) ∧
            ∀ (edges2 : List (OGMR.ConvEdge nM Rat)),
              edges.Perm edges2 →
                OGMR.validateConversions edges2 = true ∧
                  OGMR.compileApsp edges = OGMR.compileApsp edges2
```

</details>

---

## 2. Pure Flow Network and Continuous Conservative Conduit

Flow topologies are pure portless directed multigraphs $G = (V, E)$. Every transport conduit is uniquely characterized in continuous time by the Skorokhod reflection variational principle (unifying smooth streams and Dirac impulses), while spectral contraction forbids non-convergent zero-latency cycles.

### Pure G = (V, E) Graph Surface and Exit Discipline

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

### Continuous-Time Skorokhod Reflection Law

Given initial buffer $Q_0 \ge 0$, arbitrary cumulative inflow $A_{\text{in}}$ (continuous,
piecewise, or impulsive), and transport capacity $B \in [0, +\infty]$, the pair $(Q, \Phi)$
is a **Continuous Skorokhod Solution** if and only if:

1. **Exact Continuous Conservation**: $\forall t \ge 0,\; Q(t) + \Phi(t) = Q_0 + A_{\text{in}}(t)$;
2. **Buffer Non-Negativity**: $\forall t \ge 0,\; Q(t) \ge 0$;
3. **Capacity Feasibility**: $\Phi$ satisfies `RateBounded Φ B`;
4. **Work-Conserving Maximality (Complementarity)**: for every feasible cumulative outflow $\Psi$
   with `RateBounded Ψ B` and $\forall t \ge 0,\; \Psi(t) \le Q_0 + A_{\text{in}}(t)$, we have
   $\forall t \ge 0,\; \Psi(t) \le \Phi(t)$.

<details>
<summary>Formal Lean 4 Declaration (structure <code>OGMR.Theory.IsSkorokhodSolution</code>)</summary>

```lean
structure OGMR.Theory.IsSkorokhodSolution {α : Type} [F : OGMR.LinearOrderedField α] (Q0 : α) (Ain : OGMR.Theory.CumulativeFlux α) (B : OGMR.Bandwidth α) (Q : α → α) (Φ : OGMR.Theory.CumulativeFlux α) where
  conservation : ∀ {t : α},
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
        OGMR.LinearOrderedField.add (Q t) (Φ.val t) =
          OGMR.LinearOrderedField.add Q0 (Ain.val t)
  bufNonneg : ∀ {t : α},
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero (Q t)
  rateBound : OGMR.Theory.RateBounded Φ B
  maximal : ∀ (Ψ : OGMR.Theory.CumulativeFlux α),
      OGMR.Theory.RateBounded Ψ B →
        (∀ {t : α},
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
              OGMR.LinearOrderedField.le (Ψ.val t)
                (OGMR.LinearOrderedField.add Q0 (Ain.val t))) →
          ∀ {t : α},
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
              OGMR.LinearOrderedField.le (Ψ.val t) (Φ.val t)
```

</details>

### Uniqueness and Capacity Monotonicity of Continuous Conduits

For any initial buffer $Q_0 \ge 0$, any cumulative inflow trajectory $A_{\text{in}}$ (continuous or
impulsive), and any capacity $B \in [0, +\infty]$:

1. **Strict Uniqueness**: any two Continuous Skorokhod Solutions $(Q_1, \Phi_1)$ and $(Q_2, \Phi_2)$
   for the same $(Q_0, A_{\text{in}}, B)$ agree identically at every $t \ge 0$;
2. **Capacity Monotonicity**: for all $B_1 \le B_2$ in $[0, +\infty]$ (both finite-to-finite and
   finite-to-infinite), increasing capacity never decreases cumulative outflow ($\Phi_1(t) \le \Phi_2(t)$)
   and never increases stored buffer ($Q_2(t) \le Q_1(t)$).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.continuous_skorokhod_unique_and_monotone</code>)</summary>

```lean
theorem OGMR.Theory.continuous_skorokhod_unique_and_monotone :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 : α)
    (Ain : OGMR.Theory.CumulativeFlux α),
    (∀ (B : OGMR.Bandwidth α) (Q1 Q2 : α → α) (Φ1 Φ2 : OGMR.Theory.CumulativeFlux α),
        OGMR.Theory.IsSkorokhodSolution Q0 Ain B Q1 Φ1 →
          OGMR.Theory.IsSkorokhodSolution Q0 Ain B Q2 Φ2 →
            ∀ {t : α},
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
                Φ1.val t = Φ2.val t ∧ Q1 t = Q2 t) ∧
      ∀ (B1 B2 : OGMR.Bandwidth α) (Q1 Q2 : α → α) (Φ1 Φ2 : OGMR.Theory.CumulativeFlux α),
        B1.le B2 →
          OGMR.Theory.IsSkorokhodSolution Q0 Ain B1 Q1 Φ1 →
            OGMR.Theory.IsSkorokhodSolution Q0 Ain B2 Q2 Φ2 →
              ∀ {t : α},
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
                  OGMR.LinearOrderedField.le (Φ1.val t) (Φ2.val t) ∧
                    OGMR.LinearOrderedField.le (Q2 t) (Q1 t)
```

</details>

### Closed-Form Continuous Skorokhod Trajectory

For arbitrary initial buffer $Q_0 \ge 0$, constant inflow rate $I \ge 0$, and finite capacity $b \ge 0$
(covering both saturated $I \ge b$ and draining $I < b$ regimes), the continuous-time trajectory

$$\Phi^*(t) = \min(Q_0 + I t,\; b t), \qquad Q^*(t) = (Q_0 + I t) - \Phi^*(t)$$

is the **unique Continuous Skorokhod Solution** on all $t \ge 0$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.continuous_skorokhod_const_inflow_closed_form</code>)</summary>

```lean
theorem OGMR.Theory.continuous_skorokhod_const_inflow_closed_form :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 I b : α)
    (hQ0 : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0)
    (hI : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I)
    (hb : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b),
    have Ain := OGMR.Theory.constInflowFlux I hI;
    have Φ := OGMR.Theory.constSkorokhodOut Q0 I b hQ0 hI hb;
    have Q := fun t =>
      OGMR.LinearOrderedField.sub
        (OGMR.LinearOrderedField.add Q0 (OGMR.LinearOrderedField.mul I t)) (Φ.val t);
    OGMR.Theory.IsSkorokhodSolution Q0 Ain (OGMR.Bandwidth.finite b) Q Φ
```

</details>

### Contractive Zero-Latency Subgraph Guarantee

Consider the zero-latency subgraph $G_0$ consisting of all positive-weight edges with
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
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.validateGraph_zeroLatencyCycles_contractive</code>)</summary>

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

---

## 3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics

Powered by the axiomatized continuous exponential semigroup `ExpSemigroup`, continuous LIF accumulators obey exact conservation, semigroup composition, the steady-state anti-spam ceiling $I / \gamma$, and exact first-passage threshold splitting at $\tau_0$.

### Continuous Exponential Decay Semigroup

Continuous exponential decay semigroup `decay(x) = e^{-x}` over any linearly ordered field
`α` for $x \ge 0$, capturing the exact analytical properties of exponential decay without requiring
external real-analysis dependencies:

- Multiplicative semigroup law: $\text{decay}(0) = 1$ and $\text{decay}(x + y) = \text{decay}(x)\,\text{decay}(y)$;
- Positivity and contraction: $0 < \text{decay}(x) \le 1$;
- Exact third-order Taylor envelope: $0 \le 1 - \text{decay}(x)\,P_3(x) \le \frac{x^4}{24}$ for all $x \ge 0$,
  where $P_3(x) = 1 + x + \frac{x^2}{2} + \frac{x^3}{6}$.

<details>
<summary>Formal Lean 4 Declaration (class <code>OGMR.ExpSemigroup</code>)</summary>

```lean
class OGMR.ExpSemigroup (α : Type) [F : OGMR.LinearOrderedField α] where
  decay : α → α
  decay_zero : OGMR.ExpSemigroup.decay OGMR.LinearOrderedField.zero =
      OGMR.LinearOrderedField.one
  decay_add : ∀ (x y : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero y →
          OGMR.ExpSemigroup.decay (OGMR.LinearOrderedField.add x y) =
            OGMR.LinearOrderedField.mul (OGMR.ExpSemigroup.decay x)
              (OGMR.ExpSemigroup.decay y)
  decay_pos : ∀ (x : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.flt OGMR.LinearOrderedField.zero (OGMR.ExpSemigroup.decay x)
  decay_mul_taylor3_le_one : ∀ (x : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.LinearOrderedField.le
          (OGMR.LinearOrderedField.mul (OGMR.ExpSemigroup.decay x)
            (OGMR.expTaylor3 x))
          OGMR.LinearOrderedField.one
  one_sub_decay_mul_taylor3 : ∀ (x : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.LinearOrderedField.le
          (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one
            (OGMR.LinearOrderedField.mul (OGMR.ExpSemigroup.decay x)
              (OGMR.expTaylor3 x)))
          (OGMR.fdiv
            (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.mul x x)
              (OGMR.LinearOrderedField.mul x x))
            (OGMR.natCast 24))
```

</details>

### Continuous LIF Conservation, Semigroup, and Steady-State Ceiling

For every continuous time $t, t_1, t_2 \ge 0$, leak rate $\gamma > 0$, initial charge $A_0 \ge 0$,
and constant inflow rate $I \ge 0$:

1. **Exact Continuous Conservation**: $A_{\text{LIF}}(t) + L_{\text{LIF}}(t) = A_0 + I t$;
2. **Exact Continuous Semigroup**: evolving on $[0, t_1]$ then $[t_1, t_1 + t_2]$ produces the
   identical state $A_{\text{LIF}}(t_1 + t_2)$ and cumulative leak $L_{\text{LIF}}(t_1 + t_2)$;
3. **Steady-State Anti-Spam Ceiling**: if $A_0 \le I / \gamma$, then $A_{\text{LIF}}(t) \le I / \gamma$
   for **every** continuous time $t \ge 0$ (so any single source with $I / \gamma < \Theta$ can never
   cross threshold $\Theta$).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.continuous_lif_properties</code>)</summary>

```lean
theorem OGMR.Theory.continuous_lif_properties :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α]
    (gamma I A0 t1 t2 : α),
    OGMR.flt OGMR.LinearOrderedField.zero gamma →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t1 →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t2 →
          OGMR.LinearOrderedField.add (OGMR.Theory.contLifState gamma I A0 t1)
                (OGMR.Theory.contLifLeak gamma I A0 t1) =
              OGMR.LinearOrderedField.add A0 (OGMR.LinearOrderedField.mul I t1) ∧
            OGMR.Theory.contLifState gamma I (OGMR.Theory.contLifState gamma I A0 t1) t2 =
                OGMR.Theory.contLifState gamma I A0 (OGMR.LinearOrderedField.add t1 t2) ∧
              OGMR.LinearOrderedField.add (OGMR.Theory.contLifLeak gamma I A0 t1)
                    (OGMR.Theory.contLifLeak gamma I
                      (OGMR.Theory.contLifState gamma I A0 t1) t2) =
                  OGMR.Theory.contLifLeak gamma I A0 (OGMR.LinearOrderedField.add t1 t2) ∧
                (OGMR.LinearOrderedField.le A0 (OGMR.fdiv I gamma) →
                  OGMR.LinearOrderedField.le (OGMR.Theory.contLifState gamma I A0 t1)
                    (OGMR.fdiv I gamma))
```

</details>

### Continuous LIF First-Passage Uniqueness, Lower Bound, and Threshold Split

Whenever continuous LIF accumulation crosses threshold $\Theta$ at first-passage time
$\tau_0 \ge 0$ (with $\gamma > 0$, $I \ge 0$, $A_0 \ge 0$):

1. **Exact Threshold-Split Conservation**: splitting the continuous evolution at $\tau_0$ and emitting
   quantum $\Theta$ conserves total measure identically across $[0, \tau_0]$ and $[\tau_0, \tau_0 + \delta]$:
   $$L_{\text{LIF}}(\tau_0) + \Theta + L_{\text{LIF}}^{\text{post}}(\delta) + A_{\text{LIF}}^{\text{post}}(\delta) = A_0 + I(\tau_0 + \delta)$$
2. **Leakage Non-Negativity & Analytical Lower Bound**: cumulative leak satisfies $L_{\text{LIF}}(\tau_0) \ge 0$,
   so for any $I > 0$ the crossing time strictly obeys $\frac{\Theta - A_0}{I} \le \tau_0$;
3. **Strict First-Passage Uniqueness**: whenever $A_0 < I / \gamma$, $A_{\text{LIF}}(t)$ is strictly
   increasing in $t \ge 0$, so any two crossing times $\tau_1, \tau_2 \ge 0$ with
   $A_{\text{LIF}}(\tau_1) = \Theta = A_{\text{LIF}}(\tau_2)$ satisfy $\tau_1 = \tau_2$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.continuous_lif_threshold_split</code>)</summary>

```lean
theorem OGMR.Theory.continuous_lif_threshold_split :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α]
    (gamma I A0 Theta tau0 delta : α),
    OGMR.Theory.contLifState gamma I A0 tau0 = Theta →
      have leak1 := OGMR.Theory.contLifLeak gamma I A0 tau0;
      have Aend := OGMR.Theory.contLifState gamma I OGMR.LinearOrderedField.zero delta;
      have leak2 := OGMR.Theory.contLifLeak gamma I OGMR.LinearOrderedField.zero delta;
      OGMR.LinearOrderedField.add
            (OGMR.LinearOrderedField.add (OGMR.LinearOrderedField.add leak1 Theta) leak2)
            Aend =
          OGMR.LinearOrderedField.add A0
            (OGMR.LinearOrderedField.mul I (OGMR.LinearOrderedField.add tau0 delta)) ∧
        (OGMR.flt OGMR.LinearOrderedField.zero gamma →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero A0 →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero tau0 →
                  OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero leak1 ∧
                    (OGMR.flt OGMR.LinearOrderedField.zero I →
                      OGMR.LinearOrderedField.le
                        (OGMR.fdiv (OGMR.LinearOrderedField.sub Theta A0) I) tau0)) ∧
          (OGMR.flt OGMR.LinearOrderedField.zero gamma →
            OGMR.flt A0 (OGMR.fdiv I gamma) →
              ∀ (tau1 tau2 : α),
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero tau1 →
                  OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero tau2 →
                    OGMR.Theory.contLifState gamma I A0 tau1 = Theta →
                      OGMR.Theory.contLifState gamma I A0 tau2 = Theta → tau1 = tau2)
```

</details>

---

## 4. Open-System 3-Exit Boundary Operator and Global Thermodynamic Law

Every external boundary interaction follows the unified 3-exit partition and sealed-buffer continuity law. Combined with any arbitrage-free Lexicon valuation, this yields the continuous global first-and-second thermodynamic law across the entire open network.

### Unified 3-Exit Boundary Operator and Sealed-Buffer Law

At any open-system boundary interaction with buffered measure $Q \ge 0$, active duration
$\Delta\tau \ge 0$, static pre-split fraction $W_{\text{flow}} \in [0, 1]$, world consumption
$c \in [0, (1 - W_{\text{flow}})\Delta q]$, normalized contact coupling shares $g_k \ge 0$
($\sum_k g_k \le 1$), effective capacity $B \in [0, +\infty]$, and closure phase
$\text{closing} \in \{\text{false}, \text{true}\}$, the unified 3-exit boundary operator computes:

$$\Delta q = \begin{cases} \min(Q, B \cdot \Delta\tau) & B < +\infty \\ Q & B = +\infty \end{cases}, \qquad q_{\text{after}} = Q - \Delta q$$
$$\mu_{\text{flow}} = W_{\text{flow}} \cdot \Delta q, \qquad \text{budget} = (1 - W_{\text{flow}}) \cdot \Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{if } \neg\text{closing}\; (q_{\text{after}} \text{ strictly sealed}) \\ r_{\text{slice}} + q_{\text{after}} & \text{if } \text{closing}\; (q_{\text{next}} = 0) \end{cases}$$
$$\mu_{\text{match}, k} = g_k \cdot P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) \cdot P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{if } \neg\text{closing} \\ 0 & \text{if } \text{closing} \end{cases}$$

While the boundary stays open, the un-sliced buffer $q_{\text{after}}$ is strictly sealed from
external consumption and downstream exits; only upon closure is $q_{\text{after}}$ unsealed into $P$.

<details>
<summary>Formal Lean 4 Declaration (def <code>OGMR.channelStep</code>)</summary>

```lean
def OGMR.channelStep :
  {α : Type} →
    [F : OGMR.LinearOrderedField α] →
      α → α → α → α → List α → OGMR.Bandwidth α → Bool → OGMR.ChannelStepOut α
```

</details>

### Exact Boundary Conservation Identity

The unified 3-exit boundary operator conserves measure identically in both open and terminal
closure phases:

$$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$$

Any unallocated sub-Markovian exit deficit ($1 - W_{\text{match}}$ or $1 - W_{\text{rest}}$)
flows directly into the open-system dissipation complement without double-spending measure.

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

### Finite-to-Infinite Capacity Continuity and Lipschitz Stability

Finite and infinite capacities form one continuous algebraic family with no semantic chasm:
1. Whenever $b \cdot \Delta\tau \ge Q$, finite capacity $b$ yields the **identically equal** boundary
   partition as $B = +\infty$;
2. For all finite capacities $b_1 \le b_2$ and $\Delta\tau \ge 0$, $\Delta q(b)$ is monotonically
   non-decreasing and Lipschitz continuous: $0 \le \Delta q(b_2) - \Delta q(b_1) \le (b_2 - b_1)\cdot\Delta\tau$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.theorem1_capacity_continuity_and_lipschitz</code>)</summary>

```lean
theorem OGMR.theorem1_capacity_continuity_and_lipschitz :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt w_flow consumed : α) (gains : List α)
    (b b₁ b₂ : α) (closing : Bool),
    (OGMR.LinearOrderedField.le Q (OGMR.LinearOrderedField.mul b dt) →
        OGMR.channelStep Q dt w_flow consumed gains (OGMR.Bandwidth.finite b) closing =
          OGMR.channelStep Q dt w_flow consumed gains OGMR.Bandwidth.infinite closing) ∧
      (OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
        OGMR.LinearOrderedField.le b₁ b₂ →
          OGMR.LinearOrderedField.le (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₁))
              (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₂)) ∧
            OGMR.LinearOrderedField.le
              (OGMR.LinearOrderedField.sub (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₂))
                (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₁)))
              (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.sub b₂ b₁) dt))
```

</details>

### Adversarial Boundary Sanitization Firewall

Even under arbitrary or adversarial external inputs (out-of-range finite or infinite bandwidth,
negative or excessive consumption, or cumulative contact gains exceeding $1$) in **both** open
(`closing = false`) and terminal closure (`closing = true`) phases, unconditional boundary
sanitization (clamping $b \ge 0$, $\Delta\tau \ge 0$, $W_{\text{flow}} \in [0, 1]$,
$c \in [0, \text{budget}]$, and proportionally normalizing gains whenever $\sum_k \max(0, g_k) > 1$)
unconditionally guarantees:

1. Non-negativity of every output component;
2. Exact boundary conservation ($\mu_{\text{flow}} + c' + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$);
3. In open phase (`closing = false`): exact buffer sealing ($q_{\text{next}} = q_{\text{after}}$) and
   strict finite capacity cap $\le \max(0, b)\cdot\max(0, \Delta\tau)$; in closure phase
   (`closing = true`): complete buffer flush ($q_{\text{next}} = 0$).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.theorem1_adversarial_safety</code>)</summary>

```lean
theorem OGMR.theorem1_adversarial_safety :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt rawWFlow rawConsumed : α)
    (rawGains : List α) (rawB : OGMR.Bandwidth α) (closing : Bool)
    (hQ : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q),
    have res := OGMR.sanitizedChannelStep Q dt rawWFlow rawConsumed rawGains rawB closing;
    have out := res.fst;
    have c' := res.snd;
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_flow ∧
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero c' ∧
        (∀ (m : α),
            m ∈ out.mu_matches →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero m) ∧
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_rest ∧
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.q_next ∧
              OGMR.LinearOrderedField.add
                    (OGMR.LinearOrderedField.add
                      (OGMR.LinearOrderedField.add
                        (OGMR.LinearOrderedField.add out.mu_flow c')
                        (OGMR.sumList out.mu_matches))
                      out.mu_rest)
                    out.q_next =
                  Q ∧
                (closing = false →
                    out.q_next = out.q_after ∧
                      match rawB, hQ with
                      | OGMR.Bandwidth.finite b, hQ =>
                        OGMR.LinearOrderedField.le
                          (OGMR.LinearOrderedField.add
                            (OGMR.LinearOrderedField.add
                              (OGMR.LinearOrderedField.add out.mu_flow c')
                              (OGMR.sumList out.mu_matches))
                            out.mu_rest)
                          (OGMR.LinearOrderedField.mul (OGMR.fclampNonneg b)
                            (OGMR.fclampNonneg dt))
                      | OGMR.Bandwidth.infinite, hQ => True) ∧
                  (closing = true → out.q_next = OGMR.LinearOrderedField.zero)
```

</details>

### Continuous Open-System Global Thermodynamic Law

Combining per-measure continuous open-system conservation with any valid no-arbitrage Lexicon
valuation $V : M \to \alpha_{>0}$ yields a universal global Lyapunov inequality at every continuous
time $t \ge 0$:

$$\sum_{m \in M} V(m)\,\Big(\Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t)\Big) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{in}, m}(t)$$

No network topology, conversion cycle, or world-boundary interaction can create net valued measure
out of nothing at any continuous instant.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.continuous_global_lyapunov_bound</code>)</summary>

```lean
theorem OGMR.Theory.continuous_global_lyapunov_bound :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {nM : Nat}
    (bal : OGMR.Theory.ContinuousOpenBalance nM α) (V : Fin nM → α) (t : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
      OGMR.LinearOrderedField.le
          (OGMR.Theory.sumFin fun m => OGMR.LinearOrderedField.mul (V m) (bal.convIn m t))
          (OGMR.Theory.sumFin fun m =>
            OGMR.LinearOrderedField.mul (V m) (bal.convOut m t)) →
        OGMR.LinearOrderedField.le
          (OGMR.Theory.sumFin fun m =>
            OGMR.LinearOrderedField.mul (V m)
              (OGMR.LinearOrderedField.add
                (OGMR.LinearOrderedField.add (bal.absorbed m t) (bal.held m t))
                (bal.diss m t)))
          (OGMR.Theory.sumFin fun m => OGMR.LinearOrderedField.mul (V m) (bal.inflow m t))
```

</details>

### Positive 1-Homogeneity Under Unit Rescaling

Positive 1-homogeneity of the boundary operator under unit rescaling $m \mapsto \lambda m$ ($\lambda > 0$):
scaling $(Q, c, B)$ by $\lambda$ scales every measure output $(\Delta q, q_{\text{after}}, \mu_{\text{flow}},
\text{budget}, r_{\text{slice}}, \mu_{\text{match}, k}, \mu_{\text{rest}}, q_{\text{next}})$ linearly by $\lambda$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.channelStep_scale_homogeneous</code>)</summary>

```lean
theorem OGMR.channelStep_scale_homogeneous :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (lam Q dt w_flow consumed : α)
    (gains : List α) (B : OGMR.Bandwidth α) (closing : Bool),
    OGMR.flt OGMR.LinearOrderedField.zero lam →
      have out := OGMR.channelStep Q dt w_flow consumed gains B closing;
      have outS :=
        OGMR.channelStep (OGMR.LinearOrderedField.mul lam Q) dt w_flow
          (OGMR.LinearOrderedField.mul lam consumed) gains (OGMR.Bandwidth.scale lam B)
          closing;
      outS.dq = OGMR.LinearOrderedField.mul lam out.dq ∧
        outS.q_after = OGMR.LinearOrderedField.mul lam out.q_after ∧
          outS.mu_flow = OGMR.LinearOrderedField.mul lam out.mu_flow ∧
            outS.budget = OGMR.LinearOrderedField.mul lam out.budget ∧
              outS.r_slice = OGMR.LinearOrderedField.mul lam out.r_slice ∧
                outS.mu_matches =
                    List.map (fun x => OGMR.LinearOrderedField.mul lam x) out.mu_matches ∧
                  outS.mu_rest = OGMR.LinearOrderedField.mul lam out.mu_rest ∧
                    outS.q_next = OGMR.LinearOrderedField.mul lam out.q_next
```

</details>

---

## 5. Continuous-to-Discrete Exactness and Convergence Bridge

The five bridge theorems below formally relate discrete tick simulation ($\Delta\tau \ge 0$) to the continuous core: identifying regimes of exact zero-error agreement alongside quantitative $O(\Delta\tau)$ and $O((\gamma\Delta\tau)^4)$ convergence bounds.

### Exact Skorokhod Sampling and Refill-Then-Slice Semigroup

For any initial buffer $Q_0 \ge 0$, constant inflow rate $I \ge 0$, finite capacity $b \ge 0$,
and time increments $\Delta\tau_1, \Delta\tau_2 \ge 0$:

1. One discrete **Refill-Then-Slice** step ($\Delta q = \min(Q_0 + I\Delta\tau, b\Delta\tau)$)
   equals the **unique Continuous Skorokhod Solution** $(\Phi^*(\Delta\tau), Q^*(\Delta\tau))$ identically;
2. Subdividing $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ yields the exact same cumulative outflow
   ($\Delta q_1 + \Delta q_2 = \Delta q_T$) and final buffer ($q_2 = q_T$) as a single step.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.bridge_skorokhod_refill_then_slice_exact</code>)</summary>

```lean
theorem OGMR.Theory.bridge_skorokhod_refill_then_slice_exact :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 I b dt₁ dt₂ : α)
    (hQ0 : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0)
    (hI : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I)
    (hb : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
        have Φc := OGMR.Theory.constSkorokhodOut Q0 I b hQ0 hI hb;
        have Q1in := OGMR.LinearOrderedField.add Q0 (OGMR.LinearOrderedField.mul I dt₁);
        have dq1 := OGMR.sliceQty Q1in dt₁ (OGMR.Bandwidth.finite b);
        have q1 := OGMR.LinearOrderedField.sub Q1in dq1;
        have Q2in := OGMR.LinearOrderedField.add q1 (OGMR.LinearOrderedField.mul I dt₂);
        have dq2 := OGMR.sliceQty Q2in dt₂ (OGMR.Bandwidth.finite b);
        have q2 := OGMR.LinearOrderedField.sub Q2in dq2;
        have QTin :=
          OGMR.LinearOrderedField.add Q0
            (OGMR.LinearOrderedField.mul I (OGMR.LinearOrderedField.add dt₁ dt₂));
        have dqTot :=
          OGMR.sliceQty QTin (OGMR.LinearOrderedField.add dt₁ dt₂)
            (OGMR.Bandwidth.finite b);
        have qTot := OGMR.LinearOrderedField.sub QTin dqTot;
        dq1 = Φc.val dt₁ ∧
          dqTot = Φc.val (OGMR.LinearOrderedField.add dt₁ dt₂) ∧
            OGMR.LinearOrderedField.add dq1 dq2 = dqTot ∧ q2 = qTot
```

</details>

### Non-Constant Inflow Discretization Convergence Bound

When a continuous inflow trajectory $A_{\text{in}}(t)$ is non-constant on $[0, \Delta\tau]$ with
rate envelope $I_{\min} \cdot t \le A_{\text{in}}(t) \le I_{\max} \cdot t$ ($0 \le I_{\min} \le I_{\max}$),
the true Continuous Skorokhod outflow $\Phi(\Delta\tau)$ and the single-step discrete
Refill-Then-Slice approximation $\Phi_{\text{disc}}(\Delta\tau) = \min(Q_0 + A_{\text{in}}(\Delta\tau), b\Delta\tau)$
satisfy the exact single-step quantitative sandwich bound:

$$0 \;\le\; \Phi_{\text{disc}}(\Delta\tau) - \Phi(\Delta\tau) \;\le\; (I_{\max} - I_{\min}) \cdot \Delta\tau$$

In particular, whenever the inflow rate spread on $[0, \Delta\tau]$ shrinks as $I_{\max} - I_{\min} \to 0$,
the single-step discretization error vanishes faster than $\Delta\tau$ (and for $I_{\min} = I_{\max}$
reduces to exact zero error).

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound</code>)</summary>

```lean
theorem OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 b dt Imin Imax : α)
    (Ain : OGMR.Theory.CumulativeFlux α) (Q : α → α) (Φ : OGMR.Theory.CumulativeFlux α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Imin →
            (∀ {t : α},
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
                  OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.mul Imin t)
                      (Ain.val t) ∧
                    OGMR.LinearOrderedField.le (Ain.val t)
                      (OGMR.LinearOrderedField.mul Imax t)) →
              OGMR.Theory.IsSkorokhodSolution Q0 Ain (OGMR.Bandwidth.finite b) Q Φ →
                have Φdisc :=
                  OGMR.sliceQty (OGMR.LinearOrderedField.add Q0 (Ain.val dt)) dt
                    (OGMR.Bandwidth.finite b);
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero
                    (OGMR.LinearOrderedField.sub Φdisc (Φ.val dt)) ∧
                  OGMR.LinearOrderedField.le
                    (OGMR.LinearOrderedField.sub Φdisc (Φ.val dt))
                    (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.sub Imax Imin)
                      dt)
```

</details>

### Exact Discrete LIF Semigroup Sampling

Evaluating the discrete LIF update with exact exponential decay factor $\alpha(\Delta\tau) = \text{decay}(\gamma\Delta\tau)$
reproduces continuous LIF evolution identically across any subdivision $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.bridge_lif_exact_semigroup</code>)</summary>

```lean
theorem OGMR.Theory.bridge_lif_exact_semigroup :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α]
    (gamma I A0 dt₁ dt₂ : α),
    OGMR.flt OGMR.LinearOrderedField.zero gamma →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
          have a1 := OGMR.ExpSemigroup.decay (OGMR.LinearOrderedField.mul gamma dt₁);
          have a2 := OGMR.ExpSemigroup.decay (OGMR.LinearOrderedField.mul gamma dt₂);
          have A1 := OGMR.Theory.lifNext gamma I A0 a1;
          have A2 := OGMR.Theory.lifNext gamma I A1 a2;
          have L1 := OGMR.Theory.lifLeak gamma I A0 dt₁ a1;
          have L2 := OGMR.Theory.lifLeak gamma I A1 dt₂ a2;
          A1 = OGMR.Theory.contLifState gamma I A0 dt₁ ∧
            A2 =
                OGMR.Theory.contLifState gamma I A0
                  (OGMR.LinearOrderedField.add dt₁ dt₂) ∧
              OGMR.LinearOrderedField.add L1 L2 =
                OGMR.Theory.contLifLeak gamma I A0 (OGMR.LinearOrderedField.add dt₁ dt₂)
```

</details>

### Padé [0/3] Fourth-Order Accuracy, LIF State Error Bound, and L-Stability

For every dimensionless stiffness $x = \gamma\Delta\tau \ge 0$ over any linearly ordered field
with `ExpSemigroup α`, the rational Padé `[0/3]` kernel $\alpha_{\text{Padé}}(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$
satisfies:

1. **Universal Fourth-Order Local Decay Error Bound**:
   $$0 \;\le\; \alpha_{\text{Padé}}(x) - \text{decay}(x) \;\le\; \frac{x^4}{24}$$
2. **Full LIF State Fourth-Order Convergence Bound**: for any $\gamma > 0$, $\Delta\tau \ge 0$, $I$, $A_0$,
   and deviation bound $|A_0 - I/\gamma| \le d$ ($d \ge 0$),
   $$\left|\text{lifNext}\!\left(\gamma, I, A_0, \alpha_{\text{Padé}}(\gamma\Delta\tau)\right) - A_{\text{LIF}}(\Delta\tau)\right| \;\le\; \frac{(\gamma\Delta\tau)^4}{24}\,d$$
3. **Strict L-Stability and Zero Oscillation** (for all $x > 0$):
   $$0 < \alpha_{\text{Padé}}(x) < \frac{1}{1 + x} < 1$$
   and $\beta_{\text{Padé}}(x) = \frac{1 - \alpha_{\text{Padé}}(x)}{x} \in (0, 1]$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.bridge_pade03_fourth_order_and_l_stable</code>)</summary>

```lean
theorem OGMR.Theory.bridge_pade03_fourth_order_and_l_stable :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α] (x : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero
          (OGMR.LinearOrderedField.sub (OGMR.Theory.pade03AlphaField x)
            (OGMR.ExpSemigroup.decay x)) ∧
        OGMR.LinearOrderedField.le
            (OGMR.LinearOrderedField.sub (OGMR.Theory.pade03AlphaField x)
              (OGMR.ExpSemigroup.decay x))
            (OGMR.fdiv
              (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.mul x x)
                (OGMR.LinearOrderedField.mul x x))
              (OGMR.natCast 24)) ∧
          (∀ (gamma dt I A0 d : α),
              OGMR.flt OGMR.LinearOrderedField.zero gamma →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
                  OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero d →
                    OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.neg d)
                        (OGMR.LinearOrderedField.sub A0 (OGMR.fdiv I gamma)) →
                      OGMR.LinearOrderedField.le
                          (OGMR.LinearOrderedField.sub A0 (OGMR.fdiv I gamma)) d →
                        have gdt := OGMR.LinearOrderedField.mul gamma dt;
                        have err :=
                          OGMR.LinearOrderedField.mul
                            (OGMR.fdiv
                              (OGMR.LinearOrderedField.mul
                                (OGMR.LinearOrderedField.mul gdt gdt)
                                (OGMR.LinearOrderedField.mul gdt gdt))
                              (OGMR.natCast 24))
                            d;
                        have diff :=
                          OGMR.LinearOrderedField.sub
                            (OGMR.Theory.lifNext gamma I A0
                              (OGMR.Theory.pade03AlphaField gdt))
                            (OGMR.Theory.contLifState gamma I A0 dt);
                        OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.neg err)
                            diff ∧
                          OGMR.LinearOrderedField.le diff err) ∧
            (OGMR.flt OGMR.LinearOrderedField.zero x →
              OGMR.flt OGMR.LinearOrderedField.zero (OGMR.Theory.pade03AlphaField x) ∧
                OGMR.flt (OGMR.Theory.pade03AlphaField x)
                    (OGMR.fdiv OGMR.LinearOrderedField.one
                      (OGMR.LinearOrderedField.add OGMR.LinearOrderedField.one x)) ∧
                  OGMR.Theory.pade03BetaField x =
                      OGMR.fdiv
                        (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one
                          (OGMR.Theory.pade03AlphaField x))
                        x ∧
                    OGMR.flt OGMR.LinearOrderedField.zero
                        (OGMR.Theory.pade03BetaField x) ∧
                      OGMR.LinearOrderedField.le (OGMR.Theory.pade03BetaField x)
                        OGMR.LinearOrderedField.one)
```

</details>

### Collision-Close Discretization Convergence

When an open finite-capacity boundary closes mid-flight upon an external collision event
(`closing = true`, $g = 1$), the discrete excess measure released into the collision pool
$P = r_{\text{slice}} + q_{\text{after}}$ above the discrete post-slice remainder $q_{\text{after}}$
satisfies:

$$0 \;\le\; P - q_{\text{after}} \;\le\; (1 - W_{\text{flow}}) \cdot b \cdot \Delta\tau$$

bounding the extra slice-period contribution inside the closing tick by $O(\Delta\tau)$ as $\Delta\tau \to 0$.

<details>
<summary>Formal Lean 4 Declaration (theorem <code>OGMR.Theory.bridge_collision_close_discretization_bound</code>)</summary>

```lean
theorem OGMR.Theory.bridge_collision_close_discretization_bound :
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

---

*Generated directly from the compiled 4-tier Lean 4 kernel environment by `formal/SpecGen.lean` (`ogmr_spec_gen`). (Foundational Axioms Used: `propext`, `Classical.choice`, `Quot.sound`.)*
