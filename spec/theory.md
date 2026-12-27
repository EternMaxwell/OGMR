# OGMR Continuous Core Theory (v1.0)

> Tier 0 — Continuous Measure-Flow Algebra, Skorokhod Reflection, Continuous LIF, and Discretization Bounds

This document defines the continuous-time mathematical model of OGMR: closed measure lexicons with global no-arbitrage, conservative Skorokhod transport conduits, continuous leaky integrate-and-fire (LIF) accumulators, the open-system control-volume boundary operator, and discretization error bounds.

See [runtime.md](runtime.md) for flow graphs, discrete stepping, and channel semantics, and [verification.md](verification.md) for Lean 4 theorem signatures.

> **Scope**: Tier 0 covers continuous laws and discretization bridges only. Flow graphs, boundary channel roles (`IN` / `OUT(concept)` / `OUT(NONE)`), and authoring abstractions (`Pattern`, `GraphBuilder`, JSON) are specified in Tiers 1–2.

## Table of Contents

- [1. Closed Measure Lexicon and Lyapunov Valuation](#1-closed-measure-lexicon-and-lyapunov-valuation)
- [2. Continuous Conservative Transport Conduit](#2-continuous-conservative-transport-conduit)
- [3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics](#3-continuous-leaky-integrate-and-fire-lif-dynamics)
- [4. Control-Volume 3-Exit Boundary Operator and Global Conservation](#4-control-volume-3-exit-boundary-operator-and-global-conservation)
- [5. Continuous-to-Discrete Exactness and Convergence Bounds](#5-continuous-to-discrete-exactness-and-convergence-bounds)

---

## 1. Closed Measure Lexicon and Lyapunov Valuation

### Measures, Concepts, Parameter Ranges, and Conversion Edges

A `Lexicon` defines a closed vocabulary of three components:

- Measures: named scalar quantities in the Measure namespace.
- Concepts: named interaction types in the separate Concept namespace. Each concept carries an
  ordered list of optionally named closed parameter intervals (`ParamRange`) and a duplicate-free
  measure whitelist (`allowedMeasures`). An empty whitelist accepts any measure, a singleton binds
  one measure, and two or more entries form an explicit whitelist.
- Conversions: directed conversion edges `(u → v, rate, loss)` between measures.

When a single conversion hop transfers $\mu$ units of $u$ to $v$:
- $(1 - \text{loss}) \cdot \mu$ leaves $u$ via `convOut(u)`;
- $\text{loss} \cdot \mu$ dissipates directly as open-system dissipation of $u$ (`diss(u)`);
- $\text{rate} \cdot \mu$ enters $v$ via `convIn(v)`.

**Key Properties**

- **Lexicon Validation Soundness**: Every Lexicon accepted by `validateLexicon` has non-empty, pairwise-distinct Measure names
  and non-empty, pairwise-distinct Concept names. Every Concept has a duplicate-free
  `allowedMeasures` whitelist, valid `ParamRange` bounds (`lo ≤ hi`), and distinct non-empty
  parameter names. All conversion edges satisfy `ValidEdge`, and Bellman-Ford relaxation yields a
  strictly positive Lyapunov valuation.
- **Parameter Clamping Range Inclusion**: Clamping any rational value $v$ into a valid closed interval $r = [\text{lo}, \text{hi}]$
  (`r.valid = true`) yields a value inside $r$ (`r.contains (r.clamp v)`).
- **In-Range Parameter Identity**: Any rational value $v$ already inside a `ParamRange` $r$ is unchanged by clamping (`r.clamp v = v`).
- **Parameter Clamping Idempotence**: Clamping into any valid `ParamRange` $r$ (`r.valid = true`) is idempotent: `r.clamp (r.clamp v) = r.clamp v`.
- **Conversion Edge Domain Equivalence**: The decidable scalar predicate `validConvEdgeParams` holds if and only if the conversion edge
  satisfies `ValidEdge` ($\text{rate} > 0 \land 0 \le \text{loss} < 1$).

> **Formal Proof**: [`OGMR.Lexicon` + 5 properties → verification.md#proof-lexicon_vocab](verification.md#proof-lexicon_vocab)

### No-Arbitrage and Lyapunov Conversion Laws

Let every directed conversion edge $e = (u \to v)$ satisfy $\text{rate}(e) > 0$ and
$0 \le \text{loss}(e) < 1$. The conversion graph admits a strictly positive valuation
$V : M \to \alpha_{>0}$ satisfying $V(v) \cdot \text{rate}(e) \le (1 - \text{loss}(e)) \cdot V(u)$
on every edge if and only if every directed cycle $c$ obeys:

$$\prod_{e \in c} \frac{\text{rate}(e)}{1 - \text{loss}(e)} \le 1$$

Since $1 - \text{loss}(e) \in (0, 1]$ on every edge, this condition implies
$\prod_{e \in c} \text{rate}(e) \le \prod_{e \in c} (1 - \text{loss}(e)) \le 1$. Thus no cyclic
sequence of conversions can create net measure. Bellman-Ford relaxation decides this cycle
condition in finite time.

**Key Properties**

- **Bellman-Ford Decidability Equivalence**: Bellman-Ford validation (`validateConversions edges = true`) is sound and complete. It holds
  if and only if every edge satisfies `ValidEdge` and there exists a strictly positive Lyapunov
  valuation (`IsValidValuation`).
- **Multi-Hop Lyapunov Monotonicity**: For any valid multi-hop conversion path $p : s \leadsto t$, valid valuation $V$, and input
  $\mu \ge 0$, cumulative valued waste plus the valued output at $t$ never exceeds the initial
  valued input at $s$:

  $$\text{waste}_V(p, \mu) + V(t) \cdot \mu_{\text{out}} \le V(s) \cdot \mu$$

  Total Lyapunov value is non-increasing along every valid path, with equality permitted.

> **Formal Proof**: [`OGMR.theorem2_no_arbitrage_iff` + 2 properties → verification.md#proof-lexicon_no_arb](verification.md#proof-lexicon_no_arb)

### Canonical All-Pairs Conversion Routing

For every valid conversion graph (`validateConversions edges = true`), the exact-rational
all-pairs route compiler `compileApsp` ranks candidate walks lexicographically by four criteria
in priority order:

- maximum cumulative conversion rate $\prod \text{rate}$;
- maximum cumulative retention $\prod (1 - \text{loss})$;
- minimum hop count;
- lexicographically smallest sequence of measure-ID vertices.

Under this ranking, `compileApsp` satisfies four properties:

1. A route from $u$ to $v$ exists if and only if a directed walk from $u$ to $v$ exists, and the
   selected route is globally optimal across all walks from $u$ to $v$.
2. Any two globally optimal walks between $u$ and $v$ produce the same `ConvRoute`, including its
   edge list, even with parallel edges.
3. Every self-route $(u, u)$ compiles to the zero-hop identity (`rateProd = 1`,
   `retentionProd = 1`, `hops = 0`, `edges = []`).
4. Permuting `edges` preserves validation and yields the same routing table.

**Key Properties**

- **Zero-Hop Self-Conversion Identity**: Whenever `validateConversions edges = true`, every self-route $(u, u)$ compiles to the
  zero-hop identity (`rateProd = 1`, `retentionProd = 1`, `hops = 0`, `edges = []`).
- **Strict Positivity of Route Rates**: Every compiled conversion route in a `CompiledLexicon` has a strictly positive cumulative
  conversion rate (`0 < rt.rateProd`).

> **Formal Proof**: [`OGMR.compileApsp_canonical_optimal_and_invariant` + 2 properties → verification.md#proof-lexicon_apsp](verification.md#proof-lexicon_apsp)

---

## 2. Continuous Conservative Transport Conduit

### Continuous-Time Skorokhod Reflection Conduit

Given an initial buffer $Q_0 \ge 0$, a non-negative non-decreasing cumulative inflow
$A_{\text{in}}$ (continuous, piecewise, or impulsive), and a transport capacity
$B \in [0, +\infty]$, the pair $(Q, \Phi)$ is a Continuous Skorokhod Solution if and only if
it satisfies four axioms:

1. Exact conservation: $Q(t) + \Phi(t) = Q_0 + A_{\text{in}}(t)$ for all $t \ge 0$.
2. Non-negativity: $Q(t) \ge 0$ for all $t \ge 0$.
3. Capacity feasibility (`RateBounded Φ B`): for finite capacity $B = b$, $\Phi(0) = 0$ and
   $\Phi(t) - \Phi(s) \le b(t - s)$ for all $0 \le s \le t$; for $B = +\infty$, instantaneous
   transport is permitted.
4. Maximality: for every capacity-feasible cumulative outflow $\Psi$ with
   $\Psi(t) \le Q_0 + A_{\text{in}}(t)$ for all $t \ge 0$, we have $\Psi(t) \le \Phi(t)$
   for all $t \ge 0$.

**Key Properties**

- **Uniqueness and Capacity Monotonicity**: Over any linearly ordered field, suppose Continuous Skorokhod Solutions exist for an initial
  buffer $Q_0 \ge 0$ and cumulative inflow $A_{\text{in}}$. Any two solutions $(Q_1, \Phi_1)$ and
  $(Q_2, \Phi_2)$ for the same capacity $B \in [0, +\infty]$ agree at every $t \ge 0$:
  $\Phi_1(t) = \Phi_2(t)$ and $Q_1(t) = Q_2(t)$. Moreover, if $B_1 \le B_2$ in $[0, +\infty]$, then
  $\Phi_1(t) \le \Phi_2(t)$ and $Q_2(t) \le Q_1(t)$ for all $t \ge 0$.
- **Closed-Form Constant-Inflow Trajectory**: For any initial buffer $Q_0 \ge 0$, constant inflow rate $I \ge 0$, and finite capacity
  $b \ge 0$, the closed-form trajectory

  $$\Phi^*(t) = \min(Q_0 + I t,\; b t), \qquad Q^*(t) = (Q_0 + I t) - \Phi^*(t)$$

  is the unique Continuous Skorokhod Solution on all $t \ge 0$, covering both saturated ($I \ge b$)
  and draining ($I < b$) regimes.

> **Formal Proof**: [`OGMR.Theory.IsSkorokhodSolution` + 2 properties → verification.md#proof-conduit_skorokhod](verification.md#proof-conduit_skorokhod)

---

## 3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics

### Exponential Decay Semigroup and LIF Dynamics

Axiomatizes a continuous exponential decay semigroup $\text{decay}(x) = e^{-x}$ for $x \ge 0$
over any linearly ordered field $\alpha$:

- $\text{decay}(0) = 1$ and $\text{decay}(x + y) = \text{decay}(x)\,\text{decay}(y)$ for all $x, y \ge 0$;
- $0 < \text{decay}(x) \le 1$ for all $x \ge 0$;
- $0 \le 1 - \text{decay}(x)\,P_3(x) \le \frac{x^4}{24}$ for all $x \ge 0$,
  where $P_3(x) = 1 + x + \frac{x^2}{2} + \frac{x^3}{6}$.

**Key Properties**

- **LIF Conservation, Semigroup Law, and Ceiling**: For every leak rate $\gamma > 0$, initial charge $A_0$, constant inflow rate $I$, and times
  $t, t_1, t_2 \ge 0$:

  1. Exact conservation holds: $A_{\text{LIF}}(t) + L_{\text{LIF}}(t) = A_0 + I t$.
  2. Evolving over $[0, t_1]$ and then $[t_1, t_1 + t_2]$ yields the same state
     $A_{\text{LIF}}(t_1 + t_2)$ and cumulative leak $L_{\text{LIF}}(t_1 + t_2)$ as a single
     interval $[0, t_1 + t_2]$.
  3. If $A_0 \le I / \gamma$, then $A_{\text{LIF}}(t) \le I / \gamma$ for all $t \ge 0$. In
     particular, when $I / \gamma < \Theta$, the charge stays strictly below threshold $\Theta$.
- **First-Passage Uniqueness and Threshold Split**: Suppose continuous LIF accumulation reaches threshold $\Theta$ at time $\tau_0 \ge 0$, with
  $\gamma > 0$, $I \ge 0$, and $A_0 \ge 0$:

  1. Splitting the evolution at $\tau_0$ and emitting quantum $\Theta$ conserves total measure
     across $[0, \tau_0]$ and $[\tau_0, \tau_0 + \delta]$:
     $$L_{\text{LIF}}(\tau_0) + \Theta + L_{\text{LIF}}^{\text{post}}(\delta) + A_{\text{LIF}}^{\text{post}}(\delta) = A_0 + I(\tau_0 + \delta)$$
  2. Cumulative leak satisfies $L_{\text{LIF}}(\tau_0) \ge 0$, and when $I > 0$ the crossing time
     obeys $\frac{\Theta - A_0}{I} \le \tau_0$.
  3. Whenever $A_0 < I / \gamma$, $A_{\text{LIF}}(t)$ is strictly increasing for $t \ge 0$, so any
     two crossing times $\tau_1, \tau_2 \ge 0$ with
     $A_{\text{LIF}}(\tau_1) = \Theta = A_{\text{LIF}}(\tau_2)$ satisfy $\tau_1 = \tau_2$.

> **Formal Proof**: [`OGMR.ExpSemigroup` + 2 properties → verification.md#proof-lif_semigroup](verification.md#proof-lif_semigroup)

---

## 4. Control-Volume 3-Exit Boundary Operator and Global Conservation

### Control-Volume 3-Exit Boundary Operator

An open-system control-volume boundary interaction takes six inputs:

- buffered measure $Q \ge 0$ and static pre-split fraction $W_{\text{flow}} \in [0, 1]$;
- chosen discharge $\Delta q \in [0, Q]$ and external consumption $c \in [0, (1 - W_{\text{flow}})\Delta q]$;
- normalized contact shares $g_k \ge 0$ with $\sum_k g_k \le 1$, and a closure flag $\text{closing} \in \{\text{false}, \text{true}\}$.

From these inputs, `controlVolumeStep` computes the 3-exit boundary partition:

$$q_{\text{after}} = Q - \Delta q, \qquad \mu_{\text{flow}} = W_{\text{flow}} \cdot \Delta q, \qquad \text{budget} = (1 - W_{\text{flow}}) \cdot \Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{if } \neg\text{closing}\; (q_{\text{after}} \text{ sealed}) \\ r_{\text{slice}} + q_{\text{after}} & \text{if } \text{closing}\; (q_{\text{next}} = 0) \end{cases}$$
$$\mu_{\text{match}, k} = g_k \cdot P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) \cdot P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{if } \neg\text{closing} \\ 0 & \text{if } \text{closing} \end{cases}$$

Constant-rate capacity-bounded transport (`channelStep`) is the special case where
$\Delta q = \text{sliceQty}(Q, \Delta\tau, B)$, equal to $\min(Q, b \cdot \Delta\tau)$ for finite
capacity $B = b$ and $Q$ for $B = +\infty$.

**Key Properties**

- **Control-Volume Conservation Identity**: In both open and terminal closure phases, for any discharge $\Delta q$ and consumption $c$,
  the boundary operator conserves measure exactly:

  $$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$$

  Any unallocated downstream share $1 - \sum_k g_k$ routes directly to the dissipation complement
  $\mu_{\text{rest}}$, so total measure is neither created nor double-counted.
- **Zero-Discharge Hold Sealing**: When an open control volume holds with zero discharge ($\Delta q = 0$, $c = 0$,
  `closing = false`), every emitted flux vanishes:
  $\mu_{\text{flow}} = \text{budget} = r_{\text{slice}} = \sum_k \mu_{\text{match}, k} = \mu_{\text{rest}} = 0$.
  The entire buffer remains sealed, with $q_{\text{next}} = q_{\text{after}} = Q$.
- **Zero-Discharge Closure Unsealing**: When a control volume closes with zero discharge ($\Delta q = 0$, $c = 0$, `closing = true`),
  the slice fluxes vanish ($\mu_{\text{flow}} = \text{budget} = r_{\text{slice}} = 0$). The entire
  sealed buffer unseals directly into $\sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} = Q$,
  leaving $q_{\text{next}} = 0$.
- **Control-Volume Input Clamping Safety**: For any $Q \ge 0$ and arbitrary untrusted inputs, `sanitizedControlVolumeStep` clamps
  $W_{\text{flow}}' \in [0, 1]$, $\Delta q' \in [0, Q]$, and $c' \in [0, (1 - W_{\text{flow}}')\Delta q']$,
  and normalizes gains whenever $\sum_k \max(0, g_k) > 1$. Every output is non-negative and obeys
  exact conservation; open steps seal $q_{\text{next}} = q_{\text{after}}$ while releasing
  $\Delta q' \le Q$, and closing steps flush $q_{\text{next}} = 0$.
- **Positive 1-Homogeneity Under Unit Rescaling**: Scaling $(Q, \Delta q, c)$ by any scalar $\lambda \in \alpha$ (in particular any positive unit
  rescale $\lambda > 0$) scales every output component of `controlVolumeStep` linearly by $\lambda$.
  Specifically, $\Delta q$, $q_{\text{after}}$, $\mu_{\text{flow}}$, $\text{budget}$, $r_{\text{slice}}$,
  each $\mu_{\text{match}, k}$, $\mu_{\text{rest}}$, and $q_{\text{next}}$ all multiply by $\lambda$.
- **Capacity Continuity and Lipschitz Stability**: Finite and infinite capacities in the constant-rate specialization `channelStep` form a single
  continuous family:

  1. Whenever $b \cdot \Delta\tau \ge Q$, finite capacity $b$ produces the same boundary partition
     as $B = +\infty$.
  2. For all finite capacities $b_1 \le b_2$ and $\Delta\tau \ge 0$, the discharge $\Delta q(b)$ is
     non-decreasing and satisfies
     $0 \le \Delta q(b_2) - \Delta q(b_1) \le (b_2 - b_1) \cdot \Delta\tau$.

> **Formal Proof**: [`OGMR.controlVolumeStep` + 6 properties → verification.md#proof-boundary_op](verification.md#proof-boundary_op)

### Continuous Open-System Thermodynamic Law

Suppose an open system satisfies the per-measure continuous conservation balance for every
measure $m \in M$ at time $t \ge 0$:

$$\Phi_{\text{in}, m}(t) + \Phi_{\text{convIn}, m}(t) = \Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t) + \Phi_{\text{convOut}, m}(t)$$

For any valid no-arbitrage Lexicon valuation $V : M \to \alpha_{>0}$ under which valued conversion
inflow never exceeds valued conversion outflow, summing across all measures yields the global
Lyapunov inequality:

$$\sum_{m \in M} V(m)\,\Big(\Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t)\Big) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{in}, m}(t)$$

No network topology, conversion cycle, or boundary interaction can create net valued measure at
any continuous time $t \ge 0$.

> **Formal Proof**: [`OGMR.Theory.continuous_global_lyapunov_bound` → verification.md#proof-boundary_thermo](verification.md#proof-boundary_thermo)

---

## 5. Continuous-to-Discrete Exactness and Convergence Bounds

### Exact Skorokhod Sampling and Inflow Convergence

Let $Q_0 \ge 0$ be an initial buffer, $I \ge 0$ a constant inflow rate, $b \ge 0$ a finite
capacity, and $\Delta\tau_1, \Delta\tau_2 \ge 0$ time increments.

1. A single discrete Refill-Then-Slice step, $\Delta q = \min(Q_0 + I\Delta\tau, b\Delta\tau)$,
   equals the unique Continuous Skorokhod Solution $(\Phi^*(\Delta\tau), Q^*(\Delta\tau))$.
2. Splitting a step into $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ produces the same cumulative
   outflow ($\Delta q_1 + \Delta q_2 = \Delta q_T$) and final buffer ($q_2 = q_T$) as one combined
   step.

**Key Properties**

- **Time-Varying Inflow Discretization Bound**: Suppose a cumulative inflow $A_{\text{in}}(t)$ satisfies the rate envelope
  $I_{\min} \cdot t \le A_{\text{in}}(t) \le I_{\max} \cdot t$ on $[0, \Delta\tau]$, with
  $0 \le I_{\min} \le I_{\max}$. Then the true Continuous Skorokhod outflow $\Phi(\Delta\tau)$ and
  the discrete Refill-Then-Slice step
  $\Phi_{\text{disc}}(\Delta\tau) = \min(Q_0 + A_{\text{in}}(\Delta\tau), b\Delta\tau)$ satisfy:

  $$0 \;\le\; \Phi_{\text{disc}}(\Delta\tau) - \Phi(\Delta\tau) \;\le\; (I_{\max} - I_{\min}) \cdot \Delta\tau$$

  As the rate spread $I_{\max} - I_{\min} \to 0$, this one-step error vanishes faster than
  $\Delta\tau$. When $I_{\min} = I_{\max}$, the error is zero.

> **Formal Proof**: [`OGMR.Theory.bridge_skorokhod_refill_then_slice_exact` + 1 property → verification.md#proof-bridge_conduit](verification.md#proof-bridge_conduit)

### LIF Sampling and Padé [0/3] Error

With the exact decay factor $\alpha(\Delta\tau) = \text{decay}(\gamma\Delta\tau)$, the
discrete LIF update (`lifNext`, `lifLeak`) equals continuous LIF evolution. Subdividing
$\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ produces the same final state and cumulative leak as
one combined step.

**Key Properties**

- **Padé [0/3] Local Error and Damping**: Over any linearly ordered field with `ExpSemigroup α`, consider the rational Padé `[0/3]`
  kernel $\alpha_{\text{Padé}}(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$ for
  dimensionless stiffness $x = \gamma\Delta\tau \ge 0$. This kernel has $O(x^4)$ local one-step
  error, yielding third-order global accuracy over fixed time intervals with constant coefficients.
  Three one-step bounds hold:

  1. Decay error:
     $$0 \;\le\; \alpha_{\text{Padé}}(x) - \text{decay}(x) \;\le\; \frac{x^4}{24}$$
  2. LIF state error: for any $\gamma > 0$, $\Delta\tau \ge 0$, $I$, $A_0$, and bound
     $|A_0 - I/\gamma| \le d$ with $d \ge 0$,
     $$\left|\text{lifNext}\!\left(\gamma, I, A_0, \alpha_{\text{Padé}}(\gamma\Delta\tau)\right) - A_{\text{LIF}}(\Delta\tau)\right| \;\le\; \frac{(\gamma\Delta\tau)^4}{24}\,d$$
  3. Positive-real damping: for all $x > 0$,
     $0 < \alpha_{\text{Padé}}(x) < \frac{1}{1 + x} < 1$ and
     $\beta_{\text{Padé}}(x) = \frac{1 - \alpha_{\text{Padé}}(x)}{x} \in (0, 1]$.

> **Formal Proof**: [`OGMR.Theory.bridge_lif_exact_semigroup` + 1 property → verification.md#proof-bridge_lif](verification.md#proof-bridge_lif)

### Collision-Close Discretization Bound

Suppose an open finite-capacity boundary closes mid-flight upon an external collision event
(`closing = true`, $g = 1$). The excess measure released into the collision pool
$P = r_{\text{slice}} + q_{\text{after}}$ above the post-slice remainder $q_{\text{after}}$
satisfies:

$$0 \;\le\; P - q_{\text{after}} \;\le\; (1 - W_{\text{flow}}) \cdot b \cdot \Delta\tau$$

The extra slice-period contribution during the closing step is therefore $O(\Delta\tau)$ as
$\Delta\tau \to 0$.

> **Formal Proof**: [`OGMR.Theory.bridge_collision_close_discretization_bound` → verification.md#proof-bridge_collision](verification.md#proof-bridge_collision)

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`; axioms: `propext`, `Classical.choice`, `Quot.sound`).*
