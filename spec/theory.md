# OGMR Continuous Core Theory (v1.0)

> Tier 0 — Continuous Measure-Flow Algebra, Skorokhod Reflection, Continuous LIF, and Discretization Bounds

Tier 0 defines continuous-time mathematical laws and discretization bridges only. Flow graphs, discrete stepping, and boundary channel roles are specified in [runtime.md](runtime.md), and Lean 4 theorem signatures are collected in [verification.md](verification.md).

## Table of Contents

- [1. Closed Measure Lexicon and Lyapunov Valuation](#1-closed-measure-lexicon-and-lyapunov-valuation)
- [2. Continuous Conservative Transport Conduit](#2-continuous-conservative-transport-conduit)
- [3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics](#3-continuous-leaky-integrate-and-fire-lif-dynamics)
- [4. Control-Volume 3-Exit Boundary Operator and Global Conservation](#4-control-volume-3-exit-boundary-operator-and-global-conservation)
- [5. Continuous-to-Discrete Exactness and Convergence Bounds](#5-continuous-to-discrete-exactness-and-convergence-bounds)

---

## 1. Closed Measure Lexicon and Lyapunov Valuation

### Measure Set, Conversion Multigraph, and Closed Scalar Intervals

A closed measure lexicon specifies three mathematical components:

- A finite set of measures $M = \{0, \dots, n_M - 1\}$ with pairwise-distinct non-empty
  identifiers.
- A finite directed conversion multigraph $(M, E_{\text{conv}})$, where each directed edge
  $e = (u \to v, \text{rate}_e, \text{loss}_e) \in E_{\text{conv}}$ carries a conversion rate
  $\text{rate}_e > 0$ and a fractional dissipation loss $\text{loss}_e \in [0, 1)$.
- A finite set of interaction concepts $C = \{0, \dots, n_C - 1\}$ with pairwise-distinct
  non-empty identifiers, where each concept $c \in C$ is associated with a permitted measure
  subset $M_c \subseteq M$ and an ordered tuple of positional parameters. Each parameter carries
  an optional identifier and a closed scalar interval $I = [lo, hi] \subseteq [-\infty, +\infty]$
  (with $lo \le hi$ whenever both endpoints are finite); unnamed positional parameters are
  permitted, and all non-empty parameter identifiers within a concept are pairwise distinct.

When a single conversion edge $e = (u \to v, \text{rate}_e, \text{loss}_e)$ processes a flux
$\mu \ge 0$ of measure $u$:
- $(1 - \text{loss}_e)\,\mu$ leaves $u$ as conversion outflow $\Phi_{\text{convOut}, u}$;
- $\text{loss}_e\,\mu$ leaves $u$ as open-system dissipation $\Phi_{\text{diss}, u}$;
- $\text{rate}_e\,\mu$ enters $v$ as conversion inflow $\Phi_{\text{convIn}, v}$.

**Key Properties**

- **Lexicon Well-Formedness Soundness**: Every admissible measure lexicon satisfies all structural and algebraic well-formedness
  conditions: measure identifiers in $M$ are non-empty and pairwise distinct; concept identifiers
  in $C$ are non-empty and pairwise distinct; each concept carries duplicate-free permitted
  measures and positional parameters with optional identifiers, where every parameter interval is
  a non-empty closed interval ($lo \le hi$ whenever both endpoints are finite) and all non-empty
  parameter identifiers within a concept are pairwise distinct; every conversion edge
  $e \in E_{\text{conv}}$ satisfies $\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$; and the
  conversion multigraph admits a positive rational valuation $V : M \to \mathbb{Q}_{>0}$
  satisfying $V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$ on every edge
  $e = (u \to v) \in E_{\text{conv}}$.
- **Closed Interval Projection Inclusion**: For any non-empty closed interval $I = [lo, hi] \subseteq [-\infty, +\infty]$ (with
  $lo \le hi$ whenever both endpoints are finite) and any rational scalar $v \in \mathbb{Q}$, the
  interval projection $\operatorname{proj}_I(v)$ lies in $I$.
- **In-Range Projection Identity**: For any closed interval $I = [lo, hi] \subseteq [-\infty, +\infty]$ and any rational scalar
  $v \in I$, the interval projection leaves $v$ unchanged: $\operatorname{proj}_I(v) = v$.
- **Closed Interval Projection Idempotence**: For any non-empty closed interval $I = [lo, hi] \subseteq [-\infty, +\infty]$ (with
  $lo \le hi$ whenever both endpoints are finite) and any rational scalar $v \in \mathbb{Q}$,
  interval projection is idempotent:
  $\operatorname{proj}_I(\operatorname{proj}_I(v)) = \operatorname{proj}_I(v)$.
- **Conversion Edge Parameter Domain Decidability**: For any directed conversion edge $e = (u \to v, \text{rate}_e, \text{loss}_e)$ with
  rational parameters, edge-parameter admissibility is decidably equivalent to
  $\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lexicon_vocab](verification.md#proof-lexicon_vocab)

### No-Arbitrage and Lyapunov Conversion Laws

Over any linearly ordered field $\alpha$, let $(M, E_{\text{conv}})$ be a finite directed
conversion multigraph in which every edge $e = (u \to v) \in E_{\text{conv}}$ satisfies
$\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$. Then $(M, E_{\text{conv}})$ admits a positive
valuation $V : M \to \alpha_{>0}$ satisfying
$V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$ (equivalently,
$\text{loss}_e\,V(u) + \text{rate}_e\,V(v) \le V(u)$) on every edge
$e = (u \to v) \in E_{\text{conv}}$ if and only if every directed closed walk (in particular,
every directed cycle) $c$ obeys:

$$\prod_{e \in c} \frac{\text{rate}_e}{1 - \text{loss}_e} \le 1.$$

Since $1 - \text{loss}_e \in (0, 1]$ on every edge, this condition implies
$\prod_{e \in c} \text{rate}_e \le \prod_{e \in c} (1 - \text{loss}_e) \le 1$, so no cyclic
sequence of conversions can create net measure. Finite multiplicative Bellman-Ford relaxation
constructs a witness valuation in $|M|$ rounds whenever the cycle condition holds.

**Key Properties**

- **Bellman-Ford No-Arbitrage Decidability**: Over exact rational edge parameters ($\alpha = \mathbb{Q}$), finite multiplicative
  Bellman-Ford relaxation with edge-domain checking is sound and complete: it accepts a finite
  conversion multigraph $(M, E_{\text{conv}})$ if and only if every edge $e \in E_{\text{conv}}$
  satisfies $\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$ and there exists a positive
  rational valuation $V : M \to \mathbb{Q}_{>0}$ satisfying
  $V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$ on every edge
  $e = (u \to v) \in E_{\text{conv}}$.
- **Multi-Hop Lyapunov Monotonicity**: Over any linearly ordered field $\alpha$, let $(M, E_{\text{conv}})$ be a conversion
  multigraph with $\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$ on every edge, and let
  $V : M \to \alpha_{>0}$ be a no-arbitrage valuation satisfying
  $V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$ on every edge $e = (u \to v) \in E_{\text{conv}}$.
  For any directed walk $p = (e_1, \dots, e_k)$ from $s$ to $t$ and any input $\mu \ge 0$, letting
  $\mu_0 = \mu$ and $\mu_j = \text{rate}_{e_j}\,\mu_{j-1}$ so that $\mu_{\text{out}} = \mu_k$ and
  cumulative valued dissipation is
  $\text{waste}_V(p, \mu) = \sum_{j=1}^k \text{loss}_{e_j}\,V(u_j)\,\mu_{j-1}$, we have:

  $$\text{waste}_V(p, \mu) + V(t)\,\mu_{\text{out}} \le V(s)\,\mu.$$

  Total Lyapunov value is non-increasing along every directed walk, with equality permitted.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lexicon_no_arb](verification.md#proof-lexicon_no_arb)

### Canonical Optimal All-Pairs Conversion Paths

Over an arbitrage-free finite conversion multigraph $(M, E_{\text{conv}})$ with rational
edge parameters ($\text{rate}_e > 0$ and $0 \le \text{loss}_e < 1$ on every edge, and fixed
vertex indexing $M = \{0, \dots, n_M - 1\}$), candidate directed walks $w = (e_1, \dots, e_k)$
from $u$ to $v$ are ordered lexicographically by four criteria in priority order:

1. maximum cumulative conversion rate $\prod_{e \in w} \text{rate}_e$;
2. maximum cumulative retention $\prod_{e \in w} (1 - \text{loss}_e)$;
3. minimum hop count $|w|$;
4. lexicographically smallest target-vertex index sequence $(v_1, \dots, v_k)$ along $w$.

Under this ranking, all-pairs optimal conversion paths satisfy four laws:

1. **Existence and global optimality**: an optimal path from $u$ to $v$ exists if and only if
   a directed walk from $u$ to $v$ exists, and no walk from $u$ to $v$ outranks it.
2. **Canonical uniqueness**: any two globally optimal walks from $u$ to $v$ yield the same
   cumulative rate, cumulative retention, hop count, and edge sequence, even in the presence of
   parallel edges.
3. **Zero-hop self-identity**: for every measure $u \in M$, the optimal self-path from $u$ to
   $u$ is the empty zero-hop walk (cumulative rate $1$, cumulative retention $1$, $0$ hops).
4. **Edge-order permutation invariance**: any permutation of the multiset representation of
   $E_{\text{conv}}$ preserves no-arbitrage admissibility and induces the same all-pairs
   optimal path table.

**Key Properties**

- **Zero-Hop Self-Conversion Identity**: In any arbitrage-free conversion multigraph $(M, E_{\text{conv}})$ with rational edge
  parameters, the canonical optimal self-path from any measure $u \in M$ to itself is the empty
  zero-hop walk, with cumulative rate $1$, cumulative retention $1$, and hop count $0$.
- **Positivity of Optimal Path Rates**: In any admissible measure lexicon, every optimal conversion path $w$ between reachable
  measures $u, v \in M$ has positive cumulative conversion rate
  $\prod_{e \in w} \text{rate}_e > 0$.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lexicon_apsp](verification.md#proof-lexicon_apsp)

---

## 2. Continuous Conservative Transport Conduit

### Continuous-Time Skorokhod Reflection Conduit

Over a linearly ordered field $\alpha$, let $Q_0 \in \alpha$ be an initial buffer, let
$A_{\text{in}} : \alpha_{\ge 0} \to \alpha$ be a non-negative, non-decreasing cumulative inflow
trajectory (unifying continuous streams, piecewise inflows, and instantaneous impulses), and let
$B \in [0, +\infty]$ be a transport capacity. A pair $(Q, \Phi)$, where
$Q : \alpha_{\ge 0} \to \alpha$ is the buffered measure trajectory and
$\Phi : \alpha_{\ge 0} \to \alpha$ is a non-negative, non-decreasing cumulative outflow
trajectory, is a Continuous Skorokhod Solution if and only if it satisfies four axioms:

1. Exact conservation: $Q(t) + \Phi(t) = Q_0 + A_{\text{in}}(t)$ for all $t \ge 0$.
2. Non-negativity: $Q(t) \ge 0$ for all $t \ge 0$.
3. Capacity feasibility: for finite capacity $B = b$, $\Phi(0) = 0$ and
   $\Phi(t) - \Phi(s) \le b(t - s)$ for all $0 \le s \le t$; for $B = +\infty$, no rate
   constraint is imposed (instantaneous transport is permitted).
4. Maximality: for every non-negative, non-decreasing, capacity-feasible cumulative outflow
   $\Psi$ satisfying $\Psi(t) \le Q_0 + A_{\text{in}}(t)$ for all $t \ge 0$, we have
   $\Psi(t) \le \Phi(t)$ for all $t \ge 0$.

**Key Properties**

- **Uniqueness and Capacity Monotonicity**: Over any linearly ordered field $\alpha$, let $Q_0 \in \alpha$ and let $A_{\text{in}}$ be a
  non-negative, non-decreasing cumulative inflow. Any two Continuous Skorokhod Solutions
  $(Q_1, \Phi_1)$ and $(Q_2, \Phi_2)$ for the same capacity $B \in [0, +\infty]$ agree pointwise for
  all $t \ge 0$: $\Phi_1(t) = \Phi_2(t)$ and $Q_1(t) = Q_2(t)$. Moreover, if $B_1 \le B_2$ in the
  extended capacity order (with $+\infty$ as the top element), then any solutions $(Q_1, \Phi_1)$
  for $B_1$ and $(Q_2, \Phi_2)$ for $B_2$ satisfy $\Phi_1(t) \le \Phi_2(t)$ and
  $Q_2(t) \le Q_1(t)$ for all $t \ge 0$.
- **Closed-Form Constant-Inflow Trajectory**: Over any linearly ordered field $\alpha$, for any initial buffer $Q_0 \ge 0$, constant inflow
  rate $I \ge 0$ (giving $A_{\text{in}}(t) = I t$), and finite capacity $b \ge 0$, the closed-form
  trajectory

  $$\Phi^*(t) = \min(Q_0 + I t,\; b t), \qquad Q^*(t) = (Q_0 + I t) - \Phi^*(t)$$

  is the unique Continuous Skorokhod Solution on all $t \ge 0$, covering both saturated ($I \ge b$)
  and draining ($I < b$) regimes.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-conduit_skorokhod](verification.md#proof-conduit_skorokhod)

---

## 3. Continuous Leaky Integrate-and-Fire (LIF) Dynamics

### Exponential Decay Semigroup and LIF Dynamics

An exponential decay semigroup over a linearly ordered field $\alpha$ is a map $x \mapsto e^{-x}$
defined for all $x \ge 0$ (realizing the standard real exponential over $\mathbb{R}$) satisfying:

- $e^{-0} = 1$ and $e^{-(x + y)} = e^{-x}\,e^{-y}$ for all $x, y \ge 0$;
- $0 < e^{-x} \le 1$ for all $x \ge 0$;
- $0 \le 1 - e^{-x}\,P_3(x) \le \frac{x^4}{24}$ for all $x \ge 0$,
  where $P_3(x) = 1 + x + \frac{x^2}{2} + \frac{x^3}{6}$.

Given a leak rate $\gamma > 0$, initial charge $A_0 \in \alpha$, and constant inflow rate
$I \in \alpha$, the continuous leaky integrate-and-fire (LIF) state $A(t)$ and cumulative leakage
$L(t)$ for $t \ge 0$ are defined by:

$$A(t) = e^{-\gamma t} A_0 + \frac{I}{\gamma}\left(1 - e^{-\gamma t}\right), \qquad L(t) = A_0 + I t - A(t).$$

In the zero-leak limit $\gamma \to 0^+$, these reduce to lossless accumulation $A(t) = A_0 + I t$
and $L(t) = 0$.

**Key Properties**

- **LIF Conservation, Semigroup Law, and Ceiling**: Over any linearly ordered field $\alpha$ equipped with an exponential decay semigroup, for every
  leak rate $\gamma > 0$, arbitrary scalars $A_0, I \in \alpha$, and times $t_1, t_2 \ge 0$, the
  continuous LIF state $A(t) = e^{-\gamma t} A_0 + \frac{I}{\gamma}\left(1 - e^{-\gamma t}\right)$
  and cumulative leakage $L(t) = A_0 + I t - A(t)$ satisfy:

  1. Exact algebraic conservation: $A(t_1) + L(t_1) = A_0 + I t_1$.
  2. Exact semigroup composition: evolving over $[0, t_1]$ to state $A_1 = A(t_1)$ and then over
     $[t_1, t_1 + t_2]$ from initial state $A_1$ yields the same final state $A(t_1 + t_2)$ and
     the same cumulative leakage $L(t_1) + L_{\text{post}}(t_2) = L(t_1 + t_2)$ as a single
     evolution over $[0, t_1 + t_2]$ (where $L_{\text{post}}(t_2) = A_1 + I t_2 - A(t_1 + t_2)$).
  3. Steady-state ceiling: if $A_0 \le I / \gamma$, then $A(t_1) \le I / \gamma$. In particular,
     whenever $I / \gamma < \Theta$, the charge stays strictly below threshold $\Theta$.
- **First-Passage Uniqueness and Threshold Split**: Over any linearly ordered field $\alpha$ equipped with an exponential decay semigroup, suppose
  the continuous LIF state satisfies $A(\tau_0) = \Theta$ at time $\tau_0$, and let
  $A^{\text{post}}(\delta)$ and $L^{\text{post}}(\delta)$ denote the post-reset LIF state and
  leakage starting from reset charge $0$ over duration $\delta$:

  1. Algebraic threshold-split conservation (for arbitrary $\gamma, I, A_0, \Theta, \tau_0, \delta \in \alpha$
     with $A(\tau_0) = \Theta$): emitting quantum $\Theta$ at $\tau_0$ and resetting the state to
     $0$ preserves total measure across $[0, \tau_0]$ and $[\tau_0, \tau_0 + \delta]$:
     $$L(\tau_0) + \Theta + L^{\text{post}}(\delta) + A^{\text{post}}(\delta) = A_0 + I(\tau_0 + \delta).$$
  2. Non-negative leakage and crossing-time lower bound: under the physical non-negativity
     hypotheses $\gamma > 0$, $I \ge 0$, $A_0 \ge 0$, and $\tau_0 \ge 0$, cumulative leakage obeys
     $L(\tau_0) \ge 0$, and whenever $I > 0$ the crossing time satisfies
     $\frac{\Theta - A_0}{I} \le \tau_0$.
  3. First-passage uniqueness: whenever $\gamma > 0$ and $A_0 < I / \gamma$, $A(t)$ is strictly
     increasing on $t \ge 0$, so any two crossing times $\tau_1, \tau_2 \ge 0$ with
     $A(\tau_1) = \Theta = A(\tau_2)$ satisfy $\tau_1 = \tau_2$.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-lif_semigroup](verification.md#proof-lif_semigroup)

---

## 4. Control-Volume 3-Exit Boundary Operator and Global Conservation

### Control-Volume 3-Exit Boundary Operator

Over a linearly ordered field $\alpha$, the open-system control-volume 3-exit boundary
operator maps six arguments — buffer $Q$, pre-split fraction $W_{\text{flow}}$, discharge
$\Delta q$, consumption $c$, finite tuple of allocation weights $(g_k)$, and binary phase
(open or closing) — to a partition of $Q$:

$$q_{\text{after}} = Q - \Delta q, \qquad \mu_{\text{flow}} = W_{\text{flow}}\,\Delta q, \qquad \text{budget} = (1 - W_{\text{flow}})\,\Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{in open phase } (q_{\text{after}} \text{ sealed}) \\ r_{\text{slice}} + q_{\text{after}} & \text{in closing phase } (q_{\text{next}} = 0) \end{cases}$$
$$\mu_{\text{match}, k} = g_k\,P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{in open phase} \\ 0 & \text{in closing phase} \end{cases}$$

On the feasible domain $Q \ge 0$, $W_{\text{flow}} \in [0, 1]$, $\Delta q \in [0, Q]$,
$c \in [0, (1 - W_{\text{flow}})\Delta q]$, and $g_k \ge 0$ with $\sum_k g_k \le 1$, every
output component is non-negative.

The constant-rate capacity-bounded specialization sets the discharge over duration $\Delta\tau$
and capacity $B \in [0, +\infty]$ to:

$$\Delta q(Q, \Delta\tau, B) = \begin{cases} \min(Q,\, b\,\Delta\tau) & \text{if } B = b < +\infty \\ Q & \text{if } B = +\infty. \end{cases}$$

**Key Properties**

- **Control-Volume Conservation Identity**: Over any linearly ordered field $\alpha$, in both open and closing phases and for arbitrary
  scalars $Q, W_{\text{flow}}, \Delta q, c \in \alpha$ and weights $(g_k)$, the boundary operator
  satisfies the exact algebraic conservation identity:

  $$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q.$$

  Any unallocated share $1 - \sum_k g_k$ routes directly into the dissipation complement
  $\mu_{\text{rest}}$, so total measure is preserved without creation or double counting.
- **Zero-Discharge Hold Sealing**: In the open phase with zero discharge and zero consumption ($\Delta q = 0$, $c = 0$), every
  emitted flux vanishes for arbitrary $Q, W_{\text{flow}} \in \alpha$ and weights $(g_k)$:
  $\mu_{\text{flow}} = \text{budget} = r_{\text{slice}} = \sum_k \mu_{\text{match}, k} = \mu_{\text{rest}} = 0$.
  The entire buffer remains sealed, with $q_{\text{next}} = q_{\text{after}} = Q$.
- **Zero-Discharge Closure Unsealing**: In the closing phase with zero discharge and zero consumption ($\Delta q = 0$, $c = 0$), the
  slice fluxes vanish for arbitrary $Q, W_{\text{flow}} \in \alpha$ and weights $(g_k)$
  ($\mu_{\text{flow}} = \text{budget} = r_{\text{slice}} = 0$), while the sealed buffer
  $q_{\text{after}} = Q$ unseals directly into $\sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} = Q$,
  leaving $q_{\text{next}} = 0$.
- **Feasible-Domain Projection of the Boundary Operator**: Define the domain-projected boundary operator on any $Q \ge 0$ and arbitrary ordered-field
  arguments $(W_{\text{flow}}, \Delta q, c, (g_k))$ by projecting onto the feasible domain:
  $W_{\text{flow}}' = \operatorname{proj}_{[0,1]}(W_{\text{flow}})$,
  $\Delta q' = \operatorname{proj}_{[0,Q]}(\Delta q)$,
  $c' = \operatorname{proj}_{[0,(1 - W_{\text{flow}}')\Delta q']}(c)$, and
  $g_k' = \max(0, g_k)$ when $S = \sum_j \max(0, g_j) \le 1$ or $g_k' = \max(0, g_k) / S$ when
  $S > 1$, before applying the boundary operator. Every output component is non-negative
  ($0 \le \Delta q' \le Q$, $0 \le c' \le \text{budget}$, $\mu_{\text{flow}} \ge 0$,
  $\mu_{\text{match}, k} \ge 0$, $\mu_{\text{rest}} \ge 0$, $q_{\text{next}} \ge 0$) and satisfies
  exact conservation
  $\mu_{\text{flow}} + c' + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$.
  In the open phase, $q_{\text{next}} = q_{\text{after}}$ and total emitted measure equals
  $\Delta q' \le Q$; in the closing phase, $q_{\text{next}} = 0$.
- **1-Homogeneity Under Scalar Rescaling**: Scaling $(Q, \Delta q, c)$ by any scalar $\lambda \in \alpha$ (in particular, any positive
  unit rescale $\lambda > 0$) while holding $W_{\text{flow}}$, $(g_k)$, and the phase fixed
  scales every output component of the boundary operator linearly by $\lambda$: $\Delta q$,
  $q_{\text{after}}$, $\mu_{\text{flow}}$, $\text{budget}$, $r_{\text{slice}}$, each
  $\mu_{\text{match}, k}$, $\mu_{\text{rest}}$, and $q_{\text{next}}$ all multiply by $\lambda$.
- **Capacity Continuity and Lipschitz Stability**: In the constant-rate specialization of the boundary operator, for positive duration
  ($\Delta\tau > 0$), finite capacity $B = b$ reaches the infinite-capacity ($B = +\infty$)
  boundary partition once $b\,\Delta\tau \ge Q$; in general, whenever $b\,\Delta\tau \ge Q$,
  both capacities yield the same boundary partition. For non-negative duration ($\Delta\tau \ge 0$),
  finite-capacity discharge $\Delta q(Q, \Delta\tau, b) = \min(Q, b\,\Delta\tau)$ is
  non-decreasing and Lipschitz in $b$:
  $0 \le \Delta q(Q, \Delta\tau, b_2) - \Delta q(Q, \Delta\tau, b_1) \le (b_2 - b_1)\,\Delta\tau$
  for all finite capacities $b_1 \le b_2$.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-boundary_op](verification.md#proof-boundary_op)

### Continuous Open-System Thermodynamic Law

Over any linearly ordered field $\alpha$, suppose an open system over a finite measure set $M$
satisfies the per-measure continuous conservation balance for every $m \in M$ at time $t \ge 0$:

$$\Phi_{\text{in}, m}(t) + \Phi_{\text{convIn}, m}(t) = \Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t) + \Phi_{\text{convOut}, m}(t).$$

For any valuation $V : M \to \alpha$ satisfying the valued conversion-dissipation inequality at
time $t$,

$$\sum_{m \in M} V(m)\,\Phi_{\text{convIn}, m}(t) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{convOut}, m}(t)$$

(which holds automatically whenever $V : M \to \alpha_{>0}$ is a no-arbitrage lexicon valuation
and conversion fluxes arise from non-negative edge fluxes over $E_{\text{conv}}$), summing across
all measures yields the global Lyapunov inequality:

$$\sum_{m \in M} V(m)\,\Big(\Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t)\Big) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{in}, m}(t).$$

No network topology, conversion cycle, or boundary interaction can create net valued measure at
any continuous time $t \ge 0$.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-boundary_thermo](verification.md#proof-boundary_thermo)

---

## 5. Continuous-to-Discrete Exactness and Convergence Bounds

### Exact Skorokhod Sampling and Inflow Convergence

Over any linearly ordered field $\alpha$, let $Q_0 \ge 0$ be an initial buffer, $I \ge 0$ a
constant inflow rate, $b \ge 0$ a finite transport capacity, and
$\Delta\tau, \Delta\tau_1, \Delta\tau_2 \ge 0$ time increments. Define a discrete
Refill-Then-Slice step over duration $\Delta\tau$ from buffer $Q_0$ by
$\Delta q = \min(Q_0 + I\Delta\tau,\, b\Delta\tau)$ and $Q_1 = Q_0 + I\Delta\tau - \Delta q$.

1. **Single-step exactness**: the discrete discharge and post-step buffer match the unique
   Continuous Skorokhod Solution $(\Phi^*, Q^*)$ identically:
   $$\Delta q = \min(Q_0 + I\Delta\tau,\, b\Delta\tau) = \Phi^*(\Delta\tau), \qquad Q_1 = Q_0 + I\Delta\tau - \Delta q = Q^*(\Delta\tau).$$
2. **Subdivision invariance**: splitting a combined interval
   $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ into two consecutive Refill-Then-Slice steps
   produces the same cumulative outflow ($\Delta q_1 + \Delta q_2 = \Delta q_T$) and final buffer
   ($Q_2 = Q_T$) as a single combined step of duration $\Delta\tau$.

**Key Properties**

- **Time-Varying Inflow Discretization Bound**: Over any linearly ordered field $\alpha$, let $Q_0 \ge 0$, finite capacity $b \ge 0$, time
  increment $\Delta\tau \ge 0$, and rate bounds $I_{\min} \ge 0$ and $I_{\max} \in \alpha$ such
  that a non-negative, non-decreasing cumulative inflow $A_{\text{in}}$ satisfies the envelope
  $I_{\min}\,t \le A_{\text{in}}(t) \le I_{\max}\,t$ for all $t \in [0, \Delta\tau]$. For any
  Continuous Skorokhod Solution $(Q, \Phi)$ with initial buffer $Q_0$, inflow $A_{\text{in}}$, and
  capacity $b$, the discrete Refill-Then-Slice outflow estimator
  $\Phi_{\text{disc}}(\Delta\tau) = \min(Q_0 + A_{\text{in}}(\Delta\tau),\, b\Delta\tau)$
  satisfies:

  $$0 \;\le\; \Phi_{\text{disc}}(\Delta\tau) - \Phi(\Delta\tau) \;\le\; (I_{\max} - I_{\min})\,\Delta\tau.$$

  As the rate spread $I_{\max} - I_{\min} \to 0$, this one-step error vanishes faster than
  $\Delta\tau$; when $I_{\min} = I_{\max}$, the error is zero.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-bridge_conduit](verification.md#proof-bridge_conduit)

### LIF Sampling and Padé [0/3] Error

Over any linearly ordered field $\alpha$ equipped with an exponential decay semigroup, define
the one-step discrete LIF update with leak rate $\gamma > 0$, constant inflow $I \in \alpha$,
step duration $\Delta\tau \ge 0$, and decay factor $\alpha_{\text{step}} \in \alpha$ by:

$$\hat{A}(A_0, \alpha_{\text{step}}) = \alpha_{\text{step}}\,A_0 + \frac{1 - \alpha_{\text{step}}}{\gamma}\,I, \qquad \hat{L}(A_0, \Delta\tau, \alpha_{\text{step}}) = A_0 + I\Delta\tau - \hat{A}(A_0, \alpha_{\text{step}}).$$

With the exact decay factor $\alpha_{\text{step}} = e^{-\gamma\Delta\tau}$, one discrete step
equals continuous LIF evolution identically, and subdividing
$\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ ($\Delta\tau_1, \Delta\tau_2 \ge 0$) into two
consecutive steps yields the same final state $A(\Delta\tau_1 + \Delta\tau_2)$ and cumulative
leakage $L_1 + L_2 = L(\Delta\tau_1 + \Delta\tau_2)$ as one combined evolution over
$[0, \Delta\tau_1 + \Delta\tau_2]$.

**Key Properties**

- **Padé [0/3] Local Error and Damping**: Over any linearly ordered field $\alpha$ equipped with an exponential decay semigroup, consider
  the rational Padé [0/3] decay kernel
  $\alpha_{\text{Padé}}(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$ and associated
  inflow-averaging kernel
  $\beta_{\text{Padé}}(x) = \frac{1 + \frac{x}{2} + \frac{x^2}{6}}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$
  for dimensionless stiffness $x \ge 0$. This kernel has $O(x^4)$ local one-step error, yielding
  third-order global accuracy over fixed time intervals with constant coefficients. Three one-step
  bounds hold:

  1. Decay error (for all $x \ge 0$):
     $$0 \;\le\; \alpha_{\text{Padé}}(x) - e^{-x} \;\le\; \frac{x^4}{24}.$$
  2. LIF state error: for any $\gamma > 0$, $\Delta\tau \ge 0$, $I, A_0 \in \alpha$, and bound
     $d \ge 0$ with $|A_0 - I/\gamma| \le d$ (that is, $-d \le A_0 - I/\gamma \le d$),
     $$\left|\hat{A}\!\left(A_0,\, \alpha_{\text{Padé}}(\gamma\Delta\tau)\right) - A(\Delta\tau)\right| \;\le\; \frac{(\gamma\Delta\tau)^4}{24}\,d.$$
  3. Positive-real damping (for all $x > 0$):
     $0 < \alpha_{\text{Padé}}(x) < \frac{1}{1 + x} < 1$ and
     $\beta_{\text{Padé}}(x) = \frac{1 - \alpha_{\text{Padé}}(x)}{x} \in (0, 1]$.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-bridge_lif](verification.md#proof-bridge_lif)

### Collision-Close Discretization Bound

Over any linearly ordered field $\alpha$, consider the constant-rate specialization of the
boundary operator in the closing phase with finite capacity $b \ge 0$, buffer $Q \ge 0$, time
increment $\Delta\tau \ge 0$, pre-split fraction $W_{\text{flow}} \le 1$, consumption
$0 \le c \le (1 - W_{\text{flow}})\min(Q, b\,\Delta\tau)$, and unit single weight $g = 1$. The
excess measure released into the closure pool $P = r_{\text{slice}} + q_{\text{after}}$ above the
post-slice remainder $q_{\text{after}}$ satisfies:

$$0 \;\le\; P - q_{\text{after}} \;\le\; (1 - W_{\text{flow}})\,b\,\Delta\tau.$$

The extra slice-period contribution during a discrete closing step is therefore $O(\Delta\tau)$
as $\Delta\tau \to 0$.

> **Formal verification**: [Proof and theorem signatures → verification.md#proof-bridge_collision](verification.md#proof-bridge_collision)

---

*Generated from the Lean 4 formalization by `formal/SpecGen.lean` (`ogmr_spec_gen`, Formal Suite `v1.0.0`).*
