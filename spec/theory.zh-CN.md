# OGMR 纯连续核心理论规范（v0.9.0）

> Tier 0（1.0 后冻结）——纯连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近桥接定理

本文档定义 OGMR 内核的**纯连续数学本质**。全部核心性质均首先在连续时间 $t \ge 0$ 与任意线性有序域上声明并证明成立，随后在第 5 节严格建立离散步进模拟的精确性与收敛界桥接。

如需了解如何在真实离散世界中按 `IN` / `OUT(concept)` / `OUT(NONE)` 信道角色与适配器协作，请参阅 [runtime.zh-CN.md](runtime.zh-CN.md)。

> **最小数学原语边界**：在纯理论层，OGMR 仅包含两类不可再简化的数学对象——**内部保守传输管**（Skorokhod 容量反射 + 词典无套利转换）与**开放系统三出口边界算子**（边界注入与三出口守恒划分）。运行期工程分类（`IN`、`OUT(concept)`、`OUT(NONE)`、`StreamKey`、`Stage 0..3`）与作者层语法糖（`Pattern`、`Composition`、`Import`）均不属于本层。

## 目录

- [1. 封闭测度词典与李雅普诺夫估值理论](#1-封闭测度词典与李雅普诺夫估值理论)
- [2. 纯流网络与连续保守传输管](#2-纯流网络与连续保守传输管)
- [3. 连续漏积分发放（LIF）动力学](#3-连续漏积分发放lif动力学)
- [4. 开放系统三出口边界算子与全局热力学定律](#4-开放系统三出口边界算子与全局热力学定律)
- [5. 连续到离散的精确性与收敛桥接定理](#5-连续到离散的精确性与收敛桥接定理)

---

## 1. 封闭测度词典与李雅普诺夫估值理论

封闭词典刻画运行时允许出现的所有标量测度及有向耗散转换网络，通过全局无套利充要条件保证跨测度转换严格单调耗散，并确定唯一规范的全源最优路由。

### 封闭测度词典、概念与有向转换边

词典（`Lexicon`）定义封闭的标量**测度（Measure）**集合（每个测度在测度命名空间内拥有唯一的非空 UTF-8 名称）、**概念（Concept）**集合（每个概念在独立的概念命名空间内拥有唯一的非空 UTF-8 名称、可选绑定测度及有序参数区间列表），以及有向**转换边（Conversion）** $(u \to v,\; \text{rate} > 0,\; 0 \le \text{loss} < 1)$。

当单跳转换将 $\mu$ 单位测度 $u$ 转换为 $v$ 时：
- $(1 - \text{loss}) \cdot \mu$ 通过 `convOut(u)` 流出测度 $u$；
- $\text{loss} \cdot \mu$ 作为未处理耗散直接计入 `diss(u)`；
- $\text{rate} \cdot \mu$ 通过 `convIn(v)` 流入测度 $v$。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.Lexicon</code>)</summary>

```lean
structure OGMR.Lexicon (nM : Nat) (nC : Nat) where
  measureNames : Fin nM → String
  converts : List (OGMR.ConvEdge nM Rat)
  concepts : Fin nC → OGMR.ConceptDef nM
```

</details>

### 全局无套利充要等价定理

**全局无套利充要定理**：词典转换图存在严格正的单位一致测度估值 $V : M \to \mathbb{R}_{>0}$，使得每条有向转换边 $e = (u \to v)$（满足 $\text{rate}(e) > 0$ 且 $0 \le \text{loss}(e) < 1$）均满足 $V(v) \cdot \text{rate}(e) \le (1 - \text{loss}(e)) \cdot V(u)$，**当且仅当**任意有向环 $c$ 均满足：

$$\prod_{e \in c} \frac{\text{rate}(e)}{1 - \text{loss}(e)} \le 1$$

由于每个因子满足 $1 - \text{loss}(e) \in (0, 1]$，上述条件必然蕴含 $\prod_{e \in c} \text{rate}(e) \le \prod_{e \in c} (1 - \text{loss}(e)) \le 1$，从根本上杜绝任何循环转换凭空增殖测度。核心在词典构建期通过全局 Bellman-Ford 松弛严格判定该条件。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem2_no_arbitrage_iff</code>)</summary>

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

### 多跳转换李雅普诺夫单调性

沿任意合法多跳测度转换路径 $p : s \leadsto t$，沿途累计耗散的估值总和与终点输出测度估值之和永不超过起点输入估值：

$$\text{waste}_V(p, \mu) + V(t) \cdot \mu_{\text{out}} \le V(s) \cdot \mu$$

因此，测度转换网络构成词典上的严格李雅普诺夫（Lyapunov）单调耗散泛函。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem2_multihop_lyapunov_monotone</code>)</summary>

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

### 规范四元字典序全源最优转换路由

对任意通过校验的转换图（`validateConversions edges = true`），精确有理数全源最优路径编译器 `compileApsp` 严格保证：

1. **完备性与全局四元最优**：$(u, v)$ 存在路由当且仅当存在有向路径，且所选路由按四元字典序全局最优：（1）最大化累计转换率 $\prod_e \text{rate}(e)$，（2）最大化累计保留率 $\prod_e (1 - \text{loss}(e))$，（3）最小化跳数 $|w|$，（4）字典序最小的测度 ID 顶点序列；
2. **完整规范唯一性**：任意两条全局最优路径（即便存在平行边）产生**完全恒等**的 `ConvRoute`（含精确边序列）；
3. **严格自恒等路由**：任意同测度自路由 $(u, u)$ 恒为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`、`edges = []`）；
4. **边序置换不变性**：对 `edges` 执行任意排列置换均保持校验结果一致且编译出**完全恒等**的路由表。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.compileApsp_canonical_optimal_and_invariant</code>)</summary>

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

## 2. 纯流网络与连续保守传输管

流网络采用无端口纯图 $G = (V, E)$；每条内部边在连续时间上由 Skorokhod 反射变分公理唯一刻画，同时统一光滑连续流与瞬时 Dirac 脉冲，并通过零延迟子图谱压缩性杜绝瞬时死循环。

### 纯 $G = (V, E)$ 流网络与出口划分

纯流网络采用有向多重图 $G = (V, E)$，不包含任何显式端口声明、虚拟 `WORLD` 哨兵边或边界容量字段：

- 每个节点携带 `(measure, threshold Θ ≥ 0, leak γ ≥ 0, conceptId?, params[])`；
- 每条内部传输管 `(fromNode, toNode, exit?, weight ∈ [0, 1], B ∈ (0, +∞])` 严格连接 $V$ 内两个节点且容量严格为正（$B > 0$）；
- **出口约束**：无概念内部节点的出边标记 `exit = none`；绑定概念的外部边界节点将出边划分为三个互斥出口：`flow`（静态预分流）、`match_`（接触耦合）与 `rest`（余量补集）。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.FlowGraph</code>)</summary>

```lean
structure OGMR.FlowGraph (nM : Nat) (nC : Nat) (nV : Nat) where
  nodes : Fin nV → OGMR.NodeDef nM nC
  edges : List (OGMR.EdgeDef nV)
```

</details>

### 连续时间 Skorokhod 反射变分刻画

对任意初始缓冲 $Q_0 \ge 0$、任意单调非负累积流入轨迹 $A_{\text{in}}(t)$（统一涵盖光滑连续流与瞬时 Dirac 脉冲）以及传输容量 $B \in [0, +\infty]$，连续轨迹对 $(Q, \Phi)$ 构成**连续 Skorokhod 解**，当且仅当满足四条变分公理：

1. **连续精确守恒**：$\forall t \ge 0,\; Q(t) + \Phi(t) = Q_0 + A_{\text{in}}(t)$；
2. **缓冲非负**：$\forall t \ge 0,\; Q(t) \ge 0$；
3. **容量可行性**：有限容量 $B = b$ 下 $\Phi(0) = 0$ 且 $\Phi$ 为 $b$-Lipschitz 连续（$\Phi(t) - \Phi(s) \le b(t - s)$）；无穷容量 $B = +\infty$ 下允许瞬时传输；
4. **功守恒极大性（互补原理）**：对任意可行累积流出 $\Psi$（满足 `RateBounded Ψ B` 且 $\Psi(t) \le Q_0 + A_{\text{in}}(t)$），恒有 $\forall t \ge 0,\; \Psi(t) \le \Phi(t)$。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.Theory.IsSkorokhodSolution</code>)</summary>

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

### 连续传输管的唯一性与容量单调性

对任意初始缓冲 $Q_0 \ge 0$、任意累积流入轨迹 $A_{\text{in}}$（连续或脉冲）以及任意容量 $B \in [0, +\infty]$，连续 Skorokhod 反射解 $(Q, \Phi)$ 在任意时刻 $t \ge 0$ 均**严格唯一**。此外，提升容量 $B_1 \le B_2$ 永不减少累积流出（$\Phi_1(t) \le \Phi_2(t)$）且永不增加内部滞留缓冲（$Q_2(t) \le Q_1(t)$）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.continuous_skorokhod_unique_and_monotone</code>)</summary>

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

### 常定流入下的闭式连续 Skorokhod 轨迹

对任意初始缓冲 $Q_0 \ge 0$、常定流入速率 $I \ge 0$ 及有限容量 $b \ge 0$（同时统一饱和态 $I \ge b$ 与排空态 $I < b$），闭式连续轨迹：

$$\Phi^*(t) = \min(Q_0 + I t,\; b t), \qquad Q^*(t) = (Q_0 + I t) - \Phi^*(t)$$

在全部连续时间 $t \ge 0$ 上构成**唯一的连续 Skorokhod 解**。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.continuous_skorokhod_const_inflow_closed_form</code>)</summary>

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

### 零延迟子图严格压缩保证

考虑由所有离开内部节点（或边界节点 `FLOW` 出口）且满足 $B = +\infty, w > 0$ 的边构成的零延迟子图 $G_0$：

1. **逐环严格压缩安全性**：只要图通过静态校验（`validateGraph clex g = true`），$G_0$ 中的**每一条**非空有向闭合路径（`1 ≤ zeroWalkLen c`）均满足严格压缩（`zeroWalkGain c < 1`，即路径上边权重与转换率乘积严格小于 $1$），在编译期彻底拒绝无损无穷容量死循环；
2. **无环完备性与路径长度上界**：只要 $G_0$ 为有向无环图（$\forall u,\; \text{reach}_{G_0}(u, u) = \text{false}$），规则 4 无条件放行且 $G_0$ 中每条有向路径长度严格受限于 $< |V|$。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.validateGraph_zeroLatencyCycles_contractive</code>)</summary>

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

## 3. 连续漏积分发放（LIF）动力学

基于连续指数衰减半群 `ExpSemigroup`，连续 LIF 累积器在全部 $t \ge 0$ 上满足精确守恒、乘法半群律、稳态防刷上限 $I / \gamma$ 以及首次跨阈 $\tau_0$ 瞬时切分守恒。

### 连续指数衰减半群公理

任意线性有序域 $\alpha$ 上 $x \ge 0$ 的连续指数衰减半群 $\text{decay}(x) = e^{-x}$，以零外部依赖的方式精确刻画连续指数衰减的分析性质：

- **乘法半群律**：$\text{decay}(0) = 1$ 且 $\text{decay}(x + y) = \text{decay}(x)\,\text{decay}(y)$；
- **正性与压缩性**：$0 < \text{decay}(x) \le 1$（由此推出严格单调非增）；
- **三阶泰勒包络**：对全部 $x \ge 0$ 满足 $0 \le 1 - \text{decay}(x)\,P_3(x) \le \frac{x^4}{24}$，其中 $P_3(x) = 1 + x + \frac{x^2}{2} + \frac{x^3}{6}$。

<details>
<summary>形式化 Lean 4 声明 (类型类 <code>OGMR.ExpSemigroup</code>)</summary>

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

### 连续 LIF 守恒律、半群律与稳态上限

对任意连续时间 $t, t_1, t_2 \ge 0$、漏率 $\gamma > 0$、初始累积量 $A_0 \ge 0$ 及常定流入 $I \ge 0$，连续漏积分发放（LIF）演化 $A_{\text{LIF}}(t) = \text{decay}(\gamma t) A_0 + \frac{1 - \text{decay}(\gamma t)}{\gamma} I$ 与累积漏出 $L_{\text{LIF}}(t) = (A_0 + I t) - A_{\text{LIF}}(t)$ 满足：

1. **连续精确守恒**：$A_{\text{LIF}}(t) + L_{\text{LIF}}(t) = A_0 + I t$；
2. **连续时间半群律**：先演化 $[0, t_1]$ 再演化 $[t_1, t_1 + t_2]$ 所得状态与累积漏出与整段 $[0, t_1 + t_2]$ 完全恒等；
3. **稳态防刷上限**：若 $A_0 \le I / \gamma$，则对**一切**连续时刻 $t \ge 0$ 恒有 $A_{\text{LIF}}(t) \le I / \gamma$（故当单源 $I / \gamma < \Theta$ 时永不可能跨阈）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.continuous_lif_properties</code>)</summary>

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

### 连续 LIF 首次跨阈唯一性、下界与切分守恒

当连续 LIF 累积在首次跨阈时刻 $\tau_0 \ge 0$（$\gamma > 0, I \ge 0, A_0 \ge 0$）达到阈值 $\Theta$ 时：

1. **首次跨阈切分精确守恒**：在 $\tau_0$ 处切分连续演化并发射量子 $\Theta$，两段连续区间 $[0, \tau_0]$ 与 $[\tau_0, \tau_0 + \delta]$ 严格守恒：
   $$L_{\text{LIF}}(\tau_0) + \Theta + L_{\text{LIF}}^{\text{post}}(\delta) + A_{\text{LIF}}^{\text{post}}(\delta) = A_0 + I(\tau_0 + \delta)$$
2. **漏出非负与解析下界**：累积漏出满足 $L_{\text{LIF}}(\tau_0) \ge 0$，故对任意 $I > 0$ 跨阈时刻满足 $\frac{\Theta - A_0}{I} \le \tau_0$；
3. **首次跨阈严格唯一性**：只要 $A_0 < I / \gamma$，$A_{\text{LIF}}(t)$ 在 $t \ge 0$ 上严格递增，故任意满足 $A_{\text{LIF}}(\tau_1) = \Theta = A_{\text{LIF}}(\tau_2)$ 的 $\tau_1, \tau_2 \ge 0$ 必有 $\tau_1 = \tau_2$。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.continuous_lif_threshold_split</code>)</summary>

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

## 4. 开放系统三出口边界算子与全局热力学定律

开放系统与外部世界的一切测度交换均遵循统一三出口边界方程与密封缓冲律；与无套利估值联合后，在任意连续时刻推出全系统全局热力学第一+第二定律。

### 统一三出口边界算子与密封缓冲律

在任意开放系统边界交互处，给定缓冲测度 $Q \ge 0$、生效时长 $\Delta\tau \ge 0$、静态预分流比例 $W_{\text{flow}} \in [0, 1]$、世界消耗 $c \in [0, (1 - W_{\text{flow}})\Delta q]$、归一化接触耦合比例 $g_k \ge 0$（$\sum_k g_k \le 1$）、有效容量 $B \in [0, +\infty]$ 与关闭相位 $\text{closing} \in \{\text{false}, \text{true}\}$，统一三出口边界算子定义为：

$$\Delta q = \begin{cases} \min(Q, B \cdot \Delta\tau) & B < +\infty \\ Q & B = +\infty \end{cases}, \qquad q_{\text{after}} = Q - \Delta q$$
$$\mu_{\text{flow}} = W_{\text{flow}} \cdot \Delta q, \qquad \text{budget} = (1 - W_{\text{flow}}) \cdot \Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{当 } \neg\text{closing}\; (q_{\text{after}} \text{ 严格密封}) \\ r_{\text{slice}} + q_{\text{after}} & \text{当 } \text{closing}\; (q_{\text{next}} = 0) \end{cases}$$
$$\mu_{\text{match}, k} = g_k \cdot P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) \cdot P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{当 } \neg\text{closing} \\ 0 & \text{当 } \text{closing} \end{cases}$$

边界开放期间，未切片缓冲 $q_{\text{after}}$ 对外部消耗及全部下游出口严格密封；仅在关闭相位时才解封并入分配池 $P$。

<details>
<summary>形式化 Lean 4 声明 (定义 <code>OGMR.channelStep</code>)</summary>

```lean
def OGMR.channelStep :
  {α : Type} →
    [F : OGMR.LinearOrderedField α] →
      α → α → α → α → List α → OGMR.Bandwidth α → Bool → OGMR.ChannelStepOut α
```

</details>

### 边界算子精确守恒恒等式

无论处于开放相位还是关闭相位，统一三出口边界算子均严格满足测度守恒：

$$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$$

`MATCH` 或 `REST` 出口上任意未分配的次马尔可夫余量（$1 - W_{\text{match}}$ 或 $1 - W_{\text{rest}}$）直接进入开放系统耗散补集，绝不产生双重花费。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem1_conservation</code>)</summary>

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

### 有限容量到无穷容量的连续极限与 Lipschitz 稳定性

有限容量与无穷容量构成单一连续代数族，不存在语义割裂：

1. 只要 $b \cdot \Delta\tau \ge Q$，有限容量 $b$ 下的边界划分与 $B = +\infty$ **完全恒等**；
2. 对全部有限容量 $b_1 \le b_2$ 与 $\Delta\tau \ge 0$，切片量 $\Delta q(b)$ 随 $b$ 单调非降且满足 Lipschitz 连续性：$0 \le \Delta q(b_2) - \Delta q(b_1) \le (b_2 - b_1) \cdot \Delta\tau$。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem1_capacity_continuity_and_lipschitz</code>)</summary>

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

### 对抗性边界输入消毒防火墙

即便外部世界在开放相位（`closing = false`）或关闭相位（`closing = true`）下返回任意越界有限或无穷带宽、负值或超额消耗，或累计接触增益之和超过 $1$，无条件边界消毒（钳制 $b \ge 0$、$\Delta\tau \ge 0$、$W_{\text{flow}} \in [0, 1]$、$c \in [0, \text{budget}]$，并在 $\sum_k \max(0, g_k) > 1$ 时按比例归一化增益）仍绝对保证：

1. 全部输出分量严格非负；
2. 精确边界守恒恒成立（$\mu_{\text{flow}} + c' + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$）；
3. 开放相位（`closing = false`）严格密封缓冲（$q_{\text{next}} = q_{\text{after}}$）且有限容量总流出 $\le \max(0, b)\cdot\max(0, \Delta\tau)$；关闭相位（`closing = true`）完全刷空缓冲（$q_{\text{next}} = 0$）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem1_adversarial_safety</code>)</summary>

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

### 连续开放系统全局热力学定律（第一与第二定律统一）

将逐测度的连续开放系统守恒方程（$\Phi_{\text{in}, m}(t) + \Phi_{\text{convIn}, m}(t) = \Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t) + \Phi_{\text{convOut}, m}(t)$）与任意合法无套利词典估值 $V : M \to \alpha_{>0}$ 结合，即得任意连续时刻 $t \ge 0$ 的全局李雅普诺夫不等式：

$$\sum_{m \in M} V(m)\,\Big(\Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t)\Big) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{in}, m}(t)$$

任何网络拓扑、测度转换环或世界边界交互在任意连续时刻均不可能凭空创造净估值测度。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.continuous_global_lyapunov_bound</code>)</summary>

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

### 单位缩放下的正一次齐次性

边界算子对任意正单位缩放 $m \mapsto \lambda m$（$\lambda > 0$）满足严格的正一次齐次性：将 $(Q, c, B)$ 同乘 $\lambda$，全部测度输出分量（$\Delta q, q_{\text{after}}, \mu_{\text{flow}}, \text{budget}, r_{\text{slice}}, \mu_{\text{match}, k}, \mu_{\text{rest}}, q_{\text{next}}$）均严格按 $\lambda$ 线性缩放。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.channelStep_scale_homogeneous</code>)</summary>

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

## 5. 连续到离散的精确性与收敛桥接定理

以下五条桥接定理严格界定离散步进模拟（步长 $\Delta\tau \ge 0$）与连续核心理论之间的关系：哪些情形完全零误差恒等，哪些情形满足定量 $O(\Delta\tau)$ 或 $O((\gamma\Delta\tau)^4)$ 收敛界。

### Skorokhod 精确采样与先注水后切片半群定理

对任意初始缓冲 $Q_0 \ge 0$、常定流入速率 $I \ge 0$、有限容量 $b \ge 0$ 与时间步长 $\Delta\tau_1, \Delta\tau_2 \ge 0$：

1. 单步离散**先注水后切片（Refill-Then-Slice）**（$\Delta q = \min(Q_0 + I\Delta\tau, b\Delta\tau)$）与**唯一连续 Skorokhod 解** $(\Phi^*(\Delta\tau), Q^*(\Delta\tau))$ **完全恒等（零离散误差）**；
2. 任意时间细分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 所得累计流出（$\Delta q_1 + \Delta q_2 = \Delta q_T$）与最终缓冲（$q_2 = q_T$）与整步执行严格相等。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.bridge_skorokhod_refill_then_slice_exact</code>)</summary>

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

### 非恒定连续流入的单步定量夹逼界

当连续流入轨迹 $A_{\text{in}}(t)$ 在 $[0, \Delta\tau]$ 上非恒定、但满足速率包络 $I_{\min} \cdot t \le A_{\text{in}}(t) \le I_{\max} \cdot t$（$0 \le I_{\min} \le I_{\max}$）时，真实连续 Skorokhod 流出 $\Phi(\Delta\tau)$ 与单步离散先注水后切片近似 $\Phi_{\text{disc}}(\Delta\tau) = \min(Q_0 + A_{\text{in}}(\Delta\tau), b\Delta\tau)$ 严格满足精确单步双向夹逼界：

$$0 \;\le\; \Phi_{\text{disc}}(\Delta\tau) - \Phi(\Delta\tau) \;\le\; (I_{\max} - I_{\min}) \cdot \Delta\tau$$

特别地，当 $[0, \Delta\tau]$ 上流入速率展宽 $I_{\max} - I_{\min} \to 0$ 时，单步离散误差快于 $\Delta\tau$ 趋零（当 $I_{\min} = I_{\max}$ 时退化为精确零误差）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound</code>)</summary>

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

### 离散 LIF 精确半群采样

以精确指数衰减因子 $\alpha(\Delta\tau) = \text{decay}(\gamma\Delta\tau)$ 驱动离散 LIF 更新（`lifNext`、`lifLeak`）时，离散轨迹在任意步长细分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 下与连续 LIF 解完全恒等。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.bridge_lif_exact_semigroup</code>)</summary>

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

### Padé [0/3] 四阶精度、LIF 状态误差界与 L-稳定性

对任意线性有序域及 `ExpSemigroup α` 上的全部无量纲刚度 $x = \gamma\Delta\tau \ge 0$，精确有理数 Padé `[0/3]` 衰减核 $\alpha_{\text{Padé}}(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$ 严格满足：

1. **全局四阶局部衰减误差界**：
   $$0 \;\le\; \alpha_{\text{Padé}}(x) - \text{decay}(x) \;\le\; \frac{x^4}{24}$$
2. **完整 LIF 状态四阶收敛界**：对任意 $\gamma > 0$、$\Delta\tau \ge 0$、$I$、$A_0$ 及稳态偏离界 $|A_0 - I/\gamma| \le d$（$d \ge 0$），
   $$\left|\text{lifNext}\!\left(\gamma, I, A_0, \alpha_{\text{Padé}}(\gamma\Delta\tau)\right) - A_{\text{LIF}}(\Delta\tau)\right| \;\le\; \frac{(\gamma\Delta\tau)^4}{24}\,d$$
3. **严格 L-稳定与零振荡**（对一切 $x > 0$）：
   $$0 < \alpha_{\text{Padé}}(x) < \frac{1}{1 + x} < 1$$
   且 $\beta_{\text{Padé}}(x) = \frac{1 - \alpha_{\text{Padé}}(x)}{x} \in (0, 1]$。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.bridge_pade03_fourth_order_and_l_stable</code>)</summary>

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

### 碰撞关闭步的 $O(\Delta\tau)$ 离散超额界

当有限容量边界在飞行途中因外部碰撞事件关闭（`closing = true`，$g = 1$）时，释放至碰撞分配池 $P = r_{\text{slice}} + q_{\text{after}}$ 超出离散切片余量 $q_{\text{after}}$ 的附加量严格满足：

$$0 \;\le\; P - q_{\text{after}} \;\le\; (1 - W_{\text{flow}}) \cdot b \cdot \Delta\tau$$

将关闭步内切片周期带来的额外释放量严格限制在 $O(\Delta\tau)$ 范围内。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Theory.bridge_collision_close_discretization_bound</code>)</summary>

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

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`）直接反射已编译的 Lean 4 四层内核环境自动生成（基础公理集合：`propext`, `Classical.choice`, `Quot.sound`）。*
