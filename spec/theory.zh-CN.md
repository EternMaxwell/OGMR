# OGMR 连续核心理论规范（v1.0）

> Tier 0 — 连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近误差界

本文档定义 OGMR 的连续时间数学模型：无套利封闭测度词典、保守 Skorokhod 传输管、连续漏积分发放（LIF）累积器、开放系统控制体三出口边界算子，以及连续到离散的误差界。

流图编译、离散步进与信道语义见 [runtime.zh-CN.md](runtime.zh-CN.md)；Lean 4 定理签名见 [verification.zh-CN.md](verification.zh-CN.md)。

> **范围**：Tier 0 仅规定连续数学定律与离散逼近桥接。表面流图、边界信道角色（`IN` / `OUT(concept)` / `OUT(NONE)`）与作者层抽象（`Pattern`、`GraphBuilder`、JSON）在 Tier 1–2 中定义。

## 目录

- [1. 封闭测度词典与李雅普诺夫估值](#1-封闭测度词典与李雅普诺夫估值)
- [2. 连续保守传输管（Skorokhod 反射）](#2-连续保守传输管skorokhod-反射)
- [3. 连续漏积分发放（LIF）动力学](#3-连续漏积分发放lif动力学)
- [4. 控制体三出口边界算子与全局守恒定律](#4-控制体三出口边界算子与全局守恒定律)
- [5. 连续到离散的精确性与误差界](#5-连续到离散的精确性与误差界)

---

## 1. 封闭测度词典与李雅普诺夫估值

### 测度、概念、参数区间与有向转换边

词典（`Lexicon`）定义一个封闭的三元词汇表：

- **测度（Measure）**：标量资源类型，各测度在独立的测度命名空间内拥有唯一非空名称；
- **概念（Concept）**：世界动作标识，在独立的概念命名空间内拥有唯一非空名称，携带去重静态测度白名单 `allowedMeasures`（空表表示接受任意测度，单元素表示唯一绑定测度，两个及以上表示显式白名单）以及有序闭参数区间 `ParamRange` 列表（参数名可选且非空唯一）；
- **转换边（Conversion）**：有向转换规则 `(u → v, rate, loss)`。

当单跳转换将 $\mu$ 单位测度 $u$ 转换为 $v$ 时：
- $(1 - \text{loss}) \cdot \mu$ 通过 `convOut(u)` 流出测度 $u$；
- $\text{loss} \cdot \mu$ 作为开放系统耗散直接计入 `diss(u)`；
- $\text{rate} \cdot \mu$ 通过 `convIn(v)` 流入测度 $v$。

**核心性质**

- **词典校验完备性**：通过 `validateLexicon` 校验的词典满足：测度名与概念名各自非空且唯一、概念白名单无重复、参数区间合法且非空参数名不冲突、转换边均处于合法域，且存在严格正的李雅普诺夫估值。
- **参数钳制闭区间约束**：任意有理数 $v$ 钳制到合法闭区间 $r = [\text{lo}, \text{hi}]$ 后均落于 $r$ 内。
- **区间内参数不变**：已位于闭区间 $r$ 内的参数值 $v$ 经钳制后保持不变。
- **参数钳制幂等**：对任意合法闭区间，重复执行参数钳制与单次钳制结果相同。
- **转换边参数域判定**：可判定谓词 `validConvEdgeParams` 成立，当且仅当转换边满足 $\text{rate} > 0 \land 0 \le \text{loss} < 1$。

> **形式化证明**：[`OGMR.Lexicon` 及 5 条性质定理 → verification.zh-CN.md#proof-lexicon_vocab](verification.zh-CN.md#proof-lexicon_vocab)

### 全局无套利与李雅普诺夫转换律

词典转换图存在严格正的单位一致估值 $V : M \to \mathbb{R}_{>0}$，使每条有向转换边 $e = (u \to v)$（$\text{rate}(e) > 0,\; 0 \le \text{loss}(e) < 1$）满足 $V(v) \cdot \text{rate}(e) \le (1 - \text{loss}(e)) \cdot V(u)$，**当且仅当**任意有向环 $c$ 满足：

$$\prod_{e \in c} \frac{\text{rate}(e)}{1 - \text{loss}(e)} \le 1$$

由于 $1 - \text{loss}(e) \in (0, 1]$，上式蕴含 $\prod_{e \in c} \text{rate}(e) \le 1$，避免循环转换凭空增加测度。该环条件可通过 Bellman-Ford 松弛算法判定。

**核心性质**

- **Bellman-Ford 无套利判定**：可执行 Bellman-Ford 校验返回真，当且仅当每条转换边参数合法且存在严格正的单位一致李雅普诺夫估值。
- **多跳转换李雅普诺夫单调性**：沿任意合法多跳转换路径 $p : s \leadsto t$，沿途累计耗散估值与终点输出估值之和不超过起点输入估值：

  $$\text{waste}_V(p, \mu) + V(t) \cdot \mu_{\text{out}} \le V(s) \cdot \mu$$

  总李雅普诺夫估值沿合法路径单调不增。

> **形式化证明**：[`OGMR.theorem2_no_arbitrage_iff` 及 2 条性质定理 → verification.zh-CN.md#proof-lexicon_no_arb](verification.zh-CN.md#proof-lexicon_no_arb)

### 规范字典序最优转换路由

对通过无套利校验的转换图，精确有理数全测度对最短路编译器按四级优先级选出唯一路由：（1）最大化累计转换率 $\prod_e \text{rate}(e)$，（2）最大化累计保留率 $\prod_e (1 - \text{loss}(e))$，（3）最小化跳数 $|w|$，（4）字典序最小的测度 ID 顶点序列。

编译器满足四项性质：
1. $(u, v)$ 存在路由当且仅当存在有向路径，且所选路由在上述四级优先级下全局最优；
2. 任意两条全局最优路径（含平行边）产出相同的边序列与路由；
3. 同测度路由 $(u, u)$ 为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`）；
4. 任意重排输入转换边列表均得到相同的校验结果与路由表。

**核心性质**

- **自转换零跳恒等**：对合法转换图，任意同测度路由 $(u, u)$ 编译为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`）。
- **已编译路由转换率为正**：已编译词典中每条最优转换路由的累计转换率均严格大于 $0$。

> **形式化证明**：[`OGMR.compileApsp_canonical_optimal_and_invariant` 及 2 条性质定理 → verification.zh-CN.md#proof-lexicon_apsp](verification.zh-CN.md#proof-lexicon_apsp)

---

## 2. 连续保守传输管（Skorokhod 反射）

### 连续时间 Skorokhod 反射传输管

给定初始缓冲 $Q_0 \ge 0$、单调非负累积流入轨迹 $A_{\text{in}}(t)$（涵盖光滑连续流与瞬时脉冲）以及容量 $B \in [0, +\infty]$，连续轨迹对 $(Q, \Phi)$ 是**连续 Skorokhod 解**，当且仅当满足四条公理：

1. 对一切 $t \ge 0$，满足精确守恒 $Q(t) + \Phi(t) = Q_0 + A_{\text{in}}(t)$；
2. 对一切 $t \ge 0$，缓冲非负 $Q(t) \ge 0$；
3. 有限容量 $B = b$ 下 $\Phi(0) = 0$ 且 $\Phi$ 为 $b$-Lipschitz 连续（$\Phi(t) - \Phi(s) \le b(t - s)$）；无穷容量 $B = +\infty$ 下允许瞬时传输；
4. 对任意满足上述容量可行性且 $\Psi(t) \le Q_0 + A_{\text{in}}(t)$ 的累积流出 $\Psi$，恒有 $\Psi(t) \le \Phi(t)$（极大流出原理）。

**核心性质**

- **唯一性与容量单调性**：在任意线性有序域上，若连续 Skorokhod 解 $(Q, \Phi)$ 存在，则它在每个时刻 $t \ge 0$ 唯一。提高容量 $B_1 \le B_2$ 不会减少累积流出（$\Phi_1(t) \le \Phi_2(t)$），也不会增加内部滞留缓冲（$Q_2(t) \le Q_1(t)$）。
- **常定流入闭式解**：对任意初始缓冲 $Q_0 \ge 0$、常定流入速率 $I \ge 0$ 与有限容量 $b \ge 0$（涵盖饱和态 $I \ge b$ 与排空态 $I < b$），闭式轨迹：

  $$\Phi^*(t) = \min(Q_0 + I t,\; b t), \qquad Q^*(t) = (Q_0 + I t) - \Phi^*(t)$$

  是 $t \ge 0$ 上唯一的连续 Skorokhod 解。

> **形式化证明**：[`OGMR.Theory.IsSkorokhodSolution` 及 2 条性质定理 → verification.zh-CN.md#proof-conduit_skorokhod](verification.zh-CN.md#proof-conduit_skorokhod)

---

## 3. 连续漏积分发放（LIF）动力学

### 连续指数衰减半群与 LIF 动力学

在任意线性有序域 $\alpha$ 上公理化定义连续指数衰减半群 $\text{decay}(x) = e^{-x}$（$x \ge 0$）：

- 乘法半群律：$\text{decay}(0) = 1$ 且 $\text{decay}(x + y) = \text{decay}(x)\,\text{decay}(y)$；
- 正性与压缩性：$0 < \text{decay}(x) \le 1$；
- 三阶泰勒包络：对一切 $x \ge 0$，满足 $0 \le 1 - \text{decay}(x)\,P_3(x) \le \frac{x^4}{24}$，其中 $P_3(x) = 1 + x + \frac{x^2}{2} + \frac{x^3}{6}$。

**核心性质**

- **连续 LIF 守恒、半群与稳态上界**：对任意时间 $t, t_1, t_2 \ge 0$、漏率 $\gamma > 0$、初始累积量 $A_0 \ge 0$ 与常定流入 $I \ge 0$，连续漏积分发放（LIF）演化满足：

  1. 精确守恒：$A_{\text{LIF}}(t) + L_{\text{LIF}}(t) = A_0 + I t$；
  2. 半群复合：分段演化 $[0, t_1]$ 与 $[t_1, t_1 + t_2]$ 所得状态与累计漏出与整段 $[0, t_1 + t_2]$ 相等；
  3. 稳态不变上界：若 $A_0 \le I / \gamma$，则对一切 $t \ge 0$ 有 $A_{\text{LIF}}(t) \le I / \gamma$（故满足 $I / \gamma < \Theta$ 的常定流入始终低于阈值）。
- **首次跨阈唯一性、下界与切分守恒**：当连续 LIF 累积在首次跨阈时刻 $\tau_0 \ge 0$ 达到阈值 $\Theta$ 时：

  1. 在 $\tau_0$ 处发放量子 $\Theta$ 并继续演化 $\delta \ge 0$，两段区间满足精确守恒：
     $$L_{\text{LIF}}(\tau_0) + \Theta + L_{\text{LIF}}^{\text{post}}(\delta) + A_{\text{LIF}}^{\text{post}}(\delta) = A_0 + I(\tau_0 + \delta)$$
  2. 累积漏出非负，对任意 $I > 0$ 有 $\tau_0 \ge \frac{\Theta - A_0}{I}$；
  3. 当 $A_0 < I / \gamma$ 时，$A_{\text{LIF}}(t)$ 严格递增，首次跨阈时刻 $\tau_0$ 唯一。

> **形式化证明**：[`OGMR.ExpSemigroup` 及 2 条性质定理 → verification.zh-CN.md#proof-lif_semigroup](verification.zh-CN.md#proof-lif_semigroup)

---

## 4. 控制体三出口边界算子与全局守恒定律

### 控制体三出口边界算子与密封缓冲律

在控制体边界交互处，给定缓冲测度 $Q \ge 0$、静态预分流比例 $W_{\text{flow}} \in [0, 1]$、所选排放量 $\Delta q \in [0, Q]$、外部消耗 $c \in [0, (1 - W_{\text{flow}})\Delta q]$、归一化接触份额 $g_k \ge 0$（$\sum_k g_k \le 1$）以及关闭标志 $\text{closing}$，三出口边界算子定义为：

$$q_{\text{after}} = Q - \Delta q, \qquad \mu_{\text{flow}} = W_{\text{flow}} \cdot \Delta q, \qquad \text{budget} = (1 - W_{\text{flow}}) \cdot \Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{开放相位（}q_{\text{after}}\text{ 密封）} \\ r_{\text{slice}} + q_{\text{after}} & \text{关闭相位（}q_{\text{next}} = 0\text{）} \end{cases}$$
$$\mu_{\text{match}, k} = g_k \cdot P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) \cdot P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{开放相位} \\ 0 & \text{关闭相位} \end{cases}$$

常速率容量受限传输是其特例，取 $\Delta q = \min(Q, B \cdot \Delta\tau)$（$B = +\infty$ 时取 $Q$）。

**核心性质**

- **控制体精确守恒**：无论处于开放还是关闭相位，对任意排放量 $\Delta q$ 与消耗量 $c$，三出口划分满足精确守恒：

  $$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$$

  下游未分配的次马尔可夫权重余量直接归入耗散补集，不重复计费。
- **零排放持仓密封**：开放相位下提交零排放（$\Delta q = 0, c = 0$）时，所有流出分量为零，缓冲测度保持密封（$q_{\text{next}} = Q$）。
- **零排放关闭解封**：关闭相位下提交零排放（$\Delta q = 0, c = 0$）时，密封缓冲 $Q$ 全部解封至接触与余量分配池（$\sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} = Q$），终态缓冲清零（$q_{\text{next}} = 0$）。
- **越界输入钳制与守恒保护**：即使外部提交越界输入（负值或超额排放/消耗、越界 $W_{\text{flow}}$，或接触增益之和超过 $1$），钳制与按比例归一化仍保证：

  1. 所有输出分量非负且不超出合法预算；
  2. 边界精确守恒恒等式成立；
  3. 开放相位密封剩余缓冲（$q_{\text{next}} = q_{\text{after}}$），关闭相位清空缓冲（$q_{\text{next}} = 0$）。
- **单位缩放正一次齐次性**：将测度输入 $(Q, \Delta q, c)$ 同乘任意缩放因子 $\lambda > 0$，控制体边界算子的全部测度输出分量均按 $\lambda$ 线性缩放。
- **容量连续极限与 Lipschitz 稳定性**：常速率特化中的有限容量与无穷容量构成单一连续代数族：

  1. 当 $b \cdot \Delta\tau \ge Q$ 时，有限容量 $b$ 的边界划分与无穷容量 $B = +\infty$ 相同；
  2. 对任意有限容量 $b_1 \le b_2$ 与 $\Delta\tau \ge 0$，切片量单调非降且满足 $0 \le \Delta q(b_2) - \Delta q(b_1) \le (b_2 - b_1) \cdot \Delta\tau$。

> **形式化证明**：[`OGMR.controlVolumeStep` 及 6 条性质定理 → verification.zh-CN.md#proof-boundary_op](verification.zh-CN.md#proof-boundary_op)

### 开放系统全局热力学定律

将逐测度守恒方程（$\Phi_{\text{in}, m}(t) + \Phi_{\text{convIn}, m}(t) = \Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t) + \Phi_{\text{convOut}, m}(t)$）与任意合法无套利估值 $V : M \to \alpha_{>0}$ 结合，对任意连续时刻 $t \ge 0$ 有全局李雅普诺夫不等式：

$$\sum_{m \in M} V(m)\,\Big(\Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t)\Big) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{in}, m}(t)$$

任何拓扑结构、转换环或边界交互都无法凭空产生净估值测度。

> **形式化证明**：[`OGMR.Theory.continuous_global_lyapunov_bound` → verification.zh-CN.md#proof-boundary_thermo](verification.zh-CN.md#proof-boundary_thermo)

---

## 5. 连续到离散的精确性与误差界

### Skorokhod 精确采样与时间细分不变性

在常定流入速率 $I \ge 0$ 与有限容量 $b \ge 0$ 下：

1. 单步离散**先注水后切片（Refill-Then-Slice）**（$\Delta q = \min(Q_0 + I\Delta\tau, b\Delta\tau)$）与唯一连续 Skorokhod 解 $(\Phi^*(\Delta\tau), Q^*(\Delta\tau))$ 相等；
2. 任意时间细分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 所得累计流出与最终缓冲与整步执行相等。

**核心性质**

- **变速率流入单步误差界**：当连续流入在 $[0, \Delta\tau]$ 上满足速率包络 $I_{\min} t \le A_{\text{in}}(t) \le I_{\max} t$ 时，单步离散流出与连续解的偏差满足：

  $$0 \;\le\; \Phi_{\text{disc}}(\Delta\tau) - \Phi(\Delta\tau) \;\le\; (I_{\max} - I_{\min}) \cdot \Delta\tau$$

> **形式化证明**：[`OGMR.Theory.bridge_skorokhod_refill_then_slice_exact` 及 1 条性质定理 → verification.zh-CN.md#proof-bridge_conduit](verification.zh-CN.md#proof-bridge_conduit)

### 离散 LIF 精确半群采样

使用衰减因子 $\alpha(\Delta\tau) = \text{decay}(\gamma\Delta\tau)$ 驱动离散 LIF 更新时，任意时间细分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 下的离散轨迹与连续 LIF 解相等。

**核心性质**

- **Padé [0/3] 误差界与正实轴阻尼**：对任意无量纲刚度 $x = \gamma\Delta\tau \ge 0$，精确有理数 Padé `[0/3]` 衰减核 $\alpha_{\text{Padé}}(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$ 满足：

  1. 单步衰减误差：$0 \le \alpha_{\text{Padé}}(x) - \text{decay}(x) \le \frac{x^4}{24}$；
  2. 单步状态误差：若 $|A_0 - I/\gamma| \le d$，则单步 LIF 状态误差不超过 $\frac{(\gamma\Delta\tau)^4}{24}\,d$（局部四阶误差，对应常系数固定时间区间上的三阶全局精度）；
  3. 正实轴阻尼：对一切 $x > 0$，有 $0 < \alpha_{\text{Padé}}(x) < \frac{1}{1 + x} < 1$ 且 $\beta_{\text{Padé}}(x) = \frac{1 - \alpha_{\text{Padé}}(x)}{x} \in (0, 1]$。

> **形式化证明**：[`OGMR.Theory.bridge_lif_exact_semigroup` 及 1 条性质定理 → verification.zh-CN.md#proof-bridge_lif](verification.zh-CN.md#proof-bridge_lif)

### 碰撞关闭步的 $O(\Delta\tau)$ 误差界

当有限容量边界因单次单位增益碰撞关闭（`closing = true`, $g = 1$）时，释放池 $P = r_{\text{slice}} + q_{\text{after}}$ 超出密封余量 $q_{\text{after}}$ 的附加量满足：

$$0 \;\le\; P - q_{\text{after}} \;\le\; (1 - W_{\text{flow}}) \cdot b \cdot \Delta\tau$$

单步关闭离散误差为 $O(\Delta\tau)$。

> **形式化证明**：[`OGMR.Theory.bridge_collision_close_discretization_bound` → verification.zh-CN.md#proof-bridge_collision](verification.zh-CN.md#proof-bridge_collision)

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.0.0`；基础公理：`propext`, `Classical.choice`, `Quot.sound`）从 Lean 4 形式化源码自动生成。*
