# OGMR 连续核心理论规范（v1.1）

> Tier 0 — 连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近误差界

Tier 0 仅规定连续时间数学定律与离散逼近桥接；表面流图、离散步进与边界信道角色见 [runtime.zh-CN.md](runtime.zh-CN.md)，Lean 4 定理签名见 [verification.zh-CN.md](verification.zh-CN.md)。

## 目录

- [1. 封闭测度词典与李雅普诺夫估值](#1-封闭测度词典与李雅普诺夫估值)
- [2. 连续保守传输管（Skorokhod 反射）](#2-连续保守传输管skorokhod-反射)
- [3. 连续漏积分发放（LIF）动力学](#3-连续漏积分发放lif动力学)
- [4. 控制体三出口边界算子与全局守恒定律](#4-控制体三出口边界算子与全局守恒定律)
- [5. 连续到离散的等价性与误差界](#5-连续到离散的等价性与误差界)

---

## 1. 封闭测度词典与李雅普诺夫估值

### 测度集合、转换多重图与闭标量区间

封闭测度词典由三部分数学结构组成：

- **有限测度集合** $M = \{0, \dots, n_M - 1\}$，各测度拥有非空且两两互异的标识符；
- **有限有向转换多重图** $(M, E_{\text{conv}})$，每条有向边 $e = (u \to v, \text{rate}_e, \text{loss}_e) \in E_{\text{conv}}$ 携带转换率 $\text{rate}_e > 0$ 与比例耗散损耗 $\text{loss}_e \in [0, 1)$；
- **有限交互概念集合** $C = \{0, \dots, n_C - 1\}$，各概念拥有非空且两两互异的标识符，并关联允许测度子集 $M_c \subseteq M$ 以及有序位置参数元组。每个参数携带可选标识符与闭标量区间 $I = [lo, hi] \subseteq [-\infty, +\infty]$（两端点均有限时满足 $lo \le hi$）；允许匿名位置参数，且同一概念内的所有非空参数标识符两两互异。

当单条转换边 $e = (u \to v, \text{rate}_e, \text{loss}_e)$ 处理测度 $u$ 的非负通量 $\mu \ge 0$ 时：
- $(1 - \text{loss}_e)\,\mu$ 作为转换流出 $\Phi_{\text{convOut}, u}$ 离开 $u$；
- $\text{loss}_e\,\mu$ 作为开放系统耗散 $\Phi_{\text{diss}, u}$ 离开 $u$；
- $\text{rate}_e\,\mu$ 作为转换流入 $\Phi_{\text{convIn}, v}$ 进入 $v$。

**核心性质**

- **词典良构性健全定理**：任意合法测度词典均满足全部结构与代数良构条件：$M$ 中的测度标识符非空且两两互异；$C$ 中的概念标识符非空且两两互异；各概念携带无重复的允许测度子集以及具可选标识符的位置参数，其中每个参数区间均为非空闭区间（两端点有限时 $lo \le hi$），且概念内所有非空参数标识符两两互异；每条转换边 $e \in E_{\text{conv}}$ 满足 $\text{rate}_e > 0$ 与 $0 \le \text{loss}_e < 1$；且转换多重图存在正有理估值 $V : M \to \mathbb{Q}_{>0}$，使每条边 $e = (u \to v) \in E_{\text{conv}}$ 满足 $V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$。
- **闭区间投影包含性**：对任意非空闭区间 $I = [lo, hi] \subseteq [-\infty, +\infty]$（两端点有限时 $lo \le hi$）及任意有理标量 $v \in \mathbb{Q}$，区间投影 $\operatorname{proj}_I(v)$ 落在 $I$ 内。
- **区间内投影恒等性**：对任意闭区间 $I = [lo, hi] \subseteq [-\infty, +\infty]$ 及任意满足 $v \in I$ 的有理标量 $v$，区间投影保持不变：$\operatorname{proj}_I(v) = v$。
- **闭区间投影幂等性**：对任意非空闭区间 $I = [lo, hi] \subseteq [-\infty, +\infty]$（两端点有限时 $lo \le hi$）及任意有理标量 $v \in \mathbb{Q}$，区间投影满足幂等律：$\operatorname{proj}_I(\operatorname{proj}_I(v)) = \operatorname{proj}_I(v)$。
- **转换边参数域可判定性**：对任意有理参数有向转换边 $e = (u \to v, \text{rate}_e, \text{loss}_e)$，边参数合法性可判定地等价于 $\text{rate}_e > 0$ 且 $0 \le \text{loss}_e < 1$。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lexicon_vocab](verification.zh-CN.md#proof-lexicon_vocab)

### 无套利条件与李雅普诺夫转换律

在任意线性有序域 $\alpha$ 上，设 $(M, E_{\text{conv}})$ 为每条边 $e = (u \to v) \in E_{\text{conv}}$ 均满足 $\text{rate}_e > 0$ 与 $0 \le \text{loss}_e < 1$ 的有限有向转换多重图。存在正估值 $V : M \to \alpha_{>0}$ 使每条边满足 $V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$（等价于 $\text{loss}_e\,V(u) + \text{rate}_e\,V(v) \le V(u)$），**当且仅当**任意有向闭合通路（特别地，任意有向环）$c$ 满足：

$$\prod_{e \in c} \frac{\text{rate}_e}{1 - \text{loss}_e} \le 1$$

由于每条边均满足 $1 - \text{loss}_e \in (0, 1]$，上式蕴含 $\prod_{e \in c} \text{rate}_e \le \prod_{e \in c} (1 - \text{loss}_e) \le 1$，因此不存在能够凭空创造净测度的循环转换序列。环条件成立时，有限乘法 Bellman-Ford 松弛在 $|M|$ 轮内构造出见证估值。

**核心性质**

- **Bellman-Ford 无套利可判定性**：在有理边参数（$\alpha = \mathbb{Q}$）上，附带边参数域检查的有限乘法 Bellman-Ford 松弛兼具健全性与完备性：其接受有限转换多重图 $(M, E_{\text{conv}})$，当且仅当每条边 $e \in E_{\text{conv}}$ 满足 $\text{rate}_e > 0$ 与 $0 \le \text{loss}_e < 1$，且存在正有理估值 $V : M \to \mathbb{Q}_{>0}$ 使每条边 $e = (u \to v) \in E_{\text{conv}}$ 满足 $V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$。
- **多跳转换李雅普诺夫单调性**：在任意线性有序域 $\alpha$ 上，设 $(M, E_{\text{conv}})$ 每条边满足 $\text{rate}_e > 0$ 与 $0 \le \text{loss}_e < 1$，$V : M \to \alpha_{>0}$ 为满足 $V(v)\,\text{rate}_e \le (1 - \text{loss}_e)\,V(u)$ 的无套利估值。对任意从 $s$ 到 $t$ 的有向通路 $p = (e_1, \dots, e_k)$ 与输入 $\mu \ge 0$，记 $\mu_0 = \mu$、$\mu_j = \text{rate}_{e_j}\,\mu_{j-1}$、$\mu_{\text{out}} = \mu_k$ 以及累计估值耗散 $\text{waste}_V(p, \mu) = \sum_{j=1}^k \text{loss}_{e_j}\,V(u_j)\,\mu_{j-1}$，有：

  $$\text{waste}_V(p, \mu) + V(t)\,\mu_{\text{out}} \le V(s)\,\mu$$

  总李雅普诺夫估值沿任意有向通路单调不增（允许取等）。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lexicon_no_arb](verification.zh-CN.md#proof-lexicon_no_arb)

### 规范全测度对最优转换路径

在具备固定顶点编号 $M = \{0, \dots, n_M - 1\}$、每条边满足 $\text{rate}_e > 0$ 与 $0 \le \text{loss}_e < 1$ 的无套利有理有限转换多重图 $(M, E_{\text{conv}})$ 上，从 $u$ 到 $v$ 的候选有向通路 $w = (e_1, \dots, e_k)$ 按四级字典序优先排序：

1. 最大化累计转换率 $\prod_{e \in w} \text{rate}_e$；
2. 最大化累计保留率 $\prod_{e \in w} (1 - \text{loss}_e)$；
3. 最小化跳数 $|w|$；
4. 字典序最小的沿途目标顶点编号序列 $(v_1, \dots, v_k)$。

在此排序下，全测度对最优转换路径满足四条定律：

1. **存在性与全局最优**：从 $u$ 到 $v$ 存在最优路径当且仅当存在有向通路，且没有任何通路在排序上优于它。
2. **规范唯一性**：即使存在平行边，任意两条从 $u$ 到 $v$ 的全局最优通路也具有相同的累计转换率、累计保留率、跳数与边序列。
3. **零跳自转换恒等**：对任意测度 $u \in M$，从 $u$ 到 $u$ 的最优自路径为空的零跳通路（累计转换率 $1$、累计保留率 $1$、跳数 $0$）。
4. **边序置换不变性**：对 $E_{\text{conv}}$ 多重集表示的任意置换均保持无套利合法性，并诱导出相同的全测度对最优路径表。

**核心性质**

- **零跳自转换恒等**：在任意具备有理边参数的无套利转换多重图 $(M, E_{\text{conv}})$ 中，任意测度 $u \in M$ 到自身的规范最优路径为空的零跳通路（累计转换率 $1$、累计保留率 $1$、跳数 $0$）。
- **最优路径转换率正性**：在任意合法测度词典中，任意可达测度对 $u, v \in M$ 之间的最优转换路径 $w$ 均具有正累计转换率 $\prod_{e \in w} \text{rate}_e > 0$。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lexicon_apsp](verification.zh-CN.md#proof-lexicon_apsp)

---

## 2. 连续保守传输管（Skorokhod 反射）

### 连续时间 Skorokhod 反射传输管

在线性有序域 $\alpha$ 上，给定初始缓冲 $Q_0 \in \alpha$、非负单调不降的累积流入轨迹 $A_{\text{in}} : \alpha_{\ge 0} \to \alpha$（统一连续流、分段流入与瞬时脉冲）以及传输容量 $B \in [0, +\infty]$，缓冲轨迹 $Q : \alpha_{\ge 0} \to \alpha$ 与非负单调不降累积流出轨迹 $\Phi : \alpha_{\ge 0} \to \alpha$ 构成**连续 Skorokhod 解**，当且仅当满足四条公理：

1. 守恒律：对一切 $t \ge 0$，$Q(t) + \Phi(t) = Q_0 + A_{\text{in}}(t)$；
2. 非负性：对一切 $t \ge 0$，$Q(t) \ge 0$；
3. 容量可行性：有限容量 $B = b$ 下 $\Phi(0) = 0$ 且对一切 $0 \le s \le t$ 有 $\Phi(t) - \Phi(s) \le b(t - s)$；无穷容量 $B = +\infty$ 下不施加速率约束（允许瞬时传输）；
4. 极大流出性：对任意非负单调不降、满足容量可行性且对一切 $t \ge 0$ 满足 $\Psi(t) \le Q_0 + A_{\text{in}}(t)$ 的累积流出 $\Psi$，均有 $\Psi(t) \le \Phi(t)$。

**核心性质**

- **唯一性与容量单调性**：在任意线性有序域 $\alpha$ 上，对给定 $Q_0 \in \alpha$ 与非负单调不降累积流入 $A_{\text{in}}$，同一容量 $B \in [0, +\infty]$ 下的任意两个连续 Skorokhod 解 $(Q_1, \Phi_1)$ 与 $(Q_2, \Phi_2)$ 对一切 $t \ge 0$ 逐点相等（$\Phi_1(t) = \Phi_2(t)$ 且 $Q_1(t) = Q_2(t)$）。此外，若在扩展容量序（以 $+\infty$ 为顶元）中 $B_1 \le B_2$，则对应的任意解满足对一切 $t \ge 0$ 有 $\Phi_1(t) \le \Phi_2(t)$ 且 $Q_2(t) \le Q_1(t)$。
- **常定流入闭式解**：在任意线性有序域 $\alpha$ 上，对任意初始缓冲 $Q_0 \ge 0$、常定流入速率 $I \ge 0$（即 $A_{\text{in}}(t) = I t$）与有限容量 $b \ge 0$，闭式轨迹：

  $$\Phi^*(t) = \min(Q_0 + I t,\; b t), \qquad Q^*(t) = (Q_0 + I t) - \Phi^*(t)$$

  是 $t \ge 0$ 上唯一的连续 Skorokhod 解，涵盖饱和态（$I \ge b$）与排空态（$I < b$）。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-conduit_skorokhod](verification.zh-CN.md#proof-conduit_skorokhod)

---

## 3. 连续漏积分发放（LIF）动力学

### 指数衰减半群与连续 LIF 动力学

线性有序域 $\alpha$ 上的指数衰减半群是定义于 $x \ge 0$ 的映射 $x \mapsto e^{-x}$（在 $\mathbb{R}$ 上即标准实指数函数），满足：

- 对一切 $x, y \ge 0$，$e^{-0} = 1$ 且 $e^{-(x + y)} = e^{-x}\,e^{-y}$；
- 对一切 $x \ge 0$，$0 < e^{-x} \le 1$；
- 对一切 $x \ge 0$，$0 \le 1 - e^{-x}\,P_3(x) \le \frac{x^4}{24}$，其中 $P_3(x) = 1 + x + \frac{x^2}{2} + \frac{x^3}{6}$。

给定漏率 $\gamma > 0$、初始累积量 $A_0 \in \alpha$ 与常定流入速率 $I \in \alpha$，连续漏积分发放（LIF）在 $t \ge 0$ 时的状态 $A(t)$ 与累计漏出 $L(t)$ 定义为：

$$A(t) = e^{-\gamma t} A_0 + \frac{I}{\gamma}\left(1 - e^{-\gamma t}\right), \qquad L(t) = A_0 + I t - A(t)$$

在零漏极限 $\gamma \to 0^+$ 下，上式退化为无损累积 $A(t) = A_0 + I t$ 与 $L(t) = 0$。

**核心性质**

- **连续 LIF 守恒、半群律与稳态上界**：在配备指数衰减半群的任意线性有序域 $\alpha$ 上，对任意漏率 $\gamma > 0$、任意标量 $A_0, I \in \alpha$ 及时间 $t_1, t_2 \ge 0$，连续 LIF 状态 $A(t) = e^{-\gamma t} A_0 + \frac{I}{\gamma}(1 - e^{-\gamma t})$ 与累计漏出 $L(t) = A_0 + I t - A(t)$ 满足：

  1. 代数守恒：$A(t_1) + L(t_1) = A_0 + I t_1$；
  2. 半群复合：先在 $[0, t_1]$ 演化至 $A_1 = A(t_1)$ 再从 $A_1$ 在 $[t_1, t_1 + t_2]$ 演化，所得终态与累计漏出 $L(t_1) + L_{\text{post}}(t_2) = L(t_1 + t_2)$ 与在 $[0, t_1 + t_2]$ 单段演化相同（其中 $L_{\text{post}}(t_2) = A_1 + I t_2 - A(t_1 + t_2)$）；
  3. 稳态上界：若 $A_0 \le I / \gamma$，则 $A(t_1) \le I / \gamma$；特别地，只要 $I / \gamma < \Theta$，累积量便始终低于阈值 $\Theta$。
- **首次跨阈唯一性与跨阈切分**：在配备指数衰减半群的任意线性有序域 $\alpha$ 上，设连续 LIF 状态在时刻 $\tau_0$ 满足 $A(\tau_0) = \Theta$，记复位至 $0$ 后经区间 $\delta$ 的状态与漏出为 $A^{\text{post}}(\delta)$ 与 $L^{\text{post}}(\delta)$：

  1. 跨阈切分代数守恒（对任意满足 $A(\tau_0) = \Theta$ 的 $\gamma, I, A_0, \Theta, \tau_0, \delta \in \alpha$）：在 $\tau_0$ 处发放量子 $\Theta$ 并复位至 $0$ 后，跨越 $[0, \tau_0]$ 与 $[\tau_0, \tau_0 + \delta]$ 保持总测度守恒：
     $$L(\tau_0) + \Theta + L^{\text{post}}(\delta) + A^{\text{post}}(\delta) = A_0 + I(\tau_0 + \delta)$$
  2. 漏出非负性与跨阈时刻下界：在物理非负假设 $\gamma > 0, I \ge 0, A_0 \ge 0, \tau_0 \ge 0$ 下，累计漏出满足 $L(\tau_0) \ge 0$；且当 $I > 0$ 时跨阈时刻满足 $\frac{\Theta - A_0}{I} \le \tau_0$；
  3. 首次跨阈唯一性：当 $\gamma > 0$ 且 $A_0 < I / \gamma$ 时，$A(t)$ 在 $t \ge 0$ 上递增，任意两个满足 $A(\tau_1) = \Theta = A(\tau_2)$ 的时刻 $\tau_1, \tau_2 \ge 0$ 必有 $\tau_1 = \tau_2$。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lif_semigroup](verification.zh-CN.md#proof-lif_semigroup)

---

## 4. 控制体三出口边界算子与全局守恒定律

### 控制体三出口边界算子

在线性有序域 $\alpha$ 上，开放系统控制体三出口边界算子将六个参数——缓冲 $Q$、预分流比例 $W_{\text{flow}}$、排放量 $\Delta q$、消耗量 $c$、有限分配权重元组 $(g_k)$ 以及二元相位（开放或关闭）——映射为对 $Q$ 的划分：

$$q_{\text{after}} = Q - \Delta q, \qquad \mu_{\text{flow}} = W_{\text{flow}}\,\Delta q, \qquad \text{budget} = (1 - W_{\text{flow}})\,\Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{开放相位（}q_{\text{after}}\text{ 密封）} \\ r_{\text{slice}} + q_{\text{after}} & \text{关闭相位（}q_{\text{next}} = 0\text{）} \end{cases}$$
$$\mu_{\text{match}, k} = g_k\,P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{开放相位} \\ 0 & \text{关闭相位} \end{cases}$$

在可行域 $Q \ge 0$、$W_{\text{flow}} \in [0, 1]$、$\Delta q \in [0, Q]$、$c \in [0, (1 - W_{\text{flow}})\Delta q]$ 与 $g_k \ge 0, \sum_k g_k \le 1$ 上，所有输出分量均为非负。

常速率容量受限特化将时长 $\Delta\tau$ 与容量 $B \in [0, +\infty]$ 下的排放量取为：

$$\Delta q(Q, \Delta\tau, B) = \begin{cases} \min(Q,\, b\,\Delta\tau) & B = b < +\infty \\ Q & B = +\infty \end{cases}$$

**核心性质**

- **控制体守恒恒等式**：在任意线性有序域 $\alpha$ 上，无论处于开放还是关闭相位，对任意标量 $Q, W_{\text{flow}}, \Delta q, c \in \alpha$ 与权重 $(g_k)$，边界算子均满足代数守恒恒等式：

  $$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$$

  未分配份额 $1 - \sum_k g_k$ 直接汇入耗散补集 $\mu_{\text{rest}}$，避免造量与重复计费。
- **零排放持仓密封**：在开放相位下，当排放量与消耗量均为零（$\Delta q = 0, c = 0$）时，对任意 $Q, W_{\text{flow}} \in \alpha$ 与权重 $(g_k)$，所有输出通量均为零（$\mu_{\text{flow}} = \text{budget} = r_{\text{slice}} = \sum_k \mu_{\text{match}, k} = \mu_{\text{rest}} = 0$），整个缓冲保持密封（$q_{\text{next}} = q_{\text{after}} = Q$）。
- **零排放关闭解封**：在关闭相位下，当排放量与消耗量均为零（$\Delta q = 0, c = 0$）时，对任意 $Q, W_{\text{flow}} \in \alpha$ 与权重 $(g_k)$，切片通量均为零（$\mu_{\text{flow}} = \text{budget} = r_{\text{slice}} = 0$），密封缓冲 $q_{\text{after}} = Q$ 直接解封至 $\sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} = Q$，终态缓冲归零（$q_{\text{next}} = 0$）。
- **边界算子的可行域投影**：对任意 $Q \ge 0$ 与线性有序域中的任意输入 $(W_{\text{flow}}, \Delta q, c, (g_k))$，先将其投影至可行域：$W_{\text{flow}}' = \operatorname{proj}_{[0,1]}(W_{\text{flow}})$、$\Delta q' = \operatorname{proj}_{[0,Q]}(\Delta q)$、$c' = \operatorname{proj}_{[0,(1 - W_{\text{flow}}')\Delta q']}(c)$，以及当 $S = \sum_j \max(0, g_j) \le 1$ 时取 $g_k' = \max(0, g_k)$、$S > 1$ 时取 $g_k' = \max(0, g_k) / S$，再应用边界算子。所有输出分量均为非负（$0 \le \Delta q' \le Q$、$0 \le c' \le \text{budget}$、$\mu_{\text{flow}} \ge 0$、$\mu_{\text{match}, k} \ge 0$、$\mu_{\text{rest}} \ge 0$、$q_{\text{next}} \ge 0$）并满足守恒式 $\mu_{\text{flow}} + c' + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$；开放相位下 $q_{\text{next}} = q_{\text{after}}$ 且总输出为 $\Delta q' \le Q$，关闭相位下 $q_{\text{next}} = 0$。
- **标量缩放一次齐次性**：固定 $W_{\text{flow}}$、$(g_k)$ 与相位，将 $(Q, \Delta q, c)$ 同乘任意标量 $\lambda \in \alpha$（特别地，任意正单位缩放 $\lambda > 0$）后，边界算子的全部输出分量（$\Delta q, q_{\text{after}}, \mu_{\text{flow}}, \text{budget}, r_{\text{slice}}, \mu_{\text{match}, k}, \mu_{\text{rest}}, q_{\text{next}}$）均按 $\lambda$ 线性缩放。
- **容量连续极限与 Lipschitz 稳定性**：在边界算子的常速率特化中，对正时长（$\Delta\tau > 0$），有限容量 $B = b$ 一旦满足 $b\,\Delta\tau \ge Q$ 即达到无穷容量（$B = +\infty$）边界划分；一般地，只要 $b\,\Delta\tau \ge Q$，两种容量产生相同的边界划分。对非负时长（$\Delta\tau \ge 0$），有限容量排放量 $\Delta q(Q, \Delta\tau, b) = \min(Q, b\,\Delta\tau)$ 关于 $b$ 单调不降且满足 Lipschitz 界：$0 \le \Delta q(Q, \Delta\tau, b_2) - \Delta q(Q, \Delta\tau, b_1) \le (b_2 - b_1)\,\Delta\tau$（对任意有限容量 $b_1 \le b_2$）。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-boundary_op](verification.zh-CN.md#proof-boundary_op)

### 连续开放系统热力学定律

在任意线性有序域 $\alpha$ 上，设有限测度集合 $M$ 上的开放系统在时刻 $t \ge 0$ 对每个 $m \in M$ 满足逐测度连续守恒平衡：

$$\Phi_{\text{in}, m}(t) + \Phi_{\text{convIn}, m}(t) = \Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t) + \Phi_{\text{convOut}, m}(t)$$

对任意在时刻 $t$ 满足估值转换耗散不等式

$$\sum_{m \in M} V(m)\,\Phi_{\text{convIn}, m}(t) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{convOut}, m}(t)$$

的估值 $V : M \to \alpha$（当 $V : M \to \alpha_{>0}$ 为无套利词典估值且转换通量源自 $E_{\text{conv}}$ 上的非负边通量时该式自动成立），对所有测度求和即得全局李雅普诺夫不等式：

$$\sum_{m \in M} V(m)\,\Big(\Phi_{\text{abs}, m}(t) + H_m(t) + \Phi_{\text{diss}, m}(t)\Big) \;\le\; \sum_{m \in M} V(m)\,\Phi_{\text{in}, m}(t)$$

任何网络拓扑、转换环或边界交互均无法在任意连续时刻 $t \ge 0$ 凭空创造净估值测度。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-boundary_thermo](verification.zh-CN.md#proof-boundary_thermo)

---

## 5. 连续到离散的等价性与误差界

### Skorokhod 采样等价性与流入收敛

在任意线性有序域 $\alpha$ 上，设初始缓冲 $Q_0 \ge 0$、常定流入速率 $I \ge 0$、有限容量 $b \ge 0$，以及时间增量 $\Delta\tau, \Delta\tau_1, \Delta\tau_2 \ge 0$。定义从 $Q_0$ 经时长 $\Delta\tau$ 的离散**先注水后切片（Refill-Then-Slice）**步为 $\Delta q = \min(Q_0 + I\Delta\tau,\, b\Delta\tau)$ 与 $Q_1 = Q_0 + I\Delta\tau - \Delta q$。

1. **单步等价**：离散排放与步后缓冲与唯一连续 Skorokhod 解 $(\Phi^*, Q^*)$ 相等：
   $$\Delta q = \min(Q_0 + I\Delta\tau,\, b\Delta\tau) = \Phi^*(\Delta\tau), \qquad Q_1 = Q_0 + I\Delta\tau - \Delta q = Q^*(\Delta\tau)$$
2. **时间细分不变性**：将合并区间 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 拆分为两段连续先注水后切片步，所得累计流出（$\Delta q_1 + \Delta q_2 = \Delta q_T$）与终态缓冲（$Q_2 = Q_T$）与整步执行相同。

**核心性质**

- **变速率流入离散误差界**：在任意线性有序域 $\alpha$ 上，设 $Q_0 \ge 0$、有限容量 $b \ge 0$、步长 $\Delta\tau \ge 0$ 与速率界 $I_{\min} \ge 0, I_{\max} \in \alpha$，使非负单调不降累积流入 $A_{\text{in}}$ 对一切 $t \in [0, \Delta\tau]$ 满足包络 $I_{\min}\,t \le A_{\text{in}}(t) \le I_{\max}\,t$。对任意对应的连续 Skorokhod 解 $(Q, \Phi)$，离散先注水后切片估计量 $\Phi_{\text{disc}}(\Delta\tau) = \min(Q_0 + A_{\text{in}}(\Delta\tau),\, b\Delta\tau)$ 满足：

  $$0 \;\le\; \Phi_{\text{disc}}(\Delta\tau) - \Phi(\Delta\tau) \;\le\; (I_{\max} - I_{\min})\,\Delta\tau$$

  当速率跨度 $I_{\max} - I_{\min} \to 0$ 时，单步误差趋于零的速度快于 $\Delta\tau$；当 $I_{\min} = I_{\max}$ 时误差为零。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-bridge_conduit](verification.zh-CN.md#proof-bridge_conduit)

### LIF 采样与 Padé [0/3] 误差

在配备指数衰减半群的任意线性有序域 $\alpha$ 上，给定漏率 $\gamma > 0$、常定流入 $I \in \alpha$、步长 $\Delta\tau \ge 0$ 与衰减因子 $\alpha_{\text{step}} \in \alpha$，定义单步离散 LIF 更新：

$$\hat{A}(A_0, \alpha_{\text{step}}) = \alpha_{\text{step}}\,A_0 + \frac{1 - \alpha_{\text{step}}}{\gamma}\,I, \qquad \hat{L}(A_0, \Delta\tau, \alpha_{\text{step}}) = A_0 + I\Delta\tau - \hat{A}(A_0, \alpha_{\text{step}})$$

采用衰减因子 $\alpha_{\text{step}} = e^{-\gamma\Delta\tau}$ 时，单步离散更新与连续 LIF 演化相等，且将 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$（$\Delta\tau_1, \Delta\tau_2 \ge 0$）拆分为两步所得终态 $A(\Delta\tau_1 + \Delta\tau_2)$ 与累计漏出 $L_1 + L_2 = L(\Delta\tau_1 + \Delta\tau_2)$ 与单段演化相同。

**核心性质**

- **Padé [0/3] 局部误差与阻尼**：在配备指数衰减半群的任意线性有序域 $\alpha$ 上，对无量纲刚度 $x \ge 0$，考虑有理 Padé `[0/3]` 衰减核 $\alpha_{\text{Padé}}(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$ 及相应流入平均核 $\beta_{\text{Padé}}(x) = \frac{1 + \frac{x}{2} + \frac{x^2}{6}}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$。该核具有 $O(x^4)$ 局部单步误差，对应常系数固定时间区间上的三阶全局精度，并满足三条单步界：

  1. 衰减误差（对一切 $x \ge 0$）：
     $$0 \;\le\; \alpha_{\text{Padé}}(x) - e^{-x} \;\le\; \frac{x^4}{24}$$
  2. LIF 状态误差：对任意 $\gamma > 0$、$\Delta\tau \ge 0$、$I, A_0 \in \alpha$ 以及满足 $|A_0 - I/\gamma| \le d$（即 $-d \le A_0 - I/\gamma \le d$）的 $d \ge 0$，有：
     $$\left|\hat{A}\!\left(A_0,\, \alpha_{\text{Padé}}(\gamma\Delta\tau)\right) - A(\Delta\tau)\right| \;\le\; \frac{(\gamma\Delta\tau)^4}{24}\,d$$
  3. 正实轴阻尼（对一切 $x > 0$）：$0 < \alpha_{\text{Padé}}(x) < \frac{1}{1 + x} < 1$ 且 $\beta_{\text{Padé}}(x) = \frac{1 - \alpha_{\text{Padé}}(x)}{x} \in (0, 1]$。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-bridge_lif](verification.zh-CN.md#proof-bridge_lif)

### 碰撞关闭离散误差界

在任意线性有序域 $\alpha$ 上，考虑关闭相位下的常速率特化边界算子，其中有限容量 $b \ge 0$、缓冲 $Q \ge 0$、时间步长 $\Delta\tau \ge 0$、预分流比例 $W_{\text{flow}} \le 1$、消耗量 $0 \le c \le (1 - W_{\text{flow}})\min(Q, b\,\Delta\tau)$ 且单一权重 $g = 1$。释放至关闭分配池 $P = r_{\text{slice}} + q_{\text{after}}$ 的测度超出切片后余量 $q_{\text{after}}$ 的增量满足：

$$0 \;\le\; P - q_{\text{after}} \;\le\; (1 - W_{\text{flow}})\,b\,\Delta\tau$$

因此在 $\Delta\tau \to 0$ 时，离散关闭步中切片期引入的附加贡献为 $O(\Delta\tau)$。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-bridge_collision](verification.zh-CN.md#proof-bridge_collision)

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.1.0`）从 Lean 4 形式化源码自动生成。*
