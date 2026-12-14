import OGMR.Bindings.AbiSpec

/-!
  # OGMR.Spec.I18nZh — Isolated Chinese (`zh-CN`) Translation Registry (100% Coverage Enforced)

  This is the ONLY file in `formal/` containing Chinese prose, keeping all core proof modules,
  `InterfaceSpec.lean`, `AbiSpec.lean`, and `SpecGen.lean` strictly English (zero CJK).
  `ogmr_spec_gen` requires 100% lookup coverage for EVERY `@[ogmr_spec]` Lean declaration,
  EVERY `InterfaceSpec` table row, and EVERY `AbiSpec` entry, failing hard if any key is missing.
-/

namespace OGMR.Spec.I18nZh

open OGMR.AbiSpec

/-! ## 1. Chinese Translations for All `@[ogmr_spec]` Declarations -/

def declZhEntries : List (String × (String × String)) := [
  -- ==========================================================================
  -- TIER 0: spec/theory.zh-CN.md (Pure Continuous Core Theory & Bridge)
  -- ==========================================================================
  -- §1 Closed Measure Lexicon
  ("OGMR.Lexicon", (
      "封闭测度词典、概念与有向转换边",
      "词典（`Lexicon`）定义封闭的标量**测度（Measure）**集合（每个测度在测度命名空间内拥有唯一的非空 UTF-8 名称）、**概念（Concept）**集合（每个概念在独立的概念命名空间内拥有唯一的非空 UTF-8 名称、可选绑定测度及有序参数区间列表），以及有向**转换边（Conversion）** $(u \\to v,\\; \\text{rate} > 0,\\; 0 \\le \\text{loss} < 1)$。\n\n当单跳转换将 $\\mu$ 单位测度 $u$ 转换为 $v$ 时：\n- $(1 - \\text{loss}) \\cdot \\mu$ 通过 `convOut(u)` 流出测度 $u$；\n- $\\text{loss} \\cdot \\mu$ 作为未处理耗散直接计入 `diss(u)`；\n- $\\text{rate} \\cdot \\mu$ 通过 `convIn(v)` 流入测度 $v$。")),
  ("OGMR.theorem2_no_arbitrage_iff", (
      "全局无套利充要等价定理",
      "**全局无套利充要定理**：词典转换图存在严格正的单位一致测度估值 $V : M \\to \\mathbb{R}_{>0}$，使得每条有向转换边 $e = (u \\to v)$（满足 $\\text{rate}(e) > 0$ 且 $0 \\le \\text{loss}(e) < 1$）均满足 $V(v) \\cdot \\text{rate}(e) \\le (1 - \\text{loss}(e)) \\cdot V(u)$，**当且仅当**任意有向环 $c$ 均满足：\n\n$$\\prod_{e \\in c} \\frac{\\text{rate}(e)}{1 - \\text{loss}(e)} \\le 1$$\n\n由于每个因子满足 $1 - \\text{loss}(e) \\in (0, 1]$，上述条件必然蕴含 $\\prod_{e \\in c} \\text{rate}(e) \\le \\prod_{e \\in c} (1 - \\text{loss}(e)) \\le 1$，从根本上杜绝任何循环转换凭空增殖测度。核心在词典构建期通过全局 Bellman-Ford 松弛严格判定该条件。")),
  ("OGMR.theorem2_multihop_lyapunov_monotone", (
      "多跳转换李雅普诺夫单调性",
      "沿任意合法多跳测度转换路径 $p : s \\leadsto t$，沿途累计耗散的估值总和与终点输出测度估值之和永不超过起点输入估值：\n\n$$\\text{waste}_V(p, \\mu) + V(t) \\cdot \\mu_{\\text{out}} \\le V(s) \\cdot \\mu$$\n\n因此，测度转换网络构成词典上的严格李雅普诺夫（Lyapunov）单调耗散泛函。")),
  ("OGMR.compileApsp_canonical_optimal_and_invariant", (
      "规范四元字典序全源最优转换路由",
      "对任意通过校验的转换图（`validateConversions edges = true`），精确有理数全源最优路径编译器 `compileApsp` 严格保证：\n\n1. **完备性与全局四元最优**：$(u, v)$ 存在路由当且仅当存在有向路径，且所选路由按四元字典序全局最优：（1）最大化累计转换率 $\\prod_e \\text{rate}(e)$，（2）最大化累计保留率 $\\prod_e (1 - \\text{loss}(e))$，（3）最小化跳数 $|w|$，（4）字典序最小的测度 ID 顶点序列；\n2. **完整规范唯一性**：任意两条全局最优路径（即便存在平行边）产生**完全恒等**的 `ConvRoute`（含精确边序列）；\n3. **严格自恒等路由**：任意同测度自路由 $(u, u)$ 恒为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`、`edges = []`）；\n4. **边序置换不变性**：对 `edges` 执行任意排列置换均保持校验结果一致且编译出**完全恒等**的路由表。")),

  -- §2 Pure Flow Network & Continuous Conservative Transport Conduit
  ("OGMR.FlowGraph", (
      "纯 $G = (V, E)$ 流网络与出口划分",
      "纯流网络采用有向多重图 $G = (V, E)$，不包含任何显式端口声明、虚拟 `WORLD` 哨兵边或边界容量字段：\n\n- 每个节点携带 `(measure, threshold Θ ≥ 0, leak γ ≥ 0, conceptId?, params[])`；\n- 每条内部传输管 `(fromNode, toNode, exit?, weight ∈ [0, 1], B ∈ (0, +∞])` 严格连接 $V$ 内两个节点且容量严格为正（$B > 0$）；\n- **出口约束**：无概念内部节点的出边标记 `exit = none`；绑定概念的外部边界节点将出边划分为三个互斥出口：`flow`（静态预分流）、`match_`（接触耦合）与 `rest`（余量补集）。")),
  ("OGMR.Theory.IsSkorokhodSolution", (
      "连续时间 Skorokhod 反射变分刻画",
      "对任意初始缓冲 $Q_0 \\ge 0$、任意单调非负累积流入轨迹 $A_{\\text{in}}(t)$（统一涵盖光滑连续流与瞬时 Dirac 脉冲）以及传输容量 $B \\in [0, +\\infty]$，连续轨迹对 $(Q, \\Phi)$ 构成**连续 Skorokhod 解**，当且仅当满足四条变分公理：\n\n1. **连续精确守恒**：$\\forall t \\ge 0,\\; Q(t) + \\Phi(t) = Q_0 + A_{\\text{in}}(t)$；\n2. **缓冲非负**：$\\forall t \\ge 0,\\; Q(t) \\ge 0$；\n3. **容量可行性**：有限容量 $B = b$ 下 $\\Phi(0) = 0$ 且 $\\Phi$ 为 $b$-Lipschitz 连续（$\\Phi(t) - \\Phi(s) \\le b(t - s)$）；无穷容量 $B = +\\infty$ 下允许瞬时传输；\n4. **功守恒极大性（互补原理）**：对任意可行累积流出 $\\Psi$（满足 `RateBounded Ψ B` 且 $\\Psi(t) \\le Q_0 + A_{\\text{in}}(t)$），恒有 $\\forall t \\ge 0,\\; \\Psi(t) \\le \\Phi(t)$。")),
  ("OGMR.Theory.continuous_skorokhod_unique_and_monotone", (
      "连续传输管的唯一性与容量单调性",
      "对任意初始缓冲 $Q_0 \\ge 0$、任意累积流入轨迹 $A_{\\text{in}}$（连续或脉冲）以及任意容量 $B \\in [0, +\\infty]$，连续 Skorokhod 反射解 $(Q, \\Phi)$ 在任意时刻 $t \\ge 0$ 均**严格唯一**。此外，提升容量 $B_1 \\le B_2$ 永不减少累积流出（$\\Phi_1(t) \\le \\Phi_2(t)$）且永不增加内部滞留缓冲（$Q_2(t) \\le Q_1(t)$）。")),
  ("OGMR.Theory.continuous_skorokhod_const_inflow_closed_form", (
      "常定流入下的闭式连续 Skorokhod 轨迹",
      "对任意初始缓冲 $Q_0 \\ge 0$、常定流入速率 $I \\ge 0$ 及有限容量 $b \\ge 0$（同时统一饱和态 $I \\ge b$ 与排空态 $I < b$），闭式连续轨迹：\n\n$$\\Phi^*(t) = \\min(Q_0 + I t,\\; b t), \\qquad Q^*(t) = (Q_0 + I t) - \\Phi^*(t)$$\n\n在全部连续时间 $t \\ge 0$ 上构成**唯一的连续 Skorokhod 解**。")),
  ("OGMR.validateGraph_zeroLatencyCycles_contractive", (
      "零延迟子图严格压缩保证",
      "考虑由所有离开内部节点（或边界节点 `FLOW` 出口）且满足 $B = +\\infty, w > 0$ 的边构成的零延迟子图 $G_0$：\n\n1. **逐环严格压缩安全性**：只要图通过静态校验（`validateGraph clex g = true`），$G_0$ 中的**每一条**非空有向闭合路径（`1 ≤ zeroWalkLen c`）均满足严格压缩（`zeroWalkGain c < 1`，即路径上边权重与转换率乘积严格小于 $1$），在编译期彻底拒绝无损无穷容量死循环；\n2. **无环完备性与路径长度上界**：只要 $G_0$ 为有向无环图（$\\forall u,\\; \\text{reach}_{G_0}(u, u) = \\text{false}$），规则 4 无条件放行且 $G_0$ 中每条有向路径长度严格受限于 $< |V|$。")),

  -- §3 Continuous LIF Dynamics
  ("OGMR.ExpSemigroup", (
      "连续指数衰减半群公理",
      "任意线性有序域 $\\alpha$ 上 $x \\ge 0$ 的连续指数衰减半群 $\\text{decay}(x) = e^{-x}$，以零外部依赖的方式精确刻画连续指数衰减的分析性质：\n\n- **乘法半群律**：$\\text{decay}(0) = 1$ 且 $\\text{decay}(x + y) = \\text{decay}(x)\\,\\text{decay}(y)$；\n- **正性与压缩性**：$0 < \\text{decay}(x) \\le 1$（由此推出严格单调非增）；\n- **三阶泰勒包络**：对全部 $x \\ge 0$ 满足 $0 \\le 1 - \\text{decay}(x)\\,P_3(x) \\le \\frac{x^4}{24}$，其中 $P_3(x) = 1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}$。")),
  ("OGMR.Theory.continuous_lif_properties", (
      "连续 LIF 守恒律、半群律与稳态上限",
      "对任意连续时间 $t, t_1, t_2 \\ge 0$、漏率 $\\gamma > 0$、初始累积量 $A_0 \\ge 0$ 及常定流入 $I \\ge 0$，连续漏积分发放（LIF）演化 $A_{\\text{LIF}}(t) = \\text{decay}(\\gamma t) A_0 + \\frac{1 - \\text{decay}(\\gamma t)}{\\gamma} I$ 与累积漏出 $L_{\\text{LIF}}(t) = (A_0 + I t) - A_{\\text{LIF}}(t)$ 满足：\n\n1. **连续精确守恒**：$A_{\\text{LIF}}(t) + L_{\\text{LIF}}(t) = A_0 + I t$；\n2. **连续时间半群律**：先演化 $[0, t_1]$ 再演化 $[t_1, t_1 + t_2]$ 所得状态与累积漏出与整段 $[0, t_1 + t_2]$ 完全恒等；\n3. **稳态防刷上限**：若 $A_0 \\le I / \\gamma$，则对**一切**连续时刻 $t \\ge 0$ 恒有 $A_{\\text{LIF}}(t) \\le I / \\gamma$（故当单源 $I / \\gamma < \\Theta$ 时永不可能跨阈）。")),
  ("OGMR.Theory.continuous_lif_threshold_split", (
      "连续 LIF 首次跨阈唯一性、下界与切分守恒",
      "当连续 LIF 累积在首次跨阈时刻 $\\tau_0 \\ge 0$（$\\gamma > 0, I \\ge 0, A_0 \\ge 0$）达到阈值 $\\Theta$ 时：\n\n1. **首次跨阈切分精确守恒**：在 $\\tau_0$ 处切分连续演化并发射量子 $\\Theta$，两段连续区间 $[0, \\tau_0]$ 与 $[\\tau_0, \\tau_0 + \\delta]$ 严格守恒：\n   $$L_{\\text{LIF}}(\\tau_0) + \\Theta + L_{\\text{LIF}}^{\\text{post}}(\\delta) + A_{\\text{LIF}}^{\\text{post}}(\\delta) = A_0 + I(\\tau_0 + \\delta)$$\n2. **漏出非负与解析下界**：累积漏出满足 $L_{\\text{LIF}}(\\tau_0) \\ge 0$，故对任意 $I > 0$ 跨阈时刻满足 $\\frac{\\Theta - A_0}{I} \\le \\tau_0$；\n3. **首次跨阈严格唯一性**：只要 $A_0 < I / \\gamma$，$A_{\\text{LIF}}(t)$ 在 $t \\ge 0$ 上严格递增，故任意满足 $A_{\\text{LIF}}(\\tau_1) = \\Theta = A_{\\text{LIF}}(\\tau_2)$ 的 $\\tau_1, \\tau_2 \\ge 0$ 必有 $\\tau_1 = \\tau_2$。")),

  -- §4 Open-System 3-Exit Boundary Operator & Global Thermodynamic Law
  ("OGMR.channelStep", (
      "统一三出口边界算子与密封缓冲律",
      "在任意开放系统边界交互处，给定缓冲测度 $Q \\ge 0$、生效时长 $\\Delta\\tau \\ge 0$、静态预分流比例 $W_{\\text{flow}} \\in [0, 1]$、世界消耗 $c \\in [0, (1 - W_{\\text{flow}})\\Delta q]$、归一化接触耦合比例 $g_k \\ge 0$（$\\sum_k g_k \\le 1$）、有效容量 $B \\in [0, +\\infty]$ 与关闭相位 $\\text{closing} \\in \\{\\text{false}, \\text{true}\\}$，统一三出口边界算子定义为：\n\n$$\\Delta q = \\begin{cases} \\min(Q, B \\cdot \\Delta\\tau) & B < +\\infty \\\\ Q & B = +\\infty \\end{cases}, \\qquad q_{\\text{after}} = Q - \\Delta q$$\n$$\\mu_{\\text{flow}} = W_{\\text{flow}} \\cdot \\Delta q, \\qquad \\text{budget} = (1 - W_{\\text{flow}}) \\cdot \\Delta q, \\qquad r_{\\text{slice}} = \\text{budget} - c$$\n$$P = \\begin{cases} r_{\\text{slice}} & \\text{当 } \\neg\\text{closing}\\; (q_{\\text{after}} \\text{ 严格密封}) \\\\ r_{\\text{slice}} + q_{\\text{after}} & \\text{当 } \\text{closing}\\; (q_{\\text{next}} = 0) \\end{cases}$$\n$$\\mu_{\\text{match}, k} = g_k \\cdot P, \\qquad \\mu_{\\text{rest}} = \\left(1 - \\sum_k g_k\\right) \\cdot P, \\qquad q_{\\text{next}} = \\begin{cases} q_{\\text{after}} & \\text{当 } \\neg\\text{closing} \\\\ 0 & \\text{当 } \\text{closing} \\end{cases}$$\n\n边界开放期间，未切片缓冲 $q_{\\text{after}}$ 对外部消耗及全部下游出口严格密封；仅在关闭相位时才解封并入分配池 $P$。")),
  ("OGMR.theorem1_conservation", (
      "边界算子精确守恒恒等式",
      "无论处于开放相位还是关闭相位，统一三出口边界算子均严格满足测度守恒：\n\n$$\\mu_{\\text{flow}} + c + \\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} + q_{\\text{next}} = Q$$\n\n`MATCH` 或 `REST` 出口上任意未分配的次马尔可夫余量（$1 - W_{\\text{match}}$ 或 $1 - W_{\\text{rest}}$）直接进入开放系统耗散补集，绝不产生双重花费。")),
  ("OGMR.theorem1_capacity_continuity_and_lipschitz", (
      "有限容量到无穷容量的连续极限与 Lipschitz 稳定性",
      "有限容量与无穷容量构成单一连续代数族，不存在语义割裂：\n\n1. 只要 $b \\cdot \\Delta\\tau \\ge Q$，有限容量 $b$ 下的边界划分与 $B = +\\infty$ **完全恒等**；\n2. 对全部有限容量 $b_1 \\le b_2$ 与 $\\Delta\\tau \\ge 0$，切片量 $\\Delta q(b)$ 随 $b$ 单调非降且满足 Lipschitz 连续性：$0 \\le \\Delta q(b_2) - \\Delta q(b_1) \\le (b_2 - b_1) \\cdot \\Delta\\tau$。")),
  ("OGMR.theorem1_adversarial_safety", (
      "对抗性边界输入消毒防火墙",
      "即便外部世界在开放相位（`closing = false`）或关闭相位（`closing = true`）下返回任意越界有限或无穷带宽、负值或超额消耗，或累计接触增益之和超过 $1$，无条件边界消毒（钳制 $b \\ge 0$、$\\Delta\\tau \\ge 0$、$W_{\\text{flow}} \\in [0, 1]$、$c \\in [0, \\text{budget}]$，并在 $\\sum_k \\max(0, g_k) > 1$ 时按比例归一化增益）仍绝对保证：\n\n1. 全部输出分量严格非负；\n2. 精确边界守恒恒成立（$\\mu_{\\text{flow}} + c' + \\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} + q_{\\text{next}} = Q$）；\n3. 开放相位（`closing = false`）严格密封缓冲（$q_{\\text{next}} = q_{\\text{after}}$）且有限容量总流出 $\\le \\max(0, b)\\cdot\\max(0, \\Delta\\tau)$；关闭相位（`closing = true`）完全刷空缓冲（$q_{\\text{next}} = 0$）。")),
  ("OGMR.Theory.continuous_global_lyapunov_bound", (
      "连续开放系统全局热力学定律（第一与第二定律统一）",
      "将逐测度的连续开放系统守恒方程（$\\Phi_{\\text{in}, m}(t) + \\Phi_{\\text{convIn}, m}(t) = \\Phi_{\\text{abs}, m}(t) + H_m(t) + \\Phi_{\\text{diss}, m}(t) + \\Phi_{\\text{convOut}, m}(t)$）与任意合法无套利词典估值 $V : M \\to \\alpha_{>0}$ 结合，即得任意连续时刻 $t \\ge 0$ 的全局李雅普诺夫不等式：\n\n$$\\sum_{m \\in M} V(m)\\,\\Big(\\Phi_{\\text{abs}, m}(t) + H_m(t) + \\Phi_{\\text{diss}, m}(t)\\Big) \\;\\le\\; \\sum_{m \\in M} V(m)\\,\\Phi_{\\text{in}, m}(t)$$\n\n任何网络拓扑、测度转换环或世界边界交互在任意连续时刻均不可能凭空创造净估值测度。")),
  ("OGMR.channelStep_scale_homogeneous", (
      "单位缩放下的正一次齐次性",
      "边界算子对任意正单位缩放 $m \\mapsto \\lambda m$（$\\lambda > 0$）满足严格的正一次齐次性：将 $(Q, c, B)$ 同乘 $\\lambda$，全部测度输出分量（$\\Delta q, q_{\\text{after}}, \\mu_{\\text{flow}}, \\text{budget}, r_{\\text{slice}}, \\mu_{\\text{match}, k}, \\mu_{\\text{rest}}, q_{\\text{next}}$）均严格按 $\\lambda$ 线性缩放。")),

  -- §5 Continuous-to-Discrete Exactness & Convergence Bridge
  ("OGMR.Theory.bridge_skorokhod_refill_then_slice_exact", (
      "Skorokhod 精确采样与先注水后切片半群定理",
      "对任意初始缓冲 $Q_0 \\ge 0$、常定流入速率 $I \\ge 0$、有限容量 $b \\ge 0$ 与时间步长 $\\Delta\\tau_1, \\Delta\\tau_2 \\ge 0$：\n\n1. 单步离散**先注水后切片（Refill-Then-Slice）**（$\\Delta q = \\min(Q_0 + I\\Delta\\tau, b\\Delta\\tau)$）与**唯一连续 Skorokhod 解** $(\\Phi^*(\\Delta\\tau), Q^*(\\Delta\\tau))$ **完全恒等（零离散误差）**；\n2. 任意时间细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 所得累计流出（$\\Delta q_1 + \\Delta q_2 = \\Delta q_T$）与最终缓冲（$q_2 = q_T$）与整步执行严格相等。")),
  ("OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound", (
      "非恒定连续流入的单步定量夹逼界",
      "当连续流入轨迹 $A_{\\text{in}}(t)$ 在 $[0, \\Delta\\tau]$ 上非恒定、但满足速率包络 $I_{\\min} \\cdot t \\le A_{\\text{in}}(t) \\le I_{\\max} \\cdot t$（$0 \\le I_{\\min} \\le I_{\\max}$）时，真实连续 Skorokhod 流出 $\\Phi(\\Delta\\tau)$ 与单步离散先注水后切片近似 $\\Phi_{\\text{disc}}(\\Delta\\tau) = \\min(Q_0 + A_{\\text{in}}(\\Delta\\tau), b\\Delta\\tau)$ 严格满足精确单步双向夹逼界：\n\n$$0 \\;\\le\\; \\Phi_{\\text{disc}}(\\Delta\\tau) - \\Phi(\\Delta\\tau) \\;\\le\\; (I_{\\max} - I_{\\min}) \\cdot \\Delta\\tau$$\n\n特别地，当 $[0, \\Delta\\tau]$ 上流入速率展宽 $I_{\\max} - I_{\\min} \\to 0$ 时，单步离散误差快于 $\\Delta\\tau$ 趋零（当 $I_{\\min} = I_{\\max}$ 时退化为精确零误差）。")),
  ("OGMR.Theory.bridge_lif_exact_semigroup", (
      "离散 LIF 精确半群采样",
      "以精确指数衰减因子 $\\alpha(\\Delta\\tau) = \\text{decay}(\\gamma\\Delta\\tau)$ 驱动离散 LIF 更新（`lifNext`、`lifLeak`）时，离散轨迹在任意步长细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 下与连续 LIF 解完全恒等。")),
  ("OGMR.Theory.bridge_pade03_fourth_order_and_l_stable", (
      "Padé [0/3] 四阶精度、LIF 状态误差界与 L-稳定性",
      "对任意线性有序域及 `ExpSemigroup α` 上的全部无量纲刚度 $x = \\gamma\\Delta\\tau \\ge 0$，精确有理数 Padé `[0/3]` 衰减核 $\\alpha_{\\text{Padé}}(x) = \\frac{1}{1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}}$ 严格满足：\n\n1. **全局四阶局部衰减误差界**：\n   $$0 \\;\\le\\; \\alpha_{\\text{Padé}}(x) - \\text{decay}(x) \\;\\le\\; \\frac{x^4}{24}$$\n2. **完整 LIF 状态四阶收敛界**：对任意 $\\gamma > 0$、$\\Delta\\tau \\ge 0$、$I$、$A_0$ 及稳态偏离界 $|A_0 - I/\\gamma| \\le d$（$d \\ge 0$），\n   $$\\left|\\text{lifNext}\\!\\left(\\gamma, I, A_0, \\alpha_{\\text{Padé}}(\\gamma\\Delta\\tau)\\right) - A_{\\text{LIF}}(\\Delta\\tau)\\right| \\;\\le\\; \\frac{(\\gamma\\Delta\\tau)^4}{24}\\,d$$\n3. **严格 L-稳定与零振荡**（对一切 $x > 0$）：\n   $$0 < \\alpha_{\\text{Padé}}(x) < \\frac{1}{1 + x} < 1$$\n   且 $\\beta_{\\text{Padé}}(x) = \\frac{1 - \\alpha_{\\text{Padé}}(x)}{x} \\in (0, 1]$。")),
  ("OGMR.Theory.bridge_collision_close_discretization_bound", (
      "碰撞关闭步的 $O(\\Delta\\tau)$ 离散超额界",
      "当有限容量边界在飞行途中因外部碰撞事件关闭（`closing = true`，$g = 1$）时，释放至碰撞分配池 $P = r_{\\text{slice}} + q_{\\text{after}}$ 超出离散切片余量 $q_{\\text{after}}$ 的附加量严格满足：\n\n$$0 \\;\\le\\; P - q_{\\text{after}} \\;\\le\\; (1 - W_{\\text{flow}}) \\cdot b \\cdot \\Delta\\tau$$\n\n将关闭步内切片周期带来的额外释放量严格限制在 $O(\\Delta\\tau)$ 范围内。")),

  -- ==========================================================================
  -- TIER 1: spec/runtime.zh-CN.md (Operational Runtime & World-Adapter Guide)
  -- ==========================================================================
  -- §2 Core IR Lowering & Structural Compilation
  ("OGMR.CoreNode", (
      "三变体 Core IR 与确定性降阶",
      "编译阶段将每张通过静态校验的表面 `FlowGraph` 确定性降阶为仅含三种正交变体的核心中间表示 `CoreGraph`，在执行前彻底消除表面语法糖：\n\n1. **`.router (measure)`**：无状态零阈值内部路由器（$\\Theta = 0$，无概念）；\n2. **`.lif (measure, threshold, leak)`**：有状态漏积分发放（LIF）标量累积器（$\\Theta > 0, \\gamma \\ge 0$）；\n3. **`.worldOut (measure, conceptId, params, topoB)`**：零阈值世界动作输出节点，携带已钳制参数与核心推导的拓扑瓶颈带宽。\n\n任何同时配置阈值累积（$\\Theta > 0$）与世界概念（`conceptId = some c`）的表面节点，均会被确定性展开为两个相连的 Core IR 节点：`.lif →(weight = 1, B = +∞) .worldOut`。")),
  ("OGMR.lowerGraph_wellTyped", (
      "静态校验与良类型降阶完备性",
      "静态图校验保证在创建任何运行时实例前，降阶得到的 `CoreGraph` 满足以下全部结构与类型不变式：\n\n1. 每条内部边具有严格正带宽 $B \\in (0, +\\infty]$、非负权重，且两端点测度之间存在词典全源可达的转换路由；\n2. 每个节点的出边权重和满足次马尔可夫约束（$\\le 1$；世界动作节点按 `FLOW` / `MATCH` / `REST` 三个出口分别 $\\le 1$）；\n3. 每个世界动作节点与所引用概念的绑定测度一致，且参数数量严格匹配并已钳制在概念的 `[lo, hi]` 区间内；\n4. 每张可执行图至少包含一个自动 `IN` 入口，且所有内部边具有严格唯一的 `edgeId`。")),
  ("OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant", (
      "自动入口推导与图同构等变开启序",
      "编译可执行图时，每个无概念且总内部入度为 $0$ 的节点自动成为一个 `IN` 输入边界信道。核心仅依据图拓扑、测度、概念、权重与带宽为各自动 `IN` 节点计算规范拓扑签名并排序（签名完全相同的入口保持稳定插入顺序）。对任意自动 `IN` 入口拓扑签名**互异**（`((autoInNodes g1).map (topoSig clex g1 nV)).Nodup`）的图同构 $\\pi : G_1 \\cong G_2$：\n\n1. `canonicalAutoInNodes` 严格 $\\pi$-等变（`canonicalAutoInNodes clex g2 = (canonicalAutoInNodes clex g1).map π`）；\n2. 降阶后的 `(lowerGraph clex g).inEntries` 携带**完全相同**的入口测度序列；\n3. 对任意由 `createRunCore` 创建的新建活跃 Run（`inEntriesOpened = false`），Stage 0（`vrEnsureInEntriesOpened`）严格按 `inEntries` 顺序开启 `inChannels`，使 `g1` 与 `g2` 首拍开启的测度序列完全恒等。")),
  ("OGMR.topoInBandwidth", (
      "传递式单位一致拓扑瓶颈带宽",
      "核心跨无状态路由器推导只读、传递式且单位一致的拓扑瓶颈带宽 `topologyBandwidth` $\\in (0, +\\infty]$，并在 `openChannel` 回调中作为参考提示提供给适配器（适配器拥有最终裁量权，可返回任意有效带宽 $B_{\\text{eff}} \\in [0, +\\infty]$）：\n\n- **自动 `IN` 入口节点**：对所有活跃出边计算 $B_e / w_e$ 的最小值（递归穿透无状态路由器，并按规范 APSP 转换率 $R^*$ 跨测度换算）；\n- **外部动作 `OUT` 节点**：取传递供给上限与传递 `FLOW` 排泄上限之最小值，其中供给上限将各入边带宽通过 $R^*(m_u \\to m_v)$ 换算为本节点测度单位后求和（无上游限流时为 $+\\infty$）。")),
  ("OGMR.MetaTheorems.stateless_router_splice_topoB_invariant", (
      "结构等价重构下的拓扑带宽不变性",
      "核心推导的拓扑瓶颈带宽满足以下局部容量恒等式与结构降阶不变性：\n\n1. **任意图过滤局部路由器容量恒等式**：在任意 `CoreGraph` 边列表上，对任意非入口无状态 `.router` 节点 $r$，若其过滤后的正权重入边与出边分别为单元素 `[e1]`（$u \\to r$，$w = 1$）与 `[e2]`（$r \\to v$，$w = 1$）且三节点同测度，则在同一边列表上计入一跳递归步数后，`bwMin e1.bandwidth (coreDrainCap ... (k + 1) r)` 等于 `bwMin (bwMin e1.bandwidth e2.bandwidth) downV`，且 `bwMin e2.bandwidth (coreSupplyCap ... (k + 1) r)` 等于 `bwMin (bwMin e1.bandwidth e2.bandwidth) (coreSupplyCap ... k u)`；\n2. **任意图阈值+概念语法糖降阶**：在任意规模 `FlowGraph` 中，降阶合并表面节点 `Node(Θ > 0, γ, concept c)` 恒将其展开为 `vLif` 处的 `.lif` 与 `vOut` 处的 `.worldOut`，且 `cg.edges` 中指向 `vOut` 的过滤入边列表精确等于单元素 `[{ edgeId := eid, fromNode := vLif, toNode := vOut, exit := none, weight := 1, bandwidth := .infinite }]`；\n3. **规范参数化图族端到端 `topoInBandwidth` / `topoOutBandwidth` 不变性**：三节点路由器串联管道（`routerSplicedGraph` 与带宽为 $\\min(b_1, b_2)$ 的 `directBridgeGraph`）及合并语法糖图（`m1eSugarGraph` 与显式展开图 `m1eExplicitGraph`）均产出完全相等的入口与出口拓扑瓶颈带宽。")),
  ("OGMR.MetaTheorems.parallel_edge_superposition_equiv", (
      "任意出边列表中的平行边线性叠加等价性",
      "在**任意**出边列表 `pre ++ [e1, e2] ++ suf` 中，将两条非负平行边 `e1, e2`（权重 $w_1, w_2 \\ge 0$）合并为权重 $w_1 + w_2$ 的单条边 `eMerged` 后，无论总权重处于次马尔可夫区（$\\sum w \\le 1$）还是归一化区（$\\sum w > 1$），总分配量、精确余量、`FLOW` 分配总量、前后全部兄弟边（`pre` 与 `suf`）各自的分配量均完全不变，且 `eMerged` 所得份额严格等于两平行边份额之和（`d1 + d2`）。")),

  -- §3 Operational Channel Roles & World-Adapter Collaboration
  ("OGMR.StreamKey", (
      "连续流代数标识与单信道持久复用",
      "每条连续测度流均携带代数流标识 `StreamKey`，精确区分其因果来源：开放入口信道（`inCh`）、内部有限带宽管道（`intEdge`）、外部输出 `FLOW` 流（`outFlow`）、离散 LIF 脉冲（`lifPulse`）以及同拍多命中槽位（`matchSlot`）。\n\n共享同一 `(nodeId, measureId, streamKey)` 的连续令牌在多拍间自动续充同一活跃 `OUT` 信道，杜绝反复开关抖动（即使上游 `IntBuf` 在某拍排空并于后续脉冲重新注入）；同拍内触发的多个不同 `MATCH` 目标则通过 `matchSlot` 自动隔离为互不干扰的下游信道。")),
  ("OGMR.Adapter", (
      "世界—适配器边界与图正交性",
      "概念适配器将纯粹的 OGMR 核心耦合至任意目标世界 $W$ 与上下文空间 `Locus`（$x$）。核心绝不向适配器暴露图拓扑、模式实例 ID 或节点 ID；一切世界行为仅由 `(direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)` 决定。\n\n- **不可逆转移**：永久性世界效应（如能量消耗、伤害、冲量）在 `stepChannel` 中按吸收测度成比例生效；\n- **成对可逆调制**：持续性状态效应（如护盾、增益、力场）在 `openChannel` / `stepChannel` 中施加，并在必然送达的 `closeChannel` 回调中干净撤销（无论原因为 `DEPLETED`、`BY_WORLD` 还是 `CANCELLED`）；\n- **不可拒绝终端耗散**：`conceptId = none`（`OUT(NONE)`）的信道代表返还环境的未处理测度（放热、余波、溢出、退款）；适配器可依 `locus` 观测并具象化其效应，但不可拒绝或截留交付。")),
  ("OGMR.SymmetricMergeLoci", (
      "凸上下文空间（Locus）与重心合并律",
      "当多条测度流汇聚至同一共享标量池（带阈值 `.lif` 累积器、有限带宽内部管道或活跃连续 `OUT` 信道）时，核心携原始正标量测度权重 $\\{(x_i, w_i)\\}_{i=1}^N$ 调用适配器的 $N$ 元重心算子 `mergeLoci`。\n\n良态适配器应满足两条凸空间公理：\n1. **置换对称性（`SymmetricMergeLoci`）**：合并结果与输入分支的排列顺序无关；\n2. **正一次齐次性（`ScaleInvariantMergeLoci`）**：所有权重同乘任意 $\\lambda > 0$ 时合并后的 `Locus` 保持不变。\n\n当未提供自定义 `mergeLoci` 回调时，核心采用权重最大分支作为规范回退（`maxWeightLocus`，同权按确定顺序打破平局），该回退自身已证明严格满足正缩放不变性。")),
  ("OGMR.DimensionallySoundUnbound", (
      "未绑定测度概念的量纲一致性契约",
      "未绑定特定测度的概念（`measure = none`）可挂载在携带任意用户自定义测度及单位的图节点上。为在单位缩放（$m \\mapsto \\lambda m$，$\\lambda > 0$）下维持物理一致性，实现未绑定概念的适配器**必须**将其视为**无量纲 / 正一次齐次算子**：\n\n- `openChannel` 返回的有效带宽只能为 $0$、$+\\infty$，或与 `topologyBandwidth` 成线性比例（随 $\\lambda$ 线性缩放）；\n- `stepChannel` 返回的消耗只能为 $0$，或与 `budget` 成比例（随 $\\lambda$ 线性缩放）；\n- `matchList` 增益及位置/关闭决策在 $\\lambda$ 缩放下保持不变。")),
  ("OGMR.theorem_coupled_continuous_system_invariance", (
      "耦合连续世界半群不变性",
      "当任意连续目标世界 $W$ 按二元半群流 $\\text{step}_W(\\Delta\\tau_1 + \\Delta\\tau_2, c_1 + c_2, w) = \\text{step}_W(\\Delta\\tau_2, c_2, \\text{step}_W(\\Delta\\tau_1, c_1, w))$ 演化，并与带有稳态消耗比例 $c_{\\text{ratio}} \\in [0, 1]$ 及任意归一化命中增益的开放密封缓冲信道耦合时，任意步长切分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 均满足：\n\n1. 最终世界状态完全一致（$w_2 = w_T$），最终信道缓冲完全一致（$q_2 = q_T$）；\n2. 累计 `FLOW`、已消耗量、逐目标 `MATCH` 向量与 `REST` 完全一致；\n3. 每个子步均严格遵守带宽上限（$\\le b \\cdot \\Delta\\tau_i$）与开放系统精确守恒。")),
  ("OGMR.MetaTheorems.contract_joint_satisfiability_witnesses", (
      "核心与世界契约联合可满足性见证",
      "通过构造性实例证明全部静态词典与图规则（`validateLexicon`、`validateGraph`、`CoreGraphValid`、`CoreGraphWellTyped`）、动态运行不变式（`RunInv`、`ChannelIdInv`）以及概念世界—适配器契约（`SymmetricMergeLoci`、`ScaleInvariantMergeLoci`、`DimensionallySoundUnbound`）可同时满足，从根本上排除条件空真或相互矛盾的规范条款。")),

  -- §4 Deterministic Four-Stage Tick Pipeline & Lifecycle
  ("OGMR.MeasureLedger", (
      "衍生持仓开放系统守恒账本",
      "运行时为已编译词典中的每种测度 $m$ 维护五个累计非负的边界与转换列（`inflow`、`convIn`、`convOut`、`absorbed`、`unhandled`）。瞬时持仓 `held` **绝不**作为独立可变计数器重复存储，而是直接由节点累积器、内部有限带宽缓冲、开放外部输出缓冲及在途令牌中的物理存量实时求和导出：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{held}(m) + \\text{unhandled}(m) + \\text{convOut}(m)$$\n\n该守恒等式在每一次原子状态迁移（流入、单跳转换、漏出、路由、世界结算与终止）后均严格保持。")),
  ("OGMR.RunInv", (
      "四阶段确定性步进流水线与归纳不变式",
      "每次步进将活跃 Run 确定性地推进四个阶段：\n\n- **Stage 0（开启、重置与唤醒）**：首拍按规范拓扑序开启全部自动 `IN` 信道；重置本拍标志位；以 $\\Delta\\tau = 0, \\text{budget} = 0$ 结算所有被唤醒的 `IN`/`OUT` 信道并解算直接级联；\n- **Stage 1（流入与同步级联）**：步进全部开放 `IN` 信道（强制 $0 \\le \\text{supplied} \\le B_{\\text{eff}} \\cdot \\Delta\\tau$），在 `FIXED` 模式下执行次阈值 LIF 衰减，并推进零延迟转换、路由与阈值发放；\n- **Stage 2（凝聚 DAG 因果波与持久耗散刷出）**：按凝聚 DAG 因果秩顺序推进就绪 `IntBuf` 与开放 `OUT` 信道（每项每拍至多一次），在 `EXACT_SUBSTEP` 模式下补齐节点剩余衰减，并统一刷出合并后的持久 `OUT(NONE)` 耗散信道；\n- **Stage 3（排空关闭与终止判定）**：关闭已自然排空的边界信道；若无开放信道、缓冲存量、就绪 LIF 节点或持续衰减累积器，则将不可达的非漏出死态存量刷入 `OUT(NONE)` 并转入 `FINISHED`。\n\n每一个原语与阶段均归纳保持统一强不变式 `RunInv`：开放系统账本守恒（以物理 `held` 导出）、全量非负性、`ClosedOutZeroQ` 以及 1-based 单调无碰撞信道槽位不变式（`ChannelIdInv`）。")),
  ("OGMR.engine_runStepsCore_global_lyapunov_bound", (
      "端到端可执行引擎全局热力学李雅普诺夫界",
      "对**任意**已编译词典 `clex`、**任意**降阶 Core IR 图 `cg`、**任意**目标世界 $W$、**任意**（哪怕对抗性）适配器 `adp`、**任意**运行配置 `cfg` 以及**任意**有限多拍调度序列（进而对任意前缀同样成立），词典的严格正 Bellman-Ford 估值 $V : M \\to \\mathbb{Q}_{>0}$ 在执行结果状态上针对实时导出的物理持仓 `held` 强制满足全局热力学李雅普诺夫不等式：\n\n$$\\sum_{m \\in M} V(m)\\,\\Big(\\text{absorbed}(m) + \\text{held}(m) + \\text{unhandled}(m)\\Big) \\;\\le\\; \\sum_{m \\in M} V(m)\\,\\text{inflow}(m)$$\n\n直接将 Tier 0 的 `OGMR.Theory.continuous_global_lyapunov_bound` 完整实例化至可执行运行时引擎。")),
  ("OGMR.MetaTheorems.two_stage_skorokhod_semigroup", (
      "多级串联管道半群不变性",
      "两条有限带宽 Skorokhod 管道 $Q_1(b_1) \\to Q_2(b_2)$ 在常定流入 $I$ 下级联时，在任意步长细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 下满足严格的二级半群不变性：两子步后的累计下游输出以及两级最终缓冲状态与整步 $\\Delta\\tau_1 + \\Delta\\tau_2$ 执行完全相等。")),
  ("OGMR.MetaTheorems.stage2_causal_rank_strict_order", (
      "凝聚 DAG 因果波推进序与全局最小键调度",
      "在 Stage 2 中，就绪的内部有限带宽缓冲（`IntBuf`）与开放输出信道（`OutCh`）严格按**凝聚 DAG 因果秩**推进：\n\n1. **跨强连通分量严格增序**：跨越任意 `CoreGraph` 的任意正权重跨强连通分量边 $(u \\to v)$（`coreReach cg v u = false`），`coreTopoRank` 严格递增（$r(u) < r(v)$），故\n   $$\\text{rank}(\\text{OutCh}(u)) = 2\\,r(u) \\;<\\; \\text{rank}(\\text{IntBuf}(u \\to v)) = 2\\,r(u) + 1 \\;<\\; \\text{rank}(\\text{OutCh}(v)) = 2\\,r(v)$$\n   且从 $v$ 出发的任意下游边严格排在 $\\text{IntBuf}(u \\to v)$ 之后；\n2. **可执行调度器全局最小键选择**：每当 `pickNextStage2Item` 返回 `some chosen` 时，`chosen` 必属于 `stage2Candidates` 且不存在任何拥有更小 `(rank, priority)` 键的就绪候选，确保就绪上游项严格先于就绪下游项被调度。")),
  ("OGMR.bisectLifCrossing_bounds_and_zero_leak_exact", (
      "步内 LIF 跨阈精度与二分夹逼契约",
      "`StepMode.exactSubstep` 下的步内跨阈求解器 `bisectLifCrossing` 满足三条精确契约：\n\n1. **全局区间安全**：对**任意**输入参数，所求跨阈时刻恒满足 $0 \\le \\tau_0 \\le \\max(0, \\Delta\\tau)$；\n2. **零漏率（$\\gamma \\le 0$）精确有理数求解**：只要 $\\Delta\\tau > 0$、$\\text{amt} > 0$、$\\gamma \\le 0$ 且 $a_0 \\le \\Theta \\le a_0 + \\text{amt}$，$\\tau_0$ 精确满足线性跨阈方程 $a_0 + \\text{amt} \\cdot (\\tau_0 / \\Delta\\tau) = \\Theta$；\n3. **漏出节点（$\\gamma > 0$）32 步有理数求值器端点夹逼**：对**任意** `DecayModel` 求值器（`bisectLifEval`），只要 $\\Delta\\tau > 0$、$\\text{amt} > 0$、$\\gamma > 0$ 且 $\\text{evalAt}(0) < \\Theta \\le \\text{evalAt}(\\Delta\\tau)$，$\\tau_0$ 必为有效求值器端点夹逼区间 $[\\text{lo}, \\tau_0] \\subseteq [0, \\Delta\\tau]$ 的上端点，区间宽度精确等于 $\\tau_0 - \\text{lo} = \\Delta\\tau / 2^{32}$，且满足 $\\text{evalAt}(\\text{lo}) < \\Theta \\le \\text{evalAt}(\\tau_0)$（刻画所配置离散 `DecayModel` 的端点夹逼，而非连续首次跨阈或解析 $e^{-\\gamma t}$ 精确性）。")),
  ("OGMR.engine_stepRunCore_finished_exact_conservation", (
      "正常终止、死态刷出与零持仓精确闭合",
      "只要活跃 Run 自然转入终止态（`status = .finished`），**所有**边界信道（`IN`、`OUT(concept)` 与 `OUT(NONE)`）均已关闭，全部物理缓冲与节点累积器严格归零（`held = 0`），且每种测度 $m$ 的开放系统账本均零残差闭合：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{unhandled}(m) + \\text{convOut}(m)$$")),
  ("OGMR.engine_cancelRun_all_closed", (
      "立即取消与可逆调制干净回滚",
      "显式取消活跃 Run 会立即转入 `CANCELLED`，并携各信道当前实时 `locus` 向**每一个**尚未关闭的 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道派发 `closeChannel(CANCELLED)`。取消过程执行零次 `stepChannel` 回调、触发零次下游级联，确保成对可逆世界调制安全回滚，同时保持冻结存量的精确守恒。")),
  ("OGMR.engine_immediateClose_and_zeroBwIn_sound", (
      "开启即关闭与零带宽入口即时收口",
      "两条即时关闭边界规则消除多余回调并根除僵尸运行态：\n\n1. **`OUT(concept)` 开启即关闭**：若适配器在 `openChannel` 期间主动关闭新建 `OUT(concept)` 信道，核心将该信道标记为关闭（`closed = true`、`q = 0`、`steppedThisTick = true`、`streamKey = none`），保持 `(ledger m).absorbed` 不变，并严格跳过 Stage 2 `stepChannel`（`pickNextStage2Item ≠ some (.outCh cid)` 且 `vrSettleOutChAt` 为严格空操作）；\n2. **零带宽 `IN` 入口即时收口**：任意自动 `IN` 入口若收到有效带宽 $B_{\\text{eff}} = 0$（含负值钳制），均立即关闭（`closed = true`）；若全部自动 `IN` 入口的 $B_{\\text{eff}} = 0$，首拍 `stepRunCore` 即干净转入 `FINISHED`，满足 `AllBoundaryClosed` 且账本零变动。")),
  ("OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick", (
      "不可拒绝终端耗散汇与单拍单步合并",
      "连续未处理耗散（如 LIF 衰减漏出、连续转换损耗或未连边连续 `MATCH`/`REST` 溢出）按流来源共享持久终端 `OUT(NONE)` 信道。在 Stage 2 末，`vrFlushPersistentUnhandled` 对每个不同的开放且待刷出量为正的持久耗散信道**每拍至多触发一次 `stepChannel`**（`(flushedUnhandledChannels vr.run).Nodup`）。在非负不变式 `UnhandledNonneg vr.run` 成立的前提下（该不变式在 `createRunCore` 初始成立并由 `stepRunCore` 跨拍归纳保持），`vrFlushPersistentUnhandled` 保持 `UnhandledNonneg` 并在忽略适配器 `stepChannel` 返回值的情况下将每个开放持久信道的待刷出量精确清零（`u.pendingAmt = 0`）。")),
  ("OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant", (
      "全引擎单位缩放齐次性与尺度不变微尘终止",
      "在任意统一正有理数单位缩放因子 $\\lambda > 0$（$m \\mapsto \\lambda m$）下，核心的相对微尘阈值、分配/边界算子（`allocateEdges`、`allocateFlow`、`channelStep`）、规范缩放适配器桥（`scaleAdapter_pair`）以及可执行运行时算子（`cancelRunCore`、`stepRunCore` 与多拍 `runStepsCore`）均严格满足正一次齐次性：\n\n1. **尺度不变相对微尘终止**：无量纲 `quantumEpsilon` 阈值（零延迟环 $\\text{amount} < \\varepsilon \\cdot \\text{refScale}$ 与次阈值 LIF 尾迹 $\\text{rem} < \\varepsilon \\cdot \\Theta_v$）在两侧同乘 $\\lambda > 0$ 下严格不变；\n2. **核心分配与边界算子一次齐次**：`allocateEdges`、`allocateFlow` 与 `channelStep` 均按 $\\lambda$ 线性缩放；\n3. **通用单位缩放适配器桥**：任意满足 `ScaleInvariantMergeLoci` 的适配器与其规范缩放副本 `scaleAdapter λ adp` 恒构成合法 `AdapterScalePair`；\n4. **全引擎齐次交换性（`cancelRunCore`、`stepRunCore`、`runStepsCore`）**：对任意已编译词典、`CoreGraph`、`RunConfig`（涵盖 `FIXED` 与 `EXACT_SUBSTEP`）、`AdapterScalePair adp1 adp2 λ`、相等初始世界（`vr2.world = vr1.world`）、$\\lambda$-缩放初始运行态（`vr2.run = scaleRunState λ vr1.run`）以及任意公共步长 $\\Delta\\tau$ 或多拍 `(worldUpdate, wakeList, dTau)` 调度，在 `scaleCoreGraph λ cg` 上执行 `cancelRunCore`、`stepRunCore` 与 `runStepsCore` 产出**完全恒等**的最终世界 `World` 与**完全恒等**的 $\\lambda$-缩放 `RunState`。")),

  -- §5 Reference World Patterns (7 Verified Scenarios)
  ("OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact", (
      "场景 1：多测度转换菱形与限流连续传感",
      "**拓扑与机制**：三测度魔法词典（`mana`、`fire`、`ice`）经由全源最优转换路径 `fire → mana → ice` 驱动世界传感节点，其 `FLOW`、`MATCH`、`REST` 分别连接电击、炽热与冰霜新星动作。\n\n**已验证性质**：\n- $B = +\\infty$ 离散执行与大有限带宽 $B = 10^6$ 的世界结果**完全一致**（`shock = 56`、`heat = 14`、`nova = 3`、`unhandled = (21/2 mana, 3 fire, 1 ice)`，`held = 0`）；\n- 连续流（$B_{\\text{in}} = 10$）跨拍保持单一持久信道，无反复开关抖动；\n- 限流连续流（$B_{\\text{sensor}} = 4 < I = 10$）在 $1\\times 1.0$、$2\\times 0.5$、$4\\times 0.25$ 及穿插 $\\Delta\\tau = 0$ 调度下产出完全恒等的世界状态与 `held = 6`。")),
  ("OGMR.Examples.Ex2.ex2b_piercing_verified", (
      "场景 2：弹道载体、多目标穿透、自环与引爆",
      "**拓扑与机制**：火球弹道载体通过有限带宽推进信道（`propel`）建模，其 `FLOW` 出口维持持续治疗光环，`MATCH` 出口将撞击能量传递至穿透目标，`REST` 出口触发余量自爆或自环续飞。\n\n**已验证性质**：\n- **裸弹道火球**：推进消耗 `9`、持久 `OUT(NONE)` 尾迹火花 `4`、撞墙释放 `87`（$9 + 4 + 87 = 100$，正常 `FINISHED`）；\n- **多目标穿透（显式链与单节点自环）**：维持 `heal = 8`、`propel = 12`，对目标 1 与目标 2 分别造成 `36` 与 `44` 伤害（$8 + 12 + 36 + 44 = 100$）；\n- **最大射程与部分阈值引爆**：飞行期间严格密封余量缓冲，关闭时完整释放剩余能量。")),
  ("OGMR.Examples.Ex3.ex3_all_three_scenarios_verified", (
      "场景 3：零带宽休眠托管（$B_{\\text{eff}} = 0$）与无载荷唤醒",
      "**拓扑与机制**：两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\\Theta = 100$），随后进入有效带宽 $B_{\\text{eff}} = 0$ 的休眠托管动作节点。因 $B_{\\text{eff}} = 0$，等待期间执行**零次** `stepChannel` 轮询，仅通过无载荷 `Wake` 信号唤醒。\n\n**已验证性质**：\n- 两路出资经单次 `mergeLoci` 合并位置权重（`mergeCalls = 1`、休眠期 `escrowStepCalls = 0`）；\n- **成交结算**：唤醒并匹配后将全部 `100` 支付给收款方 C（`FINISHED`）；\n- **取消退还**：唤醒并关闭后按 `(60, 40)` 原路退还出资方 A 与 B；\n- **筹款不足失败**：入口关闭后未达阈值的死态余额 `60` 自动刷回出资方 A。")),
  ("OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified", (
      "场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）",
      "**拓扑与机制**：极简二节点图（`N_Charge` 具 $\\Theta = 30, \\gamma = 0.1$，经有限带宽内部管道 $B = 10$ 连至 `N_Laser`）演示自动边界推导、传递式 `topologyBandwidth`、跨空管续流与步内跨阈。\n\n**已验证性质**：\n- 核心为入口 `IN` 与 `N_Laser` 均推导出 `topologyBandwidth = 10`，而适配器自主裁定 $B_{\\text{in}} = 15$；\n- 第 4 拍施法者被沉默关闭 `IN` 后，Run 仍保持 `ACTIVE` 直至内部管道排空全部 `30` 单位能量（`laserOpens = 1`，跨拍空管续注零抖动）；\n- `EXACT_SUBSTEP` 模式下，步内跨阈时刻 $\\tau_0 \\in (0, 1)$ 将精确余时 `remDt = 1 - τ₀` 向下游传播（$0 < \\text{emitted} < 10$），与 `FIXED` 模式（`emitted = 10`）形成精确对比并保持严格账本守恒。")),
  ("OGMR.Examples.Ex5.ex5_echo_feedback_verified", (
      "场景 5：压缩反馈回声环与死态刷出",
      "**拓扑与机制**：自动入口路由器 `N_In` 向压缩反馈分流节点 `N_A` 注入初始 `100` 魔力脉冲；`N_A` 将一半测度（$w = 1/2, B = +\\infty$）送往脉冲动作节点 `N_Pulse`（`concept = pulse`），另一半（$w = 1/2, B = 20$）经有限带宽内部管道送入零漏率 LIF 累积器 `N_B`（$\\Theta = 10, \\gamma = 0$），再由 `N_B`（$w = 1, B = +\\infty$）回馈至 `N_A`，激发逐级衰减的回声序列。\n\n**已验证性质**：\n- 确定性输出脉冲序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；\n- 末次发放后剩余的次阈值存量（`5` 单位，低于 $\\Theta = 10$）既无法再触发又无活跃上游源，Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）并干净终止（`FINISHED`）。")),
  ("OGMR.Examples.Ex6.ex6_reversible_modulation_verified", (
      "场景 6：可逆维持护盾、破碎反噬与取消回滚",
      "**拓扑与机制**：可逆魔法护盾（`shield`）从 `50` 魔力缓冲中以 `10/s` 速率持续支付维持费，其 `REST` 出口连接反噬冲击节点。\n\n**已验证性质**：\n- **自然耗尽**：支付全部 `50` 维持费，以 `DEPLETED` 关闭并撤销护盾状态，触发 `0` 反噬伤害；\n- **经 `Wake` 外部击碎**：在 $t = 2$ 唤醒关闭（无论 $\\Delta\\tau = 0$ 还是 $\\Delta\\tau = 1$）均支付 `20` 维持费，以 `BY_WORLD` 关闭撤销护盾，并将密封余量 `30` 导向 `bossRecoilDmg = 30`；\n- **显式 `Cancel`**：立即以 `CANCELLED` 关闭撤销护盾，且不触发任何反噬（零 `stepChannel`、零级联）。")),
  ("OGMR.Examples.Ex7.ex7_coincidence_summon_verified", (
      "场景 7：双源符合门、防刷漏出与时间窗激活",
      "**拓扑与机制**：两条独立测度来源（`spirit` 与 `lifespan`）转换汇聚至共享漏积分符合门（$\\Theta = 90, \\gamma = 0.5$）并驱动召唤节点。\n\n**已验证性质**：\n- **单源防刷**：仅反复灌注 `spirit` 时，其稳态极限 $I / \\gamma$ 严格低于 $\\Theta$，永不误触发（`summonCount = 0`）；\n- **双源符合时间窗**：两路在时间窗内错峰到达（$\\Delta t = 0.5\\text{ s}$）可跨阈触发召唤（`energy = 90`，合并溯源 `[\"spirit\", \"lifespan\"]`），而间隔过宽（$\\Delta t = 5\\text{ s}$）则衰减至阈值以下（`summonCount = 0`）。")),

  -- ==========================================================================
  -- TIER 2: spec/interface.zh-CN.md (Language-Agnostic Abstract Interface)
  -- ==========================================================================
  -- §2 Object Model & Multi-Run Concurrency
  ("OGMR.ChannelHandle", (
      "一等内存池归属信道句柄",
      "边界信道的一等不透明身份（`none` / `NULL` 表示空句柄，无独立引用计数）。每个边界信道分配在所属 `Run` 的内存池中，在所属 `Run` 被释放之前始终保持有效；`GetRun` 以 $O(1)$ 解析所属 `Run`，且不同并发 `Run` 分配的信道句柄永不冲突。")),
  ("OGMR.ApiContract.MultiRunContext", (
      "多 Run 上下文与并发隔离",
      "单个 `Context` 可同时承载任意多个共享同一可变宿主世界 $W$ 的并发 `Run` 实例。每个 `Run` 拥有独立执行状态、单调无碰撞的专属信道内存池及各自的 `RunInv`。针对某一 `Run` 的步进或唤醒操作绝不会读写或干扰任何其他并发 `Run` 的内部状态。")),
  ("OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks", (
      "零回调 Run 创建与销毁",
      "`Run.Create` 与 `Run.Release` **绝不**调用任何适配器回调（包括 `openChannel`、`stepChannel`、`closeChannel`、`mergeLoci` 或 `onDiagnostic`），亦不解引用适配器上下文指针。自动 `IN` 信道于首次 `Run.Step` 时按规范拓扑序开启；若需在销毁前向开放信道派发 `CANCELLED` 关闭通知，调用方应在释放前显式调用 `Run.Cancel`。该契约彻底消除构造/析构顺序相关的重入与悬垂引用风险。")),
  ("OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv", (
      "跨 Run 严格状态隔离与终态守卫",
      "在异构多 `Run` 上下文中对任一活跃 `Run` 执行 `Step`、`Cancel` 或 `Wake` 时，上下文级不变式（`ContextInv`）与每个 `Run` 自身的 `RunInv` 均严格保持，所有其他并发 `Run`（`otherId ≠ targetRunId`）的状态完全不受影响；`Wake` 绝不修改 `world`；`Cancel` 将 `Run.GetState` 立即转入 `CANCELLED`；对已终态（`FINISHED` / `CANCELLED`）的 `Run` 调用 `Step` 或 `Cancel` 无副作用地返回 `INVALID_STATE`。")),

  -- §3 Authoring Abstractions & Extension Lowering Soundness
  ("OGMR.ParamRange", (
      "概念参数区间与编译期钳制",
      "概念参数的值域为闭非空实数区间 $[\\text{lo}, \\text{hi}] \\subseteq [-\\infty, +\\infty]$，允许单侧或双侧无界端点。当图节点传入有限参数值时，构建/编译阶段将每个参数值确定性地钳制至对应概念已校验的 `ParamRange` 内。")),
  ("OGMR.lexiconBuilder_import_and_build_sound", (
      "多源词典构建、菱形导入与编译完备性",
      "跨领域词典作者层通过 `lexiconBuilderImport` 合并同一上下文的独立词典并经 `lexiconBuilderBuild` 编译：\n\n1. **跨上下文隔离**：导入不同 `Context` 的词典明确返回 `INVALID_ARGUMENT`；\n2. **命名空间冲突原子拒绝**：同一命名空间（测度或概念）内若不同上下文 ID 占用相同 UTF-8 名称，导入原子失败并返回 `ALREADY_EXISTS`；\n3. **菱形导入幂等**：重复导入同一源词典为严格恒等操作；\n4. **规范编译完备性**：`lexiconBuilderBuild` 将稀疏上下文 `OgmrMeasureId` 严格升序映射为稠密 `Fin nM`（保持四元第四键规范性），并保证每条边满足 `ValidEdge` 及定理 2 全局无套利估值 `IsValidValuation`；\n5. **声明/导入序置换不变性**：任意排列测度、概念或转换边的声明顺序，均得到完全一致的符号索引与完全恒等的规范 `ConvRoute` 转换路由表（涵盖转换率、保留率、跳数及精确有向边序列）。")),
  ("OGMR.authoring_builder_and_composition_sound", (
      "构建器到拓扑忠实性、模块化组合与置换不变性",
      "可复用模块化子图（`Pattern`，允许零个自动 `IN` 入口）、`PatternBuilder` 与多实例连线组合（`Composition`）无损降阶为统一 Core IR 且零来源 ID 泄露：\n\n1. **构建器到核心完备性**：`patternBuilderBuildPattern` 产出非空合法 `Pattern`（允许 0 个自动 `IN`），`patternBuilderBuildGraph` 产出满足 `CoreGraphValid` 与 `CoreGraphWellTyped` 的可执行 `CoreGraph`；\n2. **自动 `IN` 边界精确充要推导**：对任意多实例连线组合，解析节点 `(instId, nodeId) ↦ v` 成为自动 `IN` 入口**当且仅当**它既是源模式的自动 `IN` 节点且未接收任何跨实例连线；\n3. **一般多实例连线组合运行等价性**：只要多实例连线组合展平为 `manualFg`（`flattenComposition comp = some manualFg`）且通过静态图校验（`validateGraph clex manualFg = true`），即编译出完全恒等的 `CoreGraph`，并在任意世界、适配器、配置及有限多拍调度下产生完全恒等的最终 `(world, run)` 状态（进而对任意前缀同样成立）；\n4. **前两实例交换图同构**：交换组合中的前两个模式实例并经 `swapFirstTwoWires` 重映射跨实例连线后诱导图同构 `FlowGraphIso`（在自动 `IN` 入口拓扑签名互异时，结合 `autoIn_canonical_order_iso_equivariant` 严格保持规范开启顺序）。")),
  ("OGMR.extension_lowering_soundness", (
      "扩展与语法糖 API 降阶完备性契约",
      "任何更高层的作者抽象、领域语法糖或未来的数据交换加载器，只要将其外部表示 `ext` 降阶为通过 `validateGraph` 校验的表面流图 `FlowGraph`，即自动继承全部 Core IR 结构不变式（`CoreGraphValid`、`CoreGraphWellTyped`）与全部运行时守恒及信道不变式（`RunInv`、`ChannelIdInv`），在任意世界、适配器、配置与调度下均零来源 ID 泄露，且无需修改已冻结的核心数学层。")),

  -- §4 Callback Firewall, Non-Reentrancy & Sanitization Contract
  ("OGMR.ApiContract.api_perRun_nonReentrancy_guard", (
      "按 `Run` 调用栈作用域的非重入防护",
      "非重入限制通过按 `Run` 维护的回调调用栈（`activeCallbackRuns`，由 `withCallbackGuard` 管理）动态强制执行：\n\n1. **任意嵌套深度（含 `A → B → A`）**：对当前位于活跃回调栈上的**任意** Run `targetId`（`targetId ∈ ctx.activeCallbackRuns`，无论位于栈顶还是被其他 Run 回调嵌套覆盖），调用 `Step`（对一切 `dTau` 无条件优先于 `dTau < 0`）、`Cancel` 或 `Wake` 均返回 `REENTRANT_CALL` 且不修改任何状态；在回调栈未退出期间，`ctxReleaseRun` 亦受保护作为空操作处理以防自毁；\n2. **跨 Run 独立性**：任意不在回调栈内的其他 Run（`otherId ∉ ctx.activeCallbackRuns`）绝不被 `REENTRANT_CALL` 阻塞，可独立控制；\n3. **调用栈精确恢复**：退出 `withCallbackGuard` 无条件恢复外层 `activeCallbackRuns` 栈。")),
  ("OGMR.engine_status_checks_exact", (
      "运行时状态校验与终态拒绝契约",
      "全部运行时入口在修改状态或触发任何适配器回调前执行严格状态码判别：\n\n- 传入非法步长（$\\Delta\\tau < 0$、非有限浮点）或空/非法句柄，返回 `INVALID_ARGUMENT`；\n- 对已进入 `FINISHED` 或 `CANCELLED` 的终态 `Run` 调用 `Step`、`Cancel` 或 `Wake`，无副作用地返回 `INVALID_STATE`；\n- 在 `ACTIVE` `Run` 上调用 `Wake`，当且仅当目标句柄对应尚未关闭的 `IN` 或 `OUT(concept)` 信道时成功，否则返回 `INVALID_STATE`。")),
  ("OGMR.ApiContract.scoped_callback_firewall_exact", (
      "作用域回调令牌防火墙与信道角色权限矩阵",
      "`OpenScope`、`StepScope` 与 `LocusSink` 令牌状态机无条件强制执行作用域回调权限矩阵的每一个单元格：\n\n1. **已过期 / 作用域外令牌（`active = false`）**：全部六项作用域操作无条件返回 `INVALID_STATE` 且不修改任何状态；\n2. **终端 `OUT(NONE)` 耗散汇**：全部五项信道作用域操作（`OpenScope.SetLocus`、`OpenScope.Close`、`StepScope.SetLocus`、`StepScope.AddMatch`、`StepScope.Close`）无条件返回 `INVALID_STATE`；\n3. **`IN` 供给信道**：在 open/step 帧内允许 `SetLocus` 与 `Close`，并无条件以 `INVALID_STATE` 拒绝 `StepScope.AddMatch`；\n4. **`OUT(concept)` 动作信道**：在 open/step 帧内允许 `SetLocus` 与 `Close`，且当且仅当 `0 ≤ gain` 时允许 `StepScope.AddMatch`（负增益返回 `INVALID_ARGUMENT`）；\n5. **`LocusSink.Write`**：当且仅当在活跃 `mergeLoci` 帧（`active = true`）内调用时成功。")),
  ("OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState", (
      "已关闭信道与终端耗散汇的内存池安全拒绝与错误优先级",
      "**宿主绑定 ABI 义务与 `Channel.Wake` 严格错误优先级**：在具体裸指针语言绑定中，每个 `Channel` 均分配在所属 `Run` 的内存池内，使已关闭信道与终端 `OUT(NONE)` 耗散汇句柄在 `Run.Release` 之前始终保持内存有效（调用方在所属 `Run` 释放后严禁继续解引用已失效句柄）。在形式化句柄模型 `ctxChannelWake` 中，守卫按严格顺序判别：\n\n1. 空哨兵 `none` 或 `ch.slotId = 0` 返回 `INVALID_ARGUMENT`；\n2. 否则，若 `ch.runId ∈ ctx.activeCallbackRuns`，在检查所属 `Run` 或目标信道是否活跃/可唤醒**之前**即优先返回 `REENTRANT_CALL`；\n3. 否则（`ch.slotId ≠ 0` 且 `ch.runId ∉ ctx.activeCallbackRuns`），不存在/已释放的 `Run` ID、非 `ACTIVE` `Run`、已关闭信道或终端 `OUT(NONE)` 耗散汇均安全返回 `INVALID_STATE`。")),
  ("OGMR.engine_unhandled_unrefusable_firewall", (
      "不可拒绝终端耗散汇回调防火墙",
      "终端 `OUT(NONE)` 信道（`conceptId = none`）构成**不可拒绝的耗散防火墙**：核心完全忽略适配器在 `openChannel` 或 `stepChannel` 中返回的任意原始数值，将全部耗散测度计入未处理账本；在接口层面，针对终端 `OUT(NONE)` 信道调用 `OpenScope.SetLocus`、`OpenScope.Close`、`StepScope.SetLocus`、`StepScope.AddMatch`、`StepScope.Close` 或 `Channel.Wake` 均严格返回 `INVALID_STATE`。"))
]

def declZhKeys : List String := declZhEntries.map Prod.fst

def declZh (k : String) : Option (String × String) :=
  (declZhEntries.find? (fun p => p.1 == k)).map Prod.snd

/-! ## 2. Chinese Translations for `AbiSpec` Handles, IDs, Contracts & Firewall Tables -/

def handleCategoryZh : String → Option String
  | "Engine & Immutable Assets" => some "引擎上下文与不可变编译资产"
  | "Authoring Builders"        => some "单持有者可变构建器"
  | "Runtime & Channel"         => some "运行时实例与一等信道句柄"
  | "Scoped Callback Tokens"    => some "回调栈帧作用域令牌"
  | _ => none

def handleDocZh : String → Option String
  | "OgmrContext"            => some "持有内存分配器配置、数值/激活上限守卫及上下文全局测度/概念 ID 分配器。"
  | "OgmrLexicon"            => some "已编译的不可变无套利词典，内置规范四元全源转换路由；支持多线程无锁共享读取。"
  | "OgmrPattern"            => some "已编译的不可变可复用纯子图 $G = (V, E)$（允许 0 个自动 IN 入口）；支持多线程无锁共享读取。"
  | "OgmrGraph"              => some "已编译的不可变可执行 Core IR 图（至少包含 1 个自动 IN 入口）；支持多线程无锁共享读取。"
  | "OgmrLexiconBuilder"     => some "单持有者可变词典构建器，支持原子性多源菱形导入；Build 后保持构建器完整可继续复用。"
  | "OgmrPatternBuilder"     => some "单持有者可变模式构建器，可编译为可复用 OgmrPattern 或直接编译为可执行 OgmrGraph。"
  | "OgmrCompositionBuilder" => some "单持有者可变组合构建器，将多实例模式与跨实例连线无损展平为可执行 OgmrGraph。"
  | "OgmrRun"                => some "单持有者可变运行时实例，满足零回调 Create/Release 与按 Run 非重入约束。"
  | "OgmrChannel"            => some "一等内存池归属边界信道句柄（NULL = 无；零引用计数；所属 Run 释放前始终内存有效）。"
  | "OgmrOpenContext"        => some "仅在单次 openChannel 回调栈帧内有效的非拥有作用域令牌。"
  | "OgmrStepContext"        => some "仅在单次 stepChannel 回调栈帧内有效的非拥有作用域令牌。"
  | "OgmrLocusSink"          => some "仅在单次 mergeLoci 回调栈帧内有效的非拥有输出写入令牌。"
  | _ => none

def valueIdDocZh : String → Option String
  | "OgmrMeasureId"  => some "上下文全局单调递增的测度标识符（0 = OGMR_MEASURE_ID_NONE）。"
  | "OgmrConceptId"  => some "上下文全局单调递增的概念标识符（0 = OGMR_CONCEPT_ID_NONE）。"
  | "OgmrNodeId"     => some "单个 OgmrPattern 内的 1-based 局部节点标识符（0 = OGMR_NODE_ID_NONE）。"
  | "OgmrInstanceId" => some "单个 OgmrComposition 内的 1-based 局部实例标识符（0 = OGMR_INSTANCE_ID_NONE）。"
  | _ => none

def generalContractZh : String → Option (String × String)
  | "outputClearing"  => some ("输出指针入口清零", "凡接收非 NULL 输出句柄或 ID 指针（`out*`）的函数，均在校验任何其他参数之前，于入口处无条件将其清零为 `NULL` 或 `0`（`OGMR_*_ID_NONE`）。")
  | "nullSafeRelease" => some ("空安全释放与任意释放序", "全部 8 个 `ogmr*Release` 函数对 `NULL` 均为空操作。不可变编译资产（`OgmrLexicon`、`OgmrPattern`、`OgmrGraph`）由依赖对象内部保活，可按任意顺序释放。")
  | "locusAlignment"  => some ("Locus 16 字节对齐保证", "核心传入适配器回调的每个非空 `OgmrBytesView.data` 均保证至少按 `alignof(max_align_t)`（64 位平台为 16 字节；`size == 0` 时 `data == NULL`）对齐，C/C++ 适配器可直接安全强转为标准布局结构体而无未对齐访问 UB。")
  | "countBeforePtr"  => some ("计数在前指针在后约定", "所有数组视图统一遵循 `(count, ptr)` 顺序，且要求 `count == 0 || ptr != NULL`。")
  | "concurrency"     => some ("并发与线程安全模型", "不可变编译资产（`OgmrLexicon`、`OgmrPattern`、`OgmrGraph`）支持跨线程无锁并发共享读取。可变构建器、`OgmrContext` ID 分配以及单个 `OgmrRun` 若跨线程共享须由调用方自行加锁同步。")
  | _ => none

def allocatorContractZh : String → Option String
  | "allThreeRequired"  => some "当 `OgmrContextDesc.allocator` 非 `NULL` 时，三个回调（`allocate`、`reallocate`、`deallocate`）**必须**全部非 `NULL`，否则 `ogmrContextCreate` 返回 `OGMR_STATUS_INVALID_ARGUMENT`。"
  | "powerOfTwoAlign"   => some "核心保证 `alignment` 恒为非零 2 的幂次；`size` 不保证是 `alignment` 的整数倍。"
  | "nonZeroAndFailure" => some "核心绝不以 `size == 0` 或 `newSize == 0` 调用 `allocate` / `reallocate`；`reallocate` 必接收非 `NULL` 的 `ptr` 及原 `(oldSize, alignment)`，且失败返回 `NULL` 时必须保持原 `ptr` 内容完好；核心绝不以 `NULL` 调用 `deallocate`。"
  | "userdataLifetime"  => some "`allocator.userdata` 的生命周期必须长于 `OgmrContext` 及由其派生的一切 Lexicon、Pattern、Graph、Builder 与 Run。"
  | _ => none

def scopedMatrixRowZh : String → Option (String × String × String × String)
  | "openSetLocus" => some ("允许", "允许", "`INVALID_STATE`", "`INVALID_STATE`")
  | "openClose"    => some ("允许（以 `BY_WORLD` 关闭）", "允许（跳过 step 直交 `REST`）", "`INVALID_STATE`", "`INVALID_STATE`")
  | "stepSetLocus" => some ("允许", "允许", "`INVALID_STATE`", "`INVALID_STATE`")
  | "stepAddMatch" => some ("`INVALID_STATE`", "允许（有限增益 $\\ge 0$）", "`INVALID_STATE`", "`INVALID_STATE`")
  | "stepClose"    => some ("允许（以 `BY_WORLD` 关闭）", "允许（解封 $q_{\\text{after}}$）", "`INVALID_STATE`", "`INVALID_STATE`")
  | "locusWrite"   => some ("不适用（仅 `mergeLoci`）", "不适用（仅 `mergeLoci`）", "不适用（仅 `mergeLoci`）", "`INVALID_STATE`")
  | _ => none

def firewallRowZh : String → Option (String × String × String)
  | "bwClamped"   => some ("`openChannel` 返回值（`B_eff`）", "`NaN` 或 `< 0.0`", "钳制为 `0.0`（自动 `IN` 立即以 `BY_WORLD` 关闭）")
  | "supClamped"  => some ("`IN` `stepChannel` 返回值（`supplied`）", "`NaN`、`+-INFINITY`、`< 0.0` 或 `> budget`", "非有限或 `< 0.0` 钳为 `0.0`；`> budget` 钳为 `budget`")
  | "consClamped" => some ("`OUT(concept)` `stepChannel` 返回值", "`NaN`、`+-INFINITY`、`< 0.0` 或 `> budget`", "非有限或 `< 0.0` 钳为 `0.0`；`> budget` 钳为 `budget`")
  | "matchClamp"  => some ("单步累计 `AddMatch` 增益", "同拍增益之和 `> 1.0`", "按比例归一化使总和等于 `1.0`，保持两两比值不变")
  | "actLimit"    => some ("同步级联 / 波推进上限", "激活次数达到 `maxActivationsPerStep`", "剩余就绪令牌与 LIF 节点完好保留至下一拍 `ogmrRunStep`")
  | _ => none

/-! ## 3. Chinese Translations for All 7 Enums & Enumerators -/

def enumDocZh : String → Option String
  | "OgmrStatus"           => some "覆盖构建、作用域回调及运行时的统一 C11 状态码。"
  | "OgmrExitKind"         => some "内部信道与组合连线的出边出口类别约束。"
  | "OgmrStepMode"         => some "步内 LIF 跨阈时机处理模式。"
  | "OgmrRunState"         => some "`OgmrRun` 生命周期状态（`0 = FINISHED` 保证零初始化安全）。"
  | "OgmrChannelDirection" => some "边界信道相对于核心流图的方向。"
  | "OgmrCloseReason"      => some "边界信道关闭时在 `closeChannel` 中报告的终止原因。"
  | "OgmrDiagnosticCode"   => some "运行时钳制与激活上限诊断码。"
  | _ => none

def enumItemDocZh : String → Option String
  -- OgmrStatus
  | "OGMR_STATUS_OK"                => some "操作成功。"
  | "OGMR_STATUS_INVALID_ARGUMENT"  => some "空指针、空名称、NaN/非法浮点数、非法区间或参数个数、B <= 0、负/非有限 dTau、跨上下文资产或 0 哨兵 ID。"
  | "OGMR_STATUS_INVALID_STATE"     => some "回调令牌已过期、Run 非 ACTIVE、信道已关闭，或在 IN / 终端 OUT(NONE) 信道上调用了受限操作。"
  | "OGMR_STATUS_VALIDATION_FAILED" => some "词典存在套利环、次马尔可夫权重和 > 1、测度转换不可达、非压缩无穷带宽环，或缺少自动 IN 入口。"
  | "OGMR_STATUS_ALREADY_EXISTS"    => some "同一词典命名空间内测度/概念重名，或导入时不同 ID 发生同名冲突。"
  | "OGMR_STATUS_REENTRANT_CALL"    => some "在某 Run 的适配器回调执行期间对其自身发起了重入运行时调用。"
  | "OGMR_STATUS_NOT_FOUND"         => some "未知非零测度/概念/节点/实例 ID。"
  | "OGMR_STATUS_OUT_OF_MEMORY"     => some "内存分配失败（分配器返回 NULL）。"
  | "OGMR_STATUS_FORCE32"           => some "强制 32 位枚举宽度。"
  -- OgmrExitKind
  | "OGMR_EXIT_KIND_NONE"    => some "无概念内部节点（conceptId == 0）的出边。"
  | "OGMR_EXIT_KIND_FLOW"    => some "世界动作节点（conceptId != 0）的静态预分流 FLOW 出边。"
  | "OGMR_EXIT_KIND_MATCH"   => some "世界动作节点的客观接触/命中耦合 MATCH 出边。"
  | "OGMR_EXIT_KIND_REST"    => some "世界动作节点的余量补集 REST 出边。"
  | "OGMR_EXIT_KIND_FORCE32" => some "强制 32 位枚举宽度。"
  -- OgmrStepMode
  | "OGMR_STEP_MODE_FIXED"         => some "单步先注水后切片模式（连续信道满足严格半群不变性）。"
  | "OGMR_STEP_MODE_EXACT_SUBSTEP" => some "对 gamma <= 0 精确解析求解步内 LIF 跨阈时刻 tau0，对 dTau > 0、amt > 0、gamma > 0 且满足 evalAt(0) < theta <= evalAt(dTau) 在所配置衰减模型上给出 32 步有理数求值器端点夹逼区间（宽度 dTau / 2^32），并向下游传播剩余时长 remDt = dTau - tau0。"
  | "OGMR_STEP_MODE_FORCE32"       => some "强制 32 位枚举宽度。"
  -- OgmrRunState
  | "OGMR_RUN_STATE_FINISHED"  => some "自然排空终止态（对 NULL 句柄亦返回此值）。"
  | "OGMR_RUN_STATE_ACTIVE"    => some "活跃运行态，接受 ogmrRunStep、ogmrRunCancel 与 ogmrChannelWake。"
  | "OGMR_RUN_STATE_CANCELLED" => some "经 ogmrRunCancel 显式取消的终态。"
  | "OGMR_RUN_STATE_FORCE32"   => some "强制 32 位枚举宽度。"
  -- OgmrChannelDirection
  | "OGMR_CHANNEL_DIRECTION_IN"      => some "自动开启的无概念 世界 → 流图 供给信道。"
  | "OGMR_CHANNEL_DIRECTION_OUT"     => some "流图 → 世界 动作信道（conceptId != 0）或终端耗散汇（conceptId == 0）。"
  | "OGMR_CHANNEL_DIRECTION_FORCE32" => some "强制 32 位枚举宽度。"
  -- OgmrCloseReason
  | "OGMR_CLOSE_REASON_DEPLETED"  => some "测度自然排空或 Run 静默耗尽。"
  | "OGMR_CLOSE_REASON_BY_WORLD"  => some "由适配器主动关闭（Open/StepContextClose），或 IN 信道 openChannel 返回 B_eff == 0。"
  | "OGMR_CLOSE_REASON_CANCELLED" => some "宿主显式调用 ogmrRunCancel。"
  | "OGMR_CLOSE_REASON_FORCE32"   => some "强制 32 位枚举宽度。"
  -- OgmrDiagnosticCode
  | "OGMR_DIAGNOSTIC_CODE_NONE"                 => some "哨兵值 / 无诊断。"
  | "OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED"    => some "openChannel 返回 NaN 或负带宽，已钳制为 0.0。"
  | "OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED"     => some "IN stepChannel 返回 NaN、+-INFINITY、< 0.0 或 > budget，已钳制。"
  | "OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED"     => some "OUT(concept) stepChannel 返回 NaN、+-INFINITY、< 0.0 或 > budget，已钳制。"
  | "OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED"   => some "单步累计 AddMatch 增益之和超过 1.0，已按比例归一化。"
  | "OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT" => some "触及 maxActivationsPerStep 上限，剩余就绪任务已顺延至下一拍。"
  | "OGMR_DIAGNOSTIC_CODE_FORCE32"              => some "强制 32 位枚举宽度。"
  | _ => none

/-! ## 4. Chinese Translations for All 16 Standard-Layout Structs & Every Field -/

def structDocZh : String → Option String
  | "OgmrBytesView"       => some "非拥有不透明字节切片，表示世界上下文 Locus x（核心传入非空切片时保证 16 字节对齐）。"
  | "OgmrStringView"      => some "非拥有 UTF-8 字节切片（以 NUL 结尾的 C 字符串可传 OGMR_STRLEN）。"
  | "OgmrRange"           => some "闭非空实数区间 [min, max]，支持 -INFINITY 与 +INFINITY 无界端点。"
  | "OgmrAllocator"       => some "可选自定义对齐内存分配器（于 ogmrContextCreate 时按值拷贝）。"
  | "OgmrContextDesc"     => some "引擎级数值与防 DoS 安全配置（全零初始化即采用安全默认值）。"
  | "OgmrConceptDesc"     => some "词典概念描述符（32 字节，零填充）。"
  | "OgmrNodeDesc"        => some "表面图节点描述符（40 字节）。"
  | "OgmrChannelDesc"     => some "纯内部有向测度队列描述符（32 字节）。"
  | "OgmrWireDesc"        => some "组合中跨模式直连边描述符（40 字节）。"
  | "OgmrRunDesc"         => some "可选每 Run 配置，于 ogmrRunCreate 时按值拷贝（32 字节）。"
  | "OgmrChannelOpen"     => some "纯信道创建载荷（64 字节单缓存行，零填充，不含任何图节点/实例来源标识）。"
  | "OgmrChannelStep"     => some "覆盖全部有效带宽 [0, +INFINITY] 的统一测度传输载荷（72 字节，零填充）。"
  | "OgmrChannelClose"    => some "必然送达的信道关闭载荷（64 字节单缓存行）。"
  | "OgmrLocusMergeEntry" => some "传入 N 元 mergeLoci 的加权位置条目（24 字节，零填充）。"
  | "OgmrDiagnostic"      => some "运行时钳制与激活上限诊断载荷（32 字节）。"
  | "OgmrAdapter"         => some "纯回调适配器虚表，于 ogmrRunCreate 时按值拷贝（48 字节，零填充）。"
  | _ => none

def fieldDocZh : String → String → Option String
  -- OgmrBytesView
  | "OgmrBytesView", "data" => some "字节指针（仅当 size == 0 时允许为 NULL）。"
  | "OgmrBytesView", "size" => some "字节长度。"
  -- OgmrStringView
  | "OgmrStringView", "data"   => some "UTF-8 字节指针（仅当 length == 0 时允许为 NULL）。"
  | "OgmrStringView", "length" => some "UTF-8 字节数（非码点数），或 OGMR_STRLEN。"
  -- OgmrRange
  | "OgmrRange", "min" => some "下界（非 NaN、非 +INFINITY，且 min <= max）。"
  | "OgmrRange", "max" => some "上界（非 NaN、非 -INFINITY，且 min <= max）。"
  -- OgmrAllocator
  | "OgmrAllocator", "userdata"   => some "不透明分配器上下文（须长于 OgmrContext 及全部派生对象存活）。"
  | "OgmrAllocator", "allocate"   => some "必填对齐内存分配回调。"
  | "OgmrAllocator", "reallocate" => some "必填对齐内存重分配回调。"
  | "OgmrAllocator", "deallocate" => some "必填对齐内存释放回调。"
  -- OgmrContextDesc
  | "OgmrContextDesc", "allocator"             => some "自定义分配器，传 NULL 使用标准系统堆。"
  | "OgmrContextDesc", "maxActivationsPerStep" => some "单步同步级联与 LIF 激活上限（0 = 默认 65536）。"
  | "OgmrContextDesc", "quantumEpsilon"        => some "无量纲相对微尘比率（<0/NaN/Inf 非法；0.0 = 默认 1e-9）。"
  -- OgmrConceptDesc
  | "OgmrConceptDesc", "name"            => some "必填非空 UTF-8 概念名，在概念命名空间内唯一。"
  | "OgmrConceptDesc", "measureId"       => some "可选绑定测度（0 = 未绑定无量纲算子；非 0 则须已注册于构建器）。"
  | "OgmrConceptDesc", "paramRangeCount" => some "概念参数个数。"
  | "OgmrConceptDesc", "paramRanges"     => some "参数钳制区间数组（计数在前指针在后；仅 paramRangeCount == 0 时可为 NULL）。"
  -- OgmrNodeDesc
  | "OgmrNodeDesc", "measureId"  => some "0 = 继承自绑定概念（当 conceptId == 0 或概念未绑定测度时必填非 0）。"
  | "OgmrNodeDesc", "conceptId"  => some "0 = 内部/自动 IN 节点；非 0 = 自动世界 OUT 动作节点。"
  | "OgmrNodeDesc", "threshold"  => some "有限 LIF 阈值 Theta >= 0.0。"
  | "OgmrNodeDesc", "leak"       => some "有限 LIF 漏率 gamma >= 0.0（Theta == 0 时允许 > 0，降阶时忽略）。"
  | "OgmrNodeDesc", "paramCount" => some "conceptId == 0 时须为 0，否则须等于 concept.paramRangeCount。"
  | "OgmrNodeDesc", "params"     => some "有限参数值数组，编译期钳制至 concept.paramRanges。"
  -- OgmrChannelDesc
  | "OgmrChannelDesc", "fromNodeId" => some "1-based 起点节点 ID（须 != 0）。"
  | "OgmrChannelDesc", "toNodeId"   => some "1-based 终点节点 ID（须 != 0）。"
  | "OgmrChannelDesc", "exitKind"   => some "内部源节点须为 NONE；概念源节点须为 FLOW、MATCH 或 REST。"
  | "OgmrChannelDesc", "weight"     => some "有限次马尔可夫权重，取值 [0.0, 1.0]。"
  | "OgmrChannelDesc", "bandwidth"  => some "严格正信道容量，取值 (0.0, +INFINITY]。"
  -- OgmrWireDesc
  | "OgmrWireDesc", "fromInstanceId" => some "1-based 源实例 ID。"
  | "OgmrWireDesc", "fromNodeId"     => some "源模式内的 1-based 节点 ID。"
  | "OgmrWireDesc", "exitKind"       => some "按源节点 conceptId 校验出口类别。"
  | "OgmrWireDesc", "toInstanceId"   => some "1-based 目标实例 ID。"
  | "OgmrWireDesc", "toNodeId"       => some "目标模式内的 1-based 节点 ID。"
  | "OgmrWireDesc", "weight"         => some "有限次马尔可夫权重，取值 [0.0, 1.0]。"
  | "OgmrWireDesc", "bandwidth"      => some "严格正连线容量，取值 (0.0, +INFINITY]。"
  -- OgmrRunDesc
  | "OgmrRunDesc", "initialLocus" => some "由核心拷贝并传入规范自动 IN 信道开启的初始位置。"
  | "OgmrRunDesc", "sourceTag"    => some "宿主不透明施法者/归属标签（0 合法且核心不解释）。"
  | "OgmrRunDesc", "stepMode"     => some "FIXED（0）或 EXACT_SUBSTEP（1）。"
  -- OgmrChannelOpen
  | "OgmrChannelOpen", "channel"           => some "一等内存池归属信道句柄。"
  | "OgmrChannelOpen", "direction"         => some "IN 或 OUT。"
  | "OgmrChannelOpen", "measureId"         => some "上下文唯一测度 ID。"
  | "OgmrChannelOpen", "conceptId"         => some "0 = 自动 IN 或终端 OUT(NONE) 耗散汇。"
  | "OgmrChannelOpen", "paramCount"        => some "已钳制参数个数（IN 与 OUT(NONE) 为 0）。"
  | "OgmrChannelOpen", "params"            => some "不可变已钳制参数数组（paramCount == 0 时为 NULL）。"
  | "OgmrChannelOpen", "topologyBandwidth" => some "核心推导的传递式单位一致拓扑瓶颈，取值 (0.0, +INFINITY]。"
  | "OgmrChannelOpen", "locus"             => some "16 字节对齐的初始上下文位置。"
  | "OgmrChannelOpen", "sourceTag"         => some "所属 Run 的 sourceTag。"
  -- OgmrChannelStep
  | "OgmrChannelStep", "channel"    => some "一等内存池归属信道句柄。"
  | "OgmrChannelStep", "direction"  => some "IN 或 OUT。"
  | "OgmrChannelStep", "measureId"  => some "上下文唯一测度 ID。"
  | "OgmrChannelStep", "conceptId"  => some "0 = IN 或终端 OUT(NONE) 耗散汇。"
  | "OgmrChannelStep", "paramCount" => some "已钳制参数个数。"
  | "OgmrChannelStep", "params"     => some "不可变已钳制参数数组。"
  | "OgmrChannelStep", "dTau"       => some "精确生效时长（Stage-0 唤醒时为 0.0；EXACT_SUBSTEP 或提前排空时为子步时长）。"
  | "OgmrChannelStep", "budget"     => some "标量传输上限（无上限 IN 为 +INFINITY；Stage-0 唤醒为 0.0）。"
  | "OgmrChannelStep", "locus"      => some "16 字节对齐的实时上下文位置。"
  | "OgmrChannelStep", "sourceTag"  => some "所属 Run 的 sourceTag。"
  -- OgmrChannelClose
  | "OgmrChannelClose", "channel"    => some "一等信道句柄（在 ogmrRunRelease 前保持内存有效）。"
  | "OgmrChannelClose", "direction"  => some "IN 或 OUT。"
  | "OgmrChannelClose", "measureId"  => some "上下文唯一测度 ID。"
  | "OgmrChannelClose", "conceptId"  => some "0 = IN 或终端 OUT(NONE) 耗散汇。"
  | "OgmrChannelClose", "reason"     => some "DEPLETED、BY_WORLD 或 CANCELLED。"
  | "OgmrChannelClose", "paramCount" => some "已钳制参数个数。"
  | "OgmrChannelClose", "params"     => some "不可变已钳制参数数组。"
  | "OgmrChannelClose", "locus"      => some "16 字节对齐的终态上下文位置。"
  | "OgmrChannelClose", "sourceTag"  => some "所属 Run 的 sourceTag。"
  -- OgmrLocusMergeEntry
  | "OgmrLocusMergeEntry", "locus"  => some "16 字节对齐的输入分支位置。"
  | "OgmrLocusMergeEntry", "weight" => some "未归一化的正标量测度权重（无需和为 1）。"
  -- OgmrDiagnostic
  | "OgmrDiagnostic", "code"     => some "诊断码（1..5）。"
  | "OgmrDiagnostic", "channel"  => some "触发诊断的信道句柄（ACTIVATION_LIMIT_HIT 时为 NULL）。"
  | "OgmrDiagnostic", "reported" => some "适配器返回的原始值、增益和或激活上限。"
  | "OgmrDiagnostic", "clamped"  => some "核心实际生效的消毒后数值。"
  -- OgmrAdapter
  | "OgmrAdapter", "userdata"     => some "宿主世界不透明指针（ogmrRunCreate 与 ogmrRunRelease 绝不访问）。"
  | "OgmrAdapter", "openChannel"  => some "必填：返回权威有效带宽 B_eff ∈ [0.0, +INFINITY]。"
  | "OgmrAdapter", "stepChannel"  => some "必填：返回有限供给或消耗量，取值 [0.0, budget]。"
  | "OgmrAdapter", "closeChannel" => some "必填：必然送达的信道关闭通知（在此撤销可逆世界调制）。"
  | "OgmrAdapter", "mergeLoci"    => some "可选：N 元加权重心合并（NULL = 选取最大权重分支）。"
  | "OgmrAdapter", "onDiagnostic" => some "可选：接收运行时钳制与激活上限诊断通知。"
  | _, _ => none

/-! ## 5. Chinese Translations for All 6 Function Groups & All Core Exported Functions -/

def funcGroupLabelZh : CFuncGroup → String
  | .context          => "上下文管理（Context）"
  | .lexicon          => "词典构建与生命周期（Lexicon）"
  | .pattern          => "模式构建与直接编译（Pattern）"
  | .compositionGraph => "模块化组合与图生命周期（Composition & Graph）"
  | .scopedCallbacks  => "回调作用域上下文操作（Scoped Callbacks）"
  | .runtimeChannel   => "运行时步进与一等信道控制（Runtime & Channel）"

/-- Structured table of `(fnName, docZh, preconditionsZh, statusMatrixZh)` for all exported C11 functions
    (list-backed so `ogmr_spec_gen` enforces both 100% forward coverage and 0 orphan/duplicate keys). -/
def funcSpecZhEntries : List (String × (String × List String × List (String × String))) := [
  -- Context (2)
  ("ogmrContextCreate", (
      "创建新的 `OgmrContext`，管理自定义分配器、数值/防 DoS 守卫配置及全局测度/概念 ID 分配。",
      ["`outContext` 必须非 `NULL`（入口处先清零为 `NULL`）。",
       "`desc` 可为 `NULL`（采用默认系统堆、`maxActivationsPerStep = 65536`、`quantumEpsilon = 1e-9`）。",
       "若 `desc->allocator` 非 `NULL`，三个分配器回调必须全部非 `NULL`。",
       "`desc->quantumEpsilon` 须为有限非负数（`0.0` 选用默认值 `1e-9`）。"],
      [("OGMR_STATUS_OK", "上下文创建成功并写入 `*outContext`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`outContext == NULL`、分配器回调不完整，或 `quantumEpsilon` 为负/NaN/无穷大。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "分配器分配失败。")])),
  ("ogmrContextRelease", (
      "释放 `OgmrContext` 句柄。传入 `NULL` 为安全空操作；派生对象内部自行保活所需状态。",
      ["`context` 可为 `NULL`。"],
      [])),

  -- Lexicon (8)
  ("ogmrLexiconBuilderCreate", (
      "创建关联至 `context` 的可变 `OgmrLexiconBuilder`。",
      ["`context` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "词典构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderImport", (
      "将 `sourceLexicon` 的全部测度、概念与转换边原子导入 `builder`，严格保留上下文唯一 ID。相同 ID 的菱形重复导入为幂等合并；同一命名空间内不同 ID 发生同名冲突时原子失败且不修改 `builder`。",
      ["`builder` 与 `sourceLexicon` 必须非 `NULL` 且同属一个 `OgmrContext`。"],
      [("OGMR_STATUS_OK", "符号与转换边合并完成。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、`sourceLexicon == NULL` 或跨上下文不匹配。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "测度或概念命名空间内存在不同 ID 同名冲突（`builder` 保持未修改）。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败（`builder` 保持未修改）。")])),
  ("ogmrLexiconBuilderAddMeasure", (
      "在测度命名空间中注册非空唯一 UTF-8 测度名，并分配上下文唯一的 `OgmrMeasureId`。",
      ["`builder` 与 `outMeasureId` 必须非 `NULL`（入口处 `*outMeasureId` 清零为 `0`）。",
       "`name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。"],
      [("OGMR_STATUS_OK", "测度注册成功并写入 `*outMeasureId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空句柄/输出指针，或 `name` 为空/非法。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`builder` 中已存在精确同名的测度。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderAddConversion", (
      "添加有向转换边 `(fromMeasureId -> toMeasureId)`，指定转换率 `rate` 与损耗比例 `loss`。允许同对测度间存在多条平行边，编译期自动择优。",
      ["`builder != NULL`、`fromMeasureId != 0`、`toMeasureId != 0`。",
       "`rate` 有限且 `> 0.0`；`loss` 有限且 `0.0 <= loss < 1.0`。"],
      [("OGMR_STATUS_OK", "转换边添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、哨兵 `0` ID，或 `rate` / `loss` 超出合法值域。"),
       ("OGMR_STATUS_NOT_FOUND", "`fromMeasureId` 或 `toMeasureId` 未注册于 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderAddConcept", (
      "在概念命名空间中注册非空唯一 UTF-8 概念名、可选绑定测度（`0` = 未绑定无量纲算子）及已校验的参数区间数组（支持 `-INFINITY`/`+INFINITY` 无界端点）。",
      ["`builder`、`desc` 与 `outConceptId` 必须非 `NULL`（入口处 `*outConceptId` 清零为 `0`）。",
       "`desc->name` 必须非空；`desc->paramRangeCount == 0 || desc->paramRanges != NULL`。",
       "每个 `OgmrRange` 须满足 `!isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max`。"],
      [("OGMR_STATUS_OK", "概念注册成功并写入 `*outConceptId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、空名称、非零计数配空 `paramRanges`，或非法 `OgmrRange`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `desc->measureId` 未注册于 `builder`。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`builder` 中已存在精确同名的概念。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderBuild", (
      "执行全局 Bellman-Ford 无套利校验（任意环满足 `prod(rate / (1 - loss)) <= 1`）并预计算规范四元全源最优转换路由，生成不可变 `OgmrLexicon`。构建器保持完整可继续编辑。",
      ["`builder` 与 `outLexicon` 必须非 `NULL`（入口处 `*outLexicon` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "不可变 `OgmrLexicon` 构建成功并写入 `*outLexicon`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outLexicon == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "转换图中存在套利环（`prod(rate / (1 - loss)) > 1`）。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderRelease", (
      "释放可变 `OgmrLexiconBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])),
  ("ogmrLexiconRelease", (
      "释放不可变 `OgmrLexicon`（`NULL` 安全空操作；由依赖的模式、图与构建器内部保活）。",
      ["`lexicon` 可为 `NULL`。"],
      [])),

  -- Pattern (7)
  ("ogmrPatternBuilderCreate", (
      "创建绑定至已编译 `lexicon` 的纯 `G = (V, E)` 模式构建器 `OgmrPatternBuilder`。",
      ["`lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "模式构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderAddNode", (
      "向 `builder` 添加表面节点，立即校验绑定概念测度一致性与严格参数个数，并写入 1-based 局部 `OgmrNodeId`。",
      ["`builder`、`desc` 与 `outNodeId` 必须非 `NULL`（入口处 `*outNodeId` 清零为 `0`）。",
       "`threshold` 与 `leak` 必须为有限非负数。",
       "若 `conceptId == 0`：`measureId != 0` 且 `paramCount == 0`；若 `conceptId != 0`：`paramCount == concept.paramRangeCount`、全部 `params[i]` 有限，且 `measureId` 要么继承（`0`，限已绑定概念）要么等于 `concept.measureId`。"],
      [("OGMR_STATUS_OK", "节点添加成功并将 1-based ID 写入 `*outNodeId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、内部/未绑定节点缺测度、绑定测度冲突、参数个数不符，或非法浮点数。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `measureId` 或 `conceptId` 不存在于构建器所属 `OgmrLexicon`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderAddChannel", (
      "添加有向内部测度队列 `(fromNodeId -> toNodeId)`，带宽严格为正 `B ∈ (0, +INFINITY]`，权重满足有限次马尔可夫约束 `[0, 1]`。",
      ["`builder` 与 `desc` 必须非 `NULL`；`fromNodeId != 0` 且 `toNodeId != 0`。",
       "`exitKind == OGMR_EXIT_KIND_NONE` 当且仅当源节点 `conceptId == 0`，否则为 `FLOW`、`MATCH` 或 `REST`。",
       "`weight` 有限且位于 `[0.0, 1.0]`；`bandwidth > 0.0`（有限或 `+INFINITY`，不可为 `NaN`）。"],
      [("OGMR_STATUS_OK", "内部信道添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、哨兵 `0` 节点 ID、`exitKind` 不匹配、非法权重，或 `bandwidth <= 0` / `NaN`。"),
       ("OGMR_STATUS_NOT_FOUND", "`fromNodeId` 或 `toNodeId` 在 `builder` 中不存在。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderBuild", (
      "校验并编译可复用不可变 `OgmrPattern`（允许 0 个自动 `IN` 入口以便作为子模块组合）。构建器保持完整。",
      ["`builder` 与 `outPattern` 必须非 `NULL`（入口处 `*outPattern` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "不可变 `OgmrPattern` 编译成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outPattern == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "空模式、出边权重和 `> 1.0`、测度转换不可达，或存在非压缩无穷带宽环。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderBuildGraph", (
      "将独立模式直接编译为可执行 Core IR `OgmrGraph`：推导规范自动 `IN` 入口（要求 `>= 1`）与自动 `OUT` 节点，校验权重和、APSP 可达性与零延迟压缩环，并推导传递式 `topologyBandwidth`。",
      ["`builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "可执行 `OgmrGraph` 编译成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outGraph == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "缺少自动 `IN` 入口、出边权重和 `> 1.0`、转换不可达，或存在非压缩无穷带宽环。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderRelease", (
      "释放 `OgmrPatternBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])),
  ("ogmrPatternRelease", (
      "释放已编译 `OgmrPattern`（`NULL` 安全空操作；由依赖的组合内部保活）。",
      ["`pattern` 可为 `NULL`。"],
      [])),

  -- Composition & Graph (6)
  ("ogmrCompositionBuilderCreate", (
      "创建面向统一已编译 `lexicon` 的模块化组合构建器 `OgmrCompositionBuilder`。",
      ["`lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "组合构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrCompositionBuilderAddInstance", (
      "在 `builder` 中实例化 `pattern` 并写入其 1-based 局部 `OgmrInstanceId`。`pattern` 所引用的全部测度与概念 ID 必须同属同一 `OgmrContext` 且均已存在于 `builder` 的目标词典中。",
      ["`builder`、`pattern` 与 `outInstanceId` 必须非 `NULL`（入口处 `*outInstanceId` 清零为 `0`）。"],
      [("OGMR_STATUS_OK", "模式实例化成功并写入 `*outInstanceId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针或跨上下文 `pattern`。"),
       ("OGMR_STATUS_NOT_FOUND", "`pattern` 引用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrCompositionBuilderAddWire", (
      "添加跨实例内部直连边 `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)`，带宽严格为正 `B > 0`。",
      ["`builder` 与 `desc` 必须非 `NULL`；四个实例/节点 ID 均须非零。",
       "`exitKind`、`weight ∈ [0, 1]` 与 `bandwidth > 0` 遵循与 `ogmrPatternBuilderAddChannel` 相同的校验规则。"],
      [("OGMR_STATUS_OK", "跨实例连线添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、哨兵 `0` ID、`exitKind` 不匹配、非法权重，或 `bandwidth <= 0` / `NaN`。"),
       ("OGMR_STATUS_NOT_FOUND", "未知实例 ID 或目标模式中不存在对应节点 ID。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrCompositionBuilderBuildGraph", (
      "将全部实例与连线无损展平（零来源 ID 泄露）为纯 Core IR `OgmrGraph`，在目标词典下统一校验合并权重和、全局 APSP 可达性、自动 `IN` 入口（`>= 1`）与零延迟压缩环。构建器保持完整。",
      ["`builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "可执行 `OgmrGraph` 编译成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outGraph == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "无实例、缺少自动 `IN` 入口、合并权重和 `> 1.0`、跨实例转换不可达，或存在非压缩无穷带宽环。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrCompositionBuilderRelease", (
      "释放 `OgmrCompositionBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])),
  ("ogmrGraphRelease", (
      "释放已编译 `OgmrGraph`（`NULL` 安全空操作；由活跃 Run 内部保活）。",
      ["`graph` 可为 `NULL`。"],
      [])),

  -- Scoped Callbacks (6)
  ("ogmrOpenContextSetLocus", (
      "在 `openChannel` 回调期间更新信道初始位置（核心立即拷贝字节；多次写入以最后一次为准）。",
      ["`context` 必须为当前活跃 `IN` 或 `OUT(concept)` `openChannel` 调用的有效令牌。",
       "`locus.size == 0 || locus.data != NULL`。"],
      [("OGMR_STATUS_OK", "初始位置更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `locus.size > 0 && locus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `openChannel` 作用域外调用，或在终端 `OUT(NONE)` 耗散汇上调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝位置缓冲区失败。")])),
  ("ogmrOpenContextClose", (
      "在 `openChannel` 期间立即关闭 `IN` 或 `OUT(concept)` 信道：忽略返回带宽，跳过 `stepChannel`（零 `FLOW`、零吸收），将到达的 `Q` 直接转交 `REST`，并派发 `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`。",
      ["`context` 必须为当前活跃 `IN` 或 `OUT(concept)` `openChannel` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "已排期立即关闭。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `openChannel` 作用域外调用，或在不可拒绝的终端 `OUT(NONE)` 耗散汇上调用。")])),
  ("ogmrStepContextSetLocus", (
      "在 `stepChannel` 回调期间更新信道实时位置 `x(tau)`（核心立即拷贝字节；多次写入以最后一次为准）。",
      ["`context` 必须为当前活跃 `IN` 或 `OUT(concept)` `stepChannel` 调用的有效令牌。",
       "`locus.size == 0 || locus.data != NULL`。"],
      [("OGMR_STATUS_OK", "实时位置更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `locus.size > 0 && locus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `stepChannel` 作用域外调用，或在终端 `OUT(NONE)` 耗散汇上调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝位置缓冲区失败。")])),
  ("ogmrStepContextAddMatch", (
      "在 `OUT(concept)` 的 `stepChannel` 中追加无量纲接触/命中耦合增益（`gain >= 0`，每拍可调用 `0..N` 次且保序）。信道开放时仅作用于 `r_slice`，关闭时作用于 `r_slice + q_after`。若单步累计增益和超过 `1.0`，核心按比例归一化并触发 `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`。",
      ["`context` 必须为当前活跃 `OUT(concept)` `stepChannel` 调用的有效令牌。",
       "`hitLocus.size == 0 || hitLocus.data != NULL`；`gain` 有限且 `>= 0.0`。"],
      [("OGMR_STATUS_OK", "命中条目追加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`、非法 `hitLocus`，或 `gain` 为 `NaN`、`+-INFINITY` 或 `< 0.0`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `stepChannel` 作用域外调用，或在 `IN` / 终端 `OUT(NONE)` 信道上调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "追加命中条目失败。")])),
  ("ogmrStepContextClose", (
      "请求于当前 `stepChannel` 结束时关闭信道，对 `OUT(concept)` 解封缓冲池 `P = r_slice + q_after` 并派发 `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`。",
      ["`context` 必须为当前活跃 `IN` 或 `OUT(concept)` `stepChannel` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "已排期于本步结束时关闭。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `stepChannel` 作用域外调用，或在不可拒绝的终端 `OUT(NONE)` 耗散汇上调用。")])),
  ("ogmrLocusSinkWrite", (
      "在 `mergeLoci` 回调中写入合并后的重心位置（核心立即拷贝字节；以最后一次写入为准）。若 `mergeLoci` 返回 `OGMR_FALSE` 则忽略；若返回 `OGMR_TRUE` 但未写入则回退至最大权重分支。",
      ["`sink` 必须为当前活跃 `mergeLoci` 调用的有效令牌。",
       "`locus.size == 0 || locus.data != NULL`。"],
      [("OGMR_STATUS_OK", "合并位置写入成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`sink == NULL` 或 `locus.size > 0 && locus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `mergeLoci` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝位置缓冲区失败。")])),

  -- Runtime & Channel (7)
  ("ogmrRunCreate", (
      "按值拷贝 `*adapter` 与 `*desc` 并创建 `ACTIVE` 态 `OgmrRun`。创建期间**绝不**调用任何适配器回调；全部自动 `IN` 信道于首次 `ogmrRunStep` 调用时按规范拓扑序开启。",
      ["`graph`、`adapter` 与 `outRun` 必须非 `NULL`（入口处 `*outRun` 清零为 `NULL`）。",
       "`adapter->openChannel`、`adapter->stepChannel` 与 `adapter->closeChannel` 必须非 `NULL`（`mergeLoci` 与 `onDiagnostic` 可选）。",
       "`desc` 可为 `NULL`（默认空 `initialLocus`、`sourceTag = 0`、`OGMR_STEP_MODE_FIXED`）；若非 `NULL`，其字段须合法。"],
      [("OGMR_STATUS_OK", "活跃 Run 创建成功并写入 `*outRun`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空必填指针、缺少必填回调、非法 `initialLocus` 或未知 `stepMode`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrRunStep", (
      "以有限时间增量 `dTau >= 0.0`（`0.0` 执行纯事件与唤醒排空）将活跃 Run 推进确定性 Stage 0..3 流水线。",
      ["`run != NULL`、`run` 处于 `OGMR_RUN_STATE_ACTIVE` 且 `dTau` 有限非负。",
       "严禁在 `run` 正在执行的适配器回调内部重入调用。"],
      [("OGMR_STATUS_OK", "本步执行完成（Run 可能保持 `ACTIVE` 或转入 `FINISHED`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`run == NULL`，或 `dTau` 为 `NaN`、负数或无穷大。"),
       ("OGMR_STATUS_INVALID_STATE", "`run` 已进入 `FINISHED` 或 `CANCELLED` 终态。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在 `run` 当前回调栈内发生重入调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "步进过程中内存分配失败。")])),
  ("ogmrRunCancel", (
      "显式取消活跃 Run：直接向所有尚未关闭的 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道派发 `closeChannel(OGMR_CLOSE_REASON_CANCELLED)`（零 `stepChannel`、零级联）并转入 `OGMR_RUN_STATE_CANCELLED`。",
      ["`run != NULL` 且 `run` 处于 `OGMR_RUN_STATE_ACTIVE`。",
       "严禁在 `run` 正在执行的适配器回调内部重入调用。"],
      [("OGMR_STATUS_OK", "全部开放信道已以 `CANCELLED` 关闭，Run 转入 `CANCELLED`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`run == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "`run` 已进入 `FINISHED` 或 `CANCELLED` 终态。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在 `run` 当前回调栈内发生重入调用。")])),
  ("ogmrRunRelease", (
      "销毁 `run` 及其完整 `OgmrChannel` 内存池（`NULL` 安全空操作）。绝不调用任何适配器回调；若开放信道需要关闭通知，须先调用 `ogmrRunCancel`。",
      ["`run` 可为 `NULL`；严禁在 `run` 当前回调栈内销毁其自身。"],
      [])),
  ("ogmrRunGetState", (
      "查询 Run 状态：对 `NULL` 或已自然排空的 Run 返回 `OGMR_RUN_STATE_FINISHED`（`0`），否则返回 `ACTIVE`（`1`）或 `CANCELLED`（`2`）。",
      ["`run` 可为 `NULL`。"],
      [])),
  ("ogmrChannelGetRun", (
      "以 $O(1)$ 解析一等 `OgmrChannel` 句柄所属的 `OgmrRun`。当且仅当 `channel == NULL` 时返回 `NULL`。",
      ["`channel` 可为 `NULL`；非空句柄在所属 `OgmrRun` 被 `ogmrRunRelease` 释放前始终有效。"],
      [])),
  ("ogmrChannelWake", (
      "向 `channel` 所属的 `OgmrRun` 发送无载荷 1-bit Stage-0 唤醒信号。下次对该 Run 调用 `ogmrRunStep` 时，Stage 0 将以 `dTau = 0.0, budget = 0.0` 调用 `stepChannel`，使一切世界/位置/关闭变更均严格发生在回调内。",
      ["`channel != NULL`，其所属 `OgmrRun` 处于 `ACTIVE`，且 `channel` 为尚未关闭的 `IN` 或 `OUT(concept)` 信道。",
       "严禁在所属 `OgmrRun` 当前回调栈内重入调用。"],
      [("OGMR_STATUS_OK", "信道已标记为所属 Run 的 Stage-0 唤醒目标。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`channel == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "`channel` 已关闭、为终端 `OUT(NONE)` 耗散汇，或其所属 Run 非 `ACTIVE`（`ogmrRunRelease` 前内存池安全）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在所属 `OgmrRun` 当前回调栈内发生重入调用。")]))
]

def funcSpecZhKeys : List String := funcSpecZhEntries.map Prod.fst

def funcSpecZh (k : String) : Option (String × List String × List (String × String)) :=
  (funcSpecZhEntries.find? (fun p => p.1 == k)).map Prod.snd

/-! ## 6. Chinese Translations for `OGMR.Interface.Spec` Tables -/

def stabilityTierZh : String → Option (String × String × String × String)
  | "tier0" => some ("Tier 0（1.0 后冻结）",  "`theory.zh-CN.md`",    "理论研究者、形式化验证者、内核架构师", "纯连续数学核心与离散逼近桥接定理；数学形式化定型并发布 1.0 后基本不再变更。")
  | "tier1" => some ("Tier 1（高度稳定）",    "`runtime.zh-CN.md`",   "世界设计者、适配器作者、运行时使用者", "离散操作语义、信道角色分类与世界协作指南；严格保持全部 Tier 0 定律。")
  | "tier2" => some ("Tier 2（核心稳/可扩展）", "`interface.zh-CN.md`", "各语言绑定作者与上层扩展设计者",       "语言无关最小核心接口 + 经 Lean 降阶证明的作者层/语法糖扩展准入规范。")
  | "tier3" => some ("Tier 3（语言绑定 ABI）", "`c-api.zh-CN.md`",     "C11 / FFI 集成开发者",               "抽象接口向 `ogmr.h` 与 64 位 ABI `_Static_assert` 的机械投影；可随次版本平滑扩展。")
  | _ => none

def theoryToRuntimeZh : String → Option (String × String × String)
  | "conduit" => some (
      "内部保守传输管（$B \\in (0, +\\infty]$）",
      "零延迟边（$B = +\\infty$）在 Stage 1 同步解算；有限带宽内部管道（`IntBuf`，$B < +\\infty$）在 Stage 2 按因果秩推进。",
      "常定流入下与连续解完全恒等（`Refill-Then-Slice`）；变速率流入满足 $(I_{\\max} - I_{\\min})\\Delta\\tau$ 误差界；零延迟环要求严格压缩（$< 1$）。")
  | "boundaryIn" => some (
      "开放系统边界注入通量 $J_{\\text{in}}(t)$",
      "由无概念且总内部入度为 $0$ 的节点自动推导 `IN` 供给信道，首拍按图同构等变的规范拓扑序开启。",
      "适配器每拍供给有限测度 $\\le B_{\\text{eff}}\\Delta\\tau$；返回 $B_{\\text{eff}} = 0$ 时立即以 `BY_WORLD` 关闭，根除僵尸运行态。")
  | "boundaryOut" => some (
      "开放系统三出口边界算子（$\\mu_{\\text{flow}}, c, \\mu_{\\text{match}}, \\mu_{\\text{rest}}$）",
      "`OUT(concept)` 世界动作信道，携带 `(measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`；开放期密封 $q_{\\text{after}}$，支持 $B_{\\text{eff}} = 0$ 休眠唤醒。",
      "每拍精确守恒；开放期无条件密封消除阈值跳变不连续性；飞行途中碰撞关闭以 $O(\\Delta\\tau)$ 收敛至连续极限。")
  | "dissipation" => some (
      "开放系统守恒补集 / 耗散通量 $\\Phi_{\\text{diss}}(t)$",
      "不可拒绝终端 `OUT(NONE)` 耗散汇（`conceptId = none`），按流来源在 Stage 2 末合并（每信道每拍至多 1 次 `stepChannel`）。",
      "保证 `FINISHED` 时严格零持仓闭合（`held = 0`）；适配器依 `locus` 观测并具象化放热/余波/退款，但不可拒绝或拖延。")
  | "lif" => some (
      "连续 LIF 累积器（$\\text{decay}(\\gamma t)$ 与首次跨阈 $\\tau_0$）",
      "Core IR `.lif` 节点采用精确有理数 Padé `[0/3]` 衰减核，支持 `FIXED` 与 `EXACT_SUBSTEP` 两种步内跨阈模式及相对 `quantumEpsilon` 微尘刷出。",
      "Padé `[0/3]` 严格 L-稳定且全局截断误差 $\\le (\\gamma\\Delta\\tau)^4 / 24$；`EXACT_SUBSTEP` 对 $\\gamma \\le 0$ 精确解析求解跨阈，对 $\\Delta\\tau > 0$、$\\text{amt} > 0$、$\\gamma > 0$ 且 $\\text{evalAt}(0) < \\Theta \\le \\text{evalAt}(\\Delta\\tau)$ 在所配置 `DecayModel` 上产出 32 步有理数求值器端点夹逼区间（宽度 $\\Delta\\tau / 2^{32}$），向下游传播 $\\Delta\\tau_{\\text{rem}} = \\Delta\\tau - \\tau_0$；微尘刷出尺度不变。")
  | "causalWave" => some (
      "多级连续系统同步耦合演化",
      "Stage 2 凝聚 DAG 因果秩波推进（`OutCh(u) < IntBuf(u→v) < OutCh(v)`），强连通反馈环采用双缓冲并受 `maxActivationsPerStep` 上限保护。",
      "常定流入二级串联管道严格满足半群不变性，跨强连通分量边严格按凝聚 DAG 最小键调度；含环反馈在 `maxActivationsPerStep` 守卫下确定性推进。")
  | _ => none

def operationalRoleZh : String → Option (String × String × String)
  | "roleIn" => some (
      "`IN` 供给信道（`conceptId = none`）",
      "首拍按规范拓扑序自动开启，持续向流图注入外部测度直至关闭。",
      "自主裁定 $B_{\\text{eff}} \\in [0, +\\infty]$（$0$ 立即关闭）；供给 $[0, B_{\\text{eff}}\\Delta\\tau]$；可更新 `locus` 或关闭。")
  | "roleOutConcept" => some (
      "`OUT(concept)` 世界动作信道（`conceptId = some c`）",
      "测度抵达世界动作节点时开启，借助 `StreamKey` 跨拍持久复用；承载不可逆转移、成对可逆调制或 $B_{\\text{eff}} = 0$ 休眠托管。",
      "裁定 $B_{\\text{eff}} \\in [0, +\\infty]$；消耗 $[0, \\text{budget}]$；报告 $0..N$ 条无量纲 `match` 增益；可更新 `locus`、关闭（解封 $q_{\\text{after}}$）或经 1-bit 信号唤醒。")
  | "roleOutNone" => some (
      "终端 `OUT(NONE)` 耗散汇（`conceptId = none`）",
      "承接次马尔可夫余量、转换损耗、LIF 漏出、未连边 `MATCH`/`REST` 溢出与死态刷出；每拍每汇至多合并步进 1 次。",
      "只读观测与环境具象化（放热、火花、溢出、退款）；**不可**设定带宽、拒绝、添加命中、修改位置、唤醒或关闭。")
  | _ => none

def interfaceProfileZh : String → Option (String × String × String)
  | "coreMinimal" => some (
      "核心最小接口（Core Minimal）",
      "`Context`、`Lexicon` 注册与无套利构建、直接 `FlowGraph` 编译、`Run` 生命周期（`Create`、`Step`、`Cancel`、`Release`、`GetState`）、一等 `Channel`（`GetRun`、`Wake`）以及 `Adapter` 回调与作用域令牌。",
      "所有语言绑定必须实现的规范核心；进入 1.0 后保持长期稳定。")
  | "stdAuthoring" => some (
      "标准作者层扩展（Standard Authoring）",
      "多源 `LexiconImport`（菱形幂等）、可复用 `Pattern` 子图（允许 0 个自动 `IN`）与多实例 `Composition` 连线组合。",
      "经 Lean（`OGMR.Interface.Authoring`）证明无损降阶至 Core IR，运行期零来源 ID 泄露。")
  | "futureSugar" => some (
      "未来便利与领域语法糖（Future Sugar）",
      "更高层构建器、批处理辅助、强类型封装及各语言惯用简化 API。",
      "准入前必须在 Lean 中实例化 `extension_lowering_soundness` 证明降阶完备性。")
  | "deferredNonCore" => some (
      "搁置的非核心扩展（JSON 与只读查询）",
      "JSON 数据交换 Schema/辅助库（`ogmr_json.h`、`spec/schemas/*.json`、`spec/vectors/*.json`）以及词典/图的只读反射查询接口（如按名查 ID 与结构自省）。",
      "明确不属于形式化核心；待核心定型后再以同等优先级独立纳入 Lean 形式化与生成流水线。")
  | _ => none

def abstractObjectZh : String → Option (String × String × String)
  | "Context"        => some ("Context", "核心", "持有分配器策略、`maxActivationsPerStep`/`quantumEpsilon` 守卫及上下文全局测度/概念 ID 命名空间。")
  | "Lexicon"        => some ("Lexicon", "核心", "不可变无套利词典，内置规范四元全源最优转换路由；支持多线程无锁共享读取。")
  | "Graph"          => some ("Graph",   "核心", "不可变已编译 Core IR 可执行图（$\\ge 1$ 自动 `IN` 入口）；支持多线程无锁共享读取，由活跃 Run 内部保活。")
  | "Run"            => some ("Run",     "核心", "单持有者可变运行时实例；零回调 `Create`/`Release`；严格按 Run 非重入。")
  | "Channel"        => some ("Channel", "核心", "所属 `Run` 内存池持有的一等边界信道身份（`Run` 释放前始终有效；$O(1)$ 查所属 `Run`；无独立引用计数）。")
  | "CallbackTokens" => some ("OpenScope / StepScope / LocusSink", "核心", "仅在所属适配器回调栈帧内有效的非拥有作用域操作令牌。")
  | "Pattern"        => some ("Pattern", "作者扩展", "不可变可复用纯子图 $G = (V, E)$（允许 0 个自动 `IN` 入口）；支持多线程无锁共享读取。")
  | "Builders"       => some ("Lexicon / Pattern / Composition Builders", "作者扩展", "单持有者可变暂存构建器，Build 后保持完整可继续复用；跨线程共享需外部同步。")
  | _ => none

def abstractStatusZh : String → Option String
  | "ok"               => some "操作成功。"
  | "invalidArgument"  => some "缺少必填输入、空名称、越界或非有限标量、$B \\le 0$、负/非有限 $\\Delta\\tau$、跨上下文资产或哨兵 0 ID。"
  | "invalidState"     => some "回调令牌已过期、终态 `Run`（`FINISHED`/`CANCELLED`）、信道已关闭，或在 `IN` / 终端 `OUT(NONE)` 上调用受限操作。"
  | "validationFailed" => some "词典存在套利环、次马尔可夫权重和 $> 1$、测度转换不可达、非压缩零延迟环，或缺少自动 `IN` 入口。"
  | "alreadyExists"    => some "同一词典命名空间内名称重复，或原子 `Import` 中不同 ID 占用相同名称。"
  | "reentrantCall"    => some "在某 `Run` 正在执行适配器回调期间对其自身发起 `Step`、`Cancel` 或 `Wake`。"
  | "notFound"         => some "未知非零测度、概念、节点或实例 ID（或查询扩展中未找到符号）。"
  | "outOfMemory"      => some "底层内存分配器无法满足内存分配请求。"
  | _ => none

def abstractScopedZh : String → Option (String × String × String × String)
  | "openSetLocus" => some ("允许", "允许", "`INVALID_STATE`", "`INVALID_STATE`")
  | "openClose"    => some ("允许（以 `BY_WORLD` 关闭）", "允许（跳过 step 直交 `REST`）", "`INVALID_STATE`", "`INVALID_STATE`")
  | "stepSetLocus" => some ("允许", "允许", "`INVALID_STATE`", "`INVALID_STATE`")
  | "stepAddMatch" => some ("`INVALID_STATE`", "允许（有限增益 $\\ge 0$）", "`INVALID_STATE`", "`INVALID_STATE`")
  | "stepClose"    => some ("允许（以 `BY_WORLD` 关闭）", "允许（解封 $q_{\\text{after}}$）", "`INVALID_STATE`", "`INVALID_STATE`")
  | "locusWrite"   => some ("不适用（仅 `mergeLoci`）", "不适用（仅 `mergeLoci`）", "不适用（仅 `mergeLoci`）", "`INVALID_STATE`")
  | _ => none

def abstractFirewallZh : String → Option (String × String × String)
  | "bwClamped"   => some ("`openChannel` 返回有效带宽 $B_{\\text{eff}}$", "`NaN` 或 $< 0$", "钳制为 $0$（自动 `IN` 立即以 `BY_WORLD` 关闭）")
  | "supClamped"  => some ("`IN` `stepChannel` 返回供给量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$")
  | "consClamped" => some ("`OUT(concept)` `stepChannel` 返回消耗量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$")
  | "matchClamp"  => some ("单步累计 `AddMatch` 增益", "同拍增益和 $\\sum g_k > 1$", "按比例归一化使总和为 $1$，保持两两比值不变")
  | "actLimit"    => some ("同步级联 / 波推进激活次数", "达到 `maxActivationsPerStep` 上限", "剩余就绪令牌与 LIF 节点完好顺延至下一拍")
  | _ => none

def worldPatternCardZh : String → Option (String × String × String)
  | "sc1" => some ("转换菱形与限流传感", "全源最优 `fire → mana → ice`、持久 `StreamKey`、限流 $B < I$", "$B = +\\infty$ 与 $B = 10^6$ 完全一致；$1\\times 1, 2\\times 0.5, 4\\times 0.25$ 及 $\\Delta\\tau = 0$ 切步恒等。")
  | "sc2" => some ("弹道载体、穿透与引爆", "有限带宽飞行信道（`FLOW` 光环、`MATCH` 穿透、`REST` 引爆/自环）", "裸弹道、多目标穿透、最大射程与部分阈值引爆全量 100 精确守恒。")
  | "sc3" => some ("休眠托管与无载荷唤醒", "共享 LIF 池（$\\Theta = 100$）→ 休眠 $B_{\\text{eff}} = 0$ 托管 + 1-bit `Wake`", "等待期零轮询；成交（`100`）、取消退款 `(60, 40)`、筹款不足死态刷出（`60`）全验证。")
  | "sc4" => some ("蓄能激光与步内跨阈", "`.lif`（$\\Theta = 30, \\gamma = 0.1$）→ `IntBuf(B = 10)` → `OUT`（`FIXED` vs `EXACT_SUBSTEP`）", "自动推导 `topologyBandwidth = 10`；`IN` 关闭后继续排空；跨空管零开关抖动（`opens = 1`）。")
  | "sc5" => some ("压缩反馈回声环", "分流路由器 `N_A`（$w = 1/2$ 至 `N_Pulse`，$w = 1/2, B = 20$ 至 LIF `N_B`（$\\Theta = 10, \\gamma = 0$）并回馈至 `N_A`）", "确定性回声序列 `[50, 5, ..., 5]`（`absorbed = 95`），Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）。")
  | "sc6" => some ("可逆护盾、破碎与回滚", "持续维持费（`10/s`）+ `REST` 破碎反噬 vs `Cancel` 回滚", "自然耗尽 `DEPLETED`（`0` 反噬）、`Wake` 击碎（`30` 反噬）、`Cancel` 零级联干净回滚（`0` 反噬）。")
  | "sc7" => some ("双源符合门与防刷漏出", "双源（`spirit` + `lifespan`）→ 共享漏积分门（$\\Theta = 90, \\gamma = 0.5$）", "单源稳态 $I/\\gamma < \\Theta$ 永不误触发；错峰 $\\Delta t = 0.5$ 触发（`90`），$\\Delta t = 5$ 漏出归零。")
  | _ => none

/-! ## 7. Localized Chrome & Structural Headings for All 5 Documents (`SpecDocStrings`) -/

structure SpecDocStrings where
  -- Shared
  tocHeading            : String
  detailsSummaryPrefix  : String
  kindStructure         : String
  kindInductive         : String
  kindTheorem           : String
  kindDef               : String
  kindClass             : String
  verifHeading          : String
  verifColMetric        : String
  verifColValue         : String
  verifSpecDecls        : String
  verifTierBreakdown    : String
  verifUserThms         : String
  verifAxioms           : String
  verifAxiomsNone       : String
  verifAbiCheck         : String
  verifAbiCheckVal      : String
  autoGenFooter         : String
  fmtFooterWithAxioms   : String → String
  colonSep              : String
  fmtSpecDeclSummary    : Nat → Nat → String
  fmtTierBreakdown      : Nat → Nat → Nat → String
  fmtStructSubtitle     : String → Nat → Nat → Nat → String
  -- 1. spec/README.md
  readmeTitle           : String
  readmeSubtitle        : String
  readmeIntro           : String
  readmeMapHeading      : String
  readmeDiagram         : String
  readmeTiersHeading    : String
  colTier               : String
  colDocument           : String
  colAudience           : String
  colFreezePolicy       : String
  readmeNonCoreHeading  : String
  readmeNonCoreBody     : String
  -- 2. spec/theory.md (Tier 0)
  theoryTitle           : String
  theorySubtitle        : String
  theoryIntro           : String
  theoryScopeNote       : String
  theorySec1Heading     : String
  theorySec1Intro       : String
  theorySec2Heading     : String
  theorySec2Intro       : String
  theorySec3Heading     : String
  theorySec3Intro       : String
  theorySec4Heading     : String
  theorySec4Intro       : String
  theorySec5Heading     : String
  theorySec5Intro       : String
  -- 3. spec/runtime.md (Tier 1)
  runtimeTitle          : String
  runtimeSubtitle       : String
  runtimeIntro          : String
  runtimeSec1Heading    : String
  runtimeSec1Intro      : String
  runtimeDiagram        : String
  runtimeCorrHeading    : String
  colContPrim           : String
  colRuntimeReal        : String
  colExactDev           : String
  runtimeSec2Heading    : String
  runtimeSec2Intro      : String
  runtimeSec3Heading    : String
  runtimeSec3Intro      : String
  runtimeRolesHeading   : String
  colChannelRole        : String
  colLifecycleSem       : String
  colAdapterAuth        : String
  runtimeSec4Heading    : String
  runtimeSec4Intro      : String
  runtimeSec5Heading    : String
  runtimeSec5Intro      : String
  runtimePatternsHead   : String
  colPatternName        : String
  colCoreMech           : String
  colVerifiedOut        : String
  -- 4. spec/interface.md (Tier 2)
  ifaceTitle            : String
  ifaceSubtitle         : String
  ifaceIntro            : String
  ifaceSec1Heading      : String
  ifaceSec1Intro        : String
  colProfileClass       : String
  colProfileScope       : String
  colProfileStatus      : String
  ifaceSec2Heading      : String
  ifaceSec2ObjectsHead  : String
  colObjName            : String
  colObjTier            : String
  colObjOwner           : String
  ifaceSec2FormalHead   : String
  ifaceSec3Heading      : String
  ifaceSec3Intro        : String
  ifaceSec4Heading      : String
  ifaceSec4Intro        : String
  ifaceSec4StatusHead   : String
  ifaceSec4MatrixHead   : String
  ifaceSec4FirewallHead : String
  ifaceSec4FormalHead   : String
  ifaceSec5Heading      : String
  ifaceSec5Body         : String
  -- 5. spec/c-api.md (Tier 3)
  capiTitle             : String
  capiSubtitle          : String
  capiIntro             : String
  capiVerifFunctions    : String
  capiVerifHandles      : String
  capiVerifEnums        : String
  capiVerifStructs      : String
  capiSec1Heading       : String
  capiSec1HeaderBody    : String
  capiSec1GeneralHead   : String
  capiSec1AllocHead     : String
  capiSec2Heading       : String
  capiSec2HandlesHead   : String
  capiSec2ValueIdsHead  : String
  capiSec3Heading       : String
  capiSec3Intro         : String
  capiSec3MatrixHead    : String
  capiSec3FirewallHead  : String
  capiSec4Heading       : String
  capiSec4Intro         : String
  capiSec5Heading       : String
  capiSec5Intro         : String
  capiSec5SummaryHead   : String
  capiSec5DetailHead    : String
  capiSec6Heading       : String
  capiSec6Intro         : String
  capiSec7Heading       : String
  capiSec7Intro         : String
  -- Table column headers & labels
  colHandle             : String
  colCategory           : String
  colRole               : String
  colType               : String
  colUnderlying         : String
  colAction             : String
  colFunction           : String
  colInCh               : String
  colOutConcept         : String
  colOutNone            : String
  colOutOfScope         : String
  colSource             : String
  colInvalidInput       : String
  colCoreAction         : String
  colDiagEvent          : String
  colDiagCode           : String
  colEnumerator         : String
  colValue              : String
  colSemantics          : String
  colStruct             : String
  colSize64             : String
  colAlign64            : String
  colPadding            : String
  colPurpose            : String
  colOffset             : String
  colField              : String
  colCType              : String
  colBytes              : String
  colDescription        : String
  lblPreconditions      : String
  lblStatusMatrix       : String
  colStatus             : String
  colCondition          : String
  lblNoStatusReturn     : String

def zhStrings : SpecDocStrings :=
  { tocHeading           := "目录"
  , detailsSummaryPrefix := "形式化 Lean 4 声明"
  , kindStructure        := "结构"
  , kindInductive        := "归纳类型"
  , kindTheorem          := "定理"
  , kindDef              := "定义"
  , kindClass            := "类型类"
  , verifHeading         := "形式化验证摘要"
  , verifColMetric       := "验证维度"
  , verifColValue        := "内核反射实测结果"
  , verifSpecDecls       := "规范声明总计（`@[ogmr_spec]`）"
  , verifTierBreakdown   := "分层声明分布（Theory / Runtime / Interface）"
  , verifUserThms        := "已证明用户定理（公开 / 全部）"
  , verifAxioms          := "基础公理集合"
  , verifAxiomsNone      := "仅标准逻辑内核（无额外公理）"
  , verifAbiCheck        := "C11 二进制 ABI 校验"
  , verifAbiCheckVal     := s!"{allFunctions.length} 个导出函数签名、{allEnums.length} 个 32 位枚举与 {allStructs.length} 个 64 位结构体布局经 `_Static_assert` 静态锁定"
  , autoGenFooter        := "本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`）直接反射已编译的 Lean 4 四层内核环境自动生成。"
  , fmtFooterWithAxioms  := fun ax => s!"本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`）直接反射已编译的 Lean 4 四层内核环境自动生成（基础公理集合：{ax}）。"
  , colonSep             := "："
  , fmtSpecDeclSummary   := fun total thms => s!"`{total}`（含 `{thms}` 条定理）"
  , fmtTierBreakdown     := fun t r i => s!"`{t}` / `{r}` / `{i}`"
  , fmtStructSubtitle    := fun doc sz al pad => s!"{doc} 64 位二进制布局：`sizeof = {sz}`、`alignof = {al}`、填充字节 = `{pad}`。"
  -- 1. spec/README.zh-CN.md
  , readmeTitle          := "OGMR 规范体系导读（v0.9.0）"
  , readmeSubtitle       := "> 开放图测度运行时（Open Graph Measure Runtime）——连续优先理论、离散运行时、抽象接口与 C11 ABI 四层规范总览"
  , readmeIntro          := "OGMR 将**纯连续数学核心**、**面向使用者的离散运行时与世界协作模型**、**语言无关抽象接口与扩展准入契约**以及**具体 C11 二进制 ABI** 清晰分离为四层规范。每层均以 Lean 4 形式化模块为单一真值源并由 `ogmr_spec_gen` 自动生成。"
  , readmeMapHeading     := "四层架构与演进边界"
  , readmeDiagram        := "```text\n┌── Tier 0: theory.zh-CN.md ──────────────────────────── [1.0 后冻结]\n│   纯连续核心理论与离散逼近桥接（传输管 + 三出口边界算子）\n└─────────────────────────┬──────────────────────────────────────────────\n                          │  连续 → 离散采样与收敛桥接\n                          ▼\n┌── Tier 1: runtime.zh-CN.md ─────────────────────────── [高度稳定]\n│   离散运行时、信道角色（IN / OUT(concept) / OUT(NONE)）与世界协作指南\n└─────────────────────────┬──────────────────────────────────────────────\n                          │  语言无关抽象接口与扩展降阶契约\n                          ▼\n┌── Tier 2: interface.zh-CN.md ───────────────────────── [核心稳 / 可扩展]\n│   最小核心接口、Pattern/Composition 与扩展准入定理\n└─────────────────────────┬──────────────────────────────────────────────\n                          │  C11 头文件与 64 位二进制 ABI 机械投影\n                          ▼\n┌── Tier 3: c-api.zh-CN.md ───────────────────────────── [C11 绑定 ABI]\n│   C11 表面 API（ogmr.h）与 _Static_assert 静态锁定布局\n└────────────────────────────────────────────────────────────────────────\n```"
  , readmeTiersHeading   := "按读者角色选择阅读入口"
  , colTier              := "稳定性层级"
  , colDocument          := "规范文档"
  , colAudience          := "目标读者"
  , colFreezePolicy      := "定位与演进边界"
  , readmeNonCoreHeading := "非核心搁置模块说明"
  , readmeNonCoreBody    := "- **JSON 数据交换（Schema / 测试向量 / `ogmr_json.h`）** 与 **词典/图只读自省查询接口** 均不属于形式化核心，待核心体系定型后将以同等优先级独立纳入 Lean 验证与自动生成流水线。\n- 现存草稿级 Draft 2020-12 Schema 与 63 组一致性向量位于 `spec/schemas/` 与 `spec/vectors/`，供回归验证使用。"
  -- 2. spec/theory.zh-CN.md
  , theoryTitle          := "OGMR 纯连续核心理论规范（v0.9.0）"
  , theorySubtitle       := "> Tier 0（1.0 后冻结）——纯连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近桥接定理"
  , theoryIntro          := "本文档定义 OGMR 内核的**纯连续数学本质**。全部核心性质均首先在连续时间 $t \\ge 0$ 与任意线性有序域上声明并证明成立，随后在第 5 节严格建立离散步进模拟的精确性与收敛界桥接。\n\n如需了解如何在真实离散世界中按 `IN` / `OUT(concept)` / `OUT(NONE)` 信道角色与适配器协作，请参阅 [runtime.zh-CN.md](runtime.zh-CN.md)。"
  , theoryScopeNote      := "> **最小数学原语边界**：在纯理论层，OGMR 仅包含两类不可再简化的数学对象——**内部保守传输管**（Skorokhod 容量反射 + 词典无套利转换）与**开放系统三出口边界算子**（边界注入与三出口守恒划分）。运行期工程分类（`IN`、`OUT(concept)`、`OUT(NONE)`、`StreamKey`、`Stage 0..3`）与作者层语法糖（`Pattern`、`Composition`、`Import`）均不属于本层。"
  , theorySec1Heading    := "1. 封闭测度词典与李雅普诺夫估值理论"
  , theorySec1Intro      := "封闭词典刻画运行时允许出现的所有标量测度及有向耗散转换网络，通过全局无套利充要条件保证跨测度转换严格单调耗散，并确定唯一规范的全源最优路由。"
  , theorySec2Heading    := "2. 纯流网络与连续保守传输管"
  , theorySec2Intro      := "流网络采用无端口纯图 $G = (V, E)$；每条内部边在连续时间上由 Skorokhod 反射变分公理唯一刻画，同时统一光滑连续流与瞬时 Dirac 脉冲，并通过零延迟子图谱压缩性杜绝瞬时死循环。"
  , theorySec3Heading    := "3. 连续漏积分发放（LIF）动力学"
  , theorySec3Intro      := "基于连续指数衰减半群 `ExpSemigroup`，连续 LIF 累积器在全部 $t \\ge 0$ 上满足精确守恒、乘法半群律、稳态防刷上限 $I / \\gamma$ 以及首次跨阈 $\\tau_0$ 瞬时切分守恒。"
  , theorySec4Heading    := "4. 开放系统三出口边界算子与全局热力学定律"
  , theorySec4Intro      := "开放系统与外部世界的一切测度交换均遵循统一三出口边界方程与密封缓冲律；与无套利估值联合后，在任意连续时刻推出全系统全局热力学第一+第二定律。"
  , theorySec5Heading    := "5. 连续到离散的精确性与收敛桥接定理"
  , theorySec5Intro      := "以下五条桥接定理严格界定离散步进模拟（步长 $\\Delta\\tau \\ge 0$）与连续核心理论之间的关系：哪些情形完全零误差恒等，哪些情形满足定量 $O(\\Delta\\tau)$ 或 $O((\\gamma\\Delta\\tau)^4)$ 收敛界。"
  -- 3. spec/runtime.zh-CN.md
  , runtimeTitle         := "OGMR 运行时语义与世界协作指南（v0.9.0）"
  , runtimeSubtitle      := "> Tier 1（面向使用者与世界/适配器作者）——离散步进模型、信道角色分类、连续-离散对照与验证场景"
  , runtimeIntro         := "本文档面向**世界设计者、适配器开发者与运行时使用者**，说明如何将 [theory.zh-CN.md](theory.zh-CN.md) 中的连续数学核心落地到离散帧步进引擎中，以及宿主世界如何通过概念适配器安全、正交地与内核协作。\n\n如需了解跨语言抽象接口与扩展准入规则，请参阅 [interface.zh-CN.md](interface.zh-CN.md)；C11 头文件绑定请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。"
  , runtimeSec1Heading   := "1. 运行时心智模型与连续—离散对照"
  , runtimeSec1Intro     := "真实仿真与游戏世界按离散时间步 $\\Delta\\tau$ 推进，且外部事件（命中、击碎、取消）发生在有限帧边界上。为便于使用者理解并清晰标明与连续理想的偏移，运行时将理论层的两个数学原语展开为清晰的信道角色与四阶段确定性流水线。"
  , runtimeDiagram       := "```text\n        ┌── 宿主世界 W\n        │\n        │  Stage 1: IN 供给（0 <= amt <= B_eff * dTau）\n        ▼\n  ┌ ··▶ ├── Core IR（.router / .lif / .worldOut）\n  ·     │\n  ·     ├── Stage 2 末合并（每拍至多 1 次）· OUT(NONE)\n  ·     │     └──▶ 不可拒绝耗散汇（放热 / 火花 / 溢出 / 退款）\n  ·     │\n  ·     └── Stage 2: 因果秩波 · OUT(concept)\n  ·           └──▶ 世界动作 / 可逆调制（open / step / match / close）\n  ·                 │\n  └·················┘  1-bit Wake（下拍 Stage 0 以 dTau = 0 结算）\n```"
  , runtimeCorrHeading   := "1.1 连续核心理论与离散运行时对照表"
  , colContPrim          := "Tier 0 连续理论原语"
  , colRuntimeReal       := "Tier 1 离散运行时实现"
  , colExactDev          := "精确一致性与离散偏移"
  , runtimeSec2Heading   := "2. Core IR 降阶、自动边界推导与拓扑带宽"
  , runtimeSec2Intro     := "编译期将表面纯图无损降阶为三变体 Core IR，自动识别入口与动作边界，并推导传递式单位一致拓扑瓶颈带宽供适配器参考。"
  , runtimeSec3Heading   := "3. 操作信道角色与世界—适配器协作模型"
  , runtimeSec3Intro     := "面向使用者时，所有边界交互清晰划分为三类角色：`IN` 供给信道、`OUT(concept)` 动作信道与 `OUT(NONE)` 不可拒绝耗散汇。适配器完全不感知图拓扑，仅凭信道局部元数据驱动世界状态演化。"
  , runtimeRolesHeading  := "3.1 三类边界信道操作角色总览"
  , colChannelRole       := "信道角色"
  , colLifecycleSem      := "生命周期与职责"
  , colAdapterAuth       := "适配器权限边界"
  , runtimeSec4Heading   := "4. 确定性四阶段步进流水线与账本生命周期"
  , runtimeSec4Intro     := "每次步进通过 Stage 0..3 确定性推进全部唤醒、流入、同步级联、凝聚 DAG 因果波、持久耗散合并与排空终止，全程保持衍生持仓账本零残差守恒。"
  , runtimeSec5Heading   := "5. 常见世界建模范式与七组验证场景"
  , runtimeSec5Intro     := "以下七组端到端世界场景覆盖了多测度转换、弹道载体与穿透、休眠托管、蓄能激光、压缩反馈回声、可逆护盾与双源符合门，全部已在 Lean 4 内核中机器证毕。"
  , runtimePatternsHead  := "5.1 七大世界建模范式速查表"
  , colPatternName       := "建模范式"
  , colCoreMech          := "核心图与信道机制"
  , colVerifiedOut       := "已验证运行结论"
  -- 4. spec/interface.zh-CN.md
  , ifaceTitle           := "OGMR 抽象接口与扩展规范（v0.9.0）"
  , ifaceSubtitle        := "> Tier 2（语言无关接口规范）——对象模型、作者层抽象、回调防火墙与扩展 API 降阶准则"
  , ifaceIntro           := "本文档定义**语言无关**的 OGMR 抽象接口规范，用于指导 C11、C++23、Rust、Python 等具体语言绑定以及未来各类简化/语法糖扩展 API 的设计与验证。\n\n具体 C11 头文件签名与 64 位二进制 ABI 投影请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。"
  , ifaceSec1Heading     := "1. 核心最小接口、作者层扩展与非核心模块划分"
  , ifaceSec1Intro       := "许多面向工程便利的抽象（如 `Pattern`、`Composition`、`LexiconImport` 及未来语法糖）在纯数学核心理论中并不存在。本节清晰划分最小核心接口、经 Lean 证明的标准作者扩展、未来语法糖准入准则，以及暂缓的 JSON 与只读查询扩展。"
  , colProfileClass      := "接口层级"
  , colProfileScope      := "覆盖能力"
  , colProfileStatus     := "稳定性与 Lean 验证要求"
  , ifaceSec2Heading     := "2. 抽象对象模型、所有权与多 Run 并发隔离"
  , ifaceSec2ObjectsHead := "2.1 抽象对象分类与并发所有权"
  , colObjName           := "抽象对象"
  , colObjTier           := "所属层"
  , colObjOwner          := "生命周期与并发语义"
  , ifaceSec2FormalHead  := "2.2 形式化对象模型与多 Run 隔离契约"
  , ifaceSec3Heading     := "3. 作者层抽象与扩展 API 降阶完备性"
  , ifaceSec3Intro       := "所有高于核心流图的作者层构造与未来便利 API 必须满足同一黄金法则：**在编译/构建期无损降阶为通过静态校验的表面流图，运行期零来源 ID 泄露，自动继承全部 Tier 0 与 Tier 1 守恒性质**。"
  , ifaceSec4Heading     := "4. 抽象状态码、回调防火墙与数值消毒契约"
  , ifaceSec4Intro       := "任何语言绑定在向宿主适配器暴露回调入口时，均必须强制实施以下状态码判别、按 Run 非重入保护、作用域权限矩阵、不可拒绝 `OUT(NONE)` 防火墙以及非有限/越界数值消毒。"
  , ifaceSec4StatusHead  := "4.1 语言无关状态结果集"
  , ifaceSec4MatrixHead  := "4.2 回调栈帧作用域权限矩阵"
  , ifaceSec4FirewallHead := "4.3 数值消毒与诊断事件防火墙"
  , ifaceSec4FormalHead  := "4.4 形式化非重入与防火墙定理"
  , ifaceSec5Heading     := "5. 语言绑定投影准则"
  , ifaceSec5Body        := "编写任意宿主语言绑定（如 C11、C++23、Rust 或 Python）时必须遵守以下投影准则：\n\n1. **忠实投影核心最小接口**：保留零回调 `Run.Create`/`Release`、一等内存池归属 `Channel`、按 `Run` 非重入与全部 8 个抽象状态结果；\n2. **严守图正交性**：禁止向适配器回调暴露 `Pattern` 实例 ID、节点 ID 或图拓扑结构；\n3. **扩展先证后加**：新增任何简化构建器、批处理语法糖或数据加载器时，先在 `formal/OGMR/Interface/` 证明其降阶满足 `extension_lowering_soundness`，再同步投影到绑定层；\n4. **参考绑定**：C11 权威参考绑定与 64 位二进制 ABI 见 [c-api.zh-CN.md](c-api.zh-CN.md)。JSON 数据交换与只读词典/图查询接口暂缓，待核心锁定后作为独立扩展规范纳入 Lean 验证。"
  -- 5. spec/c-api.zh-CN.md
  , capiTitle            := "OGMR C11 表面 API 与二进制 ABI 规范（v0.9.0）"
  , capiSubtitle         := "> Tier 3（C11 绑定投影）——`native/include/ogmr/ogmr.h` 权威接口契约与 64 位标准布局 ABI"
  , capiIntro            := s!"本文档是 [interface.zh-CN.md](interface.zh-CN.md) 向 C11 头文件 [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h)（`v0.9.0`）的权威机械投影，完整规定 {opaqueHandles.length} 个不透明句柄、{valueIds.length} 个值标识符、C11 回调防火墙映射、{allEnums.length} 个 32 位定宽枚举、{allStructs.length} 个 64 位已证标准布局结构体及全部 {allFunctions.length} 个核心导出函数。\n\n协议数学本质见 [theory.zh-CN.md](theory.zh-CN.md)，运行时世界协作见 [runtime.zh-CN.md](runtime.zh-CN.md)，语言无关接口与形式化隔离定理见 [interface.zh-CN.md](interface.zh-CN.md)。"
  , capiVerifFunctions   := "导出 C11 函数数量"
  , capiVerifHandles     := "不透明句柄 / 值标识符"
  , capiVerifEnums       := "定宽 4 字节枚举（`*_FORCE32`）"
  , capiVerifStructs     := "标准布局结构体（64 位 `sizeof`/`offsetof` 已证）"
  , capiSec1Heading      := "1. 头文件约定、通用 ABI 契约与自定义分配器"
  , capiSec1HeaderBody   := "- **版本宏**：`OGMR_VERSION_MAJOR = 0`、`OGMR_VERSION_MINOR = 9`、`OGMR_VERSION_PATCH = 0`；\n- **调用与可见性宏**：导出函数统一声明为 `OGMR_API <ret> OGMR_CALL <name>(...)`；\n- **基础标量与哨兵**：`OgmrBool` 为 4 字节 `uint32_t`（`OGMR_FALSE = 0`、`OGMR_TRUE = 1`）；`OGMR_STRLEN = SIZE_MAX` 用于指示 `OgmrStringView` 按以 `\\0` 结尾的 C 字符串自动测长。"
  , capiSec1GeneralHead  := "1.1 通用 ABI 契约"
  , capiSec1AllocHead    := "1.2 自定义内存分配器契约（`OgmrAllocator`）"
  , capiSec2Heading      := "2. 不透明句柄与值标识符映射"
  , capiSec2HandlesHead  := s!"2.1 不透明指针句柄（{opaqueHandles.length} 个）"
  , capiSec2ValueIdsHead := s!"2.2 值标识符类型（{valueIds.length} 个）"
  , capiSec3Heading      := "3. C11 回调作用域矩阵与 IEEE-754 防火墙映射"
  , capiSec3Intro        := "下表将 [interface.zh-CN.md](interface.zh-CN.md) §4 的抽象回调权限与数值消毒契约精确映射为 C11 函数名、状态码与 `OgmrDiagnosticCode` 枚举值（形式化非重入与防火墙定理详见 [interface.zh-CN.md](interface.zh-CN.md) §4.4）。"
  , capiSec3MatrixHead   := "3.1 C11 回调栈帧作用域权限矩阵"
  , capiSec3FirewallHead := "3.2 C11 IEEE-754 数值消毒与诊断防火墙表"
  , capiSec4Heading      := s!"4. 权威枚举定义（{allEnums.length} 个 `*_FORCE32` 4 字节枚举）"
  , capiSec4Intro        := "所有枚举均包含 `0x7FFFFFFF` 哨兵成员以确保在主流 C11/C++ ABI 下固定占用 4 字节（`sizeof == 4`）。"
  , capiSec5Heading      := s!"5. 标准布局结构体与已验证 64 位二进制 ABI（{allStructs.length} 个结构体）"
  , capiSec5Intro        := s!"全部 {allStructs.length} 个公开结构体均采用零隐式依赖的 C11 标准布局；以下 `sizeof`、`alignof`、填充字节与逐字段 `offsetof` 均由 Lean 4 内核计算并通过 C11 `_Static_assert` 与 `ogmr.h` 逐一交叉锁定（LP64 / LLP64 64 位目标平台）。"
  , capiSec5SummaryHead  := "5.1 64 位布局总览"
  , capiSec5DetailHead   := "5.2 逐结构体字段与偏移定义"
  , capiSec6Heading      := s!"6. 完整核心导出函数参考（共 {allFunctions.length} 个函数）"
  , capiSec6Intro        := s!"以下按功能分组列出 `ogmr.h` 全部 {allFunctions.length} 个核心导出 C11 函数的精确原型、前置条件、语义契约与 `OgmrStatus` 返回矩阵（只读符号自省查询与 JSON 辅助头均属非核心搁置扩展）。"
  , capiSec7Heading      := "7. 最小完整 C11 调用示例"
  , capiSec7Intro        := "以下片段演示从创建 `OgmrContext`、注册词典、构建二节点图、运行单脉冲步进循环到按序释放资源的完整最小流程。"
  -- Table column headers & labels
  , colHandle            := "句柄类型"
  , colCategory          := "所属分组"
  , colRole              := "语义职责与生命周期"
  , colType              := "类型名"
  , colUnderlying        := "底层 C 类型"
  , colAction            := "抽象操作"
  , colFunction          := "函数"
  , colInCh              := "`IN` 信道"
  , colOutConcept        := "`OUT(concept)` 信道"
  , colOutNone           := "终端 `OUT(NONE)`"
  , colOutOfScope        := "回调作用域外"
  , colSource            := "外部输入来源"
  , colInvalidInput      := "越界 / 非法值"
  , colCoreAction        := "核心强制动作"
  , colDiagEvent         := "抽象诊断事件"
  , colDiagCode          := "C11 诊断码"
  , colEnumerator        := "枚举成员"
  , colValue             := "整型值"
  , colSemantics         := "规范语义"
  , colStruct            := "结构体"
  , colSize64            := "`sizeof` (64-bit)"
  , colAlign64           := "`alignof`"
  , colPadding           := "填充字节"
  , colPurpose           := "用途"
  , colOffset            := "`offsetof`"
  , colField             := "字段名"
  , colCType             := "C11 类型"
  , colBytes             := "字节数"
  , colDescription       := "字段说明"
  , lblPreconditions     := "**前置条件**"
  , lblStatusMatrix      := "**返回状态码矩阵**"
  , colStatus            := "状态码"
  , colCondition         := "触发条件"
  , lblNoStatusReturn    := "**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。"
  }

end OGMR.Spec.I18nZh
