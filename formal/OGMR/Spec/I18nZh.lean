import OGMR.Bindings.AbiSpec
import OGMR.Spec.DocStrings

/-!
  # OGMR.Spec.I18nZh — Isolated Chinese (`zh-CN`) Translation Registry (100% Coverage Enforced)

  This is the ONLY file in `formal/` containing Chinese prose, keeping all core proof modules,
  `InterfaceSpec.lean`, `AbiSpec.lean`, `DocStrings.lean`, and `SpecGen.lean` strictly English (zero CJK).
  `ogmr_spec_gen` requires 100% lookup coverage for EVERY `@[ogmr_def]` / `@[ogmr_unit]` /
  `@[ogmr_prop]` / `@[ogmr_example]` Lean declaration, EVERY `InterfaceSpec` & `AbiSpec` entry,
  and EVERY CompCert-style `.tcb` obligation string, failing hard on any missing or orphan key.
-/

namespace OGMR.Spec.I18nZh

open OGMR.Spec.Attr
open OGMR.AbiSpec
open OGMR.Interface.Spec
open OGMR.Spec.DocStrings

/-! ## 1. Chinese Translations for All `@[ogmr_def]`, `@[ogmr_unit]`, `@[ogmr_prop]`, `@[ogmr_example]` Declarations -/

@[ogmr_zh_registry declZh]
def declZhEntries : List (String × (String × String)) := [
  -- ==========================================================================
  -- TIER 0: spec/theory.zh-CN.md (Pure Continuous Core Theory & Bridge; 0 TCB)
  -- ==========================================================================
  -- §1 Closed Measure Lexicon
  ("OGMR.Lexicon", (
      "测度集合、转换多重图与闭标量区间",
      "封闭测度词典由三部分数学结构组成：\n\n- **有限测度集合** $M = \\{0, \\dots, n_M - 1\\}$，各测度拥有非空且两两互异的标识符；\n- **有限有向转换多重图** $(M, E_{\\text{conv}})$，每条有向边 $e = (u \\to v, \\text{rate}_e, \\text{loss}_e) \\in E_{\\text{conv}}$ 携带转换率 $\\text{rate}_e > 0$ 与比例耗散损耗 $\\text{loss}_e \\in [0, 1)$；\n- **有限交互概念集合** $C = \\{0, \\dots, n_C - 1\\}$，各概念拥有非空且两两互异的标识符，并关联允许测度子集 $M_c \\subseteq M$ 以及有序位置参数元组。每个参数携带可选标识符与闭标量区间 $I = [lo, hi] \\subseteq [-\\infty, +\\infty]$（两端点均有限时满足 $lo \\le hi$）；允许匿名位置参数，且同一概念内的所有非空参数标识符两两互异。\n\n当单条转换边 $e = (u \\to v, \\text{rate}_e, \\text{loss}_e)$ 处理测度 $u$ 的非负通量 $\\mu \\ge 0$ 时：\n- $(1 - \\text{loss}_e)\\,\\mu$ 作为转换流出 $\\Phi_{\\text{convOut}, u}$ 离开 $u$；\n- $\\text{loss}_e\\,\\mu$ 作为开放系统耗散 $\\Phi_{\\text{diss}, u}$ 离开 $u$；\n- $\\text{rate}_e\\,\\mu$ 作为转换流入 $\\Phi_{\\text{convIn}, v}$ 进入 $v$。")),
  ("OGMR.validateLexicon_sound", (
      "词典良构性健全定理",
      "任意合法测度词典均满足全部结构与代数良构条件：$M$ 中的测度标识符非空且两两互异；$C$ 中的概念标识符非空且两两互异；各概念携带无重复的允许测度子集以及具可选标识符的位置参数，其中每个参数区间均为非空闭区间（两端点有限时 $lo \\le hi$），且概念内所有非空参数标识符两两互异；每条转换边 $e \\in E_{\\text{conv}}$ 满足 $\\text{rate}_e > 0$ 与 $0 \\le \\text{loss}_e < 1$；且转换多重图存在正有理估值 $V : M \\to \\mathbb{Q}_{>0}$，使每条边 $e = (u \\to v) \\in E_{\\text{conv}}$ 满足 $V(v)\\,\\text{rate}_e \\le (1 - \\text{loss}_e)\\,V(u)$。")),
  ("OGMR.ParamRange.clamp_contains", (
      "闭区间投影包含性",
      "对任意非空闭区间 $I = [lo, hi] \\subseteq [-\\infty, +\\infty]$（两端点有限时 $lo \\le hi$）及任意有理标量 $v \\in \\mathbb{Q}$，区间投影 $\\operatorname{proj}_I(v)$ 落在 $I$ 内。")),
  ("OGMR.ParamRange.clamp_eq_of_contains", (
      "区间内投影恒等性",
      "对任意闭区间 $I = [lo, hi] \\subseteq [-\\infty, +\\infty]$ 及任意满足 $v \\in I$ 的有理标量 $v$，区间投影保持不变：$\\operatorname{proj}_I(v) = v$。")),
  ("OGMR.ParamRange.clamp_idempotent", (
      "闭区间投影幂等性",
      "对任意非空闭区间 $I = [lo, hi] \\subseteq [-\\infty, +\\infty]$（两端点有限时 $lo \\le hi$）及任意有理标量 $v \\in \\mathbb{Q}$，区间投影满足幂等律：$\\operatorname{proj}_I(\\operatorname{proj}_I(v)) = \\operatorname{proj}_I(v)$。")),
  ("OGMR.validConvEdgeParams_iff", (
      "转换边参数域可判定性",
      "对任意有理参数有向转换边 $e = (u \\to v, \\text{rate}_e, \\text{loss}_e)$，边参数合法性可判定地等价于 $\\text{rate}_e > 0$ 且 $0 \\le \\text{loss}_e < 1$。")),
  ("OGMR.theorem2_no_arbitrage_iff", (
      "无套利条件与李雅普诺夫转换律",
      "在任意线性有序域 $\\alpha$ 上，设 $(M, E_{\\text{conv}})$ 为每条边 $e = (u \\to v) \\in E_{\\text{conv}}$ 均满足 $\\text{rate}_e > 0$ 与 $0 \\le \\text{loss}_e < 1$ 的有限有向转换多重图。存在正估值 $V : M \\to \\alpha_{>0}$ 使每条边满足 $V(v)\\,\\text{rate}_e \\le (1 - \\text{loss}_e)\\,V(u)$（等价于 $\\text{loss}_e\\,V(u) + \\text{rate}_e\\,V(v) \\le V(u)$），**当且仅当**任意有向闭合通路（特别地，任意有向环）$c$ 满足：\n\n$$\\prod_{e \\in c} \\frac{\\text{rate}_e}{1 - \\text{loss}_e} \\le 1$$\n\n由于每条边均满足 $1 - \\text{loss}_e \\in (0, 1]$，上式蕴含 $\\prod_{e \\in c} \\text{rate}_e \\le \\prod_{e \\in c} (1 - \\text{loss}_e) \\le 1$，因此不存在能够凭空创造净测度的循环转换序列。环条件成立时，有限乘法 Bellman-Ford 松弛在 $|M|$ 轮内构造出见证估值。")),
  ("OGMR.validateConversions_iff", (
      "Bellman-Ford 无套利可判定性",
      "在有理边参数（$\\alpha = \\mathbb{Q}$）上，附带边参数域检查的有限乘法 Bellman-Ford 松弛兼具健全性与完备性：其接受有限转换多重图 $(M, E_{\\text{conv}})$，当且仅当每条边 $e \\in E_{\\text{conv}}$ 满足 $\\text{rate}_e > 0$ 与 $0 \\le \\text{loss}_e < 1$，且存在正有理估值 $V : M \\to \\mathbb{Q}_{>0}$ 使每条边 $e = (u \\to v) \\in E_{\\text{conv}}$ 满足 $V(v)\\,\\text{rate}_e \\le (1 - \\text{loss}_e)\\,V(u)$。")),
  ("OGMR.theorem2_multihop_lyapunov_monotone", (
      "多跳转换李雅普诺夫单调性",
      "在任意线性有序域 $\\alpha$ 上，设 $(M, E_{\\text{conv}})$ 每条边满足 $\\text{rate}_e > 0$ 与 $0 \\le \\text{loss}_e < 1$，$V : M \\to \\alpha_{>0}$ 为满足 $V(v)\\,\\text{rate}_e \\le (1 - \\text{loss}_e)\\,V(u)$ 的无套利估值。对任意从 $s$ 到 $t$ 的有向通路 $p = (e_1, \\dots, e_k)$ 与输入 $\\mu \\ge 0$，记 $\\mu_0 = \\mu$、$\\mu_j = \\text{rate}_{e_j}\\,\\mu_{j-1}$、$\\mu_{\\text{out}} = \\mu_k$ 以及累计估值耗散 $\\text{waste}_V(p, \\mu) = \\sum_{j=1}^k \\text{loss}_{e_j}\\,V(u_j)\\,\\mu_{j-1}$，有：\n\n$$\\text{waste}_V(p, \\mu) + V(t)\\,\\mu_{\\text{out}} \\le V(s)\\,\\mu$$\n\n总李雅普诺夫估值沿任意有向通路单调不增（允许取等）。")),
  ("OGMR.compileApsp_canonical_optimal_and_invariant", (
      "规范全测度对最优转换路径",
      "在具备固定顶点编号 $M = \\{0, \\dots, n_M - 1\\}$、每条边满足 $\\text{rate}_e > 0$ 与 $0 \\le \\text{loss}_e < 1$ 的无套利有理有限转换多重图 $(M, E_{\\text{conv}})$ 上，从 $u$ 到 $v$ 的候选有向通路 $w = (e_1, \\dots, e_k)$ 按四级字典序优先排序：\n\n1. 最大化累计转换率 $\\prod_{e \\in w} \\text{rate}_e$；\n2. 最大化累计保留率 $\\prod_{e \\in w} (1 - \\text{loss}_e)$；\n3. 最小化跳数 $|w|$；\n4. 字典序最小的沿途目标顶点编号序列 $(v_1, \\dots, v_k)$。\n\n在此排序下，全测度对最优转换路径满足四条定律：\n\n1. **存在性与全局最优**：从 $u$ 到 $v$ 存在最优路径当且仅当存在有向通路，且没有任何通路在排序上优于它。\n2. **规范唯一性**：即使存在平行边，任意两条从 $u$ 到 $v$ 的全局最优通路也具有相同的累计转换率、累计保留率、跳数与边序列。\n3. **零跳自转换恒等**：对任意测度 $u \\in M$，从 $u$ 到 $u$ 的最优自路径为空的零跳通路（累计转换率 $1$、累计保留率 $1$、跳数 $0$）。\n4. **边序置换不变性**：对 $E_{\\text{conv}}$ 多重集表示的任意置换均保持无套利合法性，并诱导出相同的全测度对最优路径表。")),
  ("OGMR.compileApsp_self_identity", (
      "零跳自转换恒等",
      "在任意具备有理边参数的无套利转换多重图 $(M, E_{\\text{conv}})$ 中，任意测度 $u \\in M$ 到自身的规范最优路径为空的零跳通路（累计转换率 $1$、累计保留率 $1$、跳数 $0$）。")),
  ("OGMR.CompiledLexicon.route_rateProd_pos", (
      "最优路径转换率正性",
      "在任意合法测度词典中，任意可达测度对 $u, v \\in M$ 之间的最优转换路径 $w$ 均具有正累计转换率 $\\prod_{e \\in w} \\text{rate}_e > 0$。")),

  -- §2 Continuous Conservative Transport Conduit
  ("OGMR.Theory.IsSkorokhodSolution", (
      "连续时间 Skorokhod 反射传输管",
      "在线性有序域 $\\alpha$ 上，给定初始缓冲 $Q_0 \\in \\alpha$、非负单调不降的累积流入轨迹 $A_{\\text{in}} : \\alpha_{\\ge 0} \\to \\alpha$（统一连续流、分段流入与瞬时脉冲）以及传输容量 $B \\in [0, +\\infty]$，缓冲轨迹 $Q : \\alpha_{\\ge 0} \\to \\alpha$ 与非负单调不降累积流出轨迹 $\\Phi : \\alpha_{\\ge 0} \\to \\alpha$ 构成**连续 Skorokhod 解**，当且仅当满足四条公理：\n\n1. 守恒律：对一切 $t \\ge 0$，$Q(t) + \\Phi(t) = Q_0 + A_{\\text{in}}(t)$；\n2. 非负性：对一切 $t \\ge 0$，$Q(t) \\ge 0$；\n3. 容量可行性：有限容量 $B = b$ 下 $\\Phi(0) = 0$ 且对一切 $0 \\le s \\le t$ 有 $\\Phi(t) - \\Phi(s) \\le b(t - s)$；无穷容量 $B = +\\infty$ 下不施加速率约束（允许瞬时传输）；\n4. 极大流出性：对任意非负单调不降、满足容量可行性且对一切 $t \\ge 0$ 满足 $\\Psi(t) \\le Q_0 + A_{\\text{in}}(t)$ 的累积流出 $\\Psi$，均有 $\\Psi(t) \\le \\Phi(t)$。")),
  ("OGMR.Theory.continuous_skorokhod_unique_and_monotone", (
      "唯一性与容量单调性",
      "在任意线性有序域 $\\alpha$ 上，对给定 $Q_0 \\in \\alpha$ 与非负单调不降累积流入 $A_{\\text{in}}$，同一容量 $B \\in [0, +\\infty]$ 下的任意两个连续 Skorokhod 解 $(Q_1, \\Phi_1)$ 与 $(Q_2, \\Phi_2)$ 对一切 $t \\ge 0$ 逐点相等（$\\Phi_1(t) = \\Phi_2(t)$ 且 $Q_1(t) = Q_2(t)$）。此外，若在扩展容量序（以 $+\\infty$ 为顶元）中 $B_1 \\le B_2$，则对应的任意解满足对一切 $t \\ge 0$ 有 $\\Phi_1(t) \\le \\Phi_2(t)$ 且 $Q_2(t) \\le Q_1(t)$。")),
  ("OGMR.Theory.continuous_skorokhod_const_inflow_closed_form", (
      "常定流入闭式解",
      "在任意线性有序域 $\\alpha$ 上，对任意初始缓冲 $Q_0 \\ge 0$、常定流入速率 $I \\ge 0$（即 $A_{\\text{in}}(t) = I t$）与有限容量 $b \\ge 0$，闭式轨迹：\n\n$$\\Phi^*(t) = \\min(Q_0 + I t,\\; b t), \\qquad Q^*(t) = (Q_0 + I t) - \\Phi^*(t)$$\n\n是 $t \\ge 0$ 上唯一的连续 Skorokhod 解，涵盖饱和态（$I \\ge b$）与排空态（$I < b$）。")),

  -- §3 Continuous LIF Dynamics
  ("OGMR.ExpSemigroup", (
      "指数衰减半群与连续 LIF 动力学",
      "线性有序域 $\\alpha$ 上的指数衰减半群是定义于 $x \\ge 0$ 的映射 $x \\mapsto e^{-x}$（在 $\\mathbb{R}$ 上即标准实指数函数），满足：\n\n- 对一切 $x, y \\ge 0$，$e^{-0} = 1$ 且 $e^{-(x + y)} = e^{-x}\\,e^{-y}$；\n- 对一切 $x \\ge 0$，$0 < e^{-x} \\le 1$；\n- 对一切 $x \\ge 0$，$0 \\le 1 - e^{-x}\\,P_3(x) \\le \\frac{x^4}{24}$，其中 $P_3(x) = 1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}$。\n\n给定漏率 $\\gamma > 0$、初始累积量 $A_0 \\in \\alpha$ 与常定流入速率 $I \\in \\alpha$，连续漏积分发放（LIF）在 $t \\ge 0$ 时的状态 $A(t)$ 与累计漏出 $L(t)$ 定义为：\n\n$$A(t) = e^{-\\gamma t} A_0 + \\frac{I}{\\gamma}\\left(1 - e^{-\\gamma t}\\right), \\qquad L(t) = A_0 + I t - A(t)$$\n\n在零漏极限 $\\gamma \\to 0^+$ 下，上式退化为无损累积 $A(t) = A_0 + I t$ 与 $L(t) = 0$。")),
  ("OGMR.Theory.continuous_lif_properties", (
      "连续 LIF 守恒、半群律与稳态上界",
      "在配备指数衰减半群的任意线性有序域 $\\alpha$ 上，对任意漏率 $\\gamma > 0$、任意标量 $A_0, I \\in \\alpha$ 及时间 $t_1, t_2 \\ge 0$，连续 LIF 状态 $A(t) = e^{-\\gamma t} A_0 + \\frac{I}{\\gamma}(1 - e^{-\\gamma t})$ 与累计漏出 $L(t) = A_0 + I t - A(t)$ 满足：\n\n1. 代数守恒：$A(t_1) + L(t_1) = A_0 + I t_1$；\n2. 半群复合：先在 $[0, t_1]$ 演化至 $A_1 = A(t_1)$ 再从 $A_1$ 在 $[t_1, t_1 + t_2]$ 演化，所得终态与累计漏出 $L(t_1) + L_{\\text{post}}(t_2) = L(t_1 + t_2)$ 与在 $[0, t_1 + t_2]$ 单段演化相同（其中 $L_{\\text{post}}(t_2) = A_1 + I t_2 - A(t_1 + t_2)$）；\n3. 稳态上界：若 $A_0 \\le I / \\gamma$，则 $A(t_1) \\le I / \\gamma$；特别地，只要 $I / \\gamma < \\Theta$，累积量便始终低于阈值 $\\Theta$。")),
  ("OGMR.Theory.continuous_lif_threshold_split", (
      "首次跨阈唯一性与跨阈切分",
      "在配备指数衰减半群的任意线性有序域 $\\alpha$ 上，设连续 LIF 状态在时刻 $\\tau_0$ 满足 $A(\\tau_0) = \\Theta$，记复位至 $0$ 后经区间 $\\delta$ 的状态与漏出为 $A^{\\text{post}}(\\delta)$ 与 $L^{\\text{post}}(\\delta)$：\n\n1. 跨阈切分代数守恒（对任意满足 $A(\\tau_0) = \\Theta$ 的 $\\gamma, I, A_0, \\Theta, \\tau_0, \\delta \\in \\alpha$）：在 $\\tau_0$ 处发放量子 $\\Theta$ 并复位至 $0$ 后，跨越 $[0, \\tau_0]$ 与 $[\\tau_0, \\tau_0 + \\delta]$ 保持总测度守恒：\n   $$L(\\tau_0) + \\Theta + L^{\\text{post}}(\\delta) + A^{\\text{post}}(\\delta) = A_0 + I(\\tau_0 + \\delta)$$\n2. 漏出非负性与跨阈时刻下界：在物理非负假设 $\\gamma > 0, I \\ge 0, A_0 \\ge 0, \\tau_0 \\ge 0$ 下，累计漏出满足 $L(\\tau_0) \\ge 0$；且当 $I > 0$ 时跨阈时刻满足 $\\frac{\\Theta - A_0}{I} \\le \\tau_0$；\n3. 首次跨阈唯一性：当 $\\gamma > 0$ 且 $A_0 < I / \\gamma$ 时，$A(t)$ 在 $t \\ge 0$ 上递增，任意两个满足 $A(\\tau_1) = \\Theta = A(\\tau_2)$ 的时刻 $\\tau_1, \\tau_2 \\ge 0$ 必有 $\\tau_1 = \\tau_2$。")),

  -- §4 Open-System Control-Volume 3-Exit Boundary Operator & Global Thermodynamic Law
  ("OGMR.controlVolumeStep", (
      "控制体三出口边界算子",
      "在线性有序域 $\\alpha$ 上，开放系统控制体三出口边界算子将六个参数——缓冲 $Q$、预分流比例 $W_{\\text{flow}}$、排放量 $\\Delta q$、消耗量 $c$、有限分配权重元组 $(g_k)$ 以及二元相位（开放或关闭）——映射为对 $Q$ 的划分：\n\n$$q_{\\text{after}} = Q - \\Delta q, \\qquad \\mu_{\\text{flow}} = W_{\\text{flow}}\\,\\Delta q, \\qquad \\text{budget} = (1 - W_{\\text{flow}})\\,\\Delta q, \\qquad r_{\\text{slice}} = \\text{budget} - c$$\n$$P = \\begin{cases} r_{\\text{slice}} & \\text{开放相位（}q_{\\text{after}}\\text{ 密封）} \\\\ r_{\\text{slice}} + q_{\\text{after}} & \\text{关闭相位（}q_{\\text{next}} = 0\\text{）} \\end{cases}$$\n$$\\mu_{\\text{match}, k} = g_k\\,P, \\qquad \\mu_{\\text{rest}} = \\left(1 - \\sum_k g_k\\right) P, \\qquad q_{\\text{next}} = \\begin{cases} q_{\\text{after}} & \\text{开放相位} \\\\ 0 & \\text{关闭相位} \\end{cases}$$\n\n在可行域 $Q \\ge 0$、$W_{\\text{flow}} \\in [0, 1]$、$\\Delta q \\in [0, Q]$、$c \\in [0, (1 - W_{\\text{flow}})\\Delta q]$ 与 $g_k \\ge 0, \\sum_k g_k \\le 1$ 上，所有输出分量均为非负。\n\n常速率容量受限特化将时长 $\\Delta\\tau$ 与容量 $B \\in [0, +\\infty]$ 下的排放量取为：\n\n$$\\Delta q(Q, \\Delta\\tau, B) = \\begin{cases} \\min(Q,\\, b\\,\\Delta\\tau) & B = b < +\\infty \\\\ Q & B = +\\infty \\end{cases}$$")),
  ("OGMR.controlVolume_conservation", (
      "控制体守恒恒等式",
      "在任意线性有序域 $\\alpha$ 上，无论处于开放还是关闭相位，对任意标量 $Q, W_{\\text{flow}}, \\Delta q, c \\in \\alpha$ 与权重 $(g_k)$，边界算子均满足代数守恒恒等式：\n\n$$\\mu_{\\text{flow}} + c + \\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} + q_{\\text{next}} = Q$$\n\n未分配份额 $1 - \\sum_k g_k$ 直接汇入耗散补集 $\\mu_{\\text{rest}}$，避免造量与重复计费。")),
  ("OGMR.controlVolume_hold_sealing", (
      "零排放持仓密封",
      "在开放相位下，当排放量与消耗量均为零（$\\Delta q = 0, c = 0$）时，对任意 $Q, W_{\\text{flow}} \\in \\alpha$ 与权重 $(g_k)$，所有输出通量均为零（$\\mu_{\\text{flow}} = \\text{budget} = r_{\\text{slice}} = \\sum_k \\mu_{\\text{match}, k} = \\mu_{\\text{rest}} = 0$），整个缓冲保持密封（$q_{\\text{next}} = q_{\\text{after}} = Q$）。")),
  ("OGMR.controlVolume_close_unsealing", (
      "零排放关闭解封",
      "在关闭相位下，当排放量与消耗量均为零（$\\Delta q = 0, c = 0$）时，对任意 $Q, W_{\\text{flow}} \\in \\alpha$ 与权重 $(g_k)$，切片通量均为零（$\\mu_{\\text{flow}} = \\text{budget} = r_{\\text{slice}} = 0$），密封缓冲 $q_{\\text{after}} = Q$ 直接解封至 $\\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} = Q$，终态缓冲归零（$q_{\\text{next}} = 0$）。")),
  ("OGMR.controlVolume_adversarial_safety", (
      "边界算子的可行域投影",
      "对任意 $Q \\ge 0$ 与线性有序域中的任意输入 $(W_{\\text{flow}}, \\Delta q, c, (g_k))$，先将其投影至可行域：$W_{\\text{flow}}' = \\operatorname{proj}_{[0,1]}(W_{\\text{flow}})$、$\\Delta q' = \\operatorname{proj}_{[0,Q]}(\\Delta q)$、$c' = \\operatorname{proj}_{[0,(1 - W_{\\text{flow}}')\\Delta q']}(c)$，以及当 $S = \\sum_j \\max(0, g_j) \\le 1$ 时取 $g_k' = \\max(0, g_k)$、$S > 1$ 时取 $g_k' = \\max(0, g_k) / S$，再应用边界算子。所有输出分量均为非负（$0 \\le \\Delta q' \\le Q$、$0 \\le c' \\le \\text{budget}$、$\\mu_{\\text{flow}} \\ge 0$、$\\mu_{\\text{match}, k} \\ge 0$、$\\mu_{\\text{rest}} \\ge 0$、$q_{\\text{next}} \\ge 0$）并满足守恒式 $\\mu_{\\text{flow}} + c' + \\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} + q_{\\text{next}} = Q$；开放相位下 $q_{\\text{next}} = q_{\\text{after}}$ 且总输出为 $\\Delta q' \\le Q$，关闭相位下 $q_{\\text{next}} = 0$。")),
  ("OGMR.controlVolume_scale_homogeneous", (
      "标量缩放一次齐次性",
      "固定 $W_{\\text{flow}}$、$(g_k)$ 与相位，将 $(Q, \\Delta q, c)$ 同乘任意标量 $\\lambda \\in \\alpha$（特别地，任意正单位缩放 $\\lambda > 0$）后，边界算子的全部输出分量（$\\Delta q, q_{\\text{after}}, \\mu_{\\text{flow}}, \\text{budget}, r_{\\text{slice}}, \\mu_{\\text{match}, k}, \\mu_{\\text{rest}}, q_{\\text{next}}$）均按 $\\lambda$ 线性缩放。")),
  ("OGMR.theorem1_capacity_continuity_and_lipschitz", (
      "容量连续极限与 Lipschitz 稳定性",
      "在边界算子的常速率特化中，对正时长（$\\Delta\\tau > 0$），有限容量 $B = b$ 一旦满足 $b\\,\\Delta\\tau \\ge Q$ 即达到无穷容量（$B = +\\infty$）边界划分；一般地，只要 $b\\,\\Delta\\tau \\ge Q$，两种容量产生相同的边界划分。对非负时长（$\\Delta\\tau \\ge 0$），有限容量排放量 $\\Delta q(Q, \\Delta\\tau, b) = \\min(Q, b\\,\\Delta\\tau)$ 关于 $b$ 单调不降且满足 Lipschitz 界：$0 \\le \\Delta q(Q, \\Delta\\tau, b_2) - \\Delta q(Q, \\Delta\\tau, b_1) \\le (b_2 - b_1)\\,\\Delta\\tau$（对任意有限容量 $b_1 \\le b_2$）。")),
  ("OGMR.Theory.continuous_global_lyapunov_bound", (
      "连续开放系统热力学定律",
      "在任意线性有序域 $\\alpha$ 上，设有限测度集合 $M$ 上的开放系统在时刻 $t \\ge 0$ 对每个 $m \\in M$ 满足逐测度连续守恒平衡：\n\n$$\\Phi_{\\text{in}, m}(t) + \\Phi_{\\text{convIn}, m}(t) = \\Phi_{\\text{abs}, m}(t) + H_m(t) + \\Phi_{\\text{diss}, m}(t) + \\Phi_{\\text{convOut}, m}(t)$$\n\n对任意在时刻 $t$ 满足估值转换耗散不等式\n\n$$\\sum_{m \\in M} V(m)\\,\\Phi_{\\text{convIn}, m}(t) \\;\\le\\; \\sum_{m \\in M} V(m)\\,\\Phi_{\\text{convOut}, m}(t)$$\n\n的估值 $V : M \\to \\alpha$（当 $V : M \\to \\alpha_{>0}$ 为无套利词典估值且转换通量源自 $E_{\\text{conv}}$ 上的非负边通量时该式自动成立），对所有测度求和即得全局李雅普诺夫不等式：\n\n$$\\sum_{m \\in M} V(m)\\,\\Big(\\Phi_{\\text{abs}, m}(t) + H_m(t) + \\Phi_{\\text{diss}, m}(t)\\Big) \\;\\le\\; \\sum_{m \\in M} V(m)\\,\\Phi_{\\text{in}, m}(t)$$\n\n任何网络拓扑、转换环或边界交互均无法在任意连续时刻 $t \\ge 0$ 凭空创造净估值测度。")),

  -- §5 Continuous-to-Discrete Exactness & Convergence Bridge
  ("OGMR.Theory.bridge_skorokhod_refill_then_slice_exact", (
      "Skorokhod 采样等价性与流入收敛",
      "在任意线性有序域 $\\alpha$ 上，设初始缓冲 $Q_0 \\ge 0$、常定流入速率 $I \\ge 0$、有限容量 $b \\ge 0$，以及时间增量 $\\Delta\\tau, \\Delta\\tau_1, \\Delta\\tau_2 \\ge 0$。定义从 $Q_0$ 经时长 $\\Delta\\tau$ 的离散**先注水后切片（Refill-Then-Slice）**步为 $\\Delta q = \\min(Q_0 + I\\Delta\\tau,\\, b\\Delta\\tau)$ 与 $Q_1 = Q_0 + I\\Delta\\tau - \\Delta q$。\n\n1. **单步等价**：离散排放与步后缓冲与唯一连续 Skorokhod 解 $(\\Phi^*, Q^*)$ 相等：\n   $$\\Delta q = \\min(Q_0 + I\\Delta\\tau,\\, b\\Delta\\tau) = \\Phi^*(\\Delta\\tau), \\qquad Q_1 = Q_0 + I\\Delta\\tau - \\Delta q = Q^*(\\Delta\\tau)$$\n2. **时间细分不变性**：将合并区间 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 拆分为两段连续先注水后切片步，所得累计流出（$\\Delta q_1 + \\Delta q_2 = \\Delta q_T$）与终态缓冲（$Q_2 = Q_T$）与整步执行相同。")),
  ("OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound", (
      "变速率流入离散误差界",
      "在任意线性有序域 $\\alpha$ 上，设 $Q_0 \\ge 0$、有限容量 $b \\ge 0$、步长 $\\Delta\\tau \\ge 0$ 与速率界 $I_{\\min} \\ge 0, I_{\\max} \\in \\alpha$，使非负单调不降累积流入 $A_{\\text{in}}$ 对一切 $t \\in [0, \\Delta\\tau]$ 满足包络 $I_{\\min}\\,t \\le A_{\\text{in}}(t) \\le I_{\\max}\\,t$。对任意对应的连续 Skorokhod 解 $(Q, \\Phi)$，离散先注水后切片估计量 $\\Phi_{\\text{disc}}(\\Delta\\tau) = \\min(Q_0 + A_{\\text{in}}(\\Delta\\tau),\\, b\\Delta\\tau)$ 满足：\n\n$$0 \\;\\le\\; \\Phi_{\\text{disc}}(\\Delta\\tau) - \\Phi(\\Delta\\tau) \\;\\le\\; (I_{\\max} - I_{\\min})\\,\\Delta\\tau$$\n\n当速率跨度 $I_{\\max} - I_{\\min} \\to 0$ 时，单步误差趋于零的速度快于 $\\Delta\\tau$；当 $I_{\\min} = I_{\\max}$ 时误差为零。")),
  ("OGMR.Theory.bridge_lif_exact_semigroup", (
      "LIF 采样与 Padé [0/3] 误差",
      "在配备指数衰减半群的任意线性有序域 $\\alpha$ 上，给定漏率 $\\gamma > 0$、常定流入 $I \\in \\alpha$、步长 $\\Delta\\tau \\ge 0$ 与衰减因子 $\\alpha_{\\text{step}} \\in \\alpha$，定义单步离散 LIF 更新：\n\n$$\\hat{A}(A_0, \\alpha_{\\text{step}}) = \\alpha_{\\text{step}}\\,A_0 + \\frac{1 - \\alpha_{\\text{step}}}{\\gamma}\\,I, \\qquad \\hat{L}(A_0, \\Delta\\tau, \\alpha_{\\text{step}}) = A_0 + I\\Delta\\tau - \\hat{A}(A_0, \\alpha_{\\text{step}})$$\n\n采用衰减因子 $\\alpha_{\\text{step}} = e^{-\\gamma\\Delta\\tau}$ 时，单步离散更新与连续 LIF 演化相等，且将 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$（$\\Delta\\tau_1, \\Delta\\tau_2 \\ge 0$）拆分为两步所得终态 $A(\\Delta\\tau_1 + \\Delta\\tau_2)$ 与累计漏出 $L_1 + L_2 = L(\\Delta\\tau_1 + \\Delta\\tau_2)$ 与单段演化相同。")),
  ("OGMR.Theory.bridge_pade03_local_error_and_damping", (
      "Padé [0/3] 局部误差与阻尼",
      "在配备指数衰减半群的任意线性有序域 $\\alpha$ 上，对无量纲刚度 $x \\ge 0$，考虑有理 Padé `[0/3]` 衰减核 $\\alpha_{\\text{Padé}}(x) = \\frac{1}{1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}}$ 及相应流入平均核 $\\beta_{\\text{Padé}}(x) = \\frac{1 + \\frac{x}{2} + \\frac{x^2}{6}}{1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}}$。该核具有 $O(x^4)$ 局部单步误差，对应常系数固定时间区间上的三阶全局精度，并满足三条单步界：\n\n1. 衰减误差（对一切 $x \\ge 0$）：\n   $$0 \\;\\le\\; \\alpha_{\\text{Padé}}(x) - e^{-x} \\;\\le\\; \\frac{x^4}{24}$$\n2. LIF 状态误差：对任意 $\\gamma > 0$、$\\Delta\\tau \\ge 0$、$I, A_0 \\in \\alpha$ 以及满足 $|A_0 - I/\\gamma| \\le d$（即 $-d \\le A_0 - I/\\gamma \\le d$）的 $d \\ge 0$，有：\n   $$\\left|\\hat{A}\\!\\left(A_0,\\, \\alpha_{\\text{Padé}}(\\gamma\\Delta\\tau)\\right) - A(\\Delta\\tau)\\right| \\;\\le\\; \\frac{(\\gamma\\Delta\\tau)^4}{24}\\,d$$\n3. 正实轴阻尼（对一切 $x > 0$）：$0 < \\alpha_{\\text{Padé}}(x) < \\frac{1}{1 + x} < 1$ 且 $\\beta_{\\text{Padé}}(x) = \\frac{1 - \\alpha_{\\text{Padé}}(x)}{x} \\in (0, 1]$。")),
  ("OGMR.Theory.bridge_collision_close_discretization_bound", (
      "碰撞关闭离散误差界",
      "在任意线性有序域 $\\alpha$ 上，考虑关闭相位下的常速率特化边界算子，其中有限容量 $b \\ge 0$、缓冲 $Q \\ge 0$、时间步长 $\\Delta\\tau \\ge 0$、预分流比例 $W_{\\text{flow}} \\le 1$、消耗量 $0 \\le c \\le (1 - W_{\\text{flow}})\\min(Q, b\\,\\Delta\\tau)$ 且单一权重 $g = 1$。释放至关闭分配池 $P = r_{\\text{slice}} + q_{\\text{after}}$ 的测度超出切片后余量 $q_{\\text{after}}$ 的增量满足：\n\n$$0 \\;\\le\\; P - q_{\\text{after}} \\;\\le\\; (1 - W_{\\text{flow}})\\,b\\,\\Delta\\tau$$\n\n因此在 $\\Delta\\tau \\to 0$ 时，离散关闭步中切片期引入的附加贡献为 $O(\\Delta\\tau)$。")),

  -- ==========================================================================
  -- TIER 1: spec/runtime.zh-CN.md (Operational Runtime Semantics; 0 TCB)
  -- ==========================================================================
  -- §2 Core IR Lowering & Structural Compilation
  ("OGMR.FlowGraph", (
      "表面流图与静态校验",
      "表面流图是由类型化节点与带权、容量受限的内部边构成的有向多重图 $G = (V, E)$；外部 `IN` 与 `OUT` 边界直接由节点定义与图拓扑推导：\n\n- 每个节点指定测度、激活阈值 $\\Theta \\ge 0$、漏率 $\\gamma \\ge 0$、可选世界概念及概念参数；\n- 每条内部边连接 $V$ 内两个节点，携带权重、容量带宽 $B \\in (0, +\\infty]$ 及可选出口类别；\n- 无概念内部节点省略出口类别；绑定概念的世界动作节点将出边划分为三个互斥出口：`FLOW`（静态预分流）、`MATCH`（目标耦合）与 `REST`（余量补集）。")),
  ("OGMR.validatePattern_rejects_nonpos_bandwidth", (
      "拒绝非正内部带宽",
      "结构图校验与可执行图校验均拒绝包含非正有限带宽内部边（$b \\le 0$）的流图，确保每条内部边具备 $B \\in (0, +\\infty]$ 的容量，避免出现停滞的零容量内部管道。")),
  ("OGMR.validatePattern_node_contracts_sound", (
      "参数个数与概念白名单校验",
      "通过静态校验的流图中，每个节点均满足 $\\Theta \\ge 0$ 与 $\\gamma \\ge 0$；无概念节点参数列表为空；世界动作节点的参数个数与词典概念一致，且测度落在概念允许白名单内。")),
  ("OGMR.validateGraph_zeroLatencyCycles_contractive", (
      "零延迟子图收缩条件",
      "考虑由离开内部节点或世界动作节点 `FLOW` 出口、且满足正权重与无穷带宽的边构成的零延迟子图 $G_0$。静态校验检查 $G_0$ 中每条非空闭合通路的累计权重与转换率乘积均 $< 1$，在编译期拒绝非收缩（增益 $\\ge 1$）无穷带宽环。当 $G_0$ 无环时，该检查自动通过，且 $G_0$ 中任意有向通路长度均小于 $|V|$。")),
  ("OGMR.CoreNode", (
      "三变体 Core IR 与降阶规则",
      "编译阶段在执行前将合法表面流图降阶为三种 Core IR 节点变体：\n\n1. **路由器（Router）**：无状态零阈值内部路由节点（$\\Theta = 0$，无概念）；\n2. **LIF 累积器（LIF Accumulator）**：有状态漏积分发放节点（$\\Theta > 0, \\gamma \\ge 0$）；\n3. **世界动作节点（`OUT`）**：零阈值外部动作节点，携带钳制后的概念参数与推导出的拓扑带宽。\n\n同时具备阈值累积（$\\Theta > 0$）与世界概念的表面节点降阶为相连的两个 Core IR 节点：一个 LIF 累积器经单位权重、无穷带宽边连接至一个世界动作节点。\n\n起终点与出口相同的无穷带宽平行边在首条边位置合并为单条累加权重的边；有限带宽管道各自保留独立缓冲。")),
  ("OGMR.lowerGraph_wellTyped", (
      "良类型降阶与次马尔可夫权重界",
      "每张通过静态校验的流图均在执行前降阶为良类型 Core IR：每条内部边具备正带宽 $B \\in (0, +\\infty]$、非负权重、唯一边 ID 与合法转换路由；各节点（以及动作节点的各出口）出边权重和均 $\\le 1$；动作节点测度符合概念白名单且参数个数匹配、落在词典合法区间内；可执行图至少包含一个自动 `IN` 入口。")),
  ("OGMR.lowerGraph_zero_threshold_is_router", (
      "零阈值无概念节点降阶为路由器",
      "任意无概念且阈值为零（$\\Theta = 0$）的节点，无论漏率 $\\gamma$ 为何，均降阶为同测度的无状态路由器。")),
  ("OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant", (
      "图同构等变的自动 `IN` 入口顺序",
      "可执行图中每个无概念且内部入度为 $0$ 的内部节点均自动成为 `IN` 入口。编译期依据图结构、测度、概念、权重与带宽推导规范拓扑签名对其进行排序，签名相同时按原始节点插入顺序确定性决胜。在任意使各自动 `IN` 入口签名互异的图同构下，规范入口列表等变对应，降阶后的入口测度序列一致，Stage 0 开启的 `IN` 信道测度顺序相同。")),
  ("OGMR.lowerGraph_parallel_inf_merge", (
      "无穷带宽平行边细分下的降阶等价",
      "将一条无穷带宽边拆分为总权重相同的相邻平行边后，降阶得到的内部边列表与边 ID 保持不变；只要表面自动 `IN` 顺序不变，降阶后的 Core IR 即相同，适配器观察到的执行与回调轨迹（含 `mergeLoci` 加权输入）也相同。")),
  ("OGMR.topoInBandwidth", (
      "传递式拓扑瓶颈带宽",
      "编译期跨无状态路由器推导只读、单位一致的拓扑带宽提示并在 `inChannelOpen` 与 `outChannelOpen` 时提供给适配器。适配器在开启时自定有效边界带宽 $B_{\\text{eff}} \\in [0, +\\infty]$（默认 $+\\infty$；显式 $0$ 创建密封持仓），并在 `inChannelStep`、`outChannelPulse` 与 `outChannelStream` 中上报供给或消耗：\n\n- **自动 `IN` 入口**：$(0, +\\infty]$ 内的下游传递排泄容量最大不动点。在各节点对活跃出边取 $\\min(B_e, D_{\\text{down}}) / w_e$ 之最小值，其中目标 $v$ 为无状态路由器时 $D_{\\text{down}} = D(v) / R^*(m_u \\to m_v)$，否则为 $+\\infty$；\n- **世界动作 `OUT` 节点**：$[0, +\\infty]$ 内上游传递供给上限与下游 `FLOW` 传递排泄上限之最小值。每条来自 $u$ 的活跃入边至多贡献 $\\min(B_e, w_e S(u)) \\cdot R^*(m_u \\to m_v)$，未限流时为 $+\\infty$，无源纯路由器环收敛至 $0$。")),
  ("OGMR.lowerGraph_topoBandwidth_and_clamped_params", (
      "拓扑带宽界与参数钳制",
      "每张合法流图降阶后，自动 `IN` 入口均携带正拓扑带宽（$> 0$ 或 $+\\infty$），世界动作节点携带非负拓扑带宽（$\\ge 0$ 或 $+\\infty$），且动作参数个数与概念一致并落在词典校验区间内。")),
  ("OGMR.MetaTheorems.stateless_router_splice_topoB_invariant", (
      "不动点健全性与路由器串联不变性",
      "拓扑带宽编译满足不动点健全性与结构不变性。在任意合法图上，排泄容量求解器在每个槽位均达到正的最大不动点；供给容量求解器在无环路由器子图上达到最大不动点，并为无源路由器环赋予零供给。串入单位权重、同测度的无状态路由器不改变排泄与供给瓶颈容量；组合阈值概念节点经单位权重无穷带宽桥降阶后保持端到端拓扑带宽不变。")),
  ("OGMR.MetaTheorems.parallel_edge_superposition_equiv", (
      "平行边线性叠加等价",
      "将两条权重为 $w_1, w_2 \\ge 0$ 的相邻平行出边合并为权重 $w_1 + w_2$ 的单条边后，在次马尔可夫（$\\sum w \\le 1$）与归一化（$\\sum w > 1$）两种情形下，总分配量、未分配余量、`FLOW` 总量与其余兄弟边份额均保持不变，合并边分得两原边份额之和。")),

  -- §3 Operational Channel Roles & World-Adapter Collaboration
  ("OGMR.ChannelId", (
      "信道标识与连续流关联",
      "`ChannelId` 是在所属执行实例内标识边界信道的纯值关联键。`0` 表示无信道；活跃信道按 `1, 2, 3, ...` 单调分配正整数 ID。连续输出信道同时绑定稳定流键 `StreamKey`，使同一连续流的后续交付跨步复用已开启的 `ChannelId`。")),
  ("OGMR.channelId_allocSeq_valid_and_distinct", (
      "非零且两两互异的信道 ID",
      "从任意满足 $\\ge 1$ 的计数器出发，单调递增的逐执行实例分配产出所需数量的正整数、两两互异的 `ChannelId`，且均不与哨兵 `0` 冲突。")),
  ("OGMR.engine_streamKey_reuse_and_matchSlot_isolation", (
      "连续流 `StreamKey` 复用与命中槽位隔离",
      "匹配已有开放 `OUT(concept)` 信道节点、测度与流键的连续交付直接复用该信道而不再次发出 `outChannelOpen`，向其缓冲累加测度并保持世界自有的 `outLocus` 不变。已关闭信道或不同流键信道不会被另一条流复用。不同命中槽位索引（$i \\ne j$）恒生成互异的下游流键与终端溢出键。")),
  ("OGMR.Adapter", (
      "世界—适配器边界与图正交性",
      "适配器定义了 OGMR 内核与任意目标世界 $W$ 及上下文空间 `Locus`（$x$）之间的边界。每个回调仅接收信道局部元数据（`channelId`、`inChannelOpen` 上的 `entryIndex`/`entryCount`、`flowKind`、`measureId`、`conceptId`、`params`、`topologyBandwidth`、`inLocus`、`outLocus` 与 `sourceTag`），使目标世界与内部图结构解耦。任何适配器回调均不暴露下游出口权重（`FLOW`、`MATCH` 或 `REST`）；`budget` 已预先扣除静态 `FLOW` 份额。边界钳制与激活上限通知通过 `diagnostic` 回调送达。\n\n- **显式流态（`CONTINUOUS` 与 `PULSE`）**：`IN` 信道恒为连续流；LIF 累积器发放离散脉冲；有限带宽内部管道将流平滑为连续流；携未解封余量或脉冲来源关闭 `OUT(concept)` 信道时发出脉冲。\n- **按带宽切片的边界信道**：`inChannelOpen` 与 `outChannelOpen` 设定有效信道带宽 $B_{\\text{eff}} \\in [0, +\\infty]$（默认 $+\\infty$；显式 $0$ 保持缓冲密封）、可选 `outLocus` 更新或即时关闭请求。在 `IN` 上，`inChannelOpen` 接收 0 基 `entryIndex` 与 `entryCount`，`inChannelStep` 接收的 `budget` 在 $\\Delta\\tau = 0$ 时为 $0$，否则为 $B_{\\text{eff}} \\cdot \\Delta\\tau$（无界时为 $+\\infty$）。在 `OUT(concept)` 上，记 $t_{\\text{avail}} \\in [0, \\Delta\\tau]$ 为信道本步可用窗口（步初复位时对携带先前正缓冲的开放信道置为 $\\Delta\\tau$，否则置为 $0$，并在开启或续充时按到达令牌裁剪后的剩余步长扩展为 $\\max(t_{\\text{avail}}, \\min(t_{\\text{rem}}, \\Delta\\tau))$），记 $D \\ge 0$ 为本步此前累计排放量。核心切片\n\n  $$\\Delta q = \\begin{cases} Q & B_{\\text{eff}} = +\\infty, \\\\ \\min(Q, \\max(0, B_{\\text{eff}} \\cdot t_{\\text{avail}} - D)) & B_{\\text{eff}} < +\\infty, \\end{cases}$$\n\n  在内部预分流 `FLOW`，并仅将扣除 `FLOW` 后的 `budget` $= (1 - W_{\\text{flow}})\\,\\Delta q$ 交付给 `outChannelPulse`（瞬时 `PULSE` 且 $B_{\\text{eff}} = +\\infty$，无 $\\Delta\\tau$）或 `outChannelStream`（连续流及有限带宽载体）。当 $\\Delta\\tau = 0$ 时，有限带宽传输容量为 $0$，而无界瞬时工作与宿主显式关闭仍可执行。单次 `outChannelPulse` 或 `outChannelStream` 结算中返回的命中增益钳制至 $[0, +\\infty)$，若单次回调内总和超过 $1$ 则按比例归一化（绝不跨多次回调累加归一化）。\n- **排空与取消时的成对关闭**：自然终止与显式取消使每个已开启的 `IN` 与 `OUT(concept)` 信道与 `inChannelClose`、`outChannelClose` 1:1 配对。显式取消时，全部正持仓余量排空至 `cancelled` 账目列并通知可选的拓扑无关 `cancelResidual` 回调。\n- **Locus 上下文隔离（$x_{\\text{in}} \\perp x_{\\text{out}}$）**：`inLocus` 记录上游到达上下文，`outLocus` 为世界自有的输出上下文，可在开启与步进回复中经 `newOutLocus` 更新。未显式设置前 `outLocus` 默认跟随 `inLocus`；更新 `outLocus` 仅作用于输出分支，不修改 `inLocus`。终端 `OUT(NONE)` 交付只读观测两者而不修改信道状态。\n- **不可拒收终端耗散**：`OUT(NONE)` 交付不经过 `outChannelOpen` 与 `outChannelClose`，直接抵达 `outChannelPulse`（离散溢出）或 `outChannelStream`（持久连续汇每流来源每步一次逻辑合并刷新），不携带概念 ID；适配器返回的任意回复字段均被忽略。")),
  ("OGMR.theorem_coupled_continuous_system_invariance", (
      "耦合连续世界半群不变性",
      "考虑按二参数半群流演化的连续目标世界 $W$，与恒定消耗比例 $c_{\\text{ratio}} \\in [0, 1]$ 及归一化命中增益的开放带宽密封信道耦合。将任意区间切分为 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 保持终态世界、最终信道缓冲以及累计 `FLOW`、消耗量、各目标 `MATCH` 与 `REST` 总量不变，同时满足逐子步带宽合规性（$\\le b \\cdot \\Delta\\tau_i$）与开放系统守恒。")),
  ("OGMR.MetaTheorems.contract_joint_satisfiability_witnesses", (
      "核心与世界契约联合可满足性",
      "静态图校验、降阶 Core IR 良类型性、初始执行与 `ChannelId` 不变式、对称且尺度不变的 Locus 合并以及未绑定概念的量纲一致性联合可满足。")),
  ("OGMR.SymmetricMergeLoci", (
      "Locus 上下文空间与 $N$ 元合并律",
      "多路测度流汇聚至共享标量池（LIF 累积器、有限带宽内部管道或连续 `OUT` 信道的到达上下文 `inLocus`）时，核心携正标量权重 $\\{(x_i, w_i)\\}_{i=1}^N$ 调用 `mergeLoci`。\n\n三条性质共同约束 Locus 合并：\n\n1. **权重尺度不变性（0 次齐次性）**：将全部权重同乘任意 $\\lambda > 0$ 不改变合并结果：$M((x_1, \\lambda w_1), \\dots, (x_N, \\lambda w_N)) = M((x_1, w_1), \\dots, (x_N, w_N))$。全引擎单位缩放齐次性依赖此性质。\n2. **可选置换对称性**：自定义 `mergeLoci` 实现可额外保持对加权输入顺序置换的不变性。\n3. **默认最大权重首现选择器**：未提供自定义 `mergeLoci` 回调时，核心采用默认最大权重首现选择器，选取权重最大的条目并在权重相等时确定性取首次出现的条目（具备尺度不变性，平局时依赖输入顺序）。")),
  ("OGMR.maxWeightLocus_mem_and_max", (
      "默认最大权重 Locus 选择",
      "对任意非空加权 Locus 列表，默认最大权重首现选择器返回属于输入列表且权重达到全局最大值的条目。")),
  ("OGMR.maxWeightLocus_first_tie_break", (
      "首现打破平局",
      "当首项条目在全部输入条目中达到最大权重时，默认最大权重首现选择器确定性地选择该首项。")),
  ("OGMR.engine_resolvePoolLocus_exact_trace", (
      "$N$ 元 `mergeLoci` 调用次数",
      "向有限带宽内部管道缓存流入仅追加原始加权 Locus，不调用适配器回调。管道零排放时不调用合并回调；正排放（$\\Delta q > 0$）以及任意池化 Locus 合并时，0 或 1 项正权重无需回调，2 项及以上正权重携完整正权重列表调用 1 次 `mergeLoci`。")),
  ("OGMR.DimensionallySoundUnbound", (
      "未绑定概念的量纲一致性",
      "测度白名单为空的概念可实例化在携带任意自定义测度与单位的节点上。为在单位缩放（$m \\mapsto \\lambda m, \\lambda > 0$）下保持物理一致，实现未绑定概念的适配器对标量输出满足正一次齐次性：\n\n- 在 `outChannelOpen` 中将 `topologyBandwidth` 按 $\\lambda$ 缩放时，所选有效带宽按 $\\lambda$ 缩放，而世界状态、`outLocus` 更新与关闭决策保持不变；\n- 在 `outChannelPulse` 或 `outChannelStream` 中将 `budget` 按 $\\lambda$ 缩放时，`consumed` 按 $\\lambda$ 线性缩放，而世界状态、`outLocus` 更新、`matchList` 命中与增益及关闭决策保持不变。")),
  ("OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant", (
      "尺度不变适配器定律的可满足性",
      "采用默认最大权重首现选择器的线性直通适配器对任意未绑定概念与有理消耗比例 $k$ 同时满足尺度不变的 Locus 合并与正一次齐次性。")),
  ("OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant", (
      "全引擎单位缩放齐次性",
      "将所有测度统一按任意 $\\lambda > 0$ 缩放（$m \\mapsto \\lambda m$）在 `FIXED` 与 `EXACT_SUBSTEP` 两种模式下均与整套运行时引擎交换。相对微尘阈值（基于无量纲 `quantumEpsilon`）、边分配与控制体划分均按 $\\lambda$ 线性缩放。任意满足尺度不变 Locus 合并的适配器均与其 $\\lambda$ 缩放对应物规范配对，使单步、多步调度与取消产出相同的目标世界状态与按 $\\lambda$ 缩放的执行状态。")),

  -- §4 Deterministic Four-Stage Tick Pipeline & Lifecycle
  ("OGMR.MeasureLedger", (
      "开放系统守恒账本与执行不变式",
      "运行时为已编译词典中的每种测度 $m$ 维护六个累计非负边界与转换列（`inflow`、`convIn`、`convOut`、`absorbed`、`unhandled` 与 `cancelled`）。瞬时持仓（`held`）直接由节点累积器、有限带宽内部管道、开放输出信道缓冲与在途令牌实时求和计算：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{held}(m) + \\text{unhandled}(m) + \\text{cancelled}(m) + \\text{convOut}(m)$$\n\n每个执行实例由三项抽象运行时配置参数决定：\n\n- `StepMode`（`FIXED` 或 `EXACT_SUBSTEP`）：选择对整步统一求值 LIF 累积与衰减（`FIXED`），或沿步内跨阈时刻与连续活动区间边界按时间顺序推进（`EXACT_SUBSTEP`）；\n- `quantumEpsilon`（$\\varepsilon \\ge 0$）：无量纲相对微尘截断比，用于将至少经过 $|V|$ 次零延迟跳的次阈值环碎片及上游枯竭的次阈值 LIF 余量（低于参考尺度的 $\\varepsilon$ 倍）刷出；\n- `maxActivationsPerStep`：单步激活额度上限，限制同步级联与 Stage 2 派发次数；额度耗尽而仍有未完成任务时安全暂停本步并通过 `diagnostic` 发出 `ACTIVATION_LIMIT_HIT`，不破坏守恒。")),
  ("OGMR.engine_stepRun_preserves_inv", (
      "单步保持执行不变式",
      "每次步进均保持执行不变式：对照实时物理 `held` 的逐测度开放系统守恒、全部累积器/缓冲/待刷新耗散信道的非负性、已关闭输出信道缓冲归零，以及正整数无碰撞的 `ChannelId` 分配。")),
  ("OGMR.engine_runStepsCore_global_lyapunov_bound", (
      "全局热力学李雅普诺夫界",
      "对任意已编译词典、降阶 Core IR 图、目标世界、任意适配器、配置与有限多步调度，词典的正 Bellman-Ford 估值 $V : M \\to \\mathbb{Q}_{>0}$ 对实时物理 `held` 强制成立全局热力学李雅普诺夫不等式：$\\sum_{m \\in M} V(m)(\\text{absorbed}(m) + \\text{held}(m) + \\text{unhandled}(m) + \\text{cancelled}(m)) \\le \\sum_{m \\in M} V(m)\\,\\text{inflow}(m)$。系统内部与流出的估值加权测度总量永不超过估值加权流入总量。")),
  ("OGMR.ledger_primitives_monotone", (
      "累计账本计数器单调性",
      "五类原子记账转移（外部流入、终端未处理耗散、取消余量排空、世界动作结算与测度转换）在全部六个累计列（`inflow`、`absorbed`、`unhandled`、`cancelled`、`convIn`、`convOut`）上均单调不降。")),
  ("OGMR.engine_createRunCore_zero_callbacks", (
      "首步前的初始执行状态",
      "首步开始前，已初始化的执行实例处于 `ACTIVE` 状态，不发出任何适配器回调且目标世界状态不变：自动 `IN` 入口尚未开启，无开放或缓冲信道，`ChannelId` 计数器自 `1` 起计，已记录 `runId` 与 `sourceTag`，且全部测度账本列初始化为零。")),
  ("OGMR.engine_cancelRun_zero_residual", (
      "零残差取消守恒",
      "取消活跃执行实例会将全部物理持仓测度排空至零并原子转入 `cancelled` 账目列，同时保持其余账本列不变，使六列守恒方程以零物理残差闭合。")),
  ("OGMR.engine_autoIn_reopen_zero_callbacks", (
      "首步自动 `IN` 开启的幂等性",
      "首步完成初始化后，后续步的 Stage 0 自动入口开启为空操作（不再发出额外 `inChannelOpen` 回调，也不改变状态）；已开启的 `IN` 信道继续在每步通过 `inChannelStep` 参与演化。")),
  ("OGMR.engine_openAutoInStep_exact_trace", (
      "自动 `IN` 开启轨迹与 Locus 隔离",
      "开启每条自动 `IN` 入口发出 1 次 `inChannelOpen` 回调，携带 0 基规范 `entryIndex`、入口总数 `entryCount`、推导出的只读 `topologyBandwidth` 与初始 `inLocus`。若回复给出负有限带宽，运行时通过 `diagnostic`（携 `sourceTag`）发出 `BANDWIDTH_CLAMPED` 并将有效带宽钳制为 $0$。若请求即时关闭，则携解析后的输出 Locus 发出 `inChannelClose(BY_WORLD)` 并标记信道关闭。新建信道将 `inLocus` 固定为初始 Locus、保存钳制后的有效带宽、将 `outLocus` 初始化为 `newOutLocus`（默认 `inLocus`），并将 `ChannelId` 计数器加 `1`。")),
  ("OGMR.engine_stepInChOne_exact_trace", (
      "Stage 1 `IN` 步进轨迹与钳制",
      "在任意步长 $\\Delta\\tau \\ge 0$（含 `budget = 0` 的 $\\Delta\\tau = 0$）下步进开放 `IN` 信道时，发出 1 次携带 `inLocus`、`outLocus` 与带宽切片 `budget`（$\\Delta\\tau = 0$ 时为 $0$，否则为 $B_{\\text{eff}} \\cdot \\Delta\\tau$，无界时为 $+\\infty$）的 `inChannelStep` 回调；当且仅当上报供给超出 $[0, \\text{budget}]$（或无界时为负）时通过 `diagnostic` 发出 `SUPPLIED_CLAMPED`；当且仅当请求关闭时发出 `inChannelClose(BY_WORLD)`。该测度的累计流入增加钳制后的供给量，同时各信道的 `inLocus` 保持不变。")),
  ("OGMR.stepRunCore", (
      "四阶段步进流水线",
      "每一步按非负时长 $\\Delta\\tau \\ge 0$ 通过四阶段流水线推进活跃执行实例：\n\n- **Stage 0（初始化与准备）**：若自动 `IN` 入口尚未开启，按规范拓扑序经 `inChannelOpen` 开启（接收可选有效带宽 $B_{\\text{eff}} \\in [0, +\\infty]$、可选初始 `outLocus` 或即时关闭请求）；初始化完成后后续步跳过自动入口开启。复位单步信道步进标志、单步累计排放计数器（$D \\leftarrow 0$）、节点衰减时钟及可用窗口 $t_{\\text{avail}} \\in [0, \\Delta\\tau]$（对携带先前正缓冲的开放 `OUT(concept)` 信道与正积压内部管道置 $t_{\\text{avail}} = \\Delta\\tau$，其余置 $0$），清零待刷新 `OUT(NONE)` 累积量，并将跨步残留令牌的剩余时长截断至 $\\Delta\\tau$（其活动跨度同步截断至该剩余时长）。随后解算残留工作的初始零延迟级联，在待处理令牌消耗激活额度前优先发放已达阈值的 LIF 累积器。\n- **Stage 1（外部流入与输入级联）**：在任意 $\\Delta\\tau \\ge 0$（含 `budget = 0` 的 $\\Delta\\tau = 0$）下经 `inChannelStep` 步进每条开放 `IN` 信道，将上报的 `supply` 钳制至 $[0, \\text{budget}]$（无界时 $[0, +\\infty)$），以 `CONTINUOUS` 令牌将正量外部测度注入入口节点，并保持上游 `inLocus` 与世界自有 `outLocus` 隔离。在 `FIXED` 模式且 $\\Delta\\tau > 0$ 时施加整步 LIF 衰减，随后解算零延迟输入级联。\n- **Stage 2（因果波、按带宽切片结算与耗散汇刷新）**：按凝聚 DAG 因果秩顺序推进就绪的有限带宽内部管道（仅 $\\Delta\\tau > 0$）与具正缓冲的开放 `OUT(concept)` 信道，每次派发后解算零延迟级联。内部管道在注水期累积加权 Locus，仅在正排放且至少存在两条正权重记录时调用 1 次 `mergeLoci`。每条 `OUT(concept)` 信道依据有效带宽 $B_{\\text{eff}}$、可用窗口 $t_{\\text{avail}} \\in [0, \\Delta\\tau]$ 与本步先前累计排放量 $D$（依世界—适配器边界律）从缓冲 $Q$ 切片 $\\Delta q$，内部预分流 `FLOW` 后将扣除 `FLOW` 后的 `budget` 交付给 `outChannelPulse`（瞬时 `PULSE` 且 $B_{\\text{eff}} = +\\infty$，无时长参数，以 `DEPLETED` 关闭）或 `outChannelStream`（连续流及有限带宽载体），并保持 `inLocus` 与 `outLocus` 隔离。持仓信道（结算后保持开放且仍有正缓冲）每步至多步进一次；已排空信道在同一时间步内只要无界（$B_{\\text{eff}} = +\\infty$）或当前可用窗口余量 $B_{\\text{eff}} \\cdot t_{\\text{avail}} - D > 0$ 即可参与收缩环重访，并受激活额度与 `quantumEpsilon` 约束。当前可用窗口容量已耗尽（$D > 0$ 且 $D \\ge B_{\\text{eff}} \\cdot t_{\\text{avail}}$）的有限带宽信道在窗口仍处耗尽状态期间被跳过且不再扣减（超额保留于缓冲）；而后续具更大剩余时长的到达可在已排空信道上扩展 $t_{\\text{avail}}$（同时保持结算后持仓信道的单步规则不变）。零时长拒收与零消耗 `MATCH` 交付记录已访问动作节点与 Locus 以防止零时长活锁。因果波结束后，解算剩余级联，在 `EXACT_SUBSTEP` 模式且 $\\Delta\\tau > 0$ 时施加尾部 LIF 衰减，对每条具正待刷出量的开放持久连续 `OUT(NONE)` 汇按流来源每步执行 1 次逻辑合并 `outChannelStream` 刷新，并在激活额度耗尽且仍有未完成工作时通过 `diagnostic` 报告 `ACTIVATION_LIMIT_HIT`。\n- **Stage 3（排空关闭与终止）**：已排空的离散 `OUT(concept)` 信道立即以 `outChannelClose(DEPLETED)` 关闭。已排空的连续 `OUT(concept)` 信道当且仅当 $\\Delta\\tau > 0$ 且满足以下任一条件时以 `outChannelClose(DEPLETED)` 关闭：不再可能有后续馈入（无开放 `IN` 信道、无正积压内部管道、无正缓冲开放 `OUT(concept)` 信道、且无上游截断或待处理工作），或该信道本步未被馈入且无上游截断（无激活上限命中、无待处理令牌、无就绪 LIF 节点）；零时长步进（$\\Delta\\tau = 0$）因此使开放连续 `OUT(concept)` 信道免于常规排空关闭。空的持久 `OUT(NONE)` 汇在无活跃源（含带电荷的漏出型 LIF 累积器）时，或在 $\\Delta\\tau > 0$ 且本步未被馈入且无上游截断时内部静默退场。最后，在排空关闭与空汇退场之后评估保活活性；若无任何保活工作，将剩余无漏死态累积器余量经 `outChannelPulse` 刷入终端 `OUT(NONE)` 并转入 `FINISHED`。\n\n在 `EXACT_SUBSTEP` 模式下，连续令牌携带步内活动子区间，而脉冲跨度为零；子步按次阈值脉冲、LIF 跨阈时刻与输入起止边界的时间顺序推进，平局优先选择无上游待处理令牌的节点，再优先直接事件而非被动边界。在正衰减区间上，漏出型次阈值 LIF 在上游活跃时按衰减模型正常衰减，上游枯竭且衰减后余量低于相对微尘界时则刷空。")),
  ("OGMR.engine_runSteps_preserves_inv", (
      "多步保持执行不变式",
      "在任意有限多步调度与介入的目标世界状态更新下，执行不变式跨所有步进始终保持。")),
  ("OGMR.engine_lifecycle_preserves_channelIdInv", (
      "步进与取消下的 `ChannelId` 不变式",
      "步进与取消均保持 `ChannelId` 不变式：所有已分配信道 ID 均为正整数、小于下一分配计数器且两两互异。")),
  ("OGMR.engine_dt_zero_preserves_channels", (
      "零时长步进的连续信道保活",
      "在零时长步进（$\\Delta\\tau = 0$）下，Stage 3 仅通过 `outChannelClose(DEPLETED)` 关闭已排空的离散 `OUT(concept)` 信道，使所有开放的连续 `OUT(concept)` 信道免于常规排空关闭并保持不变。空的持久 `OUT(NONE)` 汇在 Stage 3 不发出回调；只要存在任意活跃源（开放 `IN` 信道、离散排空关闭后仍开放的 `OUT(concept)` 信道、非空内部管道、激活额度截断、待处理令牌、就绪 LIF 节点或带电荷的漏出型 LIF 累积器），这些持久汇即保持存活，无活跃源时才在内部静默退场。若不存在已排空的开放离散 `OUT(concept)` 信道且存在活跃源，Stage 3 关闭为空操作且不发出回调。")),
  ("OGMR.engine_stepRunCore_finite_bandwidth_compliance", (
      "单步总有限带宽合规性",
      "在活跃执行实例上执行完整一步（含 Stage 2 任意次收缩环重访与续充）后，每条具备有限有效带宽 $B_{\\text{eff}} < +\\infty$、可用窗口 $t_{\\text{avail}} \\in [0, \\Delta\\tau]$ 与本步累计排放量 $D$ 的 `OUT(concept)` 信道均满足 $0 \\le D \\le B_{\\text{eff}} \\cdot t_{\\text{avail}} \\le B_{\\text{eff}} \\cdot \\Delta\\tau$。当前可用窗口容量已耗尽（$D > 0$ 且 $D \\ge B_{\\text{eff}} \\cdot t_{\\text{avail}}$）的有限带宽信道，在该窗口仍处耗尽状态期间被 Stage 2 跳过且不再额外扣减（超额保留在缓冲中）；而同一步内携带更大剩余时长的后续到达可在未持仓的已排空信道上扩展 $t_{\\text{avail}}$（同时保持结算后带正缓冲持仓信道的单步规则不变）。")),
  ("OGMR.MetaTheorems.stage2_causal_rank_strict_order", (
      "因果波推进序、队列与子步精度",
      "Stage 2 中，就绪的有限带宽内部管道与开放输出信道按凝聚强连通分量（SCC）DAG 的确定性因果秩顺序推进：\n\n1. 跨任意连接两个不同 SCC 的正权重边 $(u \\to v)$，拓扑秩递增（$r(u) < r(v)$）。因此 $u$ 处的输出信道（秩 $2r(u)$）先于出边管道 $u \\to v$（秩 $2r(u) + 1$），后者又先于 $v$ 处的任意输出信道或出边管道（秩 $\\ge 2r(v)$）。\n2. 有限带宽内部管道具备 Stage 2 派发资格，当且仅当 $\\Delta\\tau > 0$、本步尚未派发、其缓冲为正（$q > 0$）且其可用时长为正（$t_{\\text{avail}} > 0$）。就绪候选列表按顺序汇总合格内部管道（依管道列表序，键 `(2r(u) + 1, 1)`）与就绪的开放 `OUT(concept)` 信道（依信道列表序，键 `(2r(u), 0)`）。每次 Stage 2 派发选择字典序键 `(rank, priority)` 最小的候选，键相同时确定性取就绪列表中首次出现的候选。\n3. 在 `EXACT_SUBSTEP` 模式下，待处理 LIF 事件按最早事件时刻（最大剩余步长）推进；同时刻平局按以下顺序确定性决胜：（a）无上游待处理令牌的节点优先，（b）直接事件（脉冲或跨阈）优先于被动窗口结束边界，（c）队列顺序靠前者优先；同一 LIF 节点上同一起始时刻的离散脉冲优先于连续流。\n4. 对 $\\Delta\\tau > 0$ 与正流入 $I > 0$ 的步内 LIF 跨阈：当 $\\gamma = 0$ 且 $\\Theta \\in [a_0, a_0 + I\\Delta\\tau]$ 时线性跨阈时刻解析求得；当 $\\gamma > 0$ 且衰减求值器在区间两端夹住 $\\Theta$（起点低于 $\\Theta$、终点不低于 $\\Theta$）时，有理数参考求值器的 32 步有理二分将 $\\tau_0 \\in [0, \\Delta\\tau]$ 夹逼在宽度 $\\Delta\\tau / 2^{32}$ 内。")),
  ("OGMR.MetaTheorems.two_stage_skorokhod_semigroup", (
      "串联管道半群不变性",
      "两条有限带宽管道 $Q_1(b_1) \\to Q_2(b_2)$ 在常定流入 $I$ 下串联运行时，对任意时间切分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 满足两级半群不变性：依次执行两个子步所得累计下游输出与两级最终缓冲与整步执行 $\\Delta\\tau_1 + \\Delta\\tau_2$ 相同。")),
  ("OGMR.engine_stepOneIntBuf_exact_law", (
      "Stage 2 内部管道切片律",
      "每条有限带宽内部管道在相继常速率区间上对跨步积压与本步新到达执行 Skorokhod 先注水后切片积分，并在积压排空边界切分排放。正排放时解析一次池化 Locus、发射分段令牌、扣减管道缓冲并清空本步到达列表；步初复位时仅先前有正积压的管道获得整步排空窗口。")),
  ("OGMR.bisectLifCrossing_bounds_and_zero_leak_exact", (
      "步内 LIF 跨阈与 32 步夹逼",
      "在 `EXACT_SUBSTEP` 模式下，对任意步长 $\\Delta\\tau \\ge 0$，步内 LIF 跨阈计算返回 $\\tau_0 \\in [0, \\Delta\\tau]$。在 $\\Delta\\tau > 0$ 且传入连续供给 $A > 0$ 时：当无漏（$\\gamma = 0$）且 $a_0 \\le \\Theta \\le a_0 + A$ 时，$\\tau_0$ 满足线性跨阈方程 $a_0 + A \\cdot (\\tau_0 / \\Delta\\tau) = \\Theta$（除以 $\\Delta\\tau$ 要求 $\\Delta\\tau > 0$）；当 $\\gamma > 0$ 且所配置衰减求值器在区间两端夹住跨阈点（起点低于 $\\Theta$、终点不低于 $\\Theta$）时，32 步有理二分将跨阈点夹逼在 $[0, \\Delta\\tau]$ 内宽度不超过 $\\Delta\\tau / 2^{32}$ 的区间中。")),
  ("OGMR.engine_splitHeadToken_exact", (
      "子步队头令牌切分",
      "将待处理令牌切出大小为 $a_1 \\in [0, a]$ 的首段时，首段获得量 $a_1$ 与剩余时长 $\\tau_0$（连续跨度为 $\\tau_0$，脉冲为 $0$）。若 $a_1 = a$ 则不生成尾段；否则尾段携带余量 $a - a_1$ 与未消耗的连续活动时长，保持总测度守恒。")),
  ("OGMR.engine_coalesceHeadTokens_exact", (
      "平行边令牌合并",
      "合并兼容的平行边待处理令牌时，保持目标节点、测度与连续/脉冲类别，累加合并量，并取剩余时长与活动跨度的最大值。连续 LIF 输入仅在两端活动窗口一致且拒绝记录是否为空一致时合并。")),
  ("OGMR.engine_worldOut_coalesce_dust", (
      "输出令牌合并的循环边界与参考尺度",
      "在世界动作节点上，平行令牌仅在同处于循环跳数阈值（$\\ge |V|$）的同一侧时合并，使无环令牌免受循环微尘截断影响。合并后的令牌取所有合并项参考尺度的最大值，使同尺度平行分流保持参考尺度不变。")),
  ("OGMR.engine_zero_step_no_internal_transfer", (
      "激活截断后的零时长续步",
      "从任意活跃执行实例（含因激活上限暂停的实例）执行零时长步进（$\\Delta\\tau = 0$）时，有限带宽传输容量为零，不执行有限带宽内部管道转移；瞬时零延迟工作与显式信道关闭仍可运行。")),
  ("OGMR.engine_stepRunCore_finished_exact_conservation", (
      "终止、保活、次微尘保护与循环截断",
      "活跃执行实例自然转入 `FINISHED` 时，全部边界信道（`IN`、`OUT(concept)` 与 `OUT(NONE)`）均已关闭，全部物理缓冲与累积器归零（`held = 0`），且词典中每种测度 $m$ 的开放系统账本零残差闭合（未取消运行中 $\\text{cancelled}(m) = 0$）：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{unhandled}(m) + \\text{cancelled}(m) + \\text{convOut}(m)$$\n\n为在含零时长环路的图上既保证终止又不丢失跨阈发放，OGMR 区分新鲜累积量（clean charge）与在零时长结算中被拒的测度。路由器与 LIF 累积器同时追踪各节点的新鲜余额与零时长拒绝记录，使被拒测度无法无限空转，同时新流入仍可正常触发发放。")),
  ("OGMR.engine_stage3_keepAlive_and_flush", (
      "Stage 3 保活与死态刷出",
      "在 Stage 3 末次活性检查（位于排空信道关闭与空 `OUT(NONE)` 汇退场之后）中，只要存在任意保活条件（已取消状态、任一开放信道、非空内部管道、带电荷的漏出型累积器，或 `ACTIVATION_LIMIT_HIT` 截断后残留的待处理令牌与就绪 LIF 节点），活性检查不做进一步变更（使活跃执行实例保持活跃）。所有保活条件清除后，末次检查将剩余无漏死态累积器刷入 `OUT(NONE)` 并转入 `FINISHED`，使全部信道关闭、全部累积器清零且 `held = 0`。")),
  ("OGMR.engine_lif_trickle_protection_exact", (
      "活跃上游下的次微尘 LIF 保护",
      "跨越正衰减区间时，只要存在活跃上游供给，次阈值漏出型 LIF 累积器即使当前电荷低于相对微尘界也仅扣除衰减模型损耗。当无活跃上游且配置了正相对微尘界时，低于截断界的衰减余量刷为零，两种情形均更新节点衰减时钟。")),
  ("OGMR.engine_final_decay_dust", (
      "全积分后的死上游微尘清除",
      "在正时长 `EXACT_SUBSTEP` 步进中，即使先前子步已用尽节点的整步衰减额度，末次衰减遍历仍会将无活跃上游且低于相对微尘界的漏出型次阈值 LIF 累积器刷空。")),
  ("OGMR.engine_quantumEpsilon_cycle_vs_dag", (
      "循环微尘截断与 DAG 保护",
      "在无环路径（少于 $|V|$ 次零延迟跳）上，相对微尘截断永不触发，从而在 DAG 上保留任意微小切片。一旦令牌达到至少 $|V|$ 次零延迟跳、配置了正 `quantumEpsilon`（$\\varepsilon > 0$）且测度量小于 $\\varepsilon \\cdot S_{\\text{ref}}$（相对其参考尺度 $S_{\\text{ref}}$），路由器即将其整体刷入 `OUT(NONE)` 并移出队列。")),
  ("OGMR.engine_clean_firing_progress", (
      "发放节点的局部新鲜量递减",
      "每次正量 LIF 发放均减小发放节点为正的新鲜累积量余额（脉冲超过该余额时钳制为零）。")),
  ("OGMR.engine_bridge_rejection_history", (
      "跨阈桥接的拒绝记录继承",
      "LIF 累积器无剩余新鲜量后，经单位权重无穷带宽桥发出的任意脉冲均继承其零时长拒绝记录，且清空累积器会清除该记录。")),
  ("OGMR.engine_mergeRejections_mem_iff", (
      "拒绝记录合并取并集",
      "向 LIF 累积器合并两份正量流入时，合并后的拒绝记录为两路输入拒绝记录的并集（相比之下，连续 `OUT` 信道续充时，只要任一路贡献的拒绝记录为空，即清除拒绝记录以允许再次尝试）。")),
  ("OGMR.engine_accumulate_rejected_clean_zero", (
      "被拒流入保持零新鲜累积量",
      "将先前被拒的令牌积分入新鲜量为零的 LIF 累积器时，其新鲜余额保持为零。")),
  ("OGMR.engine_fire_totalCleanCharge", (
      "LIF 发放时的全局新鲜量单调性",
      "LIF 发放永不增加任何测度的总新鲜量，脉冲超过节点新鲜余额时剥离所发射令牌的新鲜额度，并在新鲜与被拒混合脉冲上减小总新鲜量。")),
  ("OGMR.engine_route_totalCleanCharge", (
      "路由时的全局新鲜量单调性",
      "经无状态路由器转发令牌在边分流、有限带宽管道与循环微尘截断下永不增加任何测度的总新鲜量。")),
  ("OGMR.engine_accumulate_totalCleanCharge", (
      "LIF 积分时的全局新鲜量单调性",
      "将令牌积分入 LIF 累积器永不增加任何测度的总新鲜量，无新鲜额度的令牌使全部新鲜余额保持不变。")),
  ("OGMR.engine_cancelRun_exact_trace", (
      "立即取消、控制体持仓与关闭解封",
      "取消活跃执行实例会将其转入 `CANCELLED` 并关闭全部开放 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道。每条原开放 `IN` 信道收到 1 次 `inChannelClose(CANCELLED)` 回调，每条原开放 `OUT(concept)` 信道收到 1 次携其实时 `inLocus`、`outLocus` 与钳制参数的 `outChannelClose(CANCELLED)` 回调，而持久连续 `OUT(NONE)` 汇在内部静默退场且不调用 `outChannelClose`。紧接着，运行时按规范确定性四阶段顺序（输出信道缓冲、节点累积器、有限带宽内部管道与待处理令牌）排空全部正量持仓测度，为每个正余量槽位发出 1 次携 `(measureId, amount, locus, sourceTag)` 载荷的逻辑 `cancelResidual` 事件，将排空总量转入各测度的 `cancelled` 账目列，并将全部物理存储清零（`held = 0`）。取消期间不发出开启、步进、`mergeLoci` 或 `diagnostic` 回调，且对每种测度 $m$，排空余量之和等于取消前的 `held` 总量。")),
  ("OGMR.engine_controlVolume_hold_and_close_unseal_exact", (
      "控制体持仓密封与关闭解封",
      "结算按时间步进的活跃 `OUT(concept)` 信道（连续信道或有限带宽脉冲载体）遵循持仓密封与关闭解封律。当其按带宽切片的排放量为 $\\Delta q = 0$（如零带宽持仓 $B_{\\text{eff}} = 0$，或有限 $B_{\\text{eff}}$ 下可用窗口 $t_{\\text{avail}} = 0$）且 `outChannelStream` 保持信道开放并具正缓冲时，信道保持开放且全部缓冲密封，其余执行缓冲与账本保持不变，Stage 2 在本步余下阶段跳过该信道。当 `outChannelStream` 请求关闭时，信道关闭、余量缓冲归零且本步不再步进；若 $\\Delta q = 0$，则吸收量为零，全部密封缓冲直接解封至 `MATCH` 与 `REST`。")),
  ("OGMR.engine_settleOutChAt_exact_trace", (
      "Stage 2 控制体 `OUT` 结算轨迹",
      "在可用窗口 $t_{\\text{avail}} \\in [0, \\Delta\\tau]$ 与本步先前累计排放量 $D$ 上结算活跃 `OUT(concept)` 信道时，按有效带宽 $B_{\\text{eff}}$ 切片 $\\Delta q$（当前可用窗口容量已耗尽即 $D > 0$ 且 $D \\ge B_{\\text{eff}} \\cdot t_{\\text{avail}}$ 时不再扣减额外有限带宽，而后续具更大剩余时长的到达可在未持仓的已排空信道上扩展 $t_{\\text{avail}}$），内部预分流 `FLOW` 后发出 1 次仅携带扣除 `FLOW` 后 `budget`、`inLocus` 与 `outLocus`（不暴露任何下游出口权重）的概念步进回调：对瞬时 `PULSE` 且 $B_{\\text{eff}} = +\\infty$ 派发 `outChannelPulse`（无时长参数），其余派发 `outChannelStream`（传入 $t_{\\text{avail}}$）。随后依次发出经 `diagnostic` 送达的钳制通知（`CONSUMED_CLAMPED`、`MATCH_GAIN_CLAMPED`，携 `sourceTag`）、终端 `OUT(NONE)` 溢出回调（不嵌套概念步进）以及关闭时的 `outChannelClose`（`outChannelPulse` 恒为 `DEPLETED`，`outChannelStream` 当且仅当请求关闭时为 `BY_WORLD`）。信道的 `inLocus` 保持不变，`outLocus` 按回复中的 `newOutLocus` 更新，累计吸收量递增钳制后的 `consumed`，本步排放计数器 $D$ 递增 $\\Delta q$。")),
  ("OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick", (
      "终端耗散汇、状态守卫与越界钳制",
      "连续未处理耗散（LIF 衰减漏出、连续转换损耗或未连边的连续 `MATCH`/`REST` 溢出，包括立即被拒的连续 `OUT` 交付产生的未分配 `REST` 溢出）按流来源共享一条持久终端 `OUT(NONE)` 流，不调用 `outChannelOpen` 或 `outChannelClose`。每次注入复用活跃 `OUT(NONE)` 信道 ID，并贡献裁剪至剩余步长窗口的活动时长。\n\n对立即被拒的离散脉冲，正量 `REST` 溢出改为直接发出 1 次携新逻辑 `ChannelId` 的逻辑离散耗散事件（`outChannelPulse`），不调用 `outChannelOpen` 或 `outChannelClose`。\n\n在 Stage 2 末尾，运行时为每条具正待刷出量的开放持久 `OUT(NONE)` 流按流来源每步发出 1 次逻辑合并的 `outChannelStream` 刷新，跨步保持全部待刷出余额非负，并忽略适配器回复将每条已刷新流清零。")),
  ("OGMR.engine_unhandled_unrefusable_firewall", (
      "`OUT(NONE)` 回复无关性",
      "终端 `OUT(NONE)` 交付构成不可拒收耗散汇。无论适配器在终端 `outChannelPulse` 或 `outChannelStream` 耗散回调中返回何种回复值（上报消耗量、`newOutLocus`、命中条目或关闭请求），所得 `ChannelId` 计数器与持久 `OUT(NONE)` 汇记账元数据均与适配器回复值无关（离散溢出分配 1 个新逻辑 `ChannelId`）。")),
  ("OGMR.engine_emitUnhandled_discrete_exact_trace", (
      "离散终端耗散轨迹",
      "交付正量离散未处理溢出时，为该正溢出量发出 1 次携新逻辑 `ChannelId`（无概念 `OUT(NONE)`）的逻辑离散耗散事件（`outChannelPulse`），不调用 `outChannelOpen` 或 `outChannelClose`，将逻辑 `ChannelId` 计数器加 `1`，且不改动持久 `OUT(NONE)` 汇。")),
  ("OGMR.engine_flushPersistentUnhandled_firewall_and_trace", (
      "持久耗散汇刷新独立性与轨迹",
      "刷新持久连续 `OUT(NONE)` 汇时，无论适配器返回何种回复值（负值、Locus 修改、命中报告或关闭请求），所得执行状态均相同。每条具正待刷出量的开放持久 `OUT(NONE)` 汇按流来源每步执行 1 次逻辑合并的 `outChannelStream` 刷新，不触发 `outChannelOpen`、`outChannelClose`、`mergeLoci` 或 `diagnostic` 回调。")),
  ("OGMR.engine_unhandled_entry_ledger_exact", (
      "漏出与丢弃的 `unhandled` 记账",
      "LIF 衰减漏出与丢弃未处理或循环截断令牌均按耗散量累加对应测度的 `unhandled` 账目列。")),
  ("OGMR.engine_status_checks_exact", (
      "状态校验与终态拒绝",
      "运行时步进与取消在修改状态或调用任何适配器回调前先校验步长与执行状态：负步长（$\\Delta\\tau < 0$）在任何状态变更或回调前被拒绝；对 `FINISHED` 或 `CANCELLED` 终态实例调用步进或取消被拒绝，且执行实例与目标世界状态保持不变。")),
  ("OGMR.engine_conversion_terminal_trace", (
      "转换损耗的有效活动时长",
      "每一跳测度转换分别将其转换损耗送往终端 `OUT(NONE)` 汇。对连续流，持久汇在不调用 `outChannelOpen` 的情况下记录令牌活动跨度与可用窗口的较小值，并在步末 `outChannelStream` 刷新时报告该流收到的最长待处理跨度。")),
  ("OGMR.engine_router_terminal_trace", (
      "路由余量与微尘的有效活动时长",
      "无状态路由器将未分配权重余量（或在触发循环微尘截断时将整枚令牌）送往对应流的终端 `OUT(NONE)` 汇；连续输入将其裁剪至可用窗口的活动跨度计入步末 `outChannelStream` 刷新所报告的时长。")),
  ("OGMR.engine_blocked_feed_trace", (
      "受阻 `OUT` 输入与终端信道复用",
      "当令牌到达已记录在其零时长拒绝历史中的世界动作节点时，该令牌被消耗而不触发概念回调。正量连续测度在不调用 `outChannelOpen` 的情况下分配或复用该流的持久 `OUT(NONE)` `REST` 汇并携带裁剪后的活动跨度；正量脉冲则为该正溢出量直接发出 1 次携新逻辑 `ChannelId` 的逻辑离散耗散事件（`outChannelPulse`），不调用 `outChannelOpen` 或 `outChannelClose`。")),
  ("OGMR.engine_blocked_pending_trace", (
      "受阻 `OUT` 派发优先于微尘截断",
      "就绪令牌提升与平行边合并后，受阻 `OUT` 令牌优先于循环微尘截断处理，产出与直接受阻投递相同的终端 `OUT(NONE)` 轨迹，并移除该令牌而不开启或步进任何概念信道。")),
  ("OGMR.engine_out_locus_fiber_isolation", (
      "Locus 上下文隔离（`inLocus` 与 `outLocus`）",
      "开启或步进 `IN` 信道以及结算 `OUT(concept)` 信道时，无论适配器返回何种 `newOutLocus`，信道的上游到达上下文（`inLocus`）均保持不变。反之，续充连续 `OUT(concept)` 信道仅更新 `inLocus`，并保留信道的世界自有输出上下文（`outLocus`）。")),
  ("OGMR.engine_normalizeMatches_ratio_exact", (
      "命中增益归一化与比值保持",
      "在单次 `outChannelPulse` 或 `outChannelStream` 结算中，将负命中增益钳制为 $0$ 并归一化保持条目数量不变，且在非负增益之和 $\\le 1$ 时原样保留；当该单次结算上报的正增益之和 $> 1$ 时，按比例归一化在全部非负条目间保持两两比值不变（$g_i' \\cdot g_j = g_j' \\cdot g_i$）。")),
  ("OGMR.engine_stepInChannel_supply_clamped", (
      "Stage 1 `IN` 供给钳制与记账",
      "在任意适配器与任意非负步长 $\\Delta\\tau \\ge 0$ 下，步进开放 `IN` 信道先计算按带宽切片的 `budget`（$\\Delta\\tau = 0$ 时为 $0$，否则为 $B_{\\text{eff}} \\cdot \\Delta\\tau$，无界时为 $+\\infty$），并将 `inChannelStep` 上报的 `supply` 钳制至 $[0, \\text{budget}]$（无界时 $[0, +\\infty)$）。该测度累计流入增加钳制后的供给量而不改动其他测度；正量供给在信道有效 `outLocus` 上注入 1 枚 `CONTINUOUS` 待处理令牌，零供给不注入令牌。跨执行实例全部 `IN` 信道，Stage 1 永不减少任何测度的累计流入。")),
  ("OGMR.engine_diag_bandwidthClamped_on_open", (
      "`BANDWIDTH_CLAMPED` 诊断条件",
      "在有理数运行时参考模型中，在边界信道开启期间（新 `IN` 信道的 `inChannelOpen`，或开启新 `OUT(concept)` 信道而非复用已有连续流时的 `outChannelOpen`），当且仅当适配器返回负有限带宽 $b < 0$ 时，运行时在新分配的 `ChannelId` 上经 `diagnostic` 发出 `BANDWIDTH_CLAMPED`，报告 $b$ 并将信道存储的有效带宽 $B_{\\text{eff}}$ 钳制为 $0$（浮点边界上的 IEEE-754 `NaN` 与 $-\\infty$ 钳制见下方钳制表与 Tier 3）。")),
  ("OGMR.engine_diag_suppliedClamped_on_inStep", (
      "`SUPPLIED_CLAMPED` 诊断条件",
      "在有理数运行时参考模型中，在任意步长 $\\Delta\\tau \\ge 0$（含有限 `budget = 0` 的 $\\Delta\\tau = 0$）的 Stage 1 开放 `IN` 信道步进中，当且仅当适配器在无界预算下上报负 `supply`（钳制为 $0$），或在有限预算下上报超出 $[0, \\text{budget}]$ 的 `supply`（钳制至 $[0, \\text{budget}]$）时，经 `diagnostic` 发出 `SUPPLIED_CLAMPED`（浮点边界上的非有限 IEEE-754 供给见下方钳制表与 Tier 3）。")),
  ("OGMR.engine_diag_activationLimitHit_iff", (
      "`ACTIVATION_LIMIT_HIT` 诊断条件",
      "当且仅当单步激活额度耗尽且 Stage 2 末仍有未完成工作时，经 `diagnostic` 在哨兵信道 `0` 上发出 `ACTIVATION_LIMIT_HIT`（报告所配置的激活上限）。")),
  ("OGMR.engine_diag_outStep_consumed_and_matchGain_exact", (
      "`OUT` 步进钳制诊断条件",
      "在有理数运行时参考模型中，在每次 `OUT(concept)` 信道结算（`outChannelPulse` 或 `outChannelStream`）中，运行时按固定顺序经 `diagnostic` 发出越界钳制通知：当上报消耗量落在 $[0, \\text{budget}]$（相对扣除 `FLOW` 后的 `budget`）之外时发出 `CONSUMED_CLAMPED`；当原始适配器回复包含任意负命中增益（钳制为 `0`），或该单次输出结算内正命中增益之和 $> 1$（按比例归一化至总和为 `1` 并保持两两比值）时发出 `MATCH_GAIN_CLAMPED`。浮点边界上的非有限 IEEE-754 值见下方钳制表与 Tier 3。")),

  -- §5 Non-Normative Illustrative World Scenarios (7 @[ogmr_example] Walkthroughs)
  ("OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact", (
      "场景 1：转换菱形与限流连续传感",
      "三测度词典（`mana`、`fire`、`ice`）经间接转换 `fire → mana → ice` 驱动五节点图。该图含四条无界内部边（$B = +\\infty$）：`mana` 入口直连世界传感节点，传感器将 `MATCH` 路由至 `shock`、`REST` 路由至 `heat`，`heat` 再将 `REST` 路由至 `nova`。限流仅通过在 `outChannelOpen` 中选定的传感器有效带宽 $B_{\\text{eff}}$ 施加。因自动 `IN` 为连续流且无阈值节点介入，无界与有限带宽运行均通过 `outChannelStream` 连续交付，传感器上报零消耗与 `7/10` 命中增益，核心按 $B_{\\text{eff}}$ 切片。\n\n**验证结果**：\n- 首步注入 `100` 单位并关闭时，无界带宽（$B_{\\text{eff}} = +\\infty$）与大有限带宽（$B_{\\text{eff}} = 10^6/\\text{s}$）均通过 `outChannelStream` 交付并产出一致的世界效果（`shock = 56`、`heat = 14`、`nova = 3`，未处理损耗 `21/2 mana`、`3 fire`、`1 ice`，`held = 0`）；\n- 持续连续供给（$10 \\cdot \\Delta\\tau$）下，持久流键保持 `sensor_wet`、`shock` 与 `heat` 跨步开放，各信道仅开启一次；\n- 在 $10/\\text{s}$ 供给下将传感器限流至 $B_{\\text{eff}} = 4/\\text{s}$，在 $1 \\times 1.0$、$2 \\times 0.5$、$4 \\times 0.25$ 及穿插 $\\Delta\\tau = 0$ 调度下产出一致的世界状态（`shock = 56/25`、`heat = 24/25`、未处理 `2/5 mana`）、传感器缓冲 `held = 6` 以及两个复用的持久 `OUT(NONE)` 流 ID。")),
  ("OGMR.Examples.Ex2.ex2b_piercing_verified", (
      "场景 2：弹道载体、多目标穿透与引爆",
      "弹道火球载体从带阈值入口节点接收 `PULSE(100)` 量子：`outChannelOpen` 观测到 `PULSE` 流态并设定有限有效带宽 $B_{\\text{eff}} = 10/\\text{s}$。每步核心从缓冲切片至多 $10 \\cdot \\Delta\\tau$，预分流 `FLOW` 至连续治疗光环，并将其余预算交付 `outChannelStream`，同时在持久 `outLocus` 上追踪实时轨迹（$x_{\\text{in}} \\perp x_{\\text{out}}$）。撞墙、命中敌人或达到最大射程时请求关闭信道，将剩余缓冲以 `PULSE` 解封至 `boom`（`outChannelPulse`）、`OUT(NONE)`（`outChannelPulse`）或新的自环 `ballistic` 信道。\n\n**验证结果**：\n- 级联与单节点自环穿透拓扑均维持 `8` 治疗与 `12` 推进，通过 `outChannelPulse` 对两名敌人分别造成 `36` 与 `44` 伤害（$8 + 12 + 36 + 44 = 100$），在距离 `40` 处关闭；\n- 裸弹道载体消耗 `9` 推进、经单一复用持久 `OUT(NONE)` 流释放 `4` 火花、撞墙经 `outChannelPulse` 释放 `87`（$9 + 4 + 87 = 100$）并自然终止；\n- 最大射程与部分引爆运行在飞行期间保持缓冲密封，并在信道关闭时解封未消耗余量；\n- 不经 LIF 阈值直连 `ballistic` 概念触发 `CONTINUOUS` 连续火焰喷射（伤害 `100`），经 LIF 阈值则触发 `PULSE` 离散弹道火球。")),
  ("OGMR.Examples.Ex3.ex3_all_three_scenarios_verified", (
      "场景 3：持仓托管与延迟结算",
      "两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\\Theta = 100$），向 `escrow` 发放 `PULSE(100)`。`escrow` 在 `outChannelOpen` 中设定有效带宽 $B_{\\text{eff}} = 0$ 以密封 `100` 余额（核心在每次 `outChannelStream` 切片 `budget = 0`）。当世界随后在 $\\Delta\\tau = 0$ 步决定成交或中止托管时，`outChannelStream` 请求宿主主动关闭信道（`BY_WORLD`），将全部 `100` 以 `PULSE` 原子解封：带命中时经 `MATCH` 导向 `pay`（`outChannelPulse`），无命中时经未连边的 `REST` 出口导向 `OUT(NONE)`（`outChannelPulse`）实现比例退款（无需调用执行取消）。\n\n**验证结果**：\n- 两名出资方的权重在单次 `mergeLoci` 调用中合并，等待期间 `held = 100` 保持密封且无支付；\n- 带命中的宿主主动关闭（`BY_WORLD`）经 `outChannelPulse` 将全部 `100` 转给收款方 C 并结束执行；\n- 无命中的宿主主动关闭（`BY_WORLD`）将解封余额经 `REST` 送往 `OUT(NONE)`（`outChannelPulse`），按 `(60, 40)` 比例退还出资方 A 与 B 并结束执行；\n- 在未达 $\\Theta$ 时关闭两条入口，Stage 3 将不可达的 `60` 死态余额经 `outChannelPulse` 作为 `OUT(NONE)` 刷回出资方 A。")),
  ("OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified", (
      "场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）",
      "二节点图（`N_Charge` 具 $\\Theta = 30, \\gamma = 0.1$，经有限带宽内部管道 $B = 10$ 连至 `N_Laser`）演示自动边界推导、传递式拓扑带宽、流持久化与步内跨阈时机。\n\n**验证结果**：\n- 编译期为 `inChannelOpen` 与 `outChannelOpen` 均推导出 `topologyBandwidth = 10`，同时 `inChannelStep` 按 `15/s` 动态供给、`outChannelStream` 全额消耗切片预算；\n- 第 4 步关闭 `IN` 后执行实例保持 `ACTIVE`，直至内部管道经单一持久激光信道（仅开启一次）排空全部 `30` 单位，且无损排空—续充循环不重新开启信道；\n- `EXACT_SUBSTEP` 模式下，步内跨阈时刻 $\\tau_0 \\in (0, 1)$ 将剩余步长 $1 - \\tau_0$ 向下游传播（$0 < \\text{emitted} < 10$），与 `FIXED` 模式（$\\text{emitted} = 10$）形成对照并保持账本守恒。")),
  ("OGMR.Examples.Ex5.ex5_echo_feedback_verified", (
      "场景 5：收缩反馈回声环与死态刷出",
      "自动 `IN` 路由器（`N_In`）向收缩反馈分流节点（`N_A`）供流。`N_A` 将一半测度（$w = 1/2, B = +\\infty$）送往动作节点 `N_Pulse`，另一半（$w = 1/2, B = 20$）经有限带宽内部管道送入零漏率 LIF 累积器 `N_B`（$\\Theta = 10, \\gamma = 0$）并回馈（$w = 1, B = +\\infty$）至 `N_A`。首步（$\\Delta\\tau = 1/2$）供给 `100` 并以 `BY_WORLD` 关闭后，连续步进十次 $\\Delta\\tau = 1/2$ 产出首次 `50` 单位的 `outChannelStream` 连续交付，随后由 `N_B` 经 `outChannelPulse` 发出九次 `5` 单位离散回声。\n\n**验证结果**：\n- 环路输出序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；\n- 剩余 `5` 单位低于 $\\Theta = 10$ 且无活跃上游后，Stage 3 经 `outChannelPulse` 将 `5` 单位余量刷入 `OUT(NONE)`（`unhandled = 5`、`held = 0`）并终止执行。")),
  ("OGMR.Examples.Ex6.ex6_reversible_modulation_verified", (
      "场景 6：可逆护盾、破碎反噬与显式取消",
      "可逆护盾（`arcane_shield`）在 `outChannelOpen` 设定有限有效带宽 $B_{\\text{eff}} = 10/\\text{s}$，因每个单步维持步均满足 $t_{\\text{avail}} = \\Delta\\tau$ 与本步先前累计排放量 $D = 0$，核心在活跃期从 `50` 魔力池切片 $\\min(Q, 10 \\cdot \\Delta\\tau)$ 维持费，其 `REST` 出口连接反噬节点 `shatter_nova`。\n\n**验证结果**：\n- 自然耗尽经 `outChannelStream` 支付全部 `50` 维持费，以 `outChannelClose(DEPLETED)` 关闭并恢复护盾为未激活态，触发 `0` 反噬；\n- 在 $t = 2$（$\\Delta\\tau = 0$ 与 $\\Delta\\tau = 1$ 下均如此）上报零消耗并请求关闭，支付 `20` 维持费，以 `outChannelClose(BY_WORLD)` 关闭并撤销护盾，将剩余 `30` 以 `PULSE` 解封至 `shatter_nova`（`outChannelPulse` 造成 `30` 反噬伤害）；\n- 显式取消以 `outChannelClose(CANCELLED)` 关闭并撤销护盾，经 `cancelResidual` 交付 `30` 持仓余量（账本 `cancelled = 30`、`held = 0`），不触发 `outChannelStream`/`outChannelPulse` 回调或下游反噬。")),
  ("OGMR.Examples.Ex7.ex7_coincidence_summon_verified", (
      "场景 7：双源符合门与单源频率限制",
      "两路独立测度来源（`spirit`，$\\Theta = 50$，转换率 $1$；`lifespan`，$\\Theta = 1$，转换率 $50$）汇聚至共享漏出型符合门（`ritual`，$\\Theta = 90, \\gamma = 0.5$），驱动 `summon` 动作节点。跨阈时发放 `PULSE(90)` 进入 `summon` 并经 `outChannelPulse` 原子结算。\n\n**验证结果**：\n- 在 `FIXED` 步进模式下，第 1 步供给 `spirit`、第 2 步供给 `lifespan` 时，调度 `[0.5 s, 0.2 s]` 经 `outChannelPulse` 触发 `1` 次 `90` 单位召唤（合并溯源 `[\"spirit\", \"lifespan\"]`），而调度 `[5 s, 1 s]` 触发 `0` 次召唤；\n- 间隔 `5` 秒反复注入单源 `50` 单位 `spirit` 脉冲时，累积量始终保持在阈值以下（任意多次脉冲均 $\\le 59 < 90$），阻止单源激活召唤。")),

  -- ==========================================================================
  -- TIER 2: spec/interface.zh-CN.md (Language-Agnostic Abstract Interface)
  -- ==========================================================================
  -- §2 Object Model & Multi-Execution Concurrency
  ("OGMR.ApiContract.MultiRunContext", (
      "多执行实例上下文与并发隔离",
      "单个 `Context` 可同时运行多个并发 `Execution` 实例，每个实例各自绑定 `Lexicon`、`Graph`、无状态不可变 `Adapter` 与步进配置。调用方在每次 `Step` 与 `Cancel` 时传入实时宿主世界状态，而非将其保存在 `Adapter` 或 `Execution` 内部。每个 `Execution` 拥有独立的运行状态与从 `1` 递增的单调 `ChannelId` 序列（`0` 表示无信道），`Context` 则维护活跃回调栈以及跨嵌套调用单调递增的作用域 ID。")),
  ("OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks", (
      "零回调创建与销毁",
      "`Execution.Create` 与 `Execution.Release` 不触发任何 `Adapter` 回调（无论全局或特化；见第 3.3 节），也不修改宿主世界状态。创建时将已校验的无状态 `Adapter`（不完整全局回调集或缺少 `IN` 处理器时 `AdapterBuilder.Build` 返回 `VALIDATION_FAILED`）绑定至新执行 ID；销毁（含哨兵 `0` 空操作）不影响其他并发执行实例。自动 `IN` 信道在首次 `Step` 时开启；需要 `CANCELLED` 关闭通知或余量排空的宿主须在 `Release` 前调用 `Cancel`。")),
  ("OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv", (
      "跨执行实例状态隔离与终态守卫",
      "步进或取消活跃 `Execution` 保持整个 `Context` 的运行时守恒与结构不变式，且不影响其他并发 `Execution`；`Cancel` 使 `Execution.GetState` 转为 `CANCELLED`。对终态 `Execution`（`FINISHED` 或 `CANCELLED`）调用 `Step` 或 `Cancel` 返回 `INVALID_STATE`（在重入与步长守卫之后检查；见下方控制调用守卫优先级）。")),
  ("OGMR.ApiContract.api_runGetState_exact", (
      "`Execution.GetState` 语义",
      "在抽象多执行实例模型中，`Execution.GetState` 对哨兵 `0` 以及不存在或已释放的执行 ID 返回 `FINISHED`，对存活 `Execution` 返回当前生命周期状态（`ACTIVE`、`FINISHED` 或 `CANCELLED`）。具体绑定须使已释放句柄失效，不得解引用已销毁对象。")),
  ("OGMR.ApiContract.api_createRun_rejects_zero_entry_graph", (
      "零入口图执行守卫",
      "`Execution.Create` 要求传入至少包含一个自动 `IN` 入口的可执行 `Graph`（`entryCount >= 1`）。传入可复用的 0 入口 `Graph` 直接返回 `VALIDATION_FAILED`，不触发任何 `Adapter` 回调，也不修改 `Context` 状态。对 `GraphBuilder.Build` 产出的任意 `Graph`，被零入口守卫拒绝当且仅当 `entryCount == 0`。")),
  ("OGMR.ApiContract.api_stepRun_cancelRun_guards_complete", (
      "控制调用守卫优先级",
      "哨兵 `0` 返回 `INVALID_ARGUMENT`。对非零执行 ID，`Step` 与 `Cancel` 按序求值守卫：先对活跃回调重入返回 `REENTRANT_CALL`，再对负 `Step` 步长返回 `INVALID_ARGUMENT`，最后对不存在、已释放或终态 `Execution` 返回 `INVALID_STATE`。相比之下，构建器与自省查找对未知非零领域 ID 返回 `NOT_FOUND`，对 0 基位置索引越界返回 `INVALID_ARGUMENT`。")),
  ("OGMR.AdapterSpec.SpecializedAdapter", (
      "适配器特化、覆盖标记与 Locus 分发",
      "`SpecializedAdapter` 在无状态 `Adapter` 分发表基础上扩展了可选的 `(LocusTag, MeasureId, ConceptId)` 特化处理器、可选无状态分类器 `classifyLocus`、可配置的 5 位 `AdapterStrictFlags`、`UnhandledLocusPolicy` 以及按 Locus 覆盖的 `mergeLociForLocus`：\n\n- **全序优先级（无菱形歧义）**：\n  - `OUT(concept)` `(L, m, c)`：`(L, m, c)`（`L != 0` 时）> `(L, 0, c)`（`L != 0` 且未设 `OUT_CONCEPT_EXACT` 时）> `(0, m, c)` > `(0, 0, c)`（未设 `OUT_CONCEPT_EXACT` 时）> 全局 `(0, 0, 0)`（未设 `OUT_CONCEPT` 且未设 `OUT_CONCEPT_EXACT` 时）。\n  - `IN` `(L, m)`：`(L, m)`（`L != 0` 时）> `(0, m)` > 全局 `(0, 0)`（未设 `IN` 标记时）。\n  - `OUT(NONE)` `(L, m)`：`(L, m, 0)`（`L != 0` 时）> `(0, m, 0)` > 默认 `OUT(NONE)` `(0, 0, 0)` > 全局 `outChannelPulse`/`outChannelStream`（未设 `OUT_NONE` 标记时）。禁止为 `OUT(NONE)` 注册 `(L != 0, 0, 0)`，从结构上消除菱形歧义。\n  - `mergeLoci`：`entryCount < 2` 时直接返回确定性 `maxWeightLocus` 且不调用任何合并回调；当 `entryCount >= 2`、`classifyLocus` 已配置且全部输入分类为同一非零标签 `L` 并注册了 `mergeLociForLocus(L)` 时，调用该回调（若返回 `false` 或未写入 `LocusSink`，直接回退至首现最大权重而不调用全局 `mergeLoci`）；否则检查全局 `mergeLoci` 再回退至首现最大权重。\n- **基于投影 Core IR 的静态前置覆盖校验**：`Adapter.ValidateGraph` 与 `Execution.Create` 在经 1-ULP 向下投影后的图（`snapFlowGraphExitWeights`）上校验 `entryCount >= 1`、全部自动 `IN` 入口与 `OUT(concept)` 节点，以及全部五类静态 `OUT(NONE)` 发射源：（1）投影后不完整的路由分流（无概念 `NONE` 或概念 `MATCH`/`REST` 权重和 $< 1$，含 `0.1 + 0.9` 等投影后低于 `1` 的 binary64 组合），（2）LIF 阈值存储或正漏出率（`threshold > 0` 或 `leak > 0`），（3）正权重边规范转换路由上的有损转换跳（含归属于边源节点的中间跳源测度），（4a）沿非 LIF 零延迟正权重边从任意有向非 LIF 零延迟环可达的非 LIF 节点（量子截断）及（4b）位于任意正权重无穷带宽有向环（含经 LIF 节点介导的环路）上的概念节点（重入阻断），（5）`unhandledLocusPolicy = OUT_NONE` 且通配 `(0, m, c)` 未覆盖的概念节点。当 `classifyLocus` 缺失或启用 `LOCUS_TOTAL` 时，非零标签处理器（`L != 0`）不计入静态覆盖。\n- **信道开启期处理器固定**：每条信道在开启时仅对其初始 `inLocus` 分类一次（未配置 `classifyLocus` 时视为标签 `0`），并将解析出的处理器固定用于整条信道的 `open -> step -> close` 生命周期；后续连续再注水（可能更新 `inLocus`）或 `SetOutLocus` 更新均不会重新分类或切换已固定的处理器。若开启时无匹配处理器，核心发出 `UNHANDLED_LOCUS` 并按 `UnhandledLocusPolicy` 路由，且不调用 `open` 或 `close`。")),
  ("OGMR.AdapterSpec.adapterSpec_strictFlags_and_precedence_monotone", (
      "覆盖标记位掩码往返与优先级单调性",
      "5 位 `AdapterStrictFlags` 编码在 `[0, 31]` 上构成双射（`NONE = 0`、`DEFAULT = 3`、`ALL = 31`），并拒绝超出 `[0, 31]` 的未知位。增强标记位集合单调收缩 `IN`、`OUT(concept)` 与 `OUT(NONE)` 允许回退的处理器范围；启用 `OUT_CONCEPT_EXACT` 会同时禁用 `(L, 0, c)` 概念通配匹配与全局 `(0, 0, 0)` 回退，不受 `OUT_CONCEPT` 位影响。")),
  ("OGMR.AdapterSpec.adapterSpec_strictLocusTotal_guarantees_runtime_total", (
      "`LOCUS_TOTAL` 下的静态覆盖全解保证",
      "当启用 `LOCUS_TOTAL`（或未设置 `classifyLocus`）时，在经 `snapFlowGraphExitWeights` 向下投影后的图上通过静态前置校验（`Adapter.ValidateGraph`）即可保证：对任意运行时标签 `L`，每条自动 `IN` 入口、每个 `OUT(concept)` 节点以及全部五类静态 `OUT(NONE)` 发射源（`graphRequiresOutNone`：投影后不完整路由、LIF 阈值/漏率、含中间跳源测度的有损转换跳、非 LIF 零延迟环可达节点与正权重无穷带宽环上的概念节点（含经 LIF 介导环路），以及 `OUT_NONE` 策略旁路）均能解析到具体处理器，运行期绝不触发 `UNHANDLED_LOCUS`。")),
  ("OGMR.AdapterSpec.adapterSpec_bin64_projection_requires_outNone", (
      "Binary64 1-ULP 向下投影与 `OUT(NONE)` 覆盖一致性",
      "精确 IEEE-754 binary64 值 `0.1 + 0.9`（$36028797018963969 / 36028797018963968 > 1$）被 `snapFlowGraphExitWeights` 接受并向下投影为 $36028797018963965 / 36028797018963968 < 1$，从而在 `NONE`、`MATCH` 与 `REST` 三类出边上均触发 `nodeHasIncompleteProjectedRouting` 及对应的 `OUT(NONE)` 覆盖要求。")),
  ("OGMR.AdapterSpec.adapterSpec_unhandledLocus_conservation", (
      "三类未匹配 Locus 角色下的运行时测度守恒",
      "覆盖全部三类未匹配 Locus 角色：\n\n1. 在 `UnhandledLocusPolicy.REST` 与 `UnhandledLocusPolicy.OUT_NONE` 两种策略下，未匹配 `OUT(concept)` 到达均发出 `UNHANDLED_LOCUS`、不调用 `open`/`close`、消耗为 `0`、持仓为 `0`、在每条 `REST` 路由份额上保持原 `flowKind` 与非负性、保持 `dissipated >= 0`，并守恒到达总测度 $Q$（$\\sum \\text{restRoutes} + \\text{dissipated} + \\text{consumed} + \\text{held} = Q$）；在 `.outNone` 下 `restRoutes = []` 且 `dissipated = Q`。\n2. 未匹配 `IN` 入口发出 `UNHANDLED_LOCUS`，零次调用 `open`/`step`/`close`，注入供给为 `0` 并关闭该入口。\n3. 未匹配 `OUT(NONE)` 交付以 `channelId = 0` 发出 `UNHANDLED_LOCUS`，零次调用输出回调，并将全额 $Q$ 直接记入 `dissipated` 账目。")),
  ("OGMR.AdapterSpec.adapterSpec_handler_pinning_open_close_pairing", (
      "有状态信道处理器固定与 1:1 开启关闭配对",
      "基于显式有状态信道状态机验证开启期处理器固定与生命周期配对：\n\n1. 当开启分类解析到处理器 `h` 时，经任意有限序列的连续 `inLocus` 再注水（`refillInLocus`）与 `outLocus` 步进更新（`stepUpdateOutLocus`）后，无论分类器对更新后 Locus 返回何值，已固定的处理器 `h` 保持不变，`openCount = 1`、`closeCount = 0`，且每条轨迹事件均归属 `h`。\n2. 经 `closeNormal` 或 `cancel` 终止均产生精确 1:1 配对（`openCount = 1`、`closeCount = 1`），且 `closed h` 仍派发至同一固定处理器 `h`。\n3. 经 `releaseNoCallback` 销毁触发零次关闭回调（`closeCount = 0`，轨迹不变）。\n4. 开启时未匹配处理器则经任意后续操作均停留在 `unhandledOpen`，保持 `openCount = 0`、`closeCount = 0` 且轨迹为 `[unhandledDiag tag0]`。")),
  ("OGMR.AdapterSpec.adapterSpec_unclassified_ignores_nonzero_locus_handlers", (
      "未配置分类器时的不变性与 v1.0 回调恒等",
      "未设置 `classifyLocus` 时（即使零概念词典 `nC = 0` 或 `nM = 0` 亦非空成立）：\n\n1. 对任意 `strictFlags`，修改 `inHandlers`、`outExactHandlers`、`outWildcardHandlers`、`outNoneHandlers` 与 `mergeLociForLocus` 中任意非零（`L != 0`）条目均不改变任何运行期解析结果（`effectiveLocusTag`、`resolveIn`、`resolveOutConcept`、`resolveOutNone`、`resolveMergeLoci`）或任何静态覆盖谓词（`staticCoversIn`、`staticCoversOutConcept`、`staticCoversOutNone`）。\n2. 经 `ofGlobalAdapter` 包装的未特化 v1.0 全局 `Adapter` 在每条信道上解析为完全一致的底层 v1.0 回调包；当 `entries.length < 2` 时零回调直接返回 `(w, maxWeightLocus fallback entries)`，当 `entries.length >= 2` 时与 `adp.mergeLoci w entries` 完全一致。")),
  ("OGMR.AdapterSpec.adapterSpec_mergeLoci_locus_dispatch", (
      "按 Locus 特化合并的完备分发与拒绝回退",
      "与 Tier 1 及原生核心一致的 `mergeLoci` 确定性分发覆盖全部情况：\n\n1. 当 `entries.length < 2` 时，直接返回 `(w, maxWeightLocus fallback entries)`，不调用 `mergeLociForLocus` 或全局 `mergeLoci`。\n2. 当 `entries.length >= 2`、`classifyLocus = some f`、全部输入分类为同一非零标签 `L` 且已注册 `mergeLociForLocus(L) = some fn` 时，调用 `fn`：返回 `.accepted loc` 采纳 `loc`，返回 `.rejected` 时直接回退至 `maxWeightLocus` 而不调用全局 `mergeLoci`。\n3. 当 `entries.length >= 2` 且标签混杂或含 `0`、`mergeLociForLocus(L)` 未注册或 `classifyLocus = none` 时，忽略 `mergeLociForLocus`，交由全局 `mergeLoci`（拒绝或未注册时回退至 `maxWeightLocus`）。")),

  -- §4 Authoring Abstractions, JSON Codec & Extension Lowering Soundness
  ("OGMR.lexiconBuilder_import_and_build_sound", (
      "词典导入与构建健全性",
      "`LexiconBuilder` 通过 `Import` 合并同一 `Context` 下的独立词典，并经 `Build` 编译为不可变 `Lexicon`：\n\n1. 导入来自其他 `Context` 的 `Lexicon` 返回 `INVALID_ARGUMENT`。\n2. 若同一命名空间中存在两个不同上下文 ID 共用同一 UTF-8 名称，`Import` 原子失败并返回 `ALREADY_EXISTS`，不修改暂存内容或 ID 分配器状态。\n3. 重复导入同一 `Lexicon`（包括菱形依赖）幂等。\n4. `Build` 将稀疏上下文测度 ID 按升序排序映射为紧凑内部索引以保持确定性决胜，保留各概念的 `allowedMeasures` 白名单与参数区间（含可选非空名称），校验转换边，并验证全局无套利条件（Tier 0 第 1 节）。\n5. 对固定的上下文全局 ID，置换暂存的测度、概念与转换边记录产出相同的编译符号索引与规范路由表。")),
  ("OGMR.builders_status_matrix_sound", (
      "构建器状态码优先级与校验",
      "`LexiconBuilder` 与 `GraphBuilder` 共享一致的错误优先级，并将静态检查委托给 Tier 0–1 校验器：\n\n1. 哨兵 `0` ID、重复白名单项、重复的非空参数名（允许匿名位置参数）以及越界构建器标量（完整标量值域见第 5.2 节）优先返回 `INVALID_ARGUMENT`，早于未知非零领域 ID 查找返回的 `NOT_FOUND`。自省查询中 0 基位置索引越界返回 `INVALID_ARGUMENT`。\n2. 概念测度解析遵循 `allowedMeasures`：空表要求显式传入测度；单元素 `[m]` 允许省略测度（继承 `m`）或显式传入 `m`；两个及以上元素要求显式传入表中成员。\n3. 节点阈值与漏率遵循 Tier 1 规则（$\\Theta = 0$ 接受任意 $\\gamma \\ge 0$），信道出口遵循 Tier 1 规则；作者层内部信道带宽以 `INVALID_ARGUMENT` 拒绝 `< 0` 并将 `0` 降阶为 $+\\infty$（区别于边界 `OpenScope.SetBandwidth`：`0` 密封信道保持持仓，`< 0` 钳制为 `0` 并报告 `BANDWIDTH_CLAMPED`）。\n4. `GraphBuilder.AddInstance` 以 `INVALID_ARGUMENT` 拒绝跨 `Context` 子图；`GraphBuilder.GetInstanceNode` 先以 `INVALID_ARGUMENT` 拒绝哨兵 `0` ID，再对未知非零实例或子节点 ID 返回 `NOT_FOUND`。")),
  ("OGMR.builders_clear_preserves_inv", (
      "构建器 `Clear` 语义",
      "在任一作者层构建器上调用 `Clear` 幂等地清空暂存条目，同时保持其 `Context` 与 `Lexicon` 绑定不变：\n\n1. `LexiconBuilder.Clear` 清空暂存测度、概念与转换边，但不重置或回收上下文全局测度/概念 ID。\n2. `GraphBuilder.Clear` 清空暂存节点、信道与子图实例，保留所属 `Context` 与目标 `Lexicon`，并让局部 1 基节点 ID 与实例 ID 重新从 `1` 编号。")),
  ("OGMR.builder_lastError_contract_sound", (
      "构建器结构化校验错误契约",
      "`LexiconBuilder` 与 `GraphBuilder` 各自持有一个独立于暂存作者内容的结构化 `ValidationError` 诊断槽，可通过 `GetLastError` 查询：\n\n1. 新建构建器的错误槽为空（错误码 `NONE`，全部 ID 与 `value` 为 `0`）。被接受的可变操作（含 `Clear`、`Build` 与 `LoadJson`）在入口处重置 `lastError`；校验失败时记录结构化 `ValidationError`，同时保留先前暂存内容（以及 `LexiconBuilder` 上的 ID 分配器状态）。\n2. 只读查询（`GetLastError`、`GetInstanceNode`）保留 `lastError` 与暂存内容：`GetLastError` 在缺少必填参数时返回 `INVALID_ARGUMENT`，否则返回 `lastError` 副本。（原生输出槽初始化与自定义分配器重入属于 Tier 3。）\n3. `LexiconBuilder.Build` 返回 `VALIDATION_FAILED` 时填充 `lastError`——当套利环的有理增益超过 $1$ 时报告 `ARBITRAGE_CYCLE`（附带涉事测度 ID）。由于 binary64 诊断字段 `value` 在次 ULP 增益下可能舍入为 `1.0`，请以错误码而非 `value > 1.0` 判定。\n4. `GraphBuilder.Build` 返回 `VALIDATION_FAILED` 时填充 `EMPTY_GRAPH`（0 节点空图）、`EXIT_WEIGHT_OVERFLOW`（`nodeId`、`instanceId`）、`ZERO_LATENCY_CYCLE`（`nodeId`、`instanceId` 与环增益 `value >= 1`）或 `UNREACHABLE_CONVERSION`（`nodeId`、`instanceId`、`measureId`、`toMeasureId`）。\n5. `AddNode`、`AddInstance` 与 `AddChannel` 按涉事符号或节点溯源填充 `UNRESOLVED_MEASURE`、`UNALLOWED_MEASURE`、`UNRESOLVED_CONCEPT`、`INVALID_PARAM_COUNT` 与 `INVALID_EXIT_KIND`。")),
  ("OGMR.authoring_builder_and_composition_sound", (
      "统一图构建、嵌套组合与置换不变性",
      "统一 `GraphBuilder` 构建与无环子图实例 DAG 组合将作者 `Graph` 资产（拓扑、子图实例 DAG 与溯源）与可执行 Core IR 分离，同时使组合结构对运行期回调不可见：\n\n1. **统一构建规则**：`GraphBuilder.Build` 拒绝 0 节点空图（`EMPTY_GRAPH`），将非空 0 入口图构建为不含可执行 Core IR 的可复用子图，并在 `entryCount >= 1` 时编译可执行 Core IR。\n2. **自动入口传播**：本地节点成为自动 `IN` 入口当且仅当无概念且无入边；实例化子节点成为自动 `IN` 入口当且仅当其在子图中原为入口且未收到来自父图的入边。\n3. **展平透明性**：若组合 `Graph` 展平后的流拓扑与直接手写图一致，两者编译为相同的 Core IR（不向回调暴露溯源），并在任意世界、适配器、配置与调度下产出相同的运行轨迹。\n4. **实例顺序不变性**：交换两个相邻子图实例并同步更新信道端点得到同构流图；当各自动 `IN` 入口的拓扑签名互异时，其规范开启顺序不变。")),
  ("OGMR.graphBuilderBuild_sound", (
      "统一图构建器健全性",
      "`GraphBuilder.Build` 将 0 入口可复用子图与可执行图统一编译为同一种不可变 `Graph` 资产：\n\n1. 0 节点空图失败，返回 `VALIDATION_FAILED`（`EMPTY_GRAPH`）。\n2. 任意成功 `Build` 产出非空 `Graph`，保留原始作者拓扑、无环子图实例 DAG 与溯源，并在编译期间经向下投影吸收 $(1, 1 + n \\cdot 2^{-52}]$ 范围内的 binary64 出边权重超额。\n3. 当且仅当 `entryCount >= 1` 时编译可执行 Core IR：0 入口资产省略 Core IR（可经 `AddInstance` 复用，传入 `Execution.Create` 返回 `VALIDATION_FAILED`），而 `entryCount >= 1` 产出合法良类型的可执行 Core IR。")),
  ("OGMR.graphAsset_provenance_bidirectional_sound", (
      "节点、信道与实例双向溯源健全性",
      "冷路径自省在父 `Graph`（或 `GraphBuilder`）与其直接子图实例之间维护双向溯源映射：\n\n1. **前向查找**：`GraphBuilder.GetInstanceNode(instanceId, childNodeId)` 成功返回父 `nodeId`，当且仅当 `Graph.GetInstanceInfo(instanceId)` 报告连续切片 `[firstNodeId, firstNodeId + nodeCount)`、满足 `1 <= childNodeId <= nodeCount` 且 `nodeId = firstNodeId + (childNodeId - 1)`，此时 `Graph.GetNodeInfo(nodeId)` 报告 `(instanceId, sourceNodeId = childNodeId)`。\n2. **反向查找**：对每个 1 基 `nodeId`，`Graph.GetNodeInfo(nodeId)` 报告其为直接本地节点（`instanceId == 0`、`sourceNodeId == 0`，不落于任何实例切片内）或实例化子节点（`instanceId != 0`，与 `GetInstanceInfo` 和 `GetInstanceNode` 一致）。\n3. **信道溯源**：`Graph.GetChannelAt` 返回的每条信道携带 `instanceId == 0`（父图直接信道）或与两端点 `Graph.GetNodeInfo` 一致的直接子图 `instanceId`。")),
  ("OGMR.snapExitWeightsDown_sound", (
      "作者层 1-ULP 向下权重投影",
      "如 `0.1 + 0.9`（有理和 $1 + 2^{-55}$）等 binary64 权重可能因表示舍入略高于 `1`。编译 Core IR 时，`GraphBuilder.Build` 执行确定性向下权重投影，同时保持作者权重不变：\n\n1. 对同一 `(node, exit)` 出边组内 $n$ 条有理和为 $S = \\sum w_i$ 的正权重：\n   - 若 $S \\le 1$，权重原样通过。\n   - 若 $1 < S \\le 1 + n \\cdot 2^{-52}$，编译期将该组向下投影为满足 $0 < w'_i \\le w_i$ 且 $\\sum w'_i \\le 1$ 的 $w'_i$：对 binary64 输入，反复将最大正权重向下递减 1 个 binary64 ULP（平局按最小边索引决胜）直至 $\\sum w'_i \\le 1$；对非 binary64 有理数回退至有理比例缩放 $w_i / S$。作者 `Graph` 与 `DumpJson` 原样保留原始权重。\n   - 若 $S > 1 + n \\cdot 2^{-52}$，编译失败并报 `EXIT_WEIGHT_OVERFLOW`。\n2. 投影保留全部端点、出口类别、带宽与正权符号，保证 Core IR 内的次马尔可夫守恒（$\\sum w'_i \\le 1$）。")),
  ("OGMR.extension_lowering_soundness", (
      "扩展降阶健全性",
      "建立在 OGMR 之上的任意高层构建器、领域 DSL 或自定义加载器在降阶至核心流图校验器时满足三条健全性规则：\n\n1. 编译成功当且仅当扩展降阶得到通过全部静态校验的流图；\n2. 每次成功编译自动继承 Core IR 全部类型与合法性保证，以及任意调度下的测度守恒、唯一 `ChannelId` 分配与全局无套利估值界；\n3. 降阶为同一流图的两种扩展编译出相同的 Core IR，并在任意执行调度下产出相同的运行轨迹。")),
  ("OGMR.JsonLexicon", (
      "类型化 JSON 互换编解码与无损往返",
      "OGMR 定义两种规范 JSON 互换格式——词典格式 `ogmr-lexicon/1.0.0` 与递归图格式 `ogmr-graph/1.0.0`——提供确定性降阶、原子构建器加载与规范导出：\n\n1. **解析、元数据与参数命名**：词法解析与 JSON Schema 检查先于语义降阶执行并报告结构化诊断。词典在核心中不保存名称：`id` 与 `lexicon` 元数据在输入时可选、导出时省略。匿名位置概念参数省略 `\"name\"`，显式提供的 `\"name\"` 须非空且在概念内唯一。\n2. **递归图加载**：`ogmr-graph/1.0.0` 解析外部预编译 `Graph` 资产（允许多个别名引用同一句柄）、词法作用域内联 `subgraphs`（深度上限 64 的无环 DAG；省略 `format`/`lexicon`/`id` 时继承外层上下文）、本地 `nodes`（1 基 `1..L`）、命名或匿名 `instances`（1 基 `1..K`，展平后父节点 ID 从 `L+1..` 起编）以及连接任意本地或实例端点的对称 `channels`。省略 `measure` 时继承概念唯一绑定测度；参数支持位置数组或命名对象；省略、`null` 或 `0` 内部带宽降阶为 $+\\infty$，负带宽拒绝。0 节点空图与循环子图引用校验失败（收缩或经缓冲的流反馈环合法）；0 入口图正常加载而不编译可执行 Core IR。\n3. **原子替换**：被接受的 `LoadJson` 在入口处重置 `lastError`，仅在全部校验通过后提交；任何失败均回滚暂存内容（以及 `LexiconBuilder` 上的 ID 分配器状态），并将语义校验错误记录到 `lastError`。\n4. **规范导出**：`DumpJson` 输出测度、转换边、概念白名单、参数区间（对匿名参数省略 `\"name\"`）、1 基节点顺序与扁平本地端点信道。已编译词典无损往返；合法图（含 $(1, 1 + n \\cdot 2^{-52}]$ 权重超额与 0 入口片段）在展平拓扑、作者权重、节点定义与可执行行为上无损往返（省略可选元数据与实例 DAG 溯源）。")),
  ("OGMR.lexicon_json_roundtrip_complete", (
      "词典 JSON 往返一致性",
      "将任意已编译 `Lexicon` 经 `DumpJson` 导出并由 `LoadJson` 重新加载始终无损往返，保留全部测度与概念名称、`allowedMeasures` 白名单、参数区间（含可选非空名称）、转换边与最优转换路由。")),
  ("OGMR.graph_json_roundtrip_complete", (
      "图 JSON 往返一致性",
      "将任意合法 `Graph` 经 `DumpJson` 导出并由 `LoadJson` 重新加载，完整保留顶点数、1 基节点顺序、节点定义、原始作者权重（含 $(1, 1 + n \\cdot 2^{-52}]$ 内的 binary64 超额）、`entryCount` 以及（`entryCount >= 1` 时的）编译后 Core IR，覆盖 0 入口可复用片段与组合图。导出时将 `subgraphs`、`instances`、可选元数据与子图实例 DAG 溯源展平为规范扁平形式。")),
  ("OGMR.json_graph_lowering_sound", (
      "图 JSON 降阶健全性",
      "每当降阶 `ogmr-graph/1.0.0` 载荷成功时：\n\n1. 传入的每个外部 `Graph` 均属于同一 `Context`，且与其源 `Lexicon` 符号一致。\n2. 每个子图实例（内联子图或跨词典外部 `Graph`）均嵌入父图的上下文全局测度与概念 ID，并在每个节点保持符号身份不变。\n3. 产出的 `Graph` 非空、保留无环子图实例 DAG 与双向溯源、通过作者层校验，且当且仅当 `entryCount >= 1` 时编译合法良类型的 Core IR。")),
  ("OGMR.json_builder_load_atomic_sound", (
      "构建器 `LoadJson` 原子替换",
      "`LoadJson` 原子替换构建器暂存内容并在失败时完全回滚：\n\n1. **提交或回滚暂存**：候选内容仅在词法、Schema 与语义校验全部通过后提交；任何失败均保持先前暂存状态不变（语义校验失败按构建器错误契约更新 `lastError`）。\n2. **`LexiconBuilder.LoadJson`**：对预编译 `imports` 强制同 `Context` 归属，按上下文全局 ID 合并导入符号（菱形重导入幂等，拒绝不同 ID 同名冲突），允许匿名位置参数同时要求显式 `\"name\"` 非空，仅为新声明的 JSON 符号分配单调新 ID，出错时同时回滚暂存词典状态与 ID 分配器计数。\n3. **`GraphBuilder.LoadJson`**：保留构建器的 `Context` 与目标 `Lexicon`，校验全部外部 `Graph` 资产同属该 `Context`，成功时暂存可构建图，出错时保持先前暂存内容不变。")),

  -- §5 Callback Permissions, Non-Reentrancy & Input Clamping
  ("OGMR.ApiContract.api_perRun_nonReentrancy_guard", (
      "按执行实例非重入保护",
      "按 `Execution` 实例的非重入保护由 `Context` 的活跃回调栈维护：\n\n1. 在任意嵌套深度（含 `A → B → A` 等间接回路）下，对已处于活跃回调栈中的 `Execution` 调用 `Step`（无论步长 $\\Delta\\tau$ 为何，先于负步长校验）或 `Cancel` 均返回 `REENTRANT_CALL` 且不修改状态；对其调用 `Release` 为空操作。\n2. 不在活跃回调栈中的其他执行实例不受阻塞，可自由步进或取消。\n3. 退出回调帧时恢复先前的活跃回调栈与活跃作用域集合，同时单调递增作用域 ID。")),
  ("OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime", (
      "嵌套重入保护与作用域令牌过期",
      "六个签发令牌的回调（`inChannelOpen`、`outChannelOpen`、`inChannelStep`、`outChannelPulse`、`outChannelStream`、`mergeLoci`）的受保护派发执行三条帧生命周期规则：\n\n1. 每帧签发的作用域令牌在回调退出时立即失效；只读 `OUT(NONE)` 交付不签发写令牌，且 `outChannelPulse` 中的 `OutScope.Close` 不改变关闭状态。\n2. 任何在回调帧结束后继续使用的已保存令牌，在全部十一项同上下文作用域操作上均返回 `INVALID_STATE`——无论在返回后立即调用还是在后续任意回调帧内调用。\n3. 实现须在每次回调进出时压栈与出栈活跃回调栈，使嵌套重入保护在任意回调深度下均成立。")),
  ("OGMR.ApiContract.scoped_callback_firewall_exact", (
      "作用域回调令牌权限",
      "四类作用域回调令牌（`OpenScope`、`InScope`、`OutScope` 与 `LocusSink`）在全部 11 个 `Adapter` 回调（见第 3.3 节）中执行第 5.3 节的 11 项操作权限矩阵：\n\n1. **按角色签发与拒绝**：每个活跃回调仅签发其指定令牌，并对超出允许子集的操作返回 `INVALID_STATE`。只读 `OUT(NONE)` 交付（不调用 `outChannelOpen`）与只读回调（`inChannelClose`、`outChannelClose`、`classifyLocus`、`diagnostic`、`cancelResidual`）不签发写令牌；携缺失令牌调用任意作用域操作返回 `INVALID_ARGUMENT`，携过期令牌调用返回 `INVALID_STATE`。\n2. **命中增益值域守卫**：`OutScope.AddMatch` 接受有限 `gain >= 0`，并以 `INVALID_ARGUMENT` 拒绝负增益或非有限增益。\n3. **脉冲关闭语义**：在 `OUT(concept)` 的 `outChannelPulse` 中，`OutScope.Close` 为返回 `OK` 的空操作（脉冲恒以 `DEPLETED` 关闭）；而在 `outChannelStream` 中，其请求以 `BY_WORLD` 关闭并解封持仓测度。")),
  ("OGMR.ApiContract.api_cross_context_token_isolation", (
      "跨上下文回调令牌隔离",
      "跨不同 `Context` 实例传入来自另一 `Context` 的活跃回调令牌时，全部十一项作用域操作（`OpenScope`、`InScope`、`OutScope` 与 `LocusSink`）均返回 `INVALID_ARGUMENT`——即使目标 `Context` 恰有相同数字作用域 ID 的活跃回调帧。过期令牌无论原属哪个 `Context`，一律返回 `INVALID_STATE`。"))
]

/-! ## 2. Chinese Translations for `AbiSpec` Handles, IDs, Contracts & Firewall Tables -/

@[ogmr_zh_registry handleCategoryZh]
def handleCategoryZhEntries : List (String × String) := [
  ("Shared Immutable & Root", "共享不可变与根句柄"),
  ("Single-Owner Mutable",    "独占所有权可变句柄"),
  ("Scoped Callback Tokens",  "回调作用域令牌")
]

@[ogmr_zh_registry handleDocZh]
def handleDocZhEntries : List (String × String) := [
  ("OgmrContext",        "根共享句柄，管理内存分配策略、数值精度与单步激活上限配置，以及上下文全局测度/概念 ID 分配。"),
  ("OgmrLexicon",        "已编译的不可变无套利词典，预计算全测度对规范最优转换路由，支持只读查询与规范 JSON 导出。"),
  ("OgmrGraph",          "已编译的不可变流图 G = (V, E)，无损保留作者图面、直接子图实例 DAG、节点/信道溯源以及（entryCount >= 1 时的）Core IR；任意 entryCount >= 0 均可在 OgmrGraphBuilder 中复用，entryCount >= 1 时可在 ogmrExecutionCreate 中执行，支持只读自省与规范扁平 JSON 导出。"),
  ("OgmrAdapter",        "无状态不可变回调分发表（全局回退及可选 (locusTag, measureId, conceptId) 特化处理器、strictFlags、classifyLocus 与 unhandledLocusPolicy），可跨执行实例与世界并发复用；世界 userdata 在每次 Step/Cancel 调用时传入。"),
  ("OgmrLexiconBuilder", "可变词典构建器，支持原子菱形导入、原子 LoadJson 与 Clear 复用；Build 后保持暂存状态不变。"),
  ("OgmrGraphBuilder",   "统一图构建与嵌套子图组合构建器，支持直接节点、子图 OgmrGraph 实例、统一信道、原子 LoadJson、Clear 复用与 GetLastError 诊断，编译产出 OgmrGraph。"),
  ("OgmrAdapterBuilder", "可变适配器构建器，支持全局回调、特化 IN/OUT/mergeLoci 处理器、strictFlags、classifyLocus、unhandledLocusPolicy 配置与 Clear 复用；Build 后保持配置不变。"),
  ("OgmrExecution",      "可变执行实例；每次调用 Step/Cancel 时传入世界 userdata，Create/Release 不触发适配器回调，禁止对同一实例重入。"),
  ("OgmrChannelOpenContext",    "仅在当前活跃 inChannelOpen 或 outChannelOpen 回调内有效的非拥有作用域令牌。"),
  ("OgmrInChannelContext",      "仅在当前活跃 inChannelStep 回调内有效的非拥有作用域令牌。"),
  ("OgmrOutChannelContext",     "仅在当前活跃 OUT(concept) 的 outChannelPulse 或 outChannelStream 回调内有效的非拥有作用域令牌（只读 OUT(NONE) 上为 NULL）。"),
  ("OgmrLocusSink",      "仅在当前活跃 mergeLoci 回调内有效的非拥有 Locus 写入槽。")
]

@[ogmr_zh_registry valueIdDocZh]
def valueIdDocZhEntries : List (String × String) := [
  ("OgmrMeasureId",  "上下文全局单调递增的测度标识符（0 = OGMR_MEASURE_ID_NONE）。"),
  ("OgmrConceptId",  "上下文全局单调递增的概念标识符（0 = OGMR_CONCEPT_ID_NONE）。"),
  ("OgmrNodeId",     "单个 OgmrGraph 或 OgmrGraphBuilder 内从 1 开始的局部节点标识符（0 = OGMR_NODE_ID_NONE）。"),
  ("OgmrInstanceId", "单个 OgmrGraph 或 OgmrGraphBuilder 内从 1 开始的局部子图实例标识符（0 = OGMR_INSTANCE_ID_NONE）。"),
  ("OgmrChannelId",  "单个执行实例内从 1 开始单调递增的 64 位信道关联键（0 = OGMR_CHANNEL_ID_NONE）。")
]

@[ogmr_zh_registry callbackDocZh]
def callbackDocZhEntries : List (String × String) := [
  ("OgmrAllocateFn",       "自定义分配器回调（当 `OgmrContextDesc.allocator` 非 `NULL` 时必填）。分配至少 `size` 字节（绝不为 `0`）且按非零 2 的幂 `alignment` 对齐的内存（`size` 不必为 `alignment` 的整数倍），失败时返回 `NULL`；`userdata` 须长于 `OgmrContext` 及全部派生对象存活。"),
  ("OgmrReallocateFn",     "自定义分配器回调（当 `OgmrContextDesc.allocator` 非 `NULL` 时必填）。将非 `NULL` 指针 `ptr` 按原 2 的幂 `alignment` 从 `oldSize` 调整至非零 `newSize`，返回新指针或在失败时返回 `NULL` 且保持 `ptr` 原内容不变；`userdata` 须长于 `OgmrContext` 及全部派生对象存活。"),
  ("OgmrDeallocateFn",     "自定义分配器回调（当 `OgmrContextDesc.allocator` 非 `NULL` 时必填）。释放先前按 `(size, alignment)` 分配的非 `NULL` 指针 `ptr`（核心绝不传入 `NULL`）；`userdata` 须长于 `OgmrContext` 及全部派生对象存活。"),
  ("OgmrInChannelOpenFn",  "可选适配器回调（`NULL` 默认采用 `+INFINITY` 带宽、`outLocus = inLocus` 并保持开放）。在首步对每条自动 `IN` 入口调用一次，通过 `context` 配置有效带宽 `B_eff`、初始 `outLocus` 或即时关闭；`info`、其借用的 `inLocus` 视图与 `context` 仅在回调期间有效，`userdata` 为本次 `ogmrExecutionStep` 传入的指针。"),
  ("OgmrInChannelStepFn",  "`IN` 供给回调（配置 `OgmrInHandler` 或全局 `IN` 回退时必填）。每步对每条活跃 `IN` 信道调用一次，通过 `ogmrInChannelContextSupply` 提交供给、更新 `outLocus` 或关闭；`info`、借用 Locus 视图与 `context` 仅在回调期间有效，`userdata` 为本次 `ogmrExecutionStep` 传入的指针。"),
  ("OgmrInChannelCloseFn", "可选适配器回调（`NULL` 忽略 `IN` 关闭通知）。开放 `IN` 信道关闭时调用一次（`BY_WORLD` 或 `CANCELLED`；`ogmrExecutionRelease` 跳过回调）；`info` 与其借用的 `inLocus`/`outLocus` 视图仅在回调期间有效。"),
  ("OgmrOutChannelOpenFn", "`OUT(concept)` 开启回调（配置全局 `OUT` 回退或 `OUT(concept)` 特化 `OgmrOutHandler` 时必填；`OUT(NONE)` `OgmrOutHandler` 须为 `NULL`）。在 `OUT(concept)` 信道开启时调用（`OUT(NONE)` 不调用），通过 `context` 配置 `B_eff`、初始 `outLocus` 或即时关闭；`info`、借用的 `params`/`inLocus` 视图与 `context` 仅在回调期间有效。"),
  ("OgmrOutChannelPulseFn", "`OUT` 脉冲回调（配置 `OgmrOutHandler` 或全局 `OUT` 回退时必填）。交付瞬时 `OUT(concept)` 脉冲（`B_eff == +INFINITY`，非 `NULL` `context`）及离散只读 `OUT(NONE)` 耗散（`conceptId == 0`，`context == NULL`）；`info`、借用的 `params`/Locus 视图与 `context` 仅在回调期间有效。"),
  ("OgmrOutChannelStreamFn", "`OUT` 流式回调（配置 `OgmrOutHandler` 或全局 `OUT` 回退时必填）。交付按时间步进的 `OUT(concept)` 切片（非 `NULL` `context`）及按步合并的连续只读 `OUT(NONE)` 耗散（`conceptId == 0`，`context == NULL`）；`info`、借用的 `params`/Locus 视图与 `context` 仅在回调期间有效。"),
  ("OgmrOutChannelCloseFn", "`OUT(concept)` 关闭回调（配置全局 `OUT` 回退或 `OUT(concept)` 特化 `OgmrOutHandler` 时必填；`OUT(NONE)` `OgmrOutHandler` 须为 `NULL`）。在自然终止（`DEPLETED`/`BY_WORLD`）与取消（`CANCELLED`）下与 `outChannelOpen` 1:1 配对，`ogmrExecutionRelease` 跳过回调，且从不对 `OUT(NONE)` 调用；`info` 与其借用的 `params`/Locus 视图仅在回调期间有效。"),
  ("OgmrMergeLociFn",      "可选适配器回调（`NULL` 选择确定性首现最大权重回退；亦可通过 `ogmrAdapterBuilderSetMergeLociForLocus` 按非零 `locusTag` 注册覆盖）。通过 `ogmrLocusSinkWrite` 写入合并结果并返回 `OGMR_TRUE` 以合并 `entryCount >= 2` 条内部逻辑权重为正的 Locus；返回 `OGMR_FALSE` 或未成功调用 `ogmrLocusSinkWrite` 时触发基于内部逻辑正权重计算的确定性首现最大权重回退。核心可能将 `entries[i].weight` 统一缩放以适配 binary64，极小相对权重可能向下投影为 `0.0`，因此自定义 `mergeLoci` 回调须容忍 `0.0` 权重条目。`entries`、内嵌 Locus 视图与 `sink` 仅在回调期间有效。"),
  ("OgmrDiagnosticFn",     "可选适配器回调（`NULL` 关闭运行时诊断）。在步进期间接收只读钳制、激活上限与未匹配 Locus 通知；`diagnostic` 仅在回调期间借用有效。"),
  ("OgmrCancelResidualFn", "可选适配器回调（`NULL` 仅抑制余量通知；`ogmrExecutionCancel` 期间仍会执行开放信道的关闭回调）。接收 `ogmrExecutionCancel` 期间排空的拓扑无关正持仓余量；`info` 与其借用的 `locus` 视图仅在回调期间有效。"),
  ("OgmrClassifyLocusFn",  "可选无状态 Locus 分类器回调（`NULL` 关闭分类，所有 Locus 视为标签 `0`）。在执行实例非重入守卫下携带本次 `ogmrExecutionStep` 或 `ogmrExecutionCancel` 的 `userdata` 调用，将 16 字节对齐的 `locus` 视图映射为 `uint32_t` 类型 `locusTag`（`0` 表示通配/未分类，非零值用于选择按 Locus 特化处理器及 `mergeLociForLocus` 覆盖）；`locus` 仅在回调期间借用有效。"),
  ("OgmrStringSinkFn",     "传给 `ogmrLexiconDumpJson` 与 `ogmrGraphDumpJson` 的必填同步 JSON 输出回调（必须非 `NULL`）。接收仅在回调期间有效的借用 UTF-8 JSON 切片 `text`（通过所属 `OgmrContext` 分配器分配并在导出函数返回前释放）；`userdata` 原样透传。")
]

@[ogmr_zh_registry abiHeaderConventionZh]
def abiHeaderConventionZhEntries : List (String × (String × String)) := [
  ("versionMacros",
   ("版本宏",
    s!"`OGMR_VERSION_MAJOR = {versionMajor}` 与 `OGMR_VERSION_MINOR = {versionMinor}` 将 C11 头文件锁定至规范基线 `v{versionString}`。`OGMR_VERSION_PATCH` 是从 `0` 起计的独立 12 位（`0..4095`）原生实现修订号，仅随缺陷修复与性能优化递增，不改变协议语义与二进制 ABI。`OGMR_MAKE_VERSION(major, minor, patch)` 将 `(major:10 | minor:10 | patch:12)` 打包为 `uint32_t`（`OGMR_VERSION`）。独立 C11 `_Static_assert` 校验宏取值、枚举宽度与取值以及 64 位结构体 `sizeof`/`alignof`/`offsetof`；类型化函数指针赋值校验导出函数与回调的签名兼容性。")),
  ("linkageAndCallConv",
   ("调用与可见性宏",
    "每个导出函数均声明为 `OGMR_API <ret> OGMR_CALL <name>(...)`，每个回调指针类型均标注 `OGMR_CALL`。`OGMR_API` 按构建模式选择静态链接（`OGMR_STATIC`）、Windows DLL 导入/导出（经 `OGMR_EXPORTS` 切换 `__declspec(dllimport)` / `__declspec(dllexport)`）或 ELF/Mach-O 默认可见性；`OGMR_CALL` 在 Windows/Cygwin 下为 `__cdecl`，其余平台为默认 C ABI。结构体须保持自然平台对齐（禁止在 `#pragma pack(1)` 下包含 `ogmr.h`）。")),
  ("scalarSentinels",
   ("基础标量与哨兵",
    "`OgmrBool` 为 4 字节 `uint32_t`（`OGMR_FALSE = 0`、`OGMR_TRUE = 1`）；`OGMR_STRLEN = SIZE_MAX` 指示 `OgmrStringView` 对以 NUL 结尾的 C 字符串调用 `strlen` 测长；五类值标识符均以 `0`（`OGMR_*_ID_NONE`）作为缺失哨兵（其中 `OgmrChannelId` 为 64 位 `uint64_t`）。"))
]

@[ogmr_zh_registry generalContractZh]
def generalContractZhEntries : List (String × (String × String)) := [
  ("outputClearing",  ("输出指针入口清零", "凡接收非 `NULL` 输出句柄、值标识符或输出结构体指针（`out*`，含 `*Info`、`OgmrConversionRoute`、`OgmrJsonError` 与 `OgmrValidationError`）的函数，均在校验其他参数前先将其清零或全零初始化（`NULL`、`0` / `OGMR_*_ID_NONE` 或全零字段）。")),
  ("nullSafeRelease", ("NULL 安全引用计数与任意释放顺序", "全部 `ogmr*AddRef` 与 `ogmr*Release` 函数对 `NULL` 均为空操作。共享不可变句柄（`OgmrContext`、`OgmrLexicon`、`OgmrGraph`、`OgmrAdapter`）采用内部原子引用计数并由依赖对象内部保活，可按任意顺序释放。一旦句柄的最后一个引用被释放（或独占构建器、`OgmrExecution` 传入 `ogmr*Release`），其可用生命周期即告结束，此后不得再传给任何 API 函数（例如 `ogmrExecutionGetState` 仅接受 `NULL` 或存活 `OgmrExecution`，不接受已释放句柄）。")),
  ("locusAlignment",  ("Locus 16 字节对齐保证", "核心传入适配器回调的每个非空 `OgmrBytesView.data` 至少按 `max(16, alignof(max_align_t))` 字节对齐（64 位平台为 16 字节；`size == 0` 时 `data == NULL`）。这满足标准布局结构体的 C11 对齐要求，但宿主代码仍须自行遵守 C11 有效类型（effective type）、对象表示与生命周期规则。")),
  ("countBeforePtr",  ("数组视图（计数在前、指针在后）约定", "所有数组视图统一采用 `(count, ptr)` 顺序，并要求 `count == 0 || ptr != NULL`。")),
  ("concurrency",     ("并发与线程安全", "共享不可变句柄（`OgmrContext`、`OgmrLexicon`、`OgmrGraph`、`OgmrAdapter`）支持跨线程无锁并发读取（`OgmrAdapter` 无状态，世界 `userdata` 在每次 `Step`/`Cancel` 调用时传入并只需在单次调用期间有效）。独占所有权的可变构建器（`OgmrLexiconBuilder`、`OgmrGraphBuilder`、`OgmrAdapterBuilder`）与 `OgmrExecution` 跨线程访问须由调用方进行外部同步。")),
  ("borrowedViews",   ("借用视图与回调载荷生命周期", "只读查询输出（包含 `OgmrStringView`、`const OgmrMeasureId*`、`const OgmrParamDesc*`、`const double*` 或 `OgmrInstanceInfo.graph` 中借用子图 `OgmrGraph` 句柄的 `*Info` 结构体）不执行堆分配，在被查询的 `OgmrLexicon` 或 `OgmrGraph` 存活期间保持有效且线程安全（如需独立持有借用子图句柄，请调用 `ogmrGraphAddRef`）。回调载荷指针及其内嵌视图（`inLocus`、`outLocus`、`locus`、`params`、`entries`）仅在当前回调执行期间借用有效。`ogmrLexiconDumpJson` 与 `ogmrGraphDumpJson` 传给 `OgmrStringSinkFn` 的 UTF-8 切片仅在该同步回调期间有效，并在返回前经 `OgmrContext` 分配器释放。")),
  ("compileTimeExactness",
   ("编译期有理数校验与单次舍入物化",
    "构建期校验与图编译（`ogmrLexiconBuilderBuild`、`ogmrGraphBuilderBuild`）对传入的 IEEE-754 输入执行有理数运算，覆盖次马尔可夫权重和、无套利环检查、规范 APSP 路由、平行无限边合并、零延迟收缩环与拓扑带宽求解。落在 `(1, 1 + n * 2^-52]` 内的出边 `(node, exit)` binary64 权重和（例如 `0.1 + 0.9`，其有理和为 `1 + 2^-55`）会被接受，并在降阶至 Core IR 时采用确定性注水式（water-filling）投影：反复将当前最大正权重向下递减 1 个可表示 binary64 ULP（等权时按最小边索引决胜）直至有理和 `<= 1`，同时保持各权重为正并在 `OgmrGraph` 中原样保留作者权重。有限正 `topologyBandwidth` 以单次就近偶舍入物化并钳制至 `[DBL_TRUE_MIN, DBL_MAX]`。")),
  ("runtimeBinary64Boundary",
   ("运行期 IEEE-754 Binary64 边界与不造量",
    "每次 `ogmrExecutionStep` 在有界工作量内终止（受 `maxActivationsPerStep` 与有限图规模约束）、保证不造量并以零堆分配提交回调后状态。所有 `double` 输入均按其实际 IEEE-754 binary64 数值求值，向下安全的内部扣减确保流量、消耗、命中、余量与耗散总和不超过已供给测度。在回调边界上，`budget` 对 `OUT(concept)` 公布向下安全的扣除 `FLOW` 后预算（上限 `DBL_MAX`），对 `OUT(NONE)` 公布合并或离散耗散量，对 `IN` 公布 `inChannelStep` 上限（`dTau == 0.0` 时为 `0.0`，无界 `B_eff == +INFINITY` 且 `dTau > 0.0` 时为 `+INFINITY`，有限 `B_eff` 且 `dTau > 0.0` 时为数学乘积 `B_eff * dTau` 的向下安全 binary64 投影并在有限溢出时饱和至 `DBL_MAX`，例如 `B_eff = DBL_MAX, dTau = 2.0` 公布 `DBL_MAX`）。对任意 `OUT(NONE)` 输出汇或 `ogmrExecutionCancel` 余量槽位，超过 `DBL_MAX` 的数值按至多 `16` 次有限 `DBL_MAX` 回调加至多 `4` 个可表示余数分片排空（每汇每步或每取消槽位上限 `20` 次回调，绝不发出 `INFINITY`）；超过 `16 * DBL_MAX` 的超出部分在权威内部账本中饱和且不再派发后续回调。有限支付（`<= DBL_MAX`）向下投影（`<= exact`，误差 `<= 1 ULP`）。对于低于 `DBL_TRUE_MIN`（`2^-1074`）的正内部余量：在连续 `OUT(NONE)` 刷新与 `ogmrExecutionCancel` 余量槽位上予以保留或省略而不发出零值回调；在离散 `OUT(NONE)` 溢出上，正的次 `DBL_TRUE_MIN` 余量在 C11 回调边界向下投影为 `0.0`。")),
  ("runtimePrecisionAndDecay",
   ("运行期定宽精度与解析 LIF 衰减",
    "运行期数值算术采用无堆分配的定宽表示。核心在回调结算前预先保留可失败的暂存存储，并以零堆分配提交结果状态（与 `OGMR_STATUS_OUT_OF_MEMORY` 契约一致）。对 `leak > 0.0` 的 LIF 节点，C11 运行时计算解析指数衰减 `exp(-leak * dTau)`（在 `OGMR_STEP_MODE_EXACT_SUBSTEP` 下亦采用解析指数跨阈求解）。在有界相对指数窗口内，节点累积器、信道队列与持久缓冲保留余量而不造量、不将正余额当作微尘丢弃。超出该动态范围的超稀疏子窗口余量（以及深度抵消或非二进制有理数再汇合）以向下安全舍入保守暂存至后续步排空，保持不造量与因果容量约束。形式化参考模型与 TCB 对比见 [verification.zh-CN.md#tcb-tier3](verification.zh-CN.md#tcb-tier3)。"))
]

@[ogmr_zh_registry allocatorContractZh]
def allocatorContractZhEntries : List (String × String) := [
  ("allThreeRequired",  "当 `OgmrContextDesc.allocator` 非 `NULL` 时，`allocate`、`reallocate` 与 `deallocate` 必须全部非 `NULL`，否则 `ogmrContextCreate` 返回 `OGMR_STATUS_INVALID_ARGUMENT`。"),
  ("powerOfTwoAlign",   "核心保证 `alignment` 恒为非零 2 的幂次；`size` 不必是 `alignment` 的整数倍。"),
  ("nonZeroAndFailure", "核心绝不以 `0` 尺寸调用 `allocate` / `reallocate`，也不以 `NULL` 调用 `deallocate`；`reallocate` 必接收非 `NULL` 指针与原 `(oldSize, alignment)`，且分配失败返回 `NULL` 时必须保持原内存内容完好。"),
  ("userdataLifetime",  "`allocator.userdata` 的生命周期必须长于 `OgmrContext` 及由其派生的一切句柄与临时 JSON 缓冲区。")
]

@[ogmr_zh_registry scopedMatrixRowZh]
def scopedMatrixRowZhEntries : List (String × (String × String × String × String)) := [
  ("openSetBandwidth", ("允许（`inChannelOpen`，默认 $+\\infty$，$0$ = 持仓）", "允许（`outChannelOpen`，默认 $+\\infty$，$0$ = 持仓）", "不调用（无 `outChannelOpen`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("openSetOutLocus",  ("允许（`inChannelOpen`）", "允许（`outChannelOpen`）", "不调用（无 `outChannelOpen`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("openClose",        ("允许（`inChannelOpen`，以 `BY_WORLD` 关闭）", "允许（`outChannelOpen`，导向 `REST` 并以 `BY_WORLD` 关闭）", "不调用（无 `outChannelOpen`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("inSupply",         ("允许（`inChannelStep`，钳制至 `[0, budget]`）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("inSetOutLocus",    ("允许（`inChannelStep`）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("inClose",          ("允许（`inChannelStep`，以 `BY_WORLD` 关闭）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("outConsume",       ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（钳制至 `[0, budget]`）", "传入 `NULL` 上下文（`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`；过期令牌返回 `OGMR_STATUS_INVALID_STATE`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("outAddMatch",      ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（有限增益 $\\ge 0$）", "传入 `NULL` 上下文（`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`；过期令牌返回 `OGMR_STATUS_INVALID_STATE`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("outSetOutLocus",   ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许", "传入 `NULL` 上下文（`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`；过期令牌返回 `OGMR_STATUS_INVALID_STATE`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("outClose",         ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（`outChannelStream` 解封 $q_{\\text{after}}$ 并以 `BY_WORLD` 关闭；`outChannelPulse` 为返回 `OK` 的空操作）", "传入 `NULL` 上下文（`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`；过期令牌返回 `OGMR_STATUS_INVALID_STATE`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）")),
  ("locusWrite",       ("允许（仅 `mergeLoci`）", "允许（仅 `mergeLoci`）", "允许（仅 `mergeLoci`）", "`OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`）"))
]

@[ogmr_zh_registry firewallRowZh]
def firewallRowZhEntries : List (String × (String × String × String)) := [
  ("bwClamped",   ("`ogmrChannelOpenContextSetBandwidth`（`bandwidth`）", "`NaN`、`-INFINITY` 或 `< 0.0`", "钳制为 `0.0`（`+INFINITY` 保持无界；对照 `ogmrGraphBuilderAddChannel`，后者以 `OGMR_STATUS_INVALID_ARGUMENT` 拒绝 `NaN`/`< 0.0` 并将 `0.0` 降阶为 `+INFINITY`）；见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断)")),
  ("supClamped",  ("`ogmrInChannelContextSupply`（`amount`）", "`NaN`、`+-INFINITY`、`< 0.0` 或有限 `> budget`", "`NaN`/`+-INFINITY`/`< 0.0` -> `0.0`；有限 `> budget` -> 公布的 `budget`（`dTau == 0.0` 时为 `0.0`，有限 `B_eff` 饱和至 `DBL_MAX`）；见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断)")),
  ("consClamped", ("`ogmrOutChannelContextConsume`（`amount`）", "`NaN`、`+-INFINITY`、`< 0.0` 或有限 `> budget`", "`NaN`/`+-INFINITY`/`< 0.0` -> `0.0`；有限 `> budget` -> 公布的 `budget`（上限 `DBL_MAX`）；见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断)")),
  ("matchClamp",  ("`ogmrOutChannelContextAddMatch`（`gain`）", "单次回调内总和 `> 1.0`（`NaN`、`+-INFINITY` 或 `< 0.0` 立即以 `OGMR_STATUS_INVALID_ARGUMENT` 拒绝）", "追加前拒绝非法 `gain`；单次回调内总和 `> 1.0` 按 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断) 归一化")),
  ("actLimit",       ("`ogmrExecutionStep`（`maxActivationsPerStep`）", "达到单步激活上限且仍有就绪任务未完成", "以 `channelId == OGMR_CHANNEL_ID_NONE` 报告并顺延剩余就绪任务；见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断)")),
  ("unhandledLocus", ("信道开启 / `OUT(NONE)` 分发（分类后的 `locusTag`）", "在当前 `strictFlags` 下无匹配的全局或特化处理器", "发出 `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS`（`reported = (double)locusTag`、`clamped = 0.0`、`OUT(NONE)` 时 `channelId = OGMR_CHANNEL_ID_NONE`），跳过 `open`/`close`，按 `unhandledLocusPolicy` 路由 `OUT(concept)`（保持原 `flowKind` 走 `REST` 或直走 `OUT(NONE)`），以零供给关闭 `IN`，并将未匹配 `OUT(NONE)` 直接记入 `dissipated` 账目"))
]

/-! ## 3. Chinese Translations for All 11 Enums & Enumerators -/

@[ogmr_zh_registry enumDocZh]
def enumDocZhEntries : List (String × String) := [
  ("OgmrStatus",               "覆盖构建、JSON 互换、只读查询、作用域回调及执行的统一 C11 状态码。"),
  ("OgmrExitKind",             "内部图信道的出边出口类别。"),
  ("OgmrStepMode",             "步内 LIF 跨阈时机处理模式。"),
  ("OgmrExecutionState",       "`OgmrExecution` 生命周期状态（`0 = FINISHED` 保证零初始化安全）。"),
  ("OgmrFlowKind",             "由图拓扑推导并在 `outChannelOpen` 报告给 `OUT(concept)` 信道的流态类别。"),
  ("OgmrCloseReason",          "边界信道关闭时在 `inChannelClose` / `outChannelClose` 中报告的终止原因。"),
  ("OgmrDiagnosticCode",       "运行时钳制、激活上限与未匹配 Locus 诊断码。"),
  ("OgmrJsonErrorCode",        "构建器 `LoadJson` 操作在 `OgmrJsonError` 中报告的结构化错误码。"),
  ("OgmrValidationErrorCode",  "作者层构建器与 `ogmrAdapterValidateGraph` 在 `OgmrValidationError` 中报告的结构化静态校验错误码。"),
  ("OgmrAdapterStrictFlags",   "控制 `OgmrAdapter` 静态覆盖校验与运行时回退限制的位掩码常量（以 `uint32_t` 传给 `ogmrAdapterBuilderSetStrictFlags`，默认 `0 = OGMR_ADAPTER_STRICT_NONE`）。"),
  ("OgmrUnhandledLocusPolicy", "到达的 `OUT(concept)` 信道分类后的 `locusTag` 无匹配处理器时的运行时路由策略（默认 `0 = OGMR_UNHANDLED_LOCUS_POLICY_REST`）。")
]

@[ogmr_zh_registry enumItemDocZh]
def enumItemDocZhEntries : List (String × String) := [
  -- OgmrStatus
  ("OGMR_STATUS_OK",                "操作成功。"),
  ("OGMR_STATUS_INVALID_ARGUMENT",  "空必填指针、空名称、非法区间/白名单/参数个数、索引越界、跨上下文资产或活跃外部回调令牌、哨兵 0 ID、未知 strictFlags 掩码位或枚举值、非法处理器键/空指针组合，或非钳制操作上的 NaN/非法浮点数、负/非有限 dTau 或 bandwidth < 0.0（作者层内部信道、dTau、ogmrOutChannelContextAddMatch 增益与构建器标量；相比之下，ogmrChannelOpenContextSetBandwidth、ogmrInChannelContextSupply 与 ogmrOutChannelContextConsume 对越界/非有限值执行钳制并报告诊断）。"),
  ("OGMR_STATUS_INVALID_STATE",     "回调令牌已过期（无论原属哪个上下文）、回调作用域不匹配或当前信道角色不允许的操作，或终态执行实例（FINISHED/CANCELLED）。"),
  ("OGMR_STATUS_VALIDATION_FAILED", "词典存在套利环、0 节点空图、次马尔可夫权重和 > 1 + n * 2^-52、测度转换不可达、非收缩零延迟环、ogmrAdapterValidateGraph / ogmrExecutionCreate 中的 0 入口图或适配器覆盖不足、ogmrAdapterBuilderBuild 中不完整或部分配置的全局回调集，或非法/循环 JSON 载荷（构建器构建错误可通过 ogmr*BuilderGetLastError 查询）。"),
  ("OGMR_STATUS_ALREADY_EXISTS",    "同一词典命名空间内测度/概念重名，或原子导入时不同 ID 发生同名冲突。"),
  ("OGMR_STATUS_REENTRANT_CALL",    "在执行实例的适配器回调期间重入该实例，或在同线程的分配器回调期间重入可变构建器。"),
  ("OGMR_STATUS_NOT_FOUND",         "未知非零测度/概念/节点/实例 ID，或只读查询中未找到符号名。"),
  ("OGMR_STATUS_OUT_OF_MEMORY",     "内存分配失败（分配器返回 NULL）。"),
  ("OGMR_STATUS_FORCE32",           "强制 32 位枚举宽度。"),
  -- OgmrExitKind
  ("OGMR_EXIT_KIND_NONE",    "无概念内部节点（conceptId == 0）的出边。"),
  ("OGMR_EXIT_KIND_FLOW",    "世界动作节点（conceptId != 0）的静态预分流 FLOW 出边，按 dq 切分（B_eff == +INFINITY 时为 Q，否则依据 Tier 1 分段可用窗口 t_avail 与本步先前累计排放量 D 结算律取 min(Q, max(0, B_eff * t_avail - D))）。"),
  ("OGMR_EXIT_KIND_MATCH",   "世界动作节点的接触/命中耦合 MATCH 出边。"),
  ("OGMR_EXIT_KIND_REST",    "世界动作节点的余量补集 REST 出边。"),
  ("OGMR_EXIT_KIND_FORCE32", "强制 32 位枚举宽度。"),
  -- OgmrStepMode
  ("OGMR_STEP_MODE_FIXED",         "单步先注水后切片（Refill-Then-Slice）执行，并在步初统一计算 LIF 衰减。"),
  ("OGMR_STEP_MODE_EXACT_SUBSTEP", "在步内 LIF 跨阈时刻 tau0 处切分演化，并将剩余步长（dTau - tau0）向下游传播（leak == 0.0 时求解线性跨阈时刻；leak > 0.0 时求解解析指数跨阈时刻）。"),
  ("OGMR_STEP_MODE_FORCE32",       "强制 32 位枚举宽度。"),
  -- OgmrExecutionState
  ("OGMR_EXECUTION_STATE_FINISHED",  "自然排空终态，无剩余缓冲或在途测度（对 NULL 句柄亦返回此值）。"),
  ("OGMR_EXECUTION_STATE_ACTIVE",    "活跃执行态，接受 ogmrExecutionStep 与 ogmrExecutionCancel。"),
  ("OGMR_EXECUTION_STATE_CANCELLED", "经 ogmrExecutionCancel 显式取消的终态。"),
  ("OGMR_EXECUTION_STATE_FORCE32",   "强制 32 位枚举宽度。"),
  -- OgmrFlowKind
  ("OGMR_FLOW_KIND_CONTINUOUS", "来自 IN 入口、有限带宽内部管道或持续 FLOW 出口的连续流。"),
  ("OGMR_FLOW_KIND_PULSE",      "来自 .lif 跨阈发放或 OUT 信道关闭解封的离散脉冲量子。"),
  ("OGMR_FLOW_KIND_FORCE32",    "强制 32 位枚举宽度。"),
  -- OgmrCloseReason
  ("OGMR_CLOSE_REASON_DEPLETED",  "测度自然排空、瞬时脉冲结算完成或执行实例静默耗尽。"),
  ("OGMR_CLOSE_REASON_BY_WORLD",  "由适配器通过 ogmrChannelOpenContextClose、ogmrInChannelContextClose 或 ogmrOutChannelContextClose（在 outChannelStream 中）主动关闭。"),
  ("OGMR_CLOSE_REASON_CANCELLED", "宿主显式调用 ogmrExecutionCancel。"),
  ("OGMR_CLOSE_REASON_FORCE32",   "强制 32 位枚举宽度。"),
  -- OgmrDiagnosticCode
  ("OGMR_DIAGNOSTIC_CODE_NONE",                 "哨兵值 / 无诊断。"),
  ("OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED",    "inChannelOpen 或 outChannelOpen 带宽为 NaN、-INFINITY 或 < 0.0，已钳制为 0.0（密封持仓）。"),
  ("OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED",     "inChannelStep 供给量为 NaN、+-INFINITY、< 0.0 或 > budget，已钳制至 [0.0, budget]。"),
  ("OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED",     "outChannelPulse 或 outChannelStream 消耗量为 NaN、+-INFINITY、< 0.0 或 > budget，已钳制至 [0.0, budget]。"),
  ("OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED",   "单次 outChannelPulse 或 outChannelStream 回调内追加的 ogmrOutChannelContextAddMatch 增益之和超过 1.0，已按比例归一化并保持两两比值不变。"),
  ("OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT", "触及 maxActivationsPerStep 上限且仍有未完成就绪任务，剩余任务顺延至下一步。"),
  ("OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS",      "运行时分类后的 locusTag 在当前 strictFlags 下无匹配的全局或特化处理器（reported = (double)locusTag，clamped = 0.0；IN/OUT(concept) 时 channelId 为信道 ID，OUT(NONE) 时为 OGMR_CHANNEL_ID_NONE）。"),
  ("OGMR_DIAGNOSTIC_CODE_FORCE32",              "强制 32 位枚举宽度。"),
  -- OgmrJsonErrorCode
  ("OGMR_JSON_ERROR_NONE",               "无错误（零初始化哨兵）。"),
  ("OGMR_JSON_ERROR_SYNTAX",             "RFC-8259 词法或语法 JSON 解析错误。"),
  ("OGMR_JSON_ERROR_SCHEMA_TYPE",        "JSON 值的结构类型或基本类型不符。"),
  ("OGMR_JSON_ERROR_MISSING_FIELD",      "缺少必填 JSON 对象字段或不可自动继承的测度/参数。"),
  ("OGMR_JSON_ERROR_UNKNOWN_FIELD",      "未识别的 JSON 对象字段或未知命名概念参数。"),
  ("OGMR_JSON_ERROR_UNRESOLVED_REF",     "未知测度、概念、外部图、内联子图、实例或节点索引/名称引用。"),
  ("OGMR_JSON_ERROR_DUPLICATE_NAME",     "重复的测度名、概念名、白名单项、参数名、内联子图名、局部节点名或实例名。"),
  ("OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE", "空名称、非法区间、非有限标量、权重超出 [0, 1]、带宽 < 0，或负阈值/漏率。"),
  ("OGMR_JSON_ERROR_VALIDATION_FAILED",  "图/词典语义不变式违反（如 0 节点空图、循环或超深度（> 64）内联子图、参数个数不符、exitKind 不兼容或静态校验失败）。"),
  ("OGMR_JSON_ERROR_FORCE32",            "强制 32 位枚举宽度。"),
  -- OgmrValidationErrorCode
  ("OGMR_VALIDATION_ERROR_NONE",                   "无校验错误（零初始化哨兵）。"),
  ("OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE",        "转换图中存在复合转换增益（prod(rate / (1 - loss))）超过 1 的套利环。"),
  ("OGMR_VALIDATION_ERROR_EMPTY_GRAPH",            "ogmrGraphBuilderBuild 时图不含任何节点，或 ogmrAdapterValidateGraph 时图不含自动 IN 入口（非空 0 入口图属于合法可复用子图，仅在用于执行校验时拒绝）。"),
  ("OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW",   "出边 (node, exit) 权重和超出 1 + n * 2^-52 的 binary64 舍入容差。"),
  ("OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE",     "无穷带宽零延迟环未满足收缩条件（< 1）。"),
  ("OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION", "信道连接的两测度在绑定词典中不存在合法转换路由。"),
  ("OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE",      "节点测度不在其概念的 allowedMeasures 白名单中。"),
  ("OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE",     "显式 measureId 未注册于绑定词典中、省略 measureId（0）时概念不具备单元素白名单以自动继承，或所引用子图使用的测度不在构建器目标词典中。"),
  ("OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT",    "节点参数个数与其概念参数规范不符。"),
  ("OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND",      "信道 exitKind 与源节点是否绑定概念不兼容。"),
  ("OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT",     "概念 ID 未注册于构建器绑定的词典中（直接节点作者层或子图实例化时）。"),
  ("OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE",   "自动 IN 入口的 measureId 在当前 strictFlags 与 classifyLocus 配置下未被适配器覆盖（填充 measureId）。"),
  ("OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT",  "OUT(concept) 节点的 (measureId, conceptId) 在当前 strictFlags 与 classifyLocus 配置下未被适配器覆盖（填充 nodeId、measureId、conceptId）。"),
  ("OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE",     "可发出 OUT(NONE) 的节点 measureId 在当前 strictFlags、classifyLocus 与 unhandledLocusPolicy 配置下未被适配器覆盖（填充 nodeId、measureId）。"),
  ("OGMR_VALIDATION_ERROR_FORCE32",                "强制 32 位枚举宽度。"),
  -- OgmrAdapterStrictFlags
  ("OGMR_ADAPTER_STRICT_NONE",              "不启用回退限制（兼容 v1.0 的默认配置，允许全部全局回退）。"),
  ("OGMR_ADAPTER_STRICT_IN",                "禁止自动 IN 入口回退至全局 (0, 0)，要求特化 InHandler(L, m) 覆盖。"),
  ("OGMR_ADAPTER_STRICT_OUT_CONCEPT",       "禁止 OUT(concept) 节点回退至全局 (0, 0, 0)；允许概念通配 (L, 0, c) 处理器。"),
  ("OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT", "同时禁止全局 (0, 0, 0) 回退与 (L, 0, c) 概念通配处理器，要求精确 (L, m, c) 覆盖（隐含 OGMR_ADAPTER_STRICT_OUT_CONCEPT）。"),
  ("OGMR_ADAPTER_STRICT_OUT_NONE",          "禁止 OUT(NONE) 回退至默认 OutHandler(0, 0, 0) 或全局 outChannelPulse/outChannelStream，要求按测度注册 OutHandler(L, m, 0)。"),
  ("OGMR_ADAPTER_STRICT_LOCUS_TOTAL",       "静态校验时要求除按 Locus 特化处理器（L != 0）外另具备通配（L == 0）覆盖，保证运行期分发全解且不触发 UNHANDLED_LOCUS。"),
  ("OGMR_ADAPTER_STRICT_DEFAULT",           "推荐组合预设：OGMR_ADAPTER_STRICT_IN | OGMR_ADAPTER_STRICT_OUT_CONCEPT（0x03）。"),
  ("OGMR_ADAPTER_STRICT_ALL",               "全部五个已定义限制位的完整掩码（0x1F）。"),
  ("OGMR_ADAPTER_STRICT_FORCE32",           "强制 32 位枚举宽度。"),
  -- OgmrUnhandledLocusPolicy
  ("OGMR_UNHANDLED_LOCUS_POLICY_REST",     "发出 OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS 并保持原 flowKind 将到达的 OUT(concept) 测度路由至节点的 REST 出口（未连边 REST 按常规溢出至 OUT(NONE)）。"),
  ("OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE", "发出 OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS 并将到达的 OUT(concept) 测度直接耗散至 OUT(NONE)，跳过下游 REST 出边。"),
  ("OGMR_UNHANDLED_LOCUS_POLICY_FORCE32",  "强制 32 位枚举宽度。")
]

/-! ## 4. Chinese Translations for All 33 Standard-Layout Structs & Every Field -/

@[ogmr_zh_registry structDocZh]
def structDocZhEntries : List (String × String) := [
  ("OgmrBytesView",        "非拥有不透明字节切片，表示 Locus 上下文；核心传入非空切片时保证 16 字节对齐。"),
  ("OgmrStringView",       "非拥有 UTF-8 字节切片（以 NUL 结尾的 C 字符串可传 OGMR_STRLEN）。"),
  ("OgmrRange",            "闭非空实数区间 [min, max]，支持 -INFINITY 与 +INFINITY 无界端点。"),
  ("OgmrAllocator",        "可选自定义对齐内存分配器，在 ogmrContextCreate 时按值拷贝。"),
  ("OgmrContextDesc",      "引擎级数值精度与单步激活上限配置（全零初始化即采用安全默认值）。"),
  ("OgmrParamDesc",        "概念参数描述符，含可选 UTF-8 名称与闭钳制区间。"),
  ("OgmrConceptDesc",      "词典概念描述符，含静态测度白名单与参数描述。"),
  ("OgmrNodeDesc",         "用于 ogmrGraphBuilderAddNode 的图节点描述符。"),
  ("OgmrChannelDesc",      "OgmrGraphBuilder 中连接任意两个统一节点（本地或实例化）的有向内部信道描述符。"),
  ("OgmrNamedGraph",       "传给 ogmrGraphBuilderLoadJson 的命名已编译 OgmrGraph 条目，用于外部子图引用。"),
  ("OgmrJsonError",        "纯值 JSON 解析/校验诊断输出结构体。"),
  ("OgmrExecutionDesc",    "单个执行实例的可选配置（ogmrExecutionCreate 会拷贝 *desc 及 initialLocus 字节内容）。"),
  ("OgmrMeasureInfo",      "借自 OgmrLexicon 的只读测度元数据。"),
  ("OgmrConceptInfo",      "借自 OgmrLexicon 的只读概念元数据。"),
  ("OgmrConversionInfo",   "来自 OgmrLexicon 的只读原始有向转换边元数据。"),
  ("OgmrConversionRoute",  "已编译的规范最优转换路由摘要。"),
  ("OgmrNodeInfo",         "借自 OgmrGraph 的只读节点元数据与溯源信息。"),
  ("OgmrChannelInfo",      "来自 OgmrGraph 的只读内部信道元数据与溯源信息。"),
  ("OgmrInstanceInfo",     "借自 OgmrGraph 的只读直接子图实例元数据。"),
  ("OgmrGraphEntryInfo",   "来自已编译 OgmrGraph 的只读自动 IN 入口预览。"),
  ("OgmrInChannelOpenInfo",           "传给可选 inChannelOpen 回调的自动 IN 边界信道开启载荷。"),
  ("OgmrInChannelStepInfo",           "传给 inChannelStep 回调的连续 IN 供给步进载荷。"),
  ("OgmrInChannelCloseInfo",          "传给可选 inChannelClose 回调的 IN 边界信道关闭载荷。"),
  ("OgmrOutChannelOpenInfo",          "传给 outChannelOpen 回调的 OUT(concept) 边界信道开启载荷（OUT(NONE) 不调用）。"),
  ("OgmrOutChannelPulseInfo",         "传给 outChannelPulse 回调的瞬时脉冲结算载荷（不含 dTau；conceptId == 0 表示离散只读 OUT(NONE) 耗散；不暴露任何下游出口权重）。"),
  ("OgmrOutChannelStreamInfo",        "传给 outChannelStream 回调的时间步进输出载荷（CONTINUOUS、有限带宽 PULSE 或合并的连续 OUT(NONE)；不暴露任何下游出口权重）。"),
  ("OgmrOutChannelCloseInfo",         "传给 outChannelClose 回调的 OUT(concept) 关闭载荷（自然终止与取消时与 outChannelOpen 1:1 配对；Release 跳过回调；OUT(NONE) 不调用）。"),
  ("OgmrLocusMergeEntry",  "传入 N 元 mergeLoci 的加权 Locus 条目。"),
  ("OgmrDiagnostic",       "运行时钳制、激活上限与未匹配 Locus 诊断载荷。"),
  ("OgmrValidationError",    "经构建器 GetLastError 或 ogmrAdapterValidateGraph 查询的零分配结构化静态校验错误载荷。"),
  ("OgmrCancelResidualInfo", "取消执行实例期间排空的正量物理持仓余量载荷，交付给可选 cancelResidual 回调（拓扑无关）。"),
  ("OgmrInHandler",          "通过 ogmrAdapterBuilderSetInHandler 注册的特化 IN 信道处理器包。"),
  ("OgmrOutHandler",         "通过 ogmrAdapterBuilderSetOutHandler 注册的统一特化 OUT 处理器包，同时覆盖 OUT(concept)（conceptId != 0）与 OUT(NONE)（conceptId == 0）。")
]

@[ogmr_zh_registry fieldDocZh]
def fieldDocZhEntries : List (String × String) := [
  -- OgmrBytesView
  ("OgmrBytesView.data", "字节指针（仅当 size == 0 时允许为 NULL）。"),
  ("OgmrBytesView.size", "字节长度。"),
  -- OgmrStringView
  ("OgmrStringView.data",   "UTF-8 字节指针（仅当 length == 0 时允许为 NULL）。"),
  ("OgmrStringView.length", "UTF-8 字节数（非码点数），或 OGMR_STRLEN。"),
  -- OgmrRange
  ("OgmrRange.min", "下界（非 NaN、非 +INFINITY，且 min <= max）。"),
  ("OgmrRange.max", "上界（非 NaN、非 -INFINITY，且 min <= max）。"),
  -- OgmrAllocator
  ("OgmrAllocator.userdata",   "不透明分配器上下文（须长于 OgmrContext 及全部派生对象存活）。"),
  ("OgmrAllocator.allocate",   "必填对齐内存分配回调。"),
  ("OgmrAllocator.reallocate", "必填对齐内存重分配回调。"),
  ("OgmrAllocator.deallocate", "必填对齐内存释放回调。"),
  -- OgmrContextDesc
  ("OgmrContextDesc.allocator",             "自定义分配器，传 NULL 使用标准系统堆。"),
  ("OgmrContextDesc.maxActivationsPerStep", "单步同步级联与 LIF 激活上限（0 = 默认 65536）。"),
  ("OgmrContextDesc.quantumEpsilon",        "无量纲相对微尘比率（<0/NaN/Inf 非法；0.0 = 默认 1e-9）。"),
  -- OgmrParamDesc
  ("OgmrParamDesc.name",  "可选 UTF-8 参数名（空字符串表示仅按位置传参；非空名在同一概念内须唯一）。"),
  ("OgmrParamDesc.range", "已校验的闭参数钳制区间 [min, max]。"),
  -- OgmrConceptDesc
  ("OgmrConceptDesc.name",                "必填非空 UTF-8 概念名，在概念命名空间内唯一。"),
  ("OgmrConceptDesc.allowedMeasureCount", "测度白名单数量（0 = 任意测度；1 = 唯一绑定测度支持自动继承；>= 2 = 显式白名单）。"),
  ("OgmrConceptDesc.paramCount",          "概念参数个数。"),
  ("OgmrConceptDesc.allowedMeasures",     "互异的已注册非零测度 ID 数组（仅 allowedMeasureCount == 0 时可为 NULL）。"),
  ("OgmrConceptDesc.params",              "参数描述符数组（仅 paramCount == 0 时可为 NULL）。"),
  -- OgmrNodeDesc
  ("OgmrNodeDesc.measureId",  "0 = 当概念恰有 1 个允许测度时自动继承；否则为满足概念白名单的已注册测度 ID。"),
  ("OgmrNodeDesc.conceptId",  "0 = 内部节点（在编译后的 OgmrGraph 中总入度为 0 时自动成为 IN 入口）；非 0 = OUT(concept) 动作节点。"),
  ("OgmrNodeDesc.threshold",  "有限 LIF 阈值（>= 0.0）。"),
  ("OgmrNodeDesc.leak",       "有限 LIF 漏率（>= 0.0；threshold == 0.0 时允许 > 0，降阶时忽略）。"),
  ("OgmrNodeDesc.paramCount", "conceptId == 0 时须为 0，否则须等于 concept.paramCount。"),
  ("OgmrNodeDesc.params",     "有限参数值数组，编译期钳制至 concept.params[i].range。"),
  -- OgmrChannelDesc
  ("OgmrChannelDesc.fromNodeId", "OgmrGraphBuilder 中从 1 开始的统一源节点 ID（须 != 0）。"),
  ("OgmrChannelDesc.toNodeId",   "OgmrGraphBuilder 中从 1 开始的统一目标节点 ID（须 != 0）。"),
  ("OgmrChannelDesc.exitKind",   "内部源节点须为 NONE；概念源节点须为 FLOW、MATCH 或 REST。"),
  ("OgmrChannelDesc.weight",     "有限次马尔可夫权重，取值 [0.0, 1.0]。"),
  ("OgmrChannelDesc.bandwidth",  "非负信道容量，取值 [0.0, +INFINITY]（0.0 与 +INFINITY 均表示无限带宽）。"),
  -- OgmrNamedGraph
  ("OgmrNamedGraph.name",  "必填非空唯一 UTF-8 图标识符，供图 JSON 实例引用。"),
  ("OgmrNamedGraph.graph", "必填非 NULL 的同上下文已编译 OgmrGraph 句柄。"),
  -- OgmrJsonError
  ("OgmrJsonError.byteOffset", "失败位置在 JSON 输入中的 UTF-8 字节偏移（从 0 开始，不可用时为 0）。"),
  ("OgmrJsonError.line",       "源码行号（从 1 开始，不可用时为 0）。"),
  ("OgmrJsonError.column",     "源码列号（从 1 开始，不可用时为 0）。"),
  ("OgmrJsonError.code",       "结构化错误分类（成功时为 OGMR_JSON_ERROR_NONE）。"),
  -- OgmrExecutionDesc
  ("OgmrExecutionDesc.initialLocus", "初始 Locus 字节视图；核心会拷贝其内容并在自动 IN 信道开启时作为 inLocus 传入。"),
  ("OgmrExecutionDesc.sourceTag",    "宿主不透明归属标签（0 合法，核心不解释）。"),
  ("OgmrExecutionDesc.stepMode",     "OGMR_STEP_MODE_FIXED（0）或 OGMR_STEP_MODE_EXACT_SUBSTEP（1）。"),
  -- OgmrMeasureInfo
  ("OgmrMeasureInfo.id",   "上下文唯一的测度标识符。"),
  ("OgmrMeasureInfo.name", "借用 UTF-8 测度名，在所属 OgmrLexicon 存活期间有效。"),
  -- OgmrConceptInfo
  ("OgmrConceptInfo.id",                  "上下文唯一的概念标识符。"),
  ("OgmrConceptInfo.allowedMeasureCount", "测度白名单数量（0 = 任意测度）。"),
  ("OgmrConceptInfo.name",                "借用 UTF-8 概念名，在所属 OgmrLexicon 存活期间有效。"),
  ("OgmrConceptInfo.allowedMeasures",     "借用白名单数组（allowedMeasureCount == 0 时为 NULL）。"),
  ("OgmrConceptInfo.paramCount",          "概念参数个数。"),
  ("OgmrConceptInfo.params",              "借用参数描述符数组（paramCount == 0 时为 NULL）。"),
  -- OgmrConversionInfo
  ("OgmrConversionInfo.fromMeasureId", "源测度标识符。"),
  ("OgmrConversionInfo.toMeasureId",   "目标测度标识符。"),
  ("OgmrConversionInfo.rate",          "直接转换率（> 0.0）。"),
  ("OgmrConversionInfo.loss",          "直接转换损耗比例，取值 [0.0, 1.0)。"),
  -- OgmrConversionRoute
  ("OgmrConversionRoute.reachable", "若 fromId 至 toId 存在有向路径则为 OGMR_TRUE，否则为 OGMR_FALSE。"),
  ("OgmrConversionRoute.hops",      "规范最优路由的最小跳数（自路由或不可达时为 0）。"),
  ("OgmrConversionRoute.rate",      "累计最优转换率乘积（自路由为 1.0；不可达为 0.0）。"),
  ("OgmrConversionRoute.retention", "累计保留率乘积 prod(1 - loss) ∈ (0.0, 1.0]（自路由为 1.0；不可达为 0.0）。"),
  -- OgmrNodeInfo
  ("OgmrNodeInfo.id",           "OgmrGraph 内从 1 开始的局部节点标识符。"),
  ("OgmrNodeInfo.instanceId",   "直接本地节点为 0，否则为所属 1 基子图 OgmrInstanceId。"),
  ("OgmrNodeInfo.sourceNodeId", "直接本地节点为 0，否则当 instanceId != 0 时为子 OgmrGraph 内从 1 开始的 OgmrNodeId。"),
  ("OgmrNodeInfo.measureId",    "已解析的上下文唯一测度标识符。"),
  ("OgmrNodeInfo.conceptId",    "内部节点为 0，否则为上下文唯一概念标识符。"),
  ("OgmrNodeInfo.paramCount",   "参数个数（内部节点为 0）。"),
  ("OgmrNodeInfo.threshold",    "LIF 阈值（>= 0.0）。"),
  ("OgmrNodeInfo.leak",         "LIF 漏率（>= 0.0）。"),
  ("OgmrNodeInfo.params",       "借用参数数组，在所属 OgmrGraph 存活期间有效（paramCount == 0 时为 NULL）。"),
  -- OgmrChannelInfo
  ("OgmrChannelInfo.fromNodeId", "OgmrGraph 内从 1 开始的统一源节点标识符。"),
  ("OgmrChannelInfo.toNodeId",   "OgmrGraph 内从 1 开始的统一目标节点标识符。"),
  ("OgmrChannelInfo.exitKind",   "出口类别（NONE、FLOW、MATCH 或 REST）。"),
  ("OgmrChannelInfo.instanceId", "经 ogmrGraphBuilderAddChannel 添加的直接信道为 0，展开的子图内部信道为其所属 1 基子图 OgmrInstanceId。"),
  ("OgmrChannelInfo.weight",     "作者层原始次马尔可夫边权重，取值 [0.0, 1.0]。"),
  ("OgmrChannelInfo.bandwidth",  "正内部信道容量，取值 (0.0, +INFINITY]。"),
  -- OgmrInstanceInfo
  ("OgmrInstanceInfo.id",          "父 OgmrGraph 内从 1 开始的直接子图实例标识符。"),
  ("OgmrInstanceInfo.firstNodeId", "该子图实例连续节点切片在父 OgmrGraph 中从 1 开始的起始 OgmrNodeId。"),
  ("OgmrInstanceInfo.nodeCount",   "该子图实例贡献的节点总数（等于 ogmrGraphGetNodeCount(graph)）。"),
  ("OgmrInstanceInfo.graph",       "借用的非 NULL 子图 OgmrGraph 句柄，在父 OgmrGraph 存活期间有效（调用 ogmrGraphAddRef 可独立持有）。"),
  -- OgmrGraphEntryInfo
  ("OgmrGraphEntryInfo.measureId",         "自动 IN 入口的上下文唯一测度标识符。"),
  ("OgmrGraphEntryInfo.topologyBandwidth", "核心推导的正传递式瓶颈带宽，取值 (0.0, +INFINITY]。"),
  -- OgmrInChannelOpenInfo
  ("OgmrInChannelOpenInfo.channelId",         "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrInChannelOpenInfo.measureId",         "上下文唯一测度 ID。"),
  ("OgmrInChannelOpenInfo.entryIndex",        "从 0 开始的规范自动 IN 入口索引，取值 [0, entryCount)。"),
  ("OgmrInChannelOpenInfo.entryCount",        "当前图中自动 IN 入口总数。"),
  ("OgmrInChannelOpenInfo.topologyBandwidth", "核心推导的下游传递排泄瓶颈容量，取值 (0.0, +INFINITY]。"),
  ("OgmrInChannelOpenInfo.inLocus",           "16 字节对齐的执行实例初始到达 Locus（与 outLocus 隔离）。"),
  ("OgmrInChannelOpenInfo.sourceTag",         "执行实例的 sourceTag。"),
  -- OgmrInChannelStepInfo
  ("OgmrInChannelStepInfo.channelId", "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrInChannelStepInfo.measureId", "上下文唯一测度 ID。"),
  ("OgmrInChannelStepInfo.dTau",      "以 binary64 表示的步长（>= 0.0）。"),
  ("OgmrInChannelStepInfo.budget",    "本步公布的 binary64 供给上限：dTau == 0.0 时为 0.0，无界（B_eff == +INFINITY）且 dTau > 0.0 时为 +INFINITY，有限 B_eff 且 dTau > 0.0 时为数学乘积 B_eff * dTau 的向下安全 binary64 投影并在有限溢出时饱和至 DBL_MAX（例如 B_eff = DBL_MAX, dTau = 2.0 公布 DBL_MAX）。"),
  ("OgmrInChannelStepInfo.inLocus",   "16 字节对齐的固定初始到达 Locus（不被 outLocus 覆盖）。"),
  ("OgmrInChannelStepInfo.outLocus",  "16 字节对齐的持久世界自有 outLocus（经 ogmrChannelOpenContextSetOutLocus 或 ogmrInChannelContextSetOutLocus 设置前跟随 inLocus）。"),
  ("OgmrInChannelStepInfo.sourceTag", "执行实例的 sourceTag。"),
  -- OgmrInChannelCloseInfo
  ("OgmrInChannelCloseInfo.channelId", "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrInChannelCloseInfo.measureId", "上下文唯一测度 ID。"),
  ("OgmrInChannelCloseInfo.reason",    "BY_WORLD 或 CANCELLED。"),
  ("OgmrInChannelCloseInfo.inLocus",   "16 字节对齐的固定到达 Locus。"),
  ("OgmrInChannelCloseInfo.outLocus",  "16 字节对齐的终态持久世界自有 outLocus。"),
  ("OgmrInChannelCloseInfo.sourceTag", "执行实例的 sourceTag。"),
  -- OgmrOutChannelOpenInfo
  ("OgmrOutChannelOpenInfo.channelId",         "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrOutChannelOpenInfo.flowKind",          "由图拓扑推导的流态：OGMR_FLOW_KIND_CONTINUOUS 或 OGMR_FLOW_KIND_PULSE。"),
  ("OgmrOutChannelOpenInfo.measureId",         "上下文唯一测度 ID。"),
  ("OgmrOutChannelOpenInfo.conceptId",         "非零上下文唯一概念 ID。"),
  ("OgmrOutChannelOpenInfo.paramCount",        "已钳制参数个数。"),
  ("OgmrOutChannelOpenInfo.params",            "不可变已钳制参数数组（paramCount == 0 时为 NULL）。"),
  ("OgmrOutChannelOpenInfo.topologyBandwidth", "核心推导的单位一致传递式瓶颈带宽，取值 [0.0, +INFINITY]。"),
  ("OgmrOutChannelOpenInfo.inLocus",           "16 字节对齐的上游到达 Locus（与 outLocus 隔离）。"),
  ("OgmrOutChannelOpenInfo.sourceTag",         "执行实例的 sourceTag。"),
  -- OgmrOutChannelPulseInfo
  ("OgmrOutChannelPulseInfo.channelId",  "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrOutChannelPulseInfo.measureId",  "上下文唯一测度 ID。"),
  ("OgmrOutChannelPulseInfo.conceptId",  "OUT(concept) 为非零概念 ID；离散只读 OUT(NONE) 耗散为 OGMR_CONCEPT_ID_NONE（0）。"),
  ("OgmrOutChannelPulseInfo.paramCount", "已钳制参数个数（OUT(NONE) 为 0）。"),
  ("OgmrOutChannelPulseInfo.params",     "不可变已钳制参数数组（paramCount == 0 时为 NULL）。"),
  ("OgmrOutChannelPulseInfo.budget",     "OUT(concept) 为向下安全的非 FLOW 预算 (1 - W_flow) * Q（上限 DBL_MAX）；离散 OUT(NONE) 为离散溢出的向下安全 binary64 投影（溢出时最多分片为 20 次回调，正的次 DBL_TRUE_MIN 余量投影为 0.0；见第 1.1 节）。"),
  ("OgmrOutChannelPulseInfo.inLocus",    "16 字节对齐的上游到达 Locus（不被 outLocus 覆盖）。"),
  ("OgmrOutChannelPulseInfo.outLocus",   "16 字节对齐的持久世界自有 outLocus（OUT(NONE) 上等于 inLocus）。"),
  ("OgmrOutChannelPulseInfo.sourceTag",  "执行实例的 sourceTag。"),
  -- OgmrOutChannelStreamInfo
  ("OgmrOutChannelStreamInfo.channelId",  "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrOutChannelStreamInfo.measureId",  "上下文唯一测度 ID。"),
  ("OgmrOutChannelStreamInfo.conceptId",  "OUT(concept) 为非零概念 ID；连续只读 OUT(NONE) 耗散为 OGMR_CONCEPT_ID_NONE（0）。"),
  ("OgmrOutChannelStreamInfo.paramCount", "已钳制参数个数（OUT(NONE) 为 0）。"),
  ("OgmrOutChannelStreamInfo.params",     "不可变已钳制参数数组（paramCount == 0 时为 NULL）。"),
  ("OgmrOutChannelStreamInfo.dTau",       "OUT(concept) 上信道可用时间窗口（t_avail >= 0.0）的向下安全 binary64 投影（遵循 Tier 1 分段 t_avail 与本步先前累计排放量 D 结算律），或合并连续 OUT(NONE) 上的最长待处理活动窗口。"),
  ("OgmrOutChannelStreamInfo.budget",     "OUT(concept) 为向下安全的扣除 FLOW 后切片预算 (1 - W_flow) * dq（B_eff == +INFINITY 时 dq = Q，否则依据 Tier 1 分段 t_avail 与本步先前累计排放量 D 结算律取 min(Q, max(0, B_eff * t_avail - D))，上限 DBL_MAX）；OUT(NONE) 为合并耗散量。"),
  ("OgmrOutChannelStreamInfo.inLocus",    "16 字节对齐的上游到达 Locus（不被 outLocus 覆盖）。"),
  ("OgmrOutChannelStreamInfo.outLocus",   "16 字节对齐的持久世界自有 outLocus（写入前跟踪 inLocus；OUT(NONE) 上等于 inLocus）。"),
  ("OgmrOutChannelStreamInfo.sourceTag",  "执行实例的 sourceTag。"),
  -- OgmrOutChannelCloseInfo
  ("OgmrOutChannelCloseInfo.channelId",  "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrOutChannelCloseInfo.measureId",  "上下文唯一测度 ID。"),
  ("OgmrOutChannelCloseInfo.conceptId",  "非零上下文唯一概念 ID。"),
  ("OgmrOutChannelCloseInfo.reason",     "DEPLETED、BY_WORLD 或 CANCELLED。"),
  ("OgmrOutChannelCloseInfo.paramCount", "已钳制参数个数。"),
  ("OgmrOutChannelCloseInfo.params",     "不可变已钳制参数数组（paramCount == 0 时为 NULL）。"),
  ("OgmrOutChannelCloseInfo.inLocus",    "16 字节对齐的终态上游到达 Locus。"),
  ("OgmrOutChannelCloseInfo.outLocus",   "16 字节对齐的终态持久世界自有 outLocus。"),
  ("OgmrOutChannelCloseInfo.sourceTag",  "执行实例的 sourceTag。"),
  -- OgmrLocusMergeEntry
  ("OgmrLocusMergeEntry.locus",  "16 字节对齐的输入分支 Locus。"),
  ("OgmrLocusMergeEntry.weight", "未归一化的非负 binary64 测度权重（无需和为 1）。核心基于内部逻辑正权重选择条目并计算默认首现最大权重回退，随后可能将 entries[i].weight 统一缩放以适配 binary64；极小相对权重可能向下投影为 0.0，因此自定义 mergeLoci 回调须容忍 0.0 权重条目。"),
  -- OgmrDiagnostic
  ("OgmrDiagnostic.code",      "诊断码（1..6）。"),
  ("OgmrDiagnostic.channelId", "触发诊断的信道关联 ID（ACTIVATION_LIMIT_HIT 与 OUT(NONE) UNHANDLED_LOCUS 时为 OGMR_CHANNEL_ID_NONE）。"),
  ("OgmrDiagnostic.reported",  "适配器提交的原始值、增益和、激活上限，或 UNHANDLED_LOCUS 时的 (double)locusTag。"),
  ("OgmrDiagnostic.clamped",   "核心实际生效的钳制后数值（UNHANDLED_LOCUS 时为 0.0）。"),
  ("OgmrDiagnostic.sourceTag", "执行实例的 sourceTag。"),
  -- OgmrValidationError
  ("OgmrValidationError.code",        "结构化静态校验错误码（无错误时为 OGMR_VALIDATION_ERROR_NONE）。"),
  ("OgmrValidationError.instanceId",  "直接本地节点、非实例错误或内联嵌套 JSON 子图内校验错误时为 0；否则为所属 1 基子图 OgmrInstanceId。"),
  ("OgmrValidationError.nodeId",      "涉事的统一 1 基构建器 OgmrNodeId（不适用时，或 JSON 校验错误发生在内联嵌套子图而非根图节点时为 0）。"),
  ("OgmrValidationError.exitKind",    "涉事出口类别（不适用时为 OGMR_EXIT_KIND_NONE）。"),
  ("OgmrValidationError.measureId",   "涉事主测度或源测度 ID（不适用时为 0）。"),
  ("OgmrValidationError.toMeasureId", "转换不可达或环路涉及的目标测度 ID（不适用时为 0）。"),
  ("OgmrValidationError.conceptId",   "涉事概念 ID（不适用时为 0）。"),
  ("OgmrValidationError.value",       "涉事数值，如溢出权重和或套利环增益（不适用时为 0.0）。对于 OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE，尽管有理数校验证明环增益 > 1，该 C11 binary64 double 诊断字段在次 ULP 套利增益（如 rate = 1、loss = 2^-54）下可能舍入为 1.0，因此调用方必须以 code == OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE 为准，不得断言 value > 1.0。"),
  -- OgmrCancelResidualInfo
  ("OgmrCancelResidualInfo.measureId", "被取消余量所属的上下文唯一测度 ID。"),
  ("OgmrCancelResidualInfo.amount",    "位于 [DBL_TRUE_MIN, DBL_MAX] 内的向下安全有限正余量，遵循第 1.1 节的 binary64 溢出分片、向下投影与低于 DBL_TRUE_MIN 省略规则。"),
  ("OgmrCancelResidualInfo.locus",     "余量滞留处的 16 字节对齐 Locus 字节视图（输出信道 outLocus、节点 Locus 或 initLocus、内部管道 Locus 或令牌 Locus）。"),
  ("OgmrCancelResidualInfo.sourceTag", "执行实例来源标签。"),
  -- OgmrInHandler
  ("OgmrInHandler.open",  "可选 IN 开启回调（NULL 表示默认 +INFINITY 带宽、outLocus = inLocus 并保持开放）。"),
  ("OgmrInHandler.step",  "必填非 NULL 的 IN 步进回调。"),
  ("OgmrInHandler.close", "可选 IN 关闭回调（NULL 表示空操作）。"),
  -- OgmrOutHandler
  ("OgmrOutHandler.open",   "conceptId != 0 时必填非 NULL；conceptId == 0（OUT(NONE)）时必须为 NULL。"),
  ("OgmrOutHandler.pulse",  "必填非 NULL 的脉冲结算回调。"),
  ("OgmrOutHandler.stream", "必填非 NULL 的流式结算回调。"),
  ("OgmrOutHandler.close",  "conceptId != 0 时必填非 NULL；conceptId == 0（OUT(NONE)）时必须为 NULL。")
]

/-! ## 5. Chinese Translations for All 6 Function Groups & All 89 Core Exported Functions -/

def funcGroupLabelZh : CFuncGroup → String
  | .context         => "上下文管理（Context）"
  | .lexicon         => "词典构建、查询与生命周期（Lexicon）"
  | .graph           => "图构建、组合、自省与生命周期（Graph）"
  | .adapter         => "无状态适配器构建与生命周期（Adapter）"
  | .scopedCallbacks => "回调作用域操作（Scoped Callbacks）"
  | .execution       => "执行实例生命周期（Execution）"

/-- Structured table of `(fnName, docZh, preconditionsZh, statusMatrixZh)` for all 89 exported C11 functions
    (list-backed so `ogmr_spec_gen` enforces 100% forward coverage, 0 orphan/duplicate keys, exact
    precondition counts, and exact `OgmrStatus` matrix code alignment). -/
@[ogmr_zh_registry funcSpecZh]
def funcSpecZhEntries : List (String × (String × List String × List (String × String))) := [
  -- 5.1 Context (3)
  ("ogmrContextCreate", (
      "创建引用计数的 `OgmrContext`，管理自定义分配器、数值精度与单步激活上限配置及全局测度/概念 ID 分配。",
      ["`outContext` 必须非 `NULL`（入口处先清零为 `NULL`）。",
       "`desc` 可为 `NULL`（默认系统堆、`maxActivationsPerStep = 65536`、`quantumEpsilon = 1e-9`）。",
       "若 `desc->allocator` 非 `NULL`，三个分配器回调必须全部非 `NULL`。",
       "`desc->quantumEpsilon` 须为有限非负数（`0.0` 选用默认值 `1e-9`）。"],
      [("OGMR_STATUS_OK", "上下文创建成功（引用计数为 1）并写入 `*outContext`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`outContext == NULL`、分配器回调不完整，或 `quantumEpsilon` 为负/NaN/无穷大。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "分配器分配失败。")])),
  ("ogmrContextAddRef", (
      "原子递增 `context` 的引用计数（`NULL` 安全空操作）。",
      ["`context` 可为 `NULL`。"],
      [])),
  ("ogmrContextRelease", (
      "原子递减 `context` 的引用计数，归零时销毁（`NULL` 安全空操作；派生对象内部自行保活）。",
      ["`context` 可为 `NULL`。"],
      [])),

  -- 5.2 LexiconBuilder (10)
  ("ogmrLexiconBuilderCreate", (
      "创建关联至 `context` 的可变 `OgmrLexiconBuilder`。",
      ["`context` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "词典构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderImport", (
      "将 `sourceLexicon` 的全部测度、概念与转换边原子导入 `builder` 并保留上下文唯一 ID。相同 ID 的重复导入幂等；入口处重置先前的 `GetLastError` 诊断，失败时保持先前暂存的作者内容与上下文 ID 分配器状态不变。",
      ["`builder` 与 `sourceLexicon` 必须非 `NULL` 且同属一个 `OgmrContext`。"],
      [("OGMR_STATUS_OK", "符号与转换边合并完成。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、`sourceLexicon == NULL` 或跨上下文不匹配。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "测度或概念命名空间内存在不同 ID 同名冲突（保持先前暂存作者内容与上下文 ID 分配器状态不变）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败（保持先前暂存作者内容与上下文 ID 分配器状态不变）。")])),
  ("ogmrLexiconBuilderAddMeasure", (
      "在测度命名空间中注册非空唯一 UTF-8 测度名，并分配上下文唯一的 `OgmrMeasureId`。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存的作者内容与上下文 ID 分配器状态不变。",
      ["`builder` 与 `outMeasureId` 必须非 `NULL`（入口处 `*outMeasureId` 清零为 `0`）。",
       "`name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。"],
      [("OGMR_STATUS_OK", "测度注册成功并写入 `*outMeasureId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空句柄/输出指针，或 `name` 为空/非法。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`builder` 中已存在同名的测度。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败，或上下文测度 ID 空间（`UINT32_MAX`）耗尽。")])),
  ("ogmrLexiconBuilderAddConversion", (
      "添加有向转换边 `(fromId -> toId)`，指定转换率 `rate` 与损耗比例 `loss`（允许同对测度间多条平行边，编译期选择规范最优路由）。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存的作者内容与上下文 ID 分配器状态不变。",
      ["`builder != NULL`、`fromId != 0`、`toId != 0`。",
       "`rate` 有限且 `> 0.0`；`loss` 有限且 `0.0 <= loss < 1.0`。"],
      [("OGMR_STATUS_OK", "转换边添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、哨兵 `0` ID，或 `rate` / `loss` 超出合法值域。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "`fromId` 或 `toId` 未注册于 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderAddConcept", (
      "在 `builder` 中注册具备可选测度白名单与经校验参数区间描述符的命名概念，并写入上下文唯一的 `OgmrConceptId`。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存的作者内容与上下文 ID 分配器状态不变。",
      ["`builder`、`desc` 与 `outConceptId` 必须非 `NULL`（入口处 `*outConceptId` 清零为 `0`）。",
       "`desc->name` 必须非空；`desc->allowedMeasureCount == 0 || desc->allowedMeasures != NULL`；`desc->paramCount == 0 || desc->params != NULL`。",
       "`desc->allowedMeasures` 中的每项均须非零、互异且已注册于 `builder`。",
       "每个 `desc->params[i].range` 须合法（`!isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max`），且概念内所有非空参数名须唯一。"],
      [("OGMR_STATUS_OK", "概念注册成功并写入 `*outConceptId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、空/非法 `name`、非零计数配空指针、`allowedMeasures` 含 0 或重复项、非法 `OgmrRange`，或非空参数名重复。"),
       ("OGMR_STATUS_NOT_FOUND", "`desc->allowedMeasures` 中的某非零测度 ID 未注册于 `builder`。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`builder` 中已存在同名的概念。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败，或上下文概念 ID 空间（`UINT32_MAX`）耗尽。")])),
  ("ogmrLexiconBuilderLoadJson", (
      "解析并校验 `ogmr-lexicon/1.0.0` UTF-8 JSON 文档（允许 `OGMR_STRLEN`；格式见 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节与 `spec/schemas/`），可选先导入 `imports`，成功时原子替换暂存内容。入口处重置先前的 `GetLastError` 诊断；临时解析缓冲区通过 `OgmrContext` 分配器分配并在返回前释放。失败时保持先前暂存作者内容与上下文 ID 分配器状态不变，若 `outError` 非 `NULL` 则填充 `*outError`（`OgmrJsonError`），且语义校验失败同步记录于 `ogmrLexiconBuilderGetLastError`。",
      ["`builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。",
       "`importCount == 0 || imports != NULL`；每个 `imports[i]` 必须非 `NULL` 且与 `builder` 同属一个 `OgmrContext`。",
       "`json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。"],
      [("OGMR_STATUS_OK", "JSON 解析、校验并原子加载至 `builder`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、非法 `imports` 视图或空/跨上下文导入句柄，或非法 `json` 视图（`length > 0 && data == NULL`）。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "JSON 语法、Schema、引用、重名、值域或语义校验错误（`outError` 非 `NULL` 时填充；语义失败同时更新 `GetLastError`；保持先前暂存作者内容与上下文 ID 分配器状态不变）。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`imports` 之间存在不同 ID 同名冲突（保持先前暂存作者内容与上下文 ID 分配器状态不变）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败（保持先前暂存作者内容与上下文 ID 分配器状态不变）。")])),
  ("ogmrLexiconBuilderClear", (
      "清空全部暂存测度、概念与转换边以供复用，保留 `OgmrContext` 绑定；全局测度/概念 ID 永不回收，已构建的 `OgmrLexicon` 不受影响。",
      ["`builder` 必须非 `NULL`。"],
      [("OGMR_STATUS_OK", "构建器已清空待复用。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrLexiconBuilderBuild", (
      "在有理数算术下校验全局无套利条件（任意环满足 `prod(rate / (1 - loss)) <= 1`）并预计算规范最优转换路由，生成不可变 `OgmrLexicon`。保留先前暂存的作者内容，被接受时在入口处重置 `ogmrLexiconBuilderGetLastError`，并在校验失败时记录结构化 `OgmrValidationError`（非校验类失败如 `outLexicon == NULL` 返回 `OGMR_STATUS_INVALID_ARGUMENT` 或 `OGMR_STATUS_OUT_OF_MEMORY` 不生成校验错误；务必以 `code` 判定，见 `OgmrValidationError.value`）。",
      ["`builder` 与 `outLexicon` 必须非 `NULL`（入口处 `*outLexicon` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "不可变 `OgmrLexicon` 构建成功并写入 `*outLexicon`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outLexicon == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "转换图中存在套利环（有理数 `prod(rate / (1 - loss)) > 1`；在 `GetLastError` 中记录为 `OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE`；务必以 `code` 判定而非断言 `value > 1.0`）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderGetLastError", (
      "将 `builder` 记录的最近一次结构化静态校验错误拷贝至 `*outError`，不分配内存也不修改构建器状态。只读查询保留所存诊断；被接受的可变构建器操作在入口处重置先前诊断并在校验失败时记录新的结构化校验错误（初始以及 `Clear` 或任一未失败的可变操作后全零）。",
      ["`builder` 与 `outError` 必须非 `NULL`（入口处 `*outError` 全零初始化）。"],
      [("OGMR_STATUS_OK", "结构化校验错误已拷贝至 `*outError`（无错误时 `code == OGMR_VALIDATION_ERROR_NONE`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outError == NULL`（`outError` 非 `NULL` 时清零）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrLexiconBuilderRelease", (
      "释放 `OgmrLexiconBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])),

  -- 5.3 Lexicon Lifecycle, Read-Only Queries & JSON Dump (14)
  ("ogmrLexiconAddRef", (
      "原子递增不可变 `OgmrLexicon` 的引用计数（`NULL` 安全空操作）。",
      ["`lexicon` 可为 `NULL`。"],
      [])),
  ("ogmrLexiconRelease", (
      "原子递减不可变 `OgmrLexicon` 的引用计数（`NULL` 安全空操作；由依赖的图与构建器内部保活）。",
      ["`lexicon` 可为 `NULL`。"],
      [])),
  ("ogmrLexiconFindMeasure", (
      "按 UTF-8 名称 `name` 在 `lexicon` 中查找测度，并将其上下文唯一 `OgmrMeasureId` 写入 `*outId`。",
      ["`lexicon` 与 `outId` 必须非 `NULL`（入口处 `*outId` 清零为 `0`）。",
       "`name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。"],
      [("OGMR_STATUS_OK", "找到测度并将 ID 写入 `*outId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`、`outId == NULL`，或 `name` 为空/非法。"),
       ("OGMR_STATUS_NOT_FOUND", "`lexicon` 中不存在同名的测度。")])),
  ("ogmrLexiconFindConcept", (
      "按 UTF-8 名称 `name` 在 `lexicon` 中查找概念，并将其上下文唯一 `OgmrConceptId` 写入 `*outId`。",
      ["`lexicon` 与 `outId` 必须非 `NULL`（入口处 `*outId` 清零为 `0`）。",
       "`name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。"],
      [("OGMR_STATUS_OK", "找到概念并将 ID 写入 `*outId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`、`outId == NULL`，或 `name` 为空/非法。"),
       ("OGMR_STATUS_NOT_FOUND", "`lexicon` 中不存在同名的概念。")])),
  ("ogmrLexiconGetMeasureCount", (
      "返回 `lexicon` 中的测度总数；若 `lexicon == NULL` 则返回 `0`。",
      ["`lexicon` 可为 `NULL`。"],
      [])),
  ("ogmrLexiconGetMeasureAt", (
      "按索引（从 0 开始，依 `OgmrMeasureId` 升序）读取测度元数据并写入 `*outInfo`；借用的 `name` 在 `lexicon` 存活期间有效。",
      ["`lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrLexiconGetMeasureCount(lexicon)`。"],
      [("OGMR_STATUS_OK", "测度元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`、`outInfo == NULL`，或 `index` 越界。")])),
  ("ogmrLexiconGetMeasureInfo", (
      "读取测度 `id` 的只读元数据并写入 `*outInfo`；借用的 `name` 在 `lexicon` 存活期间有效。",
      ["`lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`id != OGMR_MEASURE_ID_NONE`。"],
      [("OGMR_STATUS_OK", "测度元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`、`outInfo == NULL`，或 `id == OGMR_MEASURE_ID_NONE`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `id` 不存在于 `lexicon`。")])),
  ("ogmrLexiconGetConceptCount", (
      "返回 `lexicon` 中的概念总数；若 `lexicon == NULL` 则返回 `0`。",
      ["`lexicon` 可为 `NULL`。"],
      [])),
  ("ogmrLexiconGetConceptAt", (
      "按索引（从 0 开始，依 `OgmrConceptId` 升序）读取概念元数据并写入 `*outInfo`；借用视图在 `lexicon` 存活期间有效。",
      ["`lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrLexiconGetConceptCount(lexicon)`。"],
      [("OGMR_STATUS_OK", "概念元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`、`outInfo == NULL`，或 `index` 越界。")])),
  ("ogmrLexiconGetConceptInfo", (
      "读取概念 `id` 的只读元数据并写入 `*outInfo`；借用视图在 `lexicon` 存活期间有效。",
      ["`lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`id != OGMR_CONCEPT_ID_NONE`。"],
      [("OGMR_STATUS_OK", "概念元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`、`outInfo == NULL`，或 `id == OGMR_CONCEPT_ID_NONE`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `id` 不存在于 `lexicon`。")])),
  ("ogmrLexiconGetConversionCount", (
      "返回 `lexicon` 中原始有向转换边总数；若 `lexicon == NULL` 则返回 `0`。",
      ["`lexicon` 可为 `NULL`。"],
      [])),
  ("ogmrLexiconGetConversionAt", (
      "按索引（从 0 开始）读取原始转换边元数据并写入 `*outInfo`。",
      ["`lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrLexiconGetConversionCount(lexicon)`。"],
      [("OGMR_STATUS_OK", "转换边元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`、`outInfo == NULL`，或 `index` 越界。")])),
  ("ogmrLexiconGetConversionRoute", (
      "查询 `fromId` 至 `toId` 的已编译规范最优转换路由并写入 `*outRoute`（不可达时返回 `reachable == OGMR_FALSE`；自路由返回 `hops == 0, rate == 1.0, retention == 1.0`）。",
      ["`lexicon` 与 `outRoute` 必须非 `NULL`（入口处 `*outRoute` 全零初始化）。",
       "`fromId != OGMR_MEASURE_ID_NONE` 且 `toId != OGMR_MEASURE_ID_NONE`。"],
      [("OGMR_STATUS_OK", "路由摘要已写入 `*outRoute`（`reachable` 为 `OGMR_TRUE` 或 `OGMR_FALSE`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL`、`outRoute == NULL`，或哨兵 `0` 测度 ID。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `fromId` 或 `toId` 不存在于 `lexicon`。")])),
  ("ogmrLexiconDumpJson", (
      "使用所属 `OgmrContext` 分配器将 `lexicon` 序列化为规范 `ogmr-lexicon/1.0.0` UTF-8 JSON（格式见 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节与 `spec/schemas/`），将借用 UTF-8 切片同步交付给 `OgmrStringSinkFn` `sink(userdata, text)`，并在返回前释放全部临时缓冲区。",
      ["`lexicon` 与 `sink` 必须非 `NULL`（`userdata` 原样透传给 `sink`）。"],
      [("OGMR_STATUS_OK", "规范 JSON 已同步交付至 `sink`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` 或 `sink == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "序列化 JSON 期间内存分配失败（不调用 `sink`）。")])),

  -- 5.4 GraphBuilder (10)
  ("ogmrGraphBuilderCreate", (
      "创建绑定至已编译 `lexicon` 的独占可变 `OgmrGraphBuilder`。",
      ["`lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "图构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrGraphBuilderAddNode", (
      "向 `builder` 添加直接本地节点（`instanceId == 0`），校验概念测度白名单与参数个数，并写入从 1 开始的统一 `OgmrNodeId`。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存作者内容不变，并在 `GetLastError` 中记录结构化校验错误。",
      ["`builder`、`desc` 与 `outNodeId` 必须非 `NULL`（入口处 `*outNodeId` 清零为 `0`）。",
       "`threshold` 与 `leak` 必须为有限非负数。",
       "若 `conceptId == 0`：`measureId != 0` 且 `paramCount == 0`；若 `conceptId != 0`：`paramCount == concept.paramCount`、全部 `params[i]` 必须有限（构建期钳制至 `concept.params[i].range`），且 `measureId` 必须满足概念白名单（仅当 `allowedMeasureCount == 1` 时允许 `0` 自动继承）。"],
      [("OGMR_STATUS_OK", "节点添加成功并将 1 基统一 ID 写入 `*outNodeId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、非唯一自动继承时缺测度、测度不在概念白名单内、`paramCount` 不符、负/非有限 `threshold` 或 `leak`，或非有限概念参数 `params[i]`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `measureId` 或 `conceptId` 不存在于构建器绑定的 `OgmrLexicon`（在 `GetLastError` 中记录 `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` 或 `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT`）。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrGraphBuilderAddInstance", (
      "将已编译子图 `graph`（任意 `entryCount >= 0`，支持嵌套子图）作为连续节点切片实例化到 `builder` 中，附带溯源信息拷贝其内部节点与信道，并写入从 1 开始的 `OgmrInstanceId`；`graph` 使用的全部测度与概念须同上下文且存在于目标 `OgmrLexicon` 中。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存作者内容不变，并在 `GetLastError` 中记录未解析的测度/概念错误。",
      ["`builder`、`graph` 与 `outInstanceId` 必须非 `NULL`（入口处 `*outInstanceId` 清零为 `0`）。"],
      [("OGMR_STATUS_OK", "子图实例化成功并将 1 基实例 ID 写入 `*outInstanceId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针或跨上下文 `graph`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "`graph` 引用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中（在 `GetLastError` 中记录 `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` 或 `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` 及涉事 `instanceId`、`nodeId`）。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrGraphBuilderGetInstanceNode", (
      "将子图实例 `instanceId` 内的 1 基节点 `graphNodeId` 映射为 `builder` 中对应的 1 基统一 `OgmrNodeId`（`firstNodeId + (graphNodeId - 1)`），供 `ogmrGraphBuilderAddChannel` 连线使用。",
      ["`builder` 与 `outNodeId` 必须非 `NULL`（入口处 `*outNodeId` 清零为 `0`）。",
       "`instanceId != OGMR_INSTANCE_ID_NONE` 且 `graphNodeId != OGMR_NODE_ID_NONE`。"],
      [("OGMR_STATUS_OK", "1 基统一 `OgmrNodeId` 已写入 `*outNodeId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、`outNodeId == NULL`，或 `instanceId` / `graphNodeId` 为哨兵 `0`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `instanceId` 不存在于 `builder`，或 `graphNodeId` 超出对应子图的节点数。")])),
  ("ogmrGraphBuilderAddChannel", (
      "在 `builder` 中添加直接有向内部信道（`instanceId == 0`），连接任意两个统一节点 `(fromNodeId -> toNodeId)`（本地或实例化），要求 `bandwidth >= 0.0`（`0.0` 与 `+INFINITY` 均表示无限带宽）且次马尔可夫权重位于 `[0.0, 1.0]`。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存作者内容不变，并在 `GetLastError` 中记录 `OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND` 错误。",
      ["`builder` 与 `desc` 必须非 `NULL`；`fromNodeId != 0` 且 `toNodeId != 0`。",
       "`exitKind == OGMR_EXIT_KIND_NONE` 当且仅当源节点 `conceptId == 0`，否则为 `FLOW`、`MATCH` 或 `REST`。",
       "`weight` 有限且位于 `[0.0, 1.0]`；`bandwidth >= 0.0`（`0.0` 与 `+INFINITY` 降阶为无限带宽，`< 0.0` 或 `NaN` 拒绝）。"],
      [("OGMR_STATUS_OK", "内部信道添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、哨兵 `0` 节点 ID、`exitKind` 不匹配、非法权重，或 `bandwidth < 0.0` / `NaN`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "`fromNodeId` 或 `toNodeId` 在 `builder` 中不存在。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrGraphBuilderLoadJson", (
      "解析并校验 `ogmr-graph/1.0.0` UTF-8 JSON 文档（允许 `OGMR_STRLEN`；格式见 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节与 `spec/schemas/`），从 `graphs` 解析外部子图引用（`OgmrNamedGraph` 条目须具唯一非空名称且可指向同一 `OgmrGraph` 句柄），成功时原子替换暂存内容。入口处重置先前的 `GetLastError` 诊断；临时解析缓冲区通过 `OgmrContext` 分配器分配并在返回前释放。失败时保持先前暂存作者内容不变，若 `outError` 非 `NULL` 则填充 `*outError`（`OgmrJsonError`），且语义校验失败同步记录于 `ogmrGraphBuilderGetLastError`（若错误发生在内联嵌套子图而非根图节点，则将 `instanceId` 与 `nodeId` 清零）。",
      ["`builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。",
       "`graphCount == 0 || graphs != NULL`；每项 `graphs[i]` 须具备非空唯一 UTF-8 `name` 及同上下文非 `NULL` 的 `graph` 句柄（不同名称可指向同一 `OgmrGraph` 句柄）。",
       "`json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。"],
      [("OGMR_STATUS_OK", "JSON 解析、校验并原子加载至 `builder`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、非法 `graphs` 视图、空/重复外部图名、空/跨上下文图句柄，或非法 `json` 视图。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "JSON 语法、Schema、引用、重名、值域、循环或超深度内联子图、0 节点空图或语义校验错误（`outError` 非 `NULL` 时填充；语义失败同时写入 `GetLastError`，若错误发生在内联嵌套子图而非根图节点则将 `instanceId` 与 `nodeId` 清零；保持先前暂存作者内容不变）。"),
       ("OGMR_STATUS_NOT_FOUND", "所引用外部图使用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中（在 `GetLastError` 中记录 `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` 或 `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT`，若在内联嵌套子图内触发则将 `instanceId` 与 `nodeId` 清零；保持先前暂存作者内容不变）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败（保持先前暂存作者内容不变）。")])),
  ("ogmrGraphBuilderClear", (
      "清空全部暂存节点、子图实例与信道以供复用，保留容量与 `OgmrLexicon` 绑定；局部 `OgmrNodeId` 与 `OgmrInstanceId` 均重新从 `1` 开始编号，已构建的 `OgmrGraph` 不受影响。",
      ["`builder` 必须非 `NULL`。"],
      [("OGMR_STATUS_OK", "图构建器已清空待复用。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrGraphBuilderBuild", (
      "校验并将暂存节点、子图实例与信道编译为不可变 `OgmrGraph`，无损保留作者图面、直接子图实例 DAG 与双向溯源信息。通过向 Core IR 执行 1-ULP 向下权重投影（见第 1.1 节）容忍落在 `(1, 1 + n * 2^-52]` 内的出边 `(node, exit)` binary64 权重和，同时原样保留作者权重；凡 `entryCount >= 1` 均编译 Core IR，非空 0 入口图作为可复用子图成功构建（`entryCount == 0`，在 `ogmrAdapterValidateGraph` 与 `ogmrExecutionCreate` 时拒绝）。保留先前暂存的作者内容，被接受时在入口处重置 `ogmrGraphBuilderGetLastError`，并在校验失败时记录结构化 `OgmrValidationError`（非校验类失败如 `outGraph == NULL` 返回 `OGMR_STATUS_INVALID_ARGUMENT` 或 `OGMR_STATUS_OUT_OF_MEMORY` 不生成校验错误）。",
      ["`builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "不可变 `OgmrGraph` 编译成功（当且仅当 `ogmrGraphGetEntryCount(*outGraph) >= 1` 时可直接执行）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outGraph == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "0 节点空图（`OGMR_VALIDATION_ERROR_EMPTY_GRAPH`）、合并权重和 `> 1 + n * 2^-52`、测度转换不可达，或存在非收缩无穷带宽环（可通过 `ogmrGraphBuilderGetLastError` 查询）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrGraphBuilderGetLastError", (
      "将 `builder` 记录的最近一次结构化静态校验错误拷贝至 `*outError`，不分配内存也不修改构建器状态。只读查询（含 `ogmrGraphBuilderGetInstanceNode` 与 `ogmrGraphBuilderGetLastError`）保留所存诊断；被接受的可变构建器操作在入口处重置先前诊断并在校验失败时记录新的结构化校验错误（初始以及 `Clear` 或任一未失败的可变操作后全零）。",
      ["`builder` 与 `outError` 必须非 `NULL`（入口处 `*outError` 全零初始化）。"],
      [("OGMR_STATUS_OK", "结构化校验错误已拷贝至 `*outError`（无错误时 `code == OGMR_VALIDATION_ERROR_NONE`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outError == NULL`（`outError` 非 `NULL` 时清零）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrGraphBuilderRelease", (
      "释放 `OgmrGraphBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])),

  -- 5.5 Graph Lifecycle, Cold-Path Introspection & JSON Dump (13)
  ("ogmrGraphAddRef", (
      "原子递增不可变 `OgmrGraph` 的引用计数（`NULL` 安全空操作）。",
      ["`graph` 可为 `NULL`。"],
      [])),
  ("ogmrGraphRelease", (
      "原子递减不可变 `OgmrGraph` 的引用计数（`NULL` 安全空操作；由依赖的 `OgmrGraphBuilder`、父 `OgmrGraph` 与活跃执行实例内部保活）。",
      ["`graph` 可为 `NULL`。"],
      [])),
  ("ogmrGraphGetNodeCount", (
      "返回 `graph` 中的统一节点总数；若 `graph == NULL` 则返回 `0`。",
      ["`graph` 可为 `NULL`。"],
      [])),
  ("ogmrGraphGetNodeAt", (
      "按索引（从 0 开始，`id = index + 1`）读取统一节点元数据与溯源（`instanceId`、`sourceNodeId`）并写入 `*outInfo`；借用的 `params` 在 `graph` 存活期间有效。",
      ["`graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrGraphGetNodeCount(graph)`。"],
      [("OGMR_STATUS_OK", "节点元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`、`outInfo == NULL`，或 `index` 越界。")])),
  ("ogmrGraphGetNodeInfo", (
      "读取 1 基统一 `nodeId` 对应节点的只读元数据与溯源并写入 `*outInfo`；借用的 `params` 在 `graph` 存活期间有效。",
      ["`graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`nodeId != OGMR_NODE_ID_NONE`。"],
      [("OGMR_STATUS_OK", "节点元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`、`outInfo == NULL`，或 `nodeId == OGMR_NODE_ID_NONE`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `nodeId` 超出 `ogmrGraphGetNodeCount(graph)`。")])),
  ("ogmrGraphGetChannelCount", (
      "返回 `graph` 中的内部信道总数；若 `graph == NULL` 则返回 `0`。",
      ["`graph` 可为 `NULL`。"],
      [])),
  ("ogmrGraphGetChannelAt", (
      "按索引（从 0 开始）读取内部信道元数据与溯源（直接信道 `instanceId == 0`，子图展开信道为所属 1 基子图 `OgmrInstanceId`）并写入 `*outInfo`。",
      ["`graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrGraphGetChannelCount(graph)`。"],
      [("OGMR_STATUS_OK", "信道元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`、`outInfo == NULL`，或 `index` 越界。")])),
  ("ogmrGraphGetInstanceCount", (
      "返回 `graph` 中记录的直接子图实例总数；若 `graph == NULL` 则返回 `0`。",
      ["`graph` 可为 `NULL`。"],
      [])),
  ("ogmrGraphGetInstanceAt", (
      "按索引（从 0 开始，`id = index + 1`）读取直接子图实例元数据并写入 `*outInfo`；借用的 `outInfo->graph` 在 `graph` 存活期间有效（调用 `ogmrGraphAddRef` 可独立持有）。",
      ["`graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrGraphGetInstanceCount(graph)`。"],
      [("OGMR_STATUS_OK", "子图实例元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`、`outInfo == NULL`，或 `index` 越界。")])),
  ("ogmrGraphGetInstanceInfo", (
      "读取 1 基直接子图实例 `instanceId` 的只读元数据并写入 `*outInfo`；借用的 `outInfo->graph` 在 `graph` 存活期间有效（调用 `ogmrGraphAddRef` 可独立持有）。",
      ["`graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`instanceId != OGMR_INSTANCE_ID_NONE`。"],
      [("OGMR_STATUS_OK", "子图实例元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`、`outInfo == NULL`，或 `instanceId == OGMR_INSTANCE_ID_NONE`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `instanceId` 超出 `ogmrGraphGetInstanceCount(graph)`。")])),
  ("ogmrGraphGetEntryCount", (
      "返回 `graph` 中规范自动 `IN` 入口总数（`graph == NULL` 或合法的 0 入口可复用子图返回 `0`）。",
      ["`graph` 可为 `NULL`。"],
      [])),
  ("ogmrGraphGetEntryAt", (
      "按规范开启序（索引从 0 开始）读取自动 `IN` 入口元数据（`measureId` 与 `topologyBandwidth`）并写入 `*outInfo`。",
      ["`graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrGraphGetEntryCount(graph)`。"],
      [("OGMR_STATUS_OK", "自动 `IN` 入口元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`、`outInfo == NULL`，或 `index` 越界。")])),
  ("ogmrGraphDumpJson", (
      "使用所属 `OgmrContext` 分配器将 `graph` 序列化为规范扁平 `ogmr-graph/1.0.0` UTF-8 JSON（格式见 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节与 `spec/schemas/`），将借用 UTF-8 切片同步交付给 `OgmrStringSinkFn` `sink(userdata, text)`，并在返回前释放全部临时缓冲区。",
      ["`graph` 与 `sink` 必须非 `NULL`（`userdata` 原样透传给 `sink`）。"],
      [("OGMR_STATUS_OK", "规范扁平 JSON 已同步交付至 `sink`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL` 或 `sink == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "序列化 JSON 期间内存分配失败（不调用 `sink`）。")])),

  -- 5.6 AdapterBuilder & Stateless Immutable Adapter (23)
  ("ogmrAdapterBuilderCreate", (
      "创建关联至 `context` 的 `OgmrAdapterBuilder`（所有回调与特化处理器均清空，`strictFlags = OGMR_ADAPTER_STRICT_NONE`，`unhandledLocusPolicy = OGMR_UNHANDLED_LOCUS_POLICY_REST`）。",
      ["`context` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "适配器构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrAdapterBuilderSetInChannelOpen", (
      "在 `builder` 上设置或清除（`NULL` 表示默认 `+INFINITY` 带宽、`outLocus = inLocus`、保持开放）可选全局回退 `inChannelOpen` 回调。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以使用默认开启行为）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetInChannelStep", (
      "在 `builder` 上设置或清除（`NULL`）全局回退 `inChannelStep` 回调（配置了全局 `inChannelOpen`/`inChannelClose` 或未注册任何特化 `IN` 处理器时必填）。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetInChannelClose", (
      "在 `builder` 上设置或清除（`NULL` 表示空操作）可选全局回退 `inChannelClose` 回调。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以忽略 `IN` 关闭事件）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetOutChannelOpen", (
      "在 `builder` 上设置或清除（`NULL`）全局回退 `outChannelOpen` 回调（仅在 `conceptId != 0` 的 `OUT(concept)` 上调用；构建时全局 4 项 `OUT` 回调须全设或全为 `NULL`）。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetOutChannelPulse", (
      "在 `builder` 上设置或清除（`NULL`）全局回退 `outChannelPulse` 回调（处理 `PULSE` 且 `B_eff == +INFINITY` 的瞬时脉冲以及离散 `OUT(NONE)`；构建时全局 4 项 `OUT` 回调须全设或全为 `NULL`）。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetOutChannelStream", (
      "在 `builder` 上设置或清除（`NULL`）全局回退 `outChannelStream` 回调（处理 `CONTINUOUS`、有限带宽 `PULSE` 以及合并的连续 `OUT(NONE)`；构建时全局 4 项 `OUT` 回调须全设或全为 `NULL`）。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetOutChannelClose", (
      "在 `builder` 上设置或清除（`NULL`）全局回退 `outChannelClose` 回调（自然终止与取消时与 `outChannelOpen` 1:1 配对；`ogmrExecutionRelease` 跳过回调；`OUT(NONE)` 不调用；构建时全局 4 项 `OUT` 回调须全设或全为 `NULL`）。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetMergeLoci", (
      "在 `builder` 上设置或清除可选全局 N 元 `mergeLoci` 回调（无按 Locus `mergeLociForLocus` 覆盖适用时调用）。每当 `mergeLoci` 为 `NULL`、返回 `OGMR_FALSE` 或未成功调用 `ogmrLocusSinkWrite` 时，核心采用确定性首现最大权重回退。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以选择确定性首现最大权重回退）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetDiagnostic", (
      "在 `builder` 上设置或清除（`NULL`）可选的运行时钳制、激活上限与未匹配 Locus `diagnostic` 回调。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以关闭诊断）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetCancelResidual", (
      "在 `builder` 上设置或清除（`NULL` 仅抑制 `cancelResidual` 通知；`ogmrExecutionCancel` 期间仍会执行开放信道的 `inChannelClose` / `outChannelClose` 回调）可选的拓扑无关 `cancelResidual` 回调。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL`，仅抑制 `cancelResidual` 通知，同时在 `ogmrExecutionCancel` 期间仍执行开放信道的关闭回调）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetStrictFlags", (
      "在 `builder` 上设置 5 位 `OgmrAdapterStrictFlags` 掩码，控制静态图覆盖校验与运行时处理器分发允许的全局/通配回退范围（默认 `OGMR_ADAPTER_STRICT_NONE = 0`；`ogmrAdapterBuilderClear` 将其重置为 `0`）。拒绝任何超出 `OGMR_ADAPTER_STRICT_ALL`（`0x1F`）的未知位。",
      ["`builder` 必须非 `NULL`。",
       "`(strictFlags & ~OGMR_ADAPTER_STRICT_ALL) == 0`。"],
      [("OGMR_STATUS_OK", "覆盖限制标记更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`，或设置了未知位（`(strictFlags & ~OGMR_ADAPTER_STRICT_ALL) != 0`）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetUnhandledLocusPolicy", (
      "在 `builder` 上设置到达 `OUT(concept)` 信道分类后的 `locusTag` 无匹配处理器时的运行时路由策略（默认 `OGMR_UNHANDLED_LOCUS_POLICY_REST`；`ogmrAdapterBuilderClear` 将其重置为 `REST`）。",
      ["`builder` 必须非 `NULL`。",
       "`policy` 必须为 `OGMR_UNHANDLED_LOCUS_POLICY_REST`（`0`）或 `OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE`（`1`）。"],
      [("OGMR_STATUS_OK", "未匹配 Locus 路由策略更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或未知 `policy` 枚举值。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetClassifyLocus", (
      "在 `builder` 上设置或清除（`NULL` 表示关闭分类，所有 Locus 均视为标签 `0`）可选无状态 `classifyLocus` 回调。为 `NULL` 时，按 Locus 特化（`locusTag != 0`）处理器与 `mergeLociForLocus` 覆盖不可达且不计入静态图覆盖。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以关闭 Locus 分类）。"],
      [("OGMR_STATUS_OK", "分类器回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetInHandler", (
      "在 `builder` 上注册、替换或移除（`handler == NULL`，幂等）键为 `(locusTag, measureId)` 的特化 `IN` 信道处理器包（`locusTag == 0` 匹配任意 Locus；`measureId` 须非零）。开启期优先级：`(L, m)`（`L != 0` 时）> `(0, m)` > 全局 `(0, 0)`（未设 `STRICT_IN` 时）。",
      ["`builder` 必须非 `NULL` 且 `measureId != OGMR_MEASURE_ID_NONE`。",
       "若 `handler != NULL`，`handler->step` 必须非 `NULL`（`handler->open` 与 `handler->close` 可选）；`handler == NULL` 移除 `(locusTag, measureId)` 的注册。"],
      [("OGMR_STATUS_OK", "特化 IN 处理器注册、替换或移除成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、`measureId == OGMR_MEASURE_ID_NONE`，或 `handler != NULL && handler->step == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "插入处理器条目时内存分配失败。")])),
  ("ogmrAdapterBuilderSetOutHandler", (
      "在 `builder` 上注册、替换或移除（`handler == NULL`，幂等）键为 `(locusTag, measureId, conceptId)` 的特化 `OUT` 处理器包。当 `conceptId != 0`（`OUT(concept)`）时，`locusTag` 与 `measureId` 均可为 `0` 或非零，`handler != NULL` 要求全部 4 个回调（`open`、`pulse`、`stream`、`close`）非 `NULL`。当 `conceptId == 0`（`OUT(NONE)`）时，键 `(0, 0, 0)`、`(0, m, 0)`、`(L, m, 0)` 合法，拒绝 `(L != 0, 0, 0)` 以消除菱形歧义，且 `handler != NULL` 要求 `open == NULL && close == NULL && pulse != NULL && stream != NULL`。",
      ["`builder` 必须非 `NULL`。",
       "当 `conceptId == OGMR_CONCEPT_ID_NONE` 时，禁止 `(locusTag != 0 && measureId == OGMR_MEASURE_ID_NONE)`。",
       "若 `handler != NULL`：`conceptId != 0` 要求 `open`、`pulse`、`stream`、`close` 全部非 `NULL`；`conceptId == 0` 要求 `open` 与 `close` 为 `NULL` 且 `pulse` 与 `stream` 非 `NULL`。"],
      [("OGMR_STATUS_OK", "特化 OUT 处理器注册、替换或移除成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、非法 `OUT(NONE)` 键 `(locusTag != 0, 0, 0)`，或 `*handler` 回调空/非空组合非法。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "插入处理器条目时内存分配失败。")])),
  ("ogmrAdapterBuilderSetMergeLociForLocus", (
      "在 `builder` 上为非零 `locusTag` 注册、替换或移除（`fn == NULL`，幂等）按 Locus 的 `mergeLoci` 覆盖回调。当 `classifyLocus != NULL` 且全部 `entryCount >= 2` 条待合并输入分类为同一非零 `locusTag` 时优先调用（若该覆盖返回 `OGMR_FALSE` 或未成功调用 `ogmrLocusSinkWrite`，核心直接回退至确定性首现最大权重条目而不调用全局 `mergeLoci`）；否则回退至全局 `mergeLoci` 及确定性首现最大权重规则。",
      ["`builder` 必须非 `NULL` 且 `locusTag != 0`（`fn == NULL` 移除该 `locusTag` 的覆盖）。"],
      [("OGMR_STATUS_OK", "按 Locus 的 mergeLoci 覆盖更新或移除成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `locusTag == 0`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "插入覆盖条目时内存分配失败。")])),
  ("ogmrAdapterBuilderClear", (
      "清空 `builder` 上全部全局回调、特化 `IN`/`OUT` 处理器、`classifyLocus`、`mergeLociForLocus` 覆盖，并将 `strictFlags` 重置为 `OGMR_ADAPTER_STRICT_NONE`（`0`）、`unhandledLocusPolicy` 重置为 `OGMR_UNHANDLED_LOCUS_POLICY_REST`（`0`），同时保留 `OgmrContext` 绑定；已构建的 `OgmrAdapter` 不受影响。",
      ["`builder` 必须非 `NULL`。"],
      [("OGMR_STATUS_OK", "适配器构建器已清空待复用。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderBuild", (
      "校验全局/特化处理器完整性并编译可跨执行实例与世界复用的无状态不可变 `OgmrAdapter`。全局 `IN` 回退须合法（`inChannelStep != NULL`）或完全未设置（`inChannelOpen == NULL && inChannelStep == NULL && inChannelClose == NULL` 且已通过 `ogmrAdapterBuilderSetInHandler` 注册至少一项特化处理器）；全局 `OUT` 回退须全部 4 项非 `NULL` 或全部 4 项为 `NULL`。部分配置的全局 `IN`/`OUT` 回调集及缺少任何 `IN` 处理器的配置均返回 `OGMR_STATUS_VALIDATION_FAILED`。构建器保持配置不变。",
      ["`builder` 与 `outAdapter` 必须非 `NULL`（入口处 `*outAdapter` 清零为 `NULL`）。",
       "全局 `IN` 回调须满足 `inChannelStep != NULL`，或全部 3 项全局 `IN` 回调均为 `NULL` 且已注册至少一项特化 `IN` 处理器。",
       "全局 `OUT` 回调（`outChannelOpen`、`outChannelPulse`、`outChannelStream`、`outChannelClose`）须全为非 `NULL` 或全为 `NULL`。"],
      [("OGMR_STATUS_OK", "无状态不可变 `OgmrAdapter` 编译成功并写入 `*outAdapter`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outAdapter == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "部分配置全局 `IN` 回调（`inChannelStep == NULL` 但 `inChannelOpen` 或 `inChannelClose` 非 `NULL`）、部分配置全局 `OUT` 回调（仅设置 4 项中的 1 至 3 项），或既无全局 `inChannelStep` 也未注册任何特化 `IN` 处理器。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrAdapterBuilderRelease", (
      "释放 `OgmrAdapterBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])),
  ("ogmrAdapterAddRef", (
      "原子递增无状态不可变 `OgmrAdapter` 的引用计数（`NULL` 安全空操作）。",
      ["`adapter` 可为 `NULL`。"],
      [])),
  ("ogmrAdapterValidateGraph", (
      "纯只读、线程安全的前置校验函数，执行与 `ogmrExecutionCreate` 完全一致的静态覆盖检查：校验 `adapter` 与 `graph` 同属同一 `OgmrContext`、`ogmrGraphGetEntryCount(graph) >= 1`，并在经编译投影后的图上按 `adapter` 的 `strictFlags`、`classifyLocus` 与 `unhandledLocusPolicy` 检查每条自动 `IN` 入口、每个 `OUT(concept)` 节点以及全部五类静态 `OUT(NONE)` 发射源均已覆盖（当 `classifyLocus == NULL` 或启用 `OGMR_ADAPTER_STRICT_LOCUS_TOTAL` 时，`L != 0` 处理器不计入静态覆盖）。五类静态 `OUT(NONE)` 发射源包括：（1）binary64 1-ULP 向下投影后不完整的路由分流（无概念 `NONE` 或概念 `MATCH`/`REST` 权重和 `< 1.0`），（2）LIF 阈值存储或正漏出率（`threshold > 0.0` 或 `leak > 0.0`），（3）正权重边规范转换路由上的有损转换跳（含归属于边源节点 `nodeId` 的中间跳源测度），（4a）沿非 LIF 零延迟正权重边从任意有向非 LIF 零延迟环可达的非 LIF 节点（量子截断）及（4b）位于任意正权重无穷带宽有向环（含经 LIF 节点介导的环路）上的概念节点（重入阻断），（5）`unhandledLocusPolicy == OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE` 且通配 `(0, m, c)` 未覆盖的概念节点。`outError != NULL` 时在入口处清零，并在 `OGMR_STATUS_VALIDATION_FAILED` 时写入结构化错误详情。",
      ["`adapter` 与 `graph` 必须非 `NULL` 且同属同一 `OgmrContext`。",
       "`outError` 可选（允许 `NULL`；非 `NULL` 时在入口处全零初始化为 `OGMR_VALIDATION_ERROR_NONE`）。"],
      [("OGMR_STATUS_OK", "`graph` 可执行（`entryCount >= 1`）且在 `adapter` 当前 `strictFlags`、`classifyLocus` 与 `unhandledLocusPolicy` 下被静态覆盖（非 `NULL` 时 `*outError` 已清零）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`adapter == NULL`、`graph == NULL` 或跨上下文 `adapter` / `graph`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "`graph` 不含自动 `IN` 入口（`OGMR_VALIDATION_ERROR_EMPTY_GRAPH`），或存在未静态覆盖的自动 `IN` 入口（`OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE`）、`OUT(concept)` 节点（`OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT`）或可发出 `OUT(NONE)` 的节点/有损转换跳（`OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE`），非 `NULL` 时写入 `*outError`。")])),
  ("ogmrAdapterRelease", (
      "原子递减无状态不可变 `OgmrAdapter` 的引用计数（`NULL` 安全空操作；由活跃执行实例内部保活）。",
      ["`adapter` 可为 `NULL`。"],
      [])),

  -- 5.7 Scoped Callback Context Actions (11)
  ("ogmrChannelOpenContextSetBandwidth", (
      "在 `inChannelOpen` 或 `outChannelOpen` 回调中设置边界信道有效带宽 `B_eff`（最后一次写入生效；默认 `+INFINITY`；显式 `0.0` 为密封持仓）。负值、`-INFINITY` 或 `NaN` 钳制为 `0.0` 并报告 `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED`。",
      ["`context` 必须为当前活跃 `inChannelOpen` 或 `outChannelOpen` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "有效带宽已记录（`< 0.0`、`-INFINITY` 或 `NaN` 已钳制为 `0.0`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`，或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。")])),
  ("ogmrChannelOpenContextSetOutLocus", (
      "在 `inChannelOpen` 或 `outChannelOpen` 回调中初始化持久世界自有 `outLocus`（核心立即拷贝字节；最后一次写入生效），与上游 `inLocus` 隔离。",
      ["`context` 必须为当前活跃 `inChannelOpen` 或 `outChannelOpen` 调用的有效令牌。",
       "`outLocus.size == 0 || outLocus.data != NULL`。"],
      [("OGMR_STATUS_OK", "初始持久 `outLocus` 已记录。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`、`context` 为属于其他 `OgmrContext` 的活跃回调令牌，或 `outLocus.size > 0 && outLocus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝 Locus 缓冲区失败。")])),
  ("ogmrChannelOpenContextClose", (
      "请求在开启阶段立即以 `OGMR_CLOSE_REASON_BY_WORLD` 关闭信道：`inChannelOpen` 跳过步进并派发 `inChannelClose`；`outChannelOpen` 跳过步进、将到达测度保持原 `flowKind` 导向 `REST` 并派发 `outChannelClose`。",
      ["`context` 必须为当前活跃 `inChannelOpen` 或 `outChannelOpen` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "已排期立即关闭。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`，或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。")])),
  ("ogmrInChannelContextSupply", (
      "在 `IN` 信道的 `inChannelStep` 回调中提交连续外部供给量（最后一次写入生效；默认 `0.0`）。负值、非有限值或超出 `budget` 时钳制至 `[0.0, budget]` 并报告 `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED`。",
      ["`context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "供给量已记录（越界或非有限值已钳制至 `[0.0, budget]`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`，或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `inChannelStep` 作用域外调用。")])),
  ("ogmrInChannelContextSetOutLocus", (
      "在 `inChannelStep` 回调中更新持久世界自有 `outLocus`（核心立即拷贝字节；最后一次写入生效），与上游 `inLocus` 隔离并随发射令牌向下游传递。",
      ["`context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。",
       "`outLocus.size == 0 || outLocus.data != NULL`。"],
      [("OGMR_STATUS_OK", "持久 `outLocus` 更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`、`context` 为属于其他 `OgmrContext` 的活跃回调令牌，或 `outLocus.size > 0 && outLocus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `inChannelStep` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝 Locus 缓冲区失败。")])),
  ("ogmrInChannelContextClose", (
      "排期在当前 `inChannelStep` 回调结束时关闭 `IN` 信道，并派发可选 `inChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`。",
      ["`context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "已排期在当前 `inChannelStep` 回调结束时派发 `inChannelClose(BY_WORLD)`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`，或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `inChannelStep` 作用域外调用。")])),
  ("ogmrOutChannelContextConsume", (
      "在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 回调中提交从 `budget` 消耗的测度（最后一次写入生效；默认 `0.0`）。负值、非有限值或超出 `budget` 时钳制至 `[0.0, budget]` 并报告 `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED`。",
      ["`context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌（只读 `OUT(NONE)` 上为 `NULL`）。"],
      [("OGMR_STATUS_OK", "消耗量已记录（越界或非有限值已钳制至 `[0.0, budget]`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`（含只读 `OUT(NONE)` 调用），或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。")])),
  ("ogmrOutChannelContextAddMatch", (
      "在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 中追加目标耦合份额（`gain >= 0.0`），作用于未消耗余量池（关闭时含解封余量）；若该单次输出回调内追加的增益之和超过 `1.0`，核心按比例归一化并报告 `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`。",
      ["`context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。",
       "`hitLocus.size == 0 || hitLocus.data != NULL`；`gain` 有限且 `>= 0.0`。"],
      [("OGMR_STATUS_OK", "命中条目追加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`（含只读 `OUT(NONE)` 调用）、`context` 为属于其他 `OgmrContext` 的活跃回调令牌、非法 `hitLocus`，或 `gain` 为 `NaN`、`+-INFINITY` 或 `< 0.0`。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "追加命中条目失败。")])),
  ("ogmrOutChannelContextSetOutLocus", (
      "在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 回调中更新持久世界自有 `outLocus`（核心立即拷贝字节；最后一次写入生效），与上游 `inLocus` 隔离并随后续回调及下游出口传递。",
      ["`context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。",
       "`outLocus.size == 0 || outLocus.data != NULL`。"],
      [("OGMR_STATUS_OK", "持久 `outLocus` 更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`（含只读 `OUT(NONE)` 调用）、`context` 为属于其他 `OgmrContext` 的活跃回调令牌，或 `outLocus.size > 0 && outLocus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝 Locus 缓冲区失败。")])),
  ("ogmrOutChannelContextClose", (
      "在 `outChannelStream` 中，排期于当前输出结算结束、后续级联处理之前关闭信道（`OGMR_CLOSE_REASON_BY_WORLD`）并将 `q_after` 以 `PULSE` 来源解封至 `MATCH`/`REST` 分配池。在 `outChannelPulse` 中执行返回 `OGMR_STATUS_OK` 的纯空操作（脉冲信道恒以 `OGMR_CLOSE_REASON_DEPLETED` 关闭）。",
      ["`context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。"],
      [("OGMR_STATUS_OK", "已排期关闭（`outChannelStream`）或接受空操作（`outChannelPulse`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`（含只读 `OUT(NONE)` 调用），或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。")])),
  ("ogmrLocusSinkWrite", (
      "在 `mergeLoci` 回调中向活跃 `OgmrLocusSink` 拷贝合并后的 Locus 载荷（最后一次成功写入生效）。每当 `mergeLoci` 为 `NULL`、返回 `OGMR_FALSE` 或未成功调用 `ogmrLocusSinkWrite` 时，核心回退至确定性首现最大权重输入 Locus。",
      ["`sink` 必须为当前活跃 `mergeLoci` 调用的有效非 `NULL` 令牌。",
       "`locus.size == 0 || locus.data != NULL`。"],
      [("OGMR_STATUS_OK", "Locus 已写入 Locus 写入槽。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`sink == NULL`、`sink` 为属于其他 `OgmrContext` 的活跃回调令牌，或 `locus.size > 0 && locus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "令牌已过期，或在活跃 `mergeLoci` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝 Locus 缓冲区失败。")])),

  -- 5.8 Execution Lifecycle (5)
  ("ogmrExecutionCreate", (
      "绑定同上下文的可执行 `graph`（`ogmrGraphGetEntryCount(graph) >= 1`）与 `adapter` 并拷贝 `*desc`（含 `initialLocus` 字节），创建 `ACTIVE` 态 `OgmrExecution`。分配运行状态前执行与 `ogmrAdapterValidateGraph` 相同的静态覆盖校验，不触发任何适配器回调；自动 `IN` 信道于首次 `ogmrExecutionStep` 开启；传入 0 入口图或在 `adapter` 的 `strictFlags`/`classifyLocus`/`unhandledLocusPolicy` 下覆盖不足时返回 `OGMR_STATUS_VALIDATION_FAILED`。",
      ["`graph`、`adapter` 与 `outExecution` 必须非 `NULL`（入口处 `*outExecution` 清零为 `NULL`），且 `graph` 与 `adapter` 须同属一个 `OgmrContext`。",
       "`graph` 必须至少包含一个自动 `IN` 入口（`ogmrGraphGetEntryCount(graph) >= 1`）并通过 `ogmrAdapterValidateGraph(adapter, graph, ...)`。",
       "`desc` 可为 `NULL`（默认空 `initialLocus`、`sourceTag = 0`、`OGMR_STEP_MODE_FIXED`）；若非 `NULL`，其 `initialLocus` 与 `stepMode` 须合法。"],
      [("OGMR_STATUS_OK", "活跃执行实例创建成功并写入 `*outExecution`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空必填指针、跨上下文 `graph`/`adapter`、非法 `initialLocus` 或未知 `stepMode`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "`graph` 不含自动 `IN` 入口（`ogmrGraphGetEntryCount(graph) == 0`），或 `adapter` 在当前 `strictFlags`、`classifyLocus` 与 `unhandledLocusPolicy` 下未通过静态图覆盖校验（可通过 `ogmrAdapterValidateGraph` 查询详情）。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrExecutionStep", (
      "以有限时间步长 `dTau >= 0.0` 推进活跃 `OgmrExecution`，将 `userdata` 透传给本次调用期间触发的全部适配器回调。零时长步进（`dTau == 0.0`）提供零有限带宽传输容量：开放 `IN` 信道仍接收零预算步进，瞬时工作与显式关闭/解封可运行，且 Stage 3 保护连续概念信道免于常规排空关闭（见 Tier 1 第 4 节）。",
      ["`execution != NULL`、`execution` 处于 `OGMR_EXECUTION_STATE_ACTIVE` 且 `dTau` 有限非负。",
       "`userdata` 原样透传给适配器回调，只需在本次调用期间保持有效。",
       "不得在 `execution` 正在执行的适配器回调内部重入调用。"],
      [("OGMR_STATUS_OK", "本步执行完成（执行实例保持 `ACTIVE` 或转入 `FINISHED`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`execution == NULL`，或 `dTau` 为 `NaN`、负数或无穷大。"),
       ("OGMR_STATUS_INVALID_STATE", "`execution` 已进入 `FINISHED` 或 `CANCELLED` 终态。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在 `execution` 当前回调栈内发生重入调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "步进过程中内存分配失败。核心在派发 `IN` 回调前预先保留 `IN` 步进令牌暂存空间；若在一次或多次适配器回调执行后发生 OOM，已提交的世界副作用不回滚，实例仍保持合法 `ACTIVE` 状态可供检查、重试或调用 `ogmrExecutionCancel`。")])),
  ("ogmrExecutionCancel", (
      "显式取消活跃执行实例：携带 `userdata` 向所有未关闭 `IN` 与 `OUT(concept)` 信道派发 `inChannelClose` / `outChannelClose`（`OGMR_CLOSE_REASON_CANCELLED`），随后按规范四阶段顺序（`outChannels`、`nodeAcc`、`intBufs`、`pendingTokens`）排空全部正量物理持仓余量，记入 `cancelled` 账目并派发可选 `cancelResidual`（不触发步进或级联），清零物理持仓并转入 `OGMR_EXECUTION_STATE_CANCELLED`。排空余量槽位的 binary64 溢出分片、向下投影与低于 `DBL_TRUE_MIN` 省略规则遵循第 1.1 节。",
      ["`execution != NULL` 且 `execution` 处于 `OGMR_EXECUTION_STATE_ACTIVE`。",
       "`userdata` 在本次调用期间原样透传给 `inChannelClose`、`outChannelClose` 与可选 `cancelResidual` 回调。",
       "不得在 `execution` 正在执行的适配器回调内部重入调用。"],
      [("OGMR_STATUS_OK", "全部开放信道已以 `CANCELLED` 关闭，正量物理持仓余量已排空记入 `cancelled`（并交付可选 `cancelResidual`），执行实例转入 `CANCELLED`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`execution == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "`execution` 已进入 `FINISHED` 或 `CANCELLED` 终态。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在 `execution` 当前回调栈内发生重入调用。")])),
  ("ogmrExecutionGetState", (
      "查询执行实例状态：对 `NULL` 或自然排空终态返回 `OGMR_EXECUTION_STATE_FINISHED`（`0`），否则返回 `ACTIVE`（`1`）或 `CANCELLED`（`2`）。仅接受 `NULL` 或存活句柄（不接受已释放句柄）。",
      ["`execution` 必须为 `NULL` 或存活（未释放）的 `OgmrExecution` 句柄。"],
      [])),
  ("ogmrExecutionRelease", (
      "销毁 `execution`（`NULL` 安全空操作），不调用任何适配器回调并结束该句柄的可用生命周期；如需关闭通知，须先调用 `ogmrExecutionCancel`。",
      ["`execution` 可为 `NULL`；不得在 `execution` 当前回调栈内调用（若违反，核心执行空操作并保持 `execution` 不变）。"],
      []))
]

/-! ## 6. Chinese Translations for `OGMR.Interface.Spec` Tables -/

@[ogmr_zh_registry stabilityTierZh]
def stabilityTierZhEntries : List (String × (String × String × String × String)) := [
  ("tier0", ("Tier 0", "`theory.zh-CN.md`",    "连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近误差界。", "1.0 冻结")),
  ("tier1", ("Tier 1", "`runtime.zh-CN.md`",   "表面流图、Core IR、边界信道语义、四阶段步进与参考场景。",     "1.x 稳定")),
  ("tier2", ("Tier 2", "`interface.zh-CN.md`", "语言无关接口、模块化作者层、JSON 互换与回调权限。",           "1.x 稳定")),
  ("tier3", ("Tier 3", "`c-api.zh-CN.md`",     "C11 头文件（`ogmr.h`）与 64 位标准布局 ABI。",                 "1.x ABI 稳定"))
]

@[ogmr_zh_registry versioningTrackZh]
def versioningTrackZhEntries : List (String × (String × String × String × String)) := [
  ("specBaseline", (
      "协议与规范基线（`spec/*.md`、`spec/schemas/`）",
      "`MAJOR.MINOR`（如 `1.0`、`1.1`、`2.0`）",
      "**`MAJOR`**：Tier 0–3 破坏性语义或 ABI 变更；**`MINOR`**：向后兼容的 Tier 1–3 新增或细化（Tier 0 保持冻结）。",
      "同步全部四层规范，并将两个修订计数器清零（`F = 0`，`P = 0`）。")),
  ("formalPatch", (
      "形式化验证套件（`formal/` 与规范正文勘误）",
      s!"`MAJOR.MINOR.F`（当前 `{formalVersionString}`，记录于 `formal/lakefile.toml` 与规范页脚）",
      "强化 Lean 4 证明、工具链或 `SpecGen` 更新及规范正文勘误，不改变语义与 ABI。",
      "与 `native/src/` 及 `ogmr.h` ABI 解耦；共享文档注释更新时仅生成的头文件注释随之变动。")),
  ("implPatch", (
      "原生运行时与 C11 表面（`native/` 与 `ogmr.h`）",
      "`MAJOR.MINOR.P`（`OGMR_VERSION_MAJOR`/`MINOR`/`PATCH`，12 位 `P`）",
      "缺陷修复、性能优化、编译器或分配器修复及头文件维护，不改变语义与 ABI。",
      "独立递增 `ogmr.h` 中的 `OGMR_VERSION_PATCH`；不影响形式化套件修订号（`F`）、Tier 0–2 证明与规范协议语义（生成的 Tier 3 版本宏快照与 `ogmr.h` 同步）。"))
]

@[ogmr_zh_registry theoryToRuntimeZh]
def theoryToRuntimeZhEntries : List (String × (String × String × String)) := [
  ("conduit", (
      "保守传输管（$B \\in (0, +\\infty]$）",
      "零延迟边（$B = +\\infty$）在因果级联（Stage 0–2）中同步解算；有限带宽管道（`IntBuf`，$B < +\\infty$）在 Stage 2 推进。",
      "常定流入下采用先注水后切片（`Refill-Then-Slice`），变速率流入偏差界为 $(I_{\\max} - I_{\\min})\\Delta\\tau$；零延迟环须满足收缩条件（$< 1$）。")),
  ("boundaryIn", (
      "开放系统边界流入通量 $J_{\\text{in}}(t)$",
      "由无概念零入度节点自动推导 `IN` 信道，首步按规范拓扑序作为 `CONTINUOUS` 流开启，隔离 `inLocus` 与 `outLocus`（$x_{\\text{in}} \\perp x_{\\text{out}}$）。",
      "跨每一步（$\\Delta\\tau \\ge 0$）守恒全部注入供给。`inChannelOpen` 设置 $B_{\\text{eff}} \\in [0, +\\infty]$（默认 $+\\infty$；$< 0$ 钳制为 $0$ 并报告 `BANDWIDTH_CLAMPED`）或即时关闭（`BY_WORLD`）；`inChannelStep` 将供给钳制至 `[0, budget]`（$\\Delta\\tau = 0$ 时为 $0$，否则为 $B_{\\text{eff}}\\Delta\\tau$；`SUPPLIED_CLAMPED`）并可选择关闭（`BY_WORLD`）。")),
  ("boundaryOut", (
      "控制体三出口边界算子（$\\mu_{\\text{flow}}, c, \\mu_{\\text{match}}, \\mu_{\\text{rest}}$）",
      "`OUT(concept)` 信道经 `outChannelOpen` 以图推导的 `FlowKind`（`CONTINUOUS` 或 `PULSE`）开启，并隔离 `inLocus` 与 `outLocus`。核心在 $B_{\\text{eff}} = +\\infty$ 时切片 $\\Delta q = Q$，在 $B_{\\text{eff}} < +\\infty$ 时按当前可用窗口 $t_{\\text{avail}} \\le \\Delta\\tau$ 与本步先前累计排放量 $D$ 切片 $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}} t_{\\text{avail}} - D))$（同一步后续续充可将 $t_{\\text{avail}}$ 扩展至多 $\\Delta\\tau$；见第 3.2 节），预分流 `FLOW`，并派发 `outChannelPulse`（`PULSE` 且 $B_{\\text{eff}} = +\\infty$，无 $\\Delta\\tau$）或 `outChannelStream`（`CONTINUOUS` 或有限 $B_{\\text{eff}}$）。",
      "每步对任意钳制后的 `consumed`（位于 `[0, budget]`）与归一化 `MATCH` 增益守恒，并在有限带宽（$B_{\\text{eff}} < +\\infty$）下保证单步总排放满足 $D \\le B_{\\text{eff}} t_{\\text{avail}} \\le B_{\\text{eff}} \\Delta\\tau$（同一步后续续充扩展 $t_{\\text{avail}}$ 时仅解锁增量余量 $B_{\\text{eff}} t_{\\text{avail}} - D$）；$B_{\\text{eff}} = 0$ 在开放期间保持 $Q$ 密封。在 `outChannelOpen` 即时关闭时保留 `FlowKind` 并导向 `REST`；经 `outChannelStream` 关闭时将正余量 $q_{\\text{after}}$ 以 `PULSE` 分布解封至 `MATCH` + `REST`，关闭误差为 $O(\\Delta\\tau)$。")),
  ("dissipation", (
      "开放系统守恒补集 / 耗散通量 $\\Phi_{\\text{diss}}(t)$",
      "终端 `OUT(NONE)` 耗散汇（无概念）从不调用 `outChannelOpen` 或 `outChannelClose`：离散汇直接发出 `outChannelPulse`，连续汇在 Stage 2 末按流来源每步执行 1 次逻辑合并 `outChannelStream` 刷新。",
      "保证 `FINISHED` 时以 `held = 0` 闭合全局守恒；适配器仅只读观测 `(inLocus, outLocus)`，不可消耗、拒收、添加命中、修改 `outLocus` 或关闭。")),
  ("lif", (
      "连续 LIF 累积器（$\\text{decay}(\\gamma t)$ 与首次跨阈 $\\tau_0$）",
      "核心 LIF 节点按可插拔正单调 `DecayModel` 演化，支持 `FIXED` 与 `EXACT_SUBSTEP` 跨阈模式及尺度不变的 `quantumEpsilon` 微尘刷出。",
      "保持非负守恒与单调阻尼（有理参考 `DecayModel` 的局部四阶截断界 $\\le (\\gamma\\Delta\\tau)^4 / 24$）。在 `EXACT_SUBSTEP` 下，当 $\\Delta\\tau > 0, I > 0, \\gamma > 0$ 且跨阈在端点间被夹住时，32 步有理二分将步内跨阈夹逼在 $\\Delta\\tau / 2^{32}$ 内（当 $\\gamma = 0, \\Delta\\tau > 0, I > 0$ 时解析求解跨阈），并传播剩余窗口 $\\Delta\\tau_{\\text{rem}} = \\Delta\\tau - \\tau_0$。")),
  ("causalWave", (
      "多级连续系统同步耦合",
      "Stage 2 按凝聚 DAG 因果波次序调度（沿连接不同 SCC 的正权重边满足 `OutCh(u) < IntBuf(u→v) < OutCh(v)`）。有限带宽管道每正步至多步进一次，有限带宽控制体强制累计排放 $\\le B_{\\text{eff}} t_{\\text{avail}}$，已排空收缩环同步迭代。",
      "保持二级常定流入管道半群不变性及 `maxActivationsPerStep` 下的确定性循环上界。零时长步进（$\\Delta\\tau = 0$）提供零有限带宽传输容量（不执行内部管道转移），仍向开放 `IN` 信道交付零预算步进并响应瞬时工作与显式关闭，同时保护连续 `OUT(concept)` 信道免于常规 Stage 3 排空关闭。"))
]

@[ogmr_zh_registry operationalRoleZh]
def operationalRoleZhEntries : List (String × (String × String × String)) := [
  ("roleIn", (
      "`IN` 供给信道（无概念，恒为 `CONTINUOUS`）",
      "由无概念零入度节点推导；首步按规范拓扑序经 `inChannelOpen` 开启（携带 `entryIndex`、`entryCount`、`topologyBandwidth` 与 `inLocus`），并通过 `inChannelStep` 接收连续外部供给。",
      "有效带宽 $B_{\\text{eff}} \\in [0, +\\infty]$（默认 $+\\infty$；$< 0$ 钳制为 $0$ 并报告 `BANDWIDTH_CLAMPED`）将单步供给限制在 `[0, budget]`（$\\Delta\\tau = 0$ 时为 $0$，否则为 $B_{\\text{eff}}\\Delta\\tau$；`SUPPLIED_CLAMPED`）；经 `inChannelClose` 关闭（`BY_WORLD` 或 `CANCELLED`）。")),
  ("roleOutConcept", (
      "`OUT(concept)` 控制体信道（携带概念）",
      "经 `outChannelOpen` 以图推导的 `FlowKind`（`CONTINUOUS` 或 `PULSE`）与隔离的 `inLocus`/`outLocus` 开启。`CONTINUOUS` 流按 `StreamKey` 复用信道；`PULSE` 交付每次开启独立信道。",
      "在 $B_{\\text{eff}} = +\\infty$ 时切片 $\\Delta q = Q$，在 $B_{\\text{eff}} < +\\infty$ 时切片 $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}} t_{\\text{avail}} - D))$（$B_{\\text{eff}} = 0$ 保持 $Q$ 密封；见第 3.2 节），预分流 `FLOW`，并以钳制后的 `consumed` 与归一化 `MATCH` 份额结算 `outChannelPulse`（`PULSE`，$B_{\\text{eff}} = +\\infty$）或 `outChannelStream`。排空（`DEPLETED`）、关闭（`BY_WORLD`：流关闭时解封 $q_{\\text{after}}$，开启拒收时导向 `REST`）与取消（`CANCELLED`）均使 `outChannelOpen` 与 `outChannelClose` 1:1 配对。")),
  ("roleOutNone", (
      "终端 `OUT(NONE)` 耗散汇（无概念）",
      "收集次马尔可夫余量、转换损耗、LIF 漏出、未连边 `MATCH`/`REST` 溢出及 Stage 3 死态刷出；从不调用 `outChannelOpen` 或 `outChannelClose`。",
      "离散汇直接发出 `outChannelPulse`；连续汇在 Stage 2 末按流来源每步执行 1 次逻辑合并 `outChannelStream` 刷新。只读且不可拒收：不可消耗、路由 `MATCH`/`REST`、修改 `outLocus` 或关闭。"))
]

@[ogmr_zh_registry interfaceProfileZh]
def interfaceProfileZhEntries : List (String × (String × String × String)) := [
  ("coreMinimal", (
      "核心最小接口",
      "`Context`、`Lexicon`、`Graph`、无状态 `Adapter`（10 项传统全局回退回调加可选 `classifyLocus`，共 11 类回调，并支持增量 `(LocusTag, MeasureId, ConceptId)` 处理器特化、`AdapterStrictFlags`、`UnhandledLocusPolicy`、按 Locus `mergeLoci` 与 `ValidateGraph`）、`Execution` 生命周期（`Create`/`Step`/`Cancel`/`Release`/`GetState`）、值类型 `ChannelId`、4 类回调作用域令牌与只读查询。",
      "Core 1.x 一致性必选（相对 v1.0 纯增量并保持源码/二进制兼容）；1.x 内保持稳定。")),
  ("stdAuthoring", (
      "模块化作者层",
      "多源 `Lexicon` 导入（菱形幂等）、统一 `GraphBuilder`（`AddNode`/`AddInstance`/`GetInstanceNode`/`AddChannel`）、无环子图实例 DAG、冷路径溯源查询、1-ULP 向下权重投影、`GetLastError` 与 `Clear`。",
      "Core v1.0 一致性必选；降阶至 Core IR 同时保持运行期回调正交性。")),
  ("jsonInterchange", (
      "JSON 互换层",
      "规范 `ogmr-lexicon/1.0.0` 与递归 `ogmr-graph/1.0.0`（内联 `subgraphs` 深至 64 层、对称 `from`/`to` 端点、可选 `id`/`lexicon` 元数据）、原子 `LoadJson` 与规范 `DumpJson`。",
      "Core v1.0 一致性必选；词法解析与 JSON Schema 校验位于宿主互换边界。")),
  ("futureSugar", (
      "未来扩展与语法糖",
      "高层构建器、批量辅助接口、强类型包装与领域专用加载器。",
      "Core 一致性之外的可选扩展；须经由已校验的核心流图降阶，且不破坏运行时不变式或回调正交性。"))
]

@[ogmr_zh_registry abstractObjectZh]
def abstractObjectZhEntries : List (String × (String × String × String)) := [
  ("Context",        ("Context", "核心", "根共享句柄，管理分配策略、步进保护阈值与全局测度/概念 ID 命名空间。支持并发共享使用；只要仍有依赖对象引用即保持存活，释放顺序任意。")),
  ("Lexicon",        ("Lexicon", "核心", "不可变无套利词典，预计算最优转换路由。支持无锁并发读取；只要仍有依赖的构建器、`Graph` 或 `Execution` 引用即保持存活，释放顺序任意。")),
  ("Graph",          ("Graph",   "核心 / 作者层", "不可变已编译 `Graph` 资产，保留作者拓扑、无环子图实例 DAG、双向溯源与（`entryCount >= 1` 时的）可执行 Core IR。任意 `entryCount >= 0` 均可经 `AddInstance` 复用，`entryCount >= 1` 时可执行；支持无锁并发读取，释放顺序任意。`InstanceInfo.graph` 返回的借用子图仅在父图存活期间有效，超出父生命周期存储前须保留独立所有权。")),
  ("Adapter",        ("Adapter", "核心", "无状态不可变回调分发表，组合可选全局回退与按 `(LocusTag, MeasureId, ConceptId)` 特化的 `IN`/`OUT`/`mergeLoci` 处理器、`AdapterStrictFlags`、可选 `classifyLocus` 与 `UnhandledLocusPolicy`（见第 2.3 节与第 3.3 节）。支持只读 `ValidateGraph` 前置覆盖检查；部分全局回调集或缺少任何 `IN` 处理器时构建返回 `VALIDATION_FAILED`。可跨世界与并发执行实例安全共享，释放顺序任意。")),
  ("Execution",      ("Execution", "核心", "独占所有权的可变运行实例，由可执行 `Graph`（`entryCount >= 1` 且通过 `Adapter.ValidateGraph` 覆盖检查，否则返回 `VALIDATION_FAILED`）创建。每次 `Step`/`Cancel` 接收实时世界状态，`Create`/`Release` 零回调，按实例非重入。抽象 `GetState` 对哨兵 `0` 及不存在或已释放 ID 返回 `FINISHED`；具体绑定须使已释放句柄失效，不得解引用已销毁对象。")),
  ("CallbackTokens", ("OpenScope / InScope / OutScope / LocusSink", "核心", "非拥有栈帧令牌，仅在签发它的 `Context` 的当前开启、输入步进、输出步进（`OUT(NONE)` 不签发写令牌）或 `mergeLoci` 回调期间有效。缺失令牌返回 `INVALID_ARGUMENT`，过期令牌返回 `INVALID_STATE`。")),
  ("Builders",       ("LexiconBuilder / GraphBuilder / AdapterBuilder", "核心 / 作者层", "与 `Lexicon`、`Graph`、`Adapter` 1:1 配对的独占可变构建器。跨线程访问须外部同步，`Build` 后保留暂存状态，经 `Clear` 重置。作者层构建器（`LexiconBuilder`、`GraphBuilder`）还支持原子 `LoadJson` 替换与结构化 `GetLastError` 诊断（见第 4 节）。"))
]

@[ogmr_zh_registry abstractStatusZh]
def abstractStatusZhEntries : List (String × String) := [
  ("ok",               "操作成功。"),
  ("invalidArgument",  "缺少必填输入、缺失作用域回调令牌（含只读 `OUT(NONE)`）、空名称、采用拒绝策略的标量参数越界或非有限（见第 5.2 节）、0 基位置索引越界（未知非零领域 ID 返回 `NOT_FOUND`）、跨上下文资产或活跃外部回调令牌，或哨兵 `0` ID。"),
  ("invalidState",     "回调令牌已过期（无论原属哪个上下文）、终态 `Execution`（`FINISHED`/`CANCELLED`），或当前回调角色不允许的操作。"),
  ("validationFailed", "词典套利环、0 节点空图、次马尔可夫出边权重和超过 $1 + n \\cdot 2^{-52}$、测度转换不可达、非收缩零延迟环、`Adapter.ValidateGraph` 或 `Execution.Create` 中的 0 入口图或静态覆盖不足、`AdapterBuilder.Build` 中部分配置的全局回调集或缺失 `IN` 处理器，或非法 JSON 载荷 / 循环子图引用。"),
  ("alreadyExists",    "同一词典命名空间内名称重复，或原子 `Import` 中不同 ID 发生同名冲突。"),
  ("reentrantCall",    "对当前正处于 `Adapter` 回调中的 `Execution` 发起控制调用（`Step` 或 `Cancel`，直接或经嵌套回调）。自定义分配器回调重入可变构建器属于 Tier 3。"),
  ("notFound",         "只读查找查询中的未知非零领域 ID（测度、概念、节点或实例）或缺失符号名（位置索引越界返回 `INVALID_ARGUMENT`）。"),
  ("outOfMemory",      "底层内存分配器无法满足分配请求。")
]

@[ogmr_zh_registry abstractScopedZh]
def abstractScopedZhEntries : List (String × (String × String × String × String)) := [
  ("openSetBandwidth", ("允许（`inChannelOpen`，默认 $+\\infty$，$0$ = 持仓）", "允许（`outChannelOpen`，默认 $+\\infty$，$0$ = 持仓）", "不调用（无 `outChannelOpen`）", "`INVALID_STATE`")),
  ("openSetOutLocus",  ("允许（`inChannelOpen`）", "允许（`outChannelOpen`）", "不调用（无 `outChannelOpen`）", "`INVALID_STATE`")),
  ("openClose",        ("允许（`inChannelOpen`，以 `BY_WORLD` 关闭）", "允许（`outChannelOpen`，导向 `REST` 并以 `BY_WORLD` 关闭）", "不调用（无 `outChannelOpen`）", "`INVALID_STATE`")),
  ("inSupply",         ("允许（`inChannelStep`，钳制至 `[0, budget]`）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`INVALID_STATE`")),
  ("inSetOutLocus",    ("允许（`inChannelStep`）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`INVALID_STATE`")),
  ("inClose",          ("允许（`inChannelStep`，以 `BY_WORLD` 关闭）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`INVALID_STATE`")),
  ("outConsume",       ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（钳制至 `[0, budget]`）", "不签发令牌（缺失令牌返回 `INVALID_ARGUMENT`；过期令牌返回 `INVALID_STATE`）", "`INVALID_STATE`")),
  ("outAddMatch",      ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（有限增益 $\\ge 0$）", "不签发令牌（缺失令牌返回 `INVALID_ARGUMENT`；过期令牌返回 `INVALID_STATE`）", "`INVALID_STATE`")),
  ("outSetOutLocus",   ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许", "不签发令牌（缺失令牌返回 `INVALID_ARGUMENT`；过期令牌返回 `INVALID_STATE`）", "`INVALID_STATE`")),
  ("outClose",         ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（`outChannelStream`：解封 $q_{\\text{after}}$ 并以 `BY_WORLD` 关闭；`outChannelPulse`：返回 `OK` 的空操作）", "不签发令牌（缺失令牌返回 `INVALID_ARGUMENT`；过期令牌返回 `INVALID_STATE`）", "`INVALID_STATE`")),
  ("locusWrite",       ("允许（仅 `mergeLoci`）", "允许（仅 `mergeLoci`）", "允许（仅 `mergeLoci`）", "`INVALID_STATE`"))
]

@[ogmr_zh_registry abstractFirewallZh]
def abstractFirewallZhEntries : List (String × (String × String × String)) := [
  ("bwClamped",   ("`IN` `inChannelOpen` 或 `OUT(concept)` `outChannelOpen` 带宽 $B_{\\text{eff}}$", "`NaN`、$-\\infty$ 或 $< 0$", "钳制为 $0$（密封持仓）；$+\\infty$ 与默认值保持无界")),
  ("supClamped",  ("`IN` `inChannelStep` 供给量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$（$\\Delta\\tau = 0$ 时为 $0$）")),
  ("consClamped", ("`OUT(concept)` `outChannelPulse` / `outChannelStream` 消耗量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$")),
  ("matchClamp",  ("单次输出回调（`outChannelPulse` / `outChannelStream`）内追加的增益", "单次输出结算内出现负原始增益或 $\\sum g_k > 1$", "将负原始增益钳制为 `0`；将该次结算内总和 $> 1$ 的正增益按比例归一化，保持两两比值不变")),
  ("actLimit",       ("同步级联与因果波激活次数", "达到 `maxActivationsPerStep` 且仍有波任务未完成", "剩余就绪令牌与 LIF 节点保留至下一步")),
  ("unhandledLocus", ("边界信道开启与 `OUT(NONE)` 分发（分类后的 `LocusTag`）", "分类后的运行时标签在当前覆盖限制标记下无匹配处理器", "发出 `UNHANDLED_LOCUS`（`reported = locusTag`、`clamped = 0`），跳过 `open`/`close`，按 `UnhandledLocusPolicy` 路由 `OUT(concept)`（走 `REST` 或直走 `OUT(NONE)`），以零供给关闭 `IN`，并将未匹配 `OUT(NONE)` 直接记入 `dissipated` 账目"))
]

@[ogmr_zh_registry bindingProjectionRuleZh]
def bindingProjectionRuleZhEntries : List (String × (String × String)) := [
  ("faithfulCore",
   ("忠实的核心语义与回调表面",
    "保留零回调 `Execution.Create`/`Release`、`Step`/`Cancel` 按次传入宿主世界状态，以及支持可选全局回退与按 `(LocusTag, MeasureId, ConceptId)` 特化的处理器、可选 `classifyLocus`、`AdapterStrictFlags`、`UnhandledLocusPolicy` 与 `Adapter.ValidateGraph` 的无状态不可变 `Adapter` 句柄。维护单调值类型 `ChannelId` 关联键（`0` 表示无信道）、开启期处理器固定、跨物理回调投影的逻辑耗散记账、按执行实例非重入以及全部 8 个状态码结果。")),
  ("graphOrthogonality",
   ("图正交性与 Locus 上下文隔离",
    "保持运行期 `Adapter` 回调独立于子图实例 ID、节点 ID、内部拓扑及下游出口权重（`FLOW`、`MATCH` 或 `REST`；`budget` 已扣除 `FLOW` 份额）。隔离上游 `inLocus` 与世界自有 `outLocus`（$x_{\\text{in}} \\perp x_{\\text{out}}$），并将静态图自省限定在回调之外的 `Graph` 冷路径查询中。")),
  ("jsonInterchange",
   ("规范 JSON 互换与原子加载",
    "将 `ogmr-lexicon/1.0.0`（支持预编译 `imports`）与递归 `ogmr-graph/1.0.0`（支持外部 `Graph` 资产、深至 64 层的无环内联 `subgraphs` 及对称 `from`/`to` 端点）的 `LoadJson` 实现为原子构建器替换：任一失败均回滚暂存内容与 ID 分配器状态，并在语义校验失败时记录于 `lastError`（见第 4.2 节）。将 `DumpJson` 实现为规范导出——词典无损，展平图在行为、原始作者权重与节点定义上无损。")),
  ("proveBeforeExtending",
   ("可观测所有权、借用与错误边界",
    "在具体绑定中保持可观测的所有权与错误边界：共享不可变句柄（`Context`、`Lexicon`、`Graph`、`Adapter`）在任意释放顺序下只要仍被引用即保持有效；作用域回调令牌在回调返回时立即失效且不可保留；借用回调视图（`inLocus`、`outLocus`、`locus`、`params`、`entries`）如需跨回调保存须及时拷贝。借用子图（`InstanceInfo.graph`）在父图存活期间有效，超出父生命周期前须显式保留独立所有权；已释放 `Execution` 句柄须置为失效而非解引用；高层扩展须经由已校验的核心流图降阶，不破坏状态优先级或回调隔离。"))
]

@[ogmr_zh_registry worldPatternCardZh]
def worldPatternCardZhEntries : List (String × (String × String × String)) := [
  ("sc1", ("转换菱形与限流传感", "三测度词典（`mana`、`fire`、`ice`，APSP `fire → mana → ice`）与四条无界内部边（$B = +\\infty$）：`mana` 入口直连 `sensor_wet`，将 `MATCH` 路由至 `shock`、`REST` 路由至 `heat` 再将 `REST` 路由至 `nova`，配合持久 `StreamKey` 与开启期信道带宽限流（$B_{\\text{eff}} = 4$）驱动连续 `outChannelStream`。", "无界 $B_{\\text{eff}} = +\\infty$ 与大有限 $B_{\\text{eff}} = 10^6$ 在连续 `outChannelStream` 上一致；$1\\times 1, 2\\times 0.5, 4\\times 0.25$ 与 $\\Delta\\tau = 0$ 切步保持不变（`held = 6`）。")),
  ("sc2", ("弹道载体、穿透与脉冲/流对偶", "同一 `ballistic` 概念作为有限速率 `PULSE` 火球（`IN → LIF → ballistic`，$B_{\\text{eff}} = 10$）或 `CONTINUOUS` 火焰喷射（`IN → ballistic`，$B_{\\text{eff}} = +\\infty$）运行，含 `FLOW` 光环、`MATCH` 穿透、`REST` 引爆/自环与隔离的 `outLocus`。", "裸弹道飞行、多目标穿透、最大射程过期、部分阈值引爆与同概念脉冲/连续流对偶均守恒全部 `100` 单位。")),
  ("sc3", ("密封控制体托管", "共享 LIF 池（$\\Theta = 100$）馈入以零带宽（$B_{\\text{eff}} = 0$）开启的托管控制体，将持仓测度密封直至宿主请求关闭信道。", "持仓期保持零被动通量密封；宿主主动关闭将 `100` 解封至 `MATCH` 结算（`100`）或未连边 `REST` 比例退款 `(60, 40)`（非执行 `Cancel`），筹款不足池在 Stage 3 刷出 `60`。")),
  ("sc4", ("蓄能 LIF 激光", "串联 LIF 节点（$\\Theta = 30, \\gamma = 0.1$）→ `IntBuf(B = 10)` → `OUT`，覆盖 `FIXED` 与 `EXACT_SUBSTEP` 两种跨阈模式。", "推导 `topologyBandwidth = 10`，`IN` 关闭后保持光束存活，并复用单一持久激光信道（`opens = 1`）。")),
  ("sc5", ("收缩反馈回声环", "路由器 `N_A` 分流（$w = 1/2$ 至 `N_Pulse`；$w = 1/2, B = 20$ 至零漏 LIF `N_B`，$\\Theta = 10, \\gamma = 0$）并回馈至 `N_A`。", "发出首次 `50` 单位连续交付（`outChannelStream`）与九次 `5` 单位离散脉冲回声（`outChannelPulse`，`absorbed = 95`），随后 Stage 3 刷出剩余 `5` 单位（`held = 0`）。")),
  ("sc6", ("可逆维持护盾与回滚", "开启期设定 $B_{\\text{eff}} = 10$ 按 $\\min(Q, 10 \\cdot \\Delta\\tau)$（$t_{\\text{avail}} = \\Delta\\tau, D = 0$）切片持续维持；零消耗击碎关闭触发 `REST` 反噬，对照 `Cancel` 回滚与 `cancelResidual` 退还。", "区分自然 `DEPLETED`（`recoil = 0`）、击碎关闭（`recoil = 30`）与 `Cancel` 回滚（`status = cancelled`、`upkeep = 20`、`recoil = 0`、`cancelled = 30`、`held = 0`）。")),
  ("sc7", ("双源符合门", "合并两路测度来源（`spirit` 与 `lifespan`）至共享漏出型 LIF 节点（$\\Theta = 90, \\gamma = 0.5$）。", "在 `FIXED` 步进下，调度 `[0.5 s, 0.2 s]` 符合触发（`1` 次 `90` 单位召唤），而 `[5 s, 1 s]` 为 `0` 次召唤；任意步数下间隔 5 s 的单源 50 单位重复脉冲均受阻于阈值以下（`summonCount = 0`）。"))
]

/-! ## 6B. Chinese Translations for CompCert-Style Audited TCB Boundary Obligations -/

@[ogmr_zh_registry tcbObligationZh]
def tcbObligationZhEntries : List (String × String) := [
  ("Absent required input reference & scalar-domain rejection (non-finite builder scalars, Δτ, and OutScope.AddMatch gains; negative threshold, leak, authored internal bandwidth, Δτ, or OutScope.AddMatch gains; channel weight outside [0, 1]; non-positive conversion rate; conversion loss outside [0, 1); invalid parameter-range ordering min > max; authored internal bandwidth permits +∞, parameter bounds permit -∞ lower / +∞ upper, and finite concept parameters outside [lo, hi] are accepted and clamped during compilation)",
   "缺失必填输入引用与标量值域拒绝（非有限构建器标量、$\\Delta\\tau$ 与 `OutScope.AddMatch` 增益；负阈值、负漏出率、负作者层内部带宽、负 $\\Delta\\tau$ 或负 `OutScope.AddMatch` 增益；超出 `[0, 1]` 的信道权重；非正转换比率；超出 `[0, 1)` 的转换损耗；非法参数区间顺序 `min > max`；作者层内部带宽允许 $+\\infty$，参数区间允许下界 $-\\infty$ 与上界 $+\\infty$，且超出 `[lo, hi]` 的有限概念参数值被接受并在编译期钳制）"),
  ("Alignment >= max(16, alignof(max_align_t)) bytes for non-empty OgmrBytesView locus slices",
   "非空 `OgmrBytesView` Locus 切片满足至少 `max(16, alignof(max_align_t))` 字节（64 位平台 16 字节）对齐"),
  ("C11 macro, enum and layout assertions plus typed export and callback signature checks",
   "C11 宏、枚举和布局静态断言以及导出函数和回调的类型化签名检查"),
  ("Concrete host-binding callback payloads omit subgraph instance IDs, node IDs, internal graph topology, and downstream exit weights",
   "具体宿主绑定回调载荷不包含子图实例 ID、节点 ID、内部图拓扑与下游出口权重"),
  ("Count-before-pointer span validation (count == 0 || ptr != NULL)",
   "计数在前数组视图（`count == 0 || ptr != NULL`）校验"),
  ("Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime",
   "自定义 `OgmrAllocator` 三回调完整性、2 的幂对齐、非零尺寸与 `userdata` 生命周期约束"),
  ("Exact rational build-time validation, APSP, topology bandwidth solver, and single-rounding binary64 materialization",
   "构建期有理数校验、规范 APSP、拓扑带宽求解与单次偶舍入 binary64 物化"),
  ("Fixed-width heap-free runtime arithmetic with pre-reserved fallible staging and zero-allocation post-callback commit, conservative remainder conservation, analytical exponential LIF decay vs rational Pade [0/3] reference, and out-of-domain conservative non-creation",
   "定宽无堆运行期算术、回调前预留可失败暂存与回调后零分配提交、保守余量守恒、原生解析指数 LIF 衰减与有理 Padé `[0/3]` 参考模型差异及域外保守不造量"),
  ("Host allocator allocation failure returns `OUT_OF_MEMORY` cleanly",
   "宿主分配器分配失败时无损坏地返回 `OUT_OF_MEMORY`"),
  ("Host JSON syntax parsing & schema checking before typed AST lowering",
   "类型化 AST 降阶前的宿主 JSON 词法语法解析与 Schema 校验"),
  ("Host JSON syntax parsing, schema checking, and OgmrContext-allocated serialization via OgmrStringSinkFn",
   "宿主 JSON 词法语法解析、Schema 校验及经 `OgmrContext` 分配器分配并通过 `OgmrStringSinkFn` 交付的序列化"),
  ("Host memory allocator & thread-safe immutable handle sharing",
   "宿主内存分配器与不可变句柄的无锁跨线程共享"),
  ("Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling",
   "宿主空指针校验、IEEE-754 `NaN`/`Inf` 过滤与内存不足（OOM）安全返回"),
  ("Host runtime callback dispatch pushes/pops the owning Execution on the per-Execution active callback stack across every callback entry and exit",
   "宿主运行时回调派发在每次适配器回调入口与出口压栈/出栈所属执行实例的活跃回调栈"),
  ("IEEE-754 `NaN`/`±∞` consumption clamped to `0`",
   "IEEE-754 `NaN`/`±∞` 消耗量钳制为 `0`"),
  ("IEEE-754 `NaN`/`-∞` open bandwidth clamped to `0`",
   "IEEE-754 `NaN`/`-∞` 开启带宽钳制为 `0`"),
  ("IEEE-754 `NaN`/`±∞` supply clamped to `0`",
   "IEEE-754 `NaN`/`±∞` 供给量钳制为 `0`"),
  ("IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT`",
   "非有限 IEEE-754 `gain` 返回 `INVALID_ARGUMENT`"),
  ("Internal reference retention across arbitrary release orders",
   "依赖对象内部保活与任意释放顺序的内存安全"),
  ("NULL-safe AddRef/Release no-ops and order-independent atomic reference counting",
   "`NULL` 安全 `AddRef`/`Release` 空操作与无序释放下的原子引用计数保活"),
  ("ogmrAdapterBuilderBuild validation of global fallback / specialized handler completeness (rejecting partial global IN or OUT callback sets) and stateless immutable OgmrAdapter compilation",
   "`ogmrAdapterBuilderBuild` 对全局回退与特化处理器完整性的校验（拒绝部分配置的全局 `IN`/`OUT` 回调集）及无状态不可变 `OgmrAdapter` 编译"),
  ("Output-pointer clearing to NULL / 0 / zero-initialized struct on function entry",
   "全部输出句柄、值 ID 与输出结构体指针在函数入口先清零或全零初始化"),
  ("Read-only query bounds checks and borrowed view lifetime tied to owning immutable handle",
   "只读查询越界检查以及绑定至所属不可变句柄生命周期的借用视图安全"),
  ("Runtime binary64 ABI boundary: bounded termination, non-creation, downward-safe budget/dTau/cancelResidual projection, zero-allocation post-callback commit, <=16*DBL_MAX per-slot overflow saturation, <=1 ULP callback quantization, and sub-DBL_TRUE_MIN retained/omitted without zero-valued callbacks on continuous OUT(NONE) flushes and ogmrExecutionCancel slots (discrete spills project sub-DBL_TRUE_MIN downward to 0.0)",
   "运行期 binary64 ABI 边界：有界终止、不造量、向下安全的 `budget`/`dTau`/`cancelResidual` 投影、回调后零分配提交、每槽 `<= 16 * DBL_MAX` 溢出饱和、`<= 1 ULP` 回调量化，以及在连续 `OUT(NONE)` 刷新与 `ogmrExecutionCancel` 槽位上保留或省略低于 `DBL_TRUE_MIN` 的余量而不发出零值回调（离散溢出将低于 `DBL_TRUE_MIN` 的余量向下投影为 `0.0`）"),
  ("Stack-frame C pointer lifetime enforcement for scoped callback contexts",
   "回调栈帧内作用域上下文 C 指针的瞬时生命周期约束"),
  ("Stack-frame host reference lifetime enforcement for scoped callback tokens",
   "回调栈帧内作用域令牌宿主引用的瞬时生命周期约束"),
  ("Thread-safe shared ownership & lock-free concurrent reads",
   "线程安全共享所有权与不可变资产的无锁并发读取"),
  ("UTF-8 OgmrStringView length resolution (OGMR_STRLEN) and non-empty check",
   "UTF-8 `OgmrStringView` 长度解析（`OGMR_STRLEN`）与非空校验")
]

def tcbGateLabelZh : OGMR.Spec.Attr.TcbGate → String
  | .gate3aC11Abi     => "C11 ABI 静态校验"
  | .gate4Conformance => "宿主一致性测试套件"

def zeroTcbForbiddenTokensZh : List String :=
  ["门禁", "门禁 3A", "门禁 4", "受审", "可信计算基", "宿主义务", "宿主边界义务",
   "宿主绑定", "原生绑定", "信任绑定", "绑定层", "回调栈", "嵌入实现", "宿主实现",
   "宿主运行时", "abi 义务"]

/-! ## 7. Localized Chinese Chrome (`zhStrings : SpecDocStrings`) -/

def zhStrings : SpecDocStrings :=
  { tocHeading              := "目录"
  , verifDocFile            := "verification.zh-CN.md"
  , fmtProofPointerDef      := fun anchor =>
      s!"> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#{anchor}](verification.zh-CN.md#{anchor})"
  , fmtProofPointerUnit     := fun anchor =>
      s!"> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#{anchor}](verification.zh-CN.md#{anchor})"
  , fmtProofPointerExample  := fun anchor =>
      s!"> **验证示例**：[形式化轨迹证明 → verification.zh-CN.md#{anchor}](verification.zh-CN.md#{anchor})"
  , fmtTableBackingPointer  := fun label anchor =>
      s!"> **{label}**：[verification.zh-CN.md#{anchor}](verification.zh-CN.md#{anchor})"
  , fmtDetailsExample       := fun kLbl nm => s!"Lean 4 定理签名（{kLbl} <code>{nm}</code>）"
  , fmtDetailsDef           := fun kLbl nm nProps => s!"Lean 4 签名（{kLbl} <code>{nm}</code> + {nProps} 条性质定理）"
  , fmtDetailsUnit          := fun nm nExtra =>
      if nExtra == 0 then s!"Lean 4 签名（定理 <code>{nm}</code>）"
      else s!"Lean 4 签名（定理 <code>{nm}</code> + {nExtra} 条性质定理）"
  , lblKeyProperties        := "**核心性质**"
  , lblFormalBacking        := "形式化证明索引"
  , lblProvenBy             := "已证明"
  , lblAuditedTcb           := "受审 TCB"
  , colFormalBacking        := "形式化支撑"
  , colProvenTheorems       := "Lean 4 定理"
  , colUniversalTheorems    := "通用支撑定理"
  , colExampleWitnesses     := "场景见证定理"
  , colAuditedGates         := "受审验证依据"
  , colSpecItem             := "规范条目"
  , colProperty             := "性质"
  , colLeanTheorem          := "Lean 4 定理"
  , kindStructure           := "结构"
  , kindInductive           := "归纳类型"
  , kindTheorem             := "定理"
  , kindDef                 := "定义"
  , kindClass               := "类型类"
  , autoGenFooter           := s!"本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v{formalVersionString}`）从 Lean 4 形式化源码自动生成。"
  , colonSep                := "："
  , fmtStructSubtitle       := fun doc sz al pad => s!"{doc}\n\n*64 位 ABI 布局*：`sizeof = {sz}`，`alignof = {al}`，填充 `{pad}` 字节。"
  -- 1. spec/README.zh-CN.md
  , readmeTitle             := s!"OGMR 规范总览（v{versionString}）"
  , readmeSubtitle          := "> 开放图测度运行时（Open Graph Measure Runtime）——连续理论、运行时语义、抽象接口与 C11 ABI"
  , readmeIntro             := "OGMR 是一个领域无关的守恒标量测度流内核，用于描述守恒量在有向流图与外部宿主世界之间的演化。整套规范按单向依赖分为四个层级（`Theory → Runtime → Interface → C11 ABI`），另附形式化验证附录。"
  , readmeMapHeading        := "架构分层"
  , readmeDiagram           := "```text\n┌── Tier 0: theory.zh-CN.md ──────────────────────────── [连续理论 · 1.0 冻结]\n│   测度代数、Skorokhod 反射、连续 LIF 与离散逼近误差界\n└─────────────────────────┬────────────────────────────────────────────────────\n                          │  连续 → 离散桥接\n                          ▼\n┌── Tier 1: runtime.zh-CN.md ─────────────────────────── [运行时语义 · 1.x 稳定]\n│   表面流图、Core IR、边界信道与四阶段步进\n└─────────────────────────┬────────────────────────────────────────────────────\n                          │  语言无关抽象接口\n                          ▼\n┌── Tier 2: interface.zh-CN.md ───────────────────────── [抽象接口 · 1.x 稳定]\n│   对象模型、模块化作者层、JSON 互换与回调权限\n└─────────────────────────┬────────────────────────────────────────────────────\n                          │  C11 ABI 投影\n                          ▼\n┌── Tier 3: c-api.zh-CN.md ───────────────────────────── [C11 ABI · 1.x ABI 稳定]\n│   公开头文件（ogmr.h）与 64 位标准布局 ABI\n└──────────────────────────────────────────────────────────────────────────────\n\n验证附录：verification.zh-CN.md — Lean 4 定理索引、核验统计与 TCB 清单\n```"
  , readmeTiersHeading      := "规范文档"
  , colTier                 := "层级"
  , colDocument             := "文档"
  , colScope                := "内容"
  , colStability            := "稳定性"
  , readmeVerifRowTier      := "验证附录"
  , readmeVerifRowScope     := "Lean 4 定理索引、核验统计与 TCB 清单。"
  , readmeVerifRowStability := "随证明同步更新"
  , readmeVerHeading        := "版本策略"
  , readmeVerIntro          := "四层规范共享同一兼容性基线（`MAJOR.MINOR`），形式化套件修订（`F`）与原生实现修订（`P`）各自独立递增："
  , colVerTrack             := "发布轨道"
  , colVerFormat            := "版本格式"
  , colVerRule              := "递增规则"
  , colVerCoupling          := "跨层联动"
  , readmeVerMilestone      := s!"> **v{versionString} 基线**：`Spec {versionString}`（`formal {formalVersionString}`）冻结 Tier 0（[theory.zh-CN.md](theory.zh-CN.md)），并锁定全部四层规范共享的 `MAJOR.MINOR` 兼容性基线。"
  , readmeNonCoreHeading    := "核心范围与外部扩展"
  , readmeNonCoreBody       := s!"- **v{versionString} 核心**：连续理论、离散运行时、抽象接口、C11 ABI（`ogmr.h`）、只读自省查询与 JSON 互换（`LoadJson` / `DumpJson`，配套 Draft 2020-12 `spec/schemas/` 与 `spec/vectors/`）。\n- **核心之外**：引擎插件、语言绑定、可视化与外部编排工具。新增图降阶扩展进入核心前，须保持经校验的流图降阶语义。"
  , readmeVerifCalloutHead  := "形式化验证"
  , readmeVerifSummary      := "全部规范文档及 `native/include/ogmr/ogmr.h` 均由 Lean 4 形式化源码直接生成。核验指标、Lean 4 定理签名、形式化追溯表与受审计 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。"
  -- 2. spec/theory.zh-CN.md
  , theoryTitle             := s!"OGMR 连续核心理论规范（v{versionString}）"
  , theorySubtitle          := "> Tier 0 — 连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近误差界"
  , theoryIntro             := "Tier 0 仅规定连续时间数学定律与离散逼近桥接；表面流图、离散步进与边界信道角色见 [runtime.zh-CN.md](runtime.zh-CN.md)，Lean 4 定理签名见 [verification.zh-CN.md](verification.zh-CN.md)。"
  , theoryScopeNote         := ""
  , theorySec1Heading       := "1. 封闭测度词典与李雅普诺夫估值"
  , theorySec1Intro         := ""
  , theorySec2Heading       := "2. 连续保守传输管（Skorokhod 反射）"
  , theorySec2Intro         := ""
  , theorySec3Heading       := "3. 连续漏积分发放（LIF）动力学"
  , theorySec3Intro         := ""
  , theorySec4Heading       := "4. 控制体三出口边界算子与全局守恒定律"
  , theorySec4Intro         := ""
  , theorySec5Heading       := "5. 连续到离散的等价性与误差界"
  , theorySec5Intro         := ""
  -- 3. spec/runtime.zh-CN.md
  , runtimeTitle            := s!"OGMR 运行时语义规范（v{versionString}）"
  , runtimeSubtitle         := "> Tier 1 — 表面流图、边界信道、四阶段步进与参考场景"
  , runtimeIntro            := "本文档规定 OGMR 如何编译有向流图、如何按离散步长 $\\Delta\\tau \\ge 0$ 推进演化，以及如何通过边界信道与外部宿主世界交换守恒测度。\n\n连续数学基础见 [theory.zh-CN.md](theory.zh-CN.md)，语言无关接口见 [interface.zh-CN.md](interface.zh-CN.md)，原生二进制 ABI 见 [c-api.zh-CN.md](c-api.zh-CN.md)，Lean 4 证明见 [verification.zh-CN.md](verification.zh-CN.md)。"
  , runtimeSec1Heading      := "1. 基本概念"
  , runtimeSec1Intro        := "一次 OGMR 执行将已编译的有向流图与宿主世界耦合，核心包含四个部分："
  , runtimeGlossary         := "- **流图（Flow Graph）**：由类型化节点（无状态路由器、带阈值 LIF 累积器、世界动作节点）与带权、容量受限的内部边构成的有向多重图。\n- **边界信道（`IN`、`OUT(concept)`、`OUT(NONE)`）**：运行时与宿主世界的交互边界——外部供给入口（`IN`）、控制体动作信道（`OUT(concept)`）以及不可拒收耗散汇（`OUT(NONE)`）。\n- **Locus 上下文隔离（`inLocus ⊥ outLocus`）**：每条边界信道将只读的上游到达 Locus 上下文（`inLocus`）与世界自行维护的持久输出上下文（`outLocus`）分开保存。\n- **四阶段步进（$\\Delta\\tau \\ge 0$，Stage 0–3）**：**Stage 0** 于首步开启自动 `IN` 信道、复位单步排放计数器（$D \\leftarrow 0$）与可用窗口（$t_{\\text{avail}}$），并解算残留工作与已达阈值的 LIF；**Stage 1** 收集 `IN` 供给（`CONTINUOUS`）、施加 `FIXED` 模式 LIF 衰减（$\\Delta\\tau > 0$）并解算零延迟输入级联；**Stage 2** 按因果波次序推进有限带宽管道（$\\Delta\\tau > 0$）与 `OUT(concept)` 控制体（离散 `OUT(NONE)` 溢出到达即耗散）、解算剩余级联与 `EXACT_SUBSTEP` 尾部 LIF 衰减（$\\Delta\\tau > 0$）、刷新按流来源合并的连续 `OUT(NONE)` 汇并检查激活上限（`diagnostic`）；**Stage 3** 关闭已排空信道、检查保活条件并在终止时刷出不可达死态余量。"
  , runtimeDiagram          := "```text\n┌────────────────────────────── 宿主世界 W（inLocus ⊥ outLocus）──────────────────────────────┐\n│                                                                                               │\n│ Stage 0: 初始化与准备                                                                         │\n│   首步开启自动 IN（inChannelOpen, B_eff）-> 步初复位（D <- 0, t_avail）                       │\n│   -> 解算残留工作与已达阈值 LIF 的初始级联                                                    │\n│                                                                                               │\n│ Stage 1: 外部流入与输入级联                                                                   │\n│   inChannelStep（CONTINUOUS 供给 ∈ [0, budget]）-> FIXED 模式 LIF 衰减（Δτ > 0）              │\n│   -> 零延迟输入级联                                                                           │\n│                                                                                               │\n│ Stage 2: 因果波、控制体结算与耗散汇刷新                                                       │\n│   凝聚 DAG 波：IntBuf（Δτ > 0）与 OUT(concept) 按 t_avail / D 切片                            │\n│     -> outChannelPulse（PULSE, B_eff=+∞）或 outChannelStream（CONTINUOUS / 有限 B_eff）       │\n│     -> 离散 OUT(NONE) 到达即经只读 outChannelPulse 耗散                                       │\n│   -> 剩余级联 -> EXACT_SUBSTEP 尾部 LIF 衰减（Δτ > 0）                                        │\n│   -> 连续 OUT(NONE) 逻辑合并刷新（outChannelStream）-> 激活上限检查（diagnostic）             │\n│                                                                                               │\n│ Stage 3: 排空关闭与终止                                                                       │\n│   关闭已排空 OUT(concept)（DEPLETED；连续信道仅在 Δτ > 0 时关闭）                             │\n│   -> 空 OUT(NONE) 汇退场 -> 保活检查与死态刷出 -> FINISHED                                    │\n└───────────────────────────────────────────────────────────────────────────────────────────────┘\n```"
  , runtimeRolesHeading     := "1.1 边界信道角色"
  , colChannelRole          := "信道角色"
  , colLifecycleSem         := "生命周期与行为"
  , colAdapterAuth          := "结算与关闭"
  , runtimeCorrHeading      := "1.2 连续理论与离散运行时对应关系"
  , colContPrim             := "Tier 0 连续原语"
  , colRuntimeReal          := "Tier 1 离散实现"
  , colExactDev             := "等价性与误差界"
  , runtimeSec2Heading      := "2. 流图校验、Core IR 降阶与拓扑带宽"
  , runtimeSec2Intro        := ""
  , runtimeSec3Heading      := "3. 信道标识、世界—适配器边界与 Locus 几何"
  , runtimeSec3Intro        := ""
  , runtimeSec4Heading      := "4. 四阶段步进流水线与守恒生命周期"
  , runtimeSec4Intro        := ""
  , runtimeClampingHead     := "输入钳制与诊断"
  , runtimeSec5Heading      := "5. 世界建模参考场景（非规范）"
  , runtimeSec5Intro        := ""
  , runtimePatternsHead     := "5.1 场景速查表"
  , colPatternName          := "参考场景"
  , colCoreMech             := "图与信道机制"
  , colVerifiedOut          := "验证结果"
  , runtimeExamplesPtrLabel := "相关通用定理与示例证明索引"
  -- 4. spec/interface.zh-CN.md
  , ifaceTitle               := s!"OGMR 抽象接口规范（v{versionString}）"
  , ifaceSubtitle            := "> Tier 2 — 语言无关对象模型、抽象 API、模块化构建、JSON 互换与回调权限"
  , ifaceIntro               := "本文档定义 OGMR 的语言无关抽象接口：对象所有权、适配器特化与生命周期（第 2 节）、完整的抽象 API 与回调契约（第 3 节）、模块化图组合与规范 JSON 互换（第 4 节）、状态码、标量输入值域与回调作用域权限（第 5 节），以及绑定投影要求（第 6 节）。\n\n运行时步进语义见 [runtime.zh-CN.md](runtime.zh-CN.md)，具体原生二进制 ABI 投影见 [c-api.zh-CN.md](c-api.zh-CN.md)，Lean 4 定理签名与宿主 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。"
  , ifaceSec1Heading         := "1. 概览与执行流程"
  , ifaceSec1Intro           := "OGMR 将已编译规则、无状态回调表、单次运行状态与宿主世界数据划分为四层：\n\n- **不可变编译资产**（`Lexicon`、`Graph`）：一次编译校验，支持多线程与多实例无锁共享。\n- **无状态回调表**（`Adapter`）：可复用的回调分发表，组合可选全局回退与按 `(LocusTag, MeasureId, ConceptId)` 特化的处理器、可配置 `AdapterStrictFlags`、可选 `classifyLocus` 及 `UnhandledLocusPolicy`，不持有世界状态。\n- **独占可变运行实例**（`Execution`）：维护单次执行的缓冲、累积器与单调 `ChannelId`。\n- **按次传入的宿主状态**（`world`）：每次调用 `Step(dTau, world)` 或 `Cancel(world)` 时现场传入，不存入 `Adapter` 或 `Execution`。"
  , ifaceSec1Diagram         := "```text\nContext（分配策略、保护上限、全局 Measure/Concept ID 命名空间）\n  ├── LexiconBuilder  ──Build()──▶  Lexicon  （共享不可变，无锁并发读）\n  ├── GraphBuilder    ──Build()──▶  Graph    （共享不可变；可复用资产，可执行时含 Core IR）\n  ├── AdapterBuilder  ──Build()──▶  Adapter  （共享不可变，无状态分发与特化处理器）\n  │                                   └── ValidateGraph(Graph)  [只读前置覆盖校验]\n  │\n  └── Execution.Create(Graph, Adapter)  [0 回调；静态覆盖校验 + entryCount >= 1]\n        │\n        ├── Step(dTau, world)  ──▶  触发 Adapter 回调并签发栈帧作用域令牌：\n        │                             • classifyLocus（可选）            ──▶ LocusTag（开启期固定）\n        │                             • inChannelOpen / outChannelOpen ──▶ OpenScope\n        │                             • inChannelStep                  ──▶ InScope\n        │                             • outChannelPulse / Stream       ──▶ OutScope（OUT(NONE) 不签发）\n        │                             • mergeLoci                      ──▶ LocusSink\n        │\n        ├── Cancel(world)      ──▶  1:1 关闭回调（CANCELLED）+ cancelResidual 排空\n        └── Release()          ──▶  0 回调（若需关闭通知，须先调用 Cancel）\n```"
  , ifaceSec1Walkthrough     := "**5 步最小流程**\n\n一次完整执行从创建 `Context`、编译不可变资产推进到按步传入宿主世界并释放：\n\n```text\n// 1. 创建 Context（管理内存策略、步进保护上限与全局符号 ID）\nctx = Context.Create(config)                                     // 检查 status == OK\n\n// 2. 构建不可变 Lexicon（测度、转换边、概念）\nlexB = LexiconBuilder.Create(ctx)\nmana = lexB.AddMeasure(\"mana\")\nbolt = lexB.AddConcept(\"bolt\", allowedMeasures = [mana])\nlex  = lexB.Build()                                              // 检查 status == OK\n\n// 3. 构建不可变 Graph（直接节点与信道，或嵌套子图）\ngB  = GraphBuilder.Create(lex)\nsrc = gB.AddNode(measure = mana)                                 // 无概念且无入边 -> 自动 IN 入口\ndst = gB.AddNode(concept = bolt)                                 // 自动继承唯一绑定测度 \"mana\"\ngB.AddChannel(from = src, to = dst, exit = NONE, weight = 1.0)   // 0/省略内部带宽 -> 无界\ngraph = gB.Build()                                               // 检查 status == OK\n\n// 4. 构建无状态 Adapter（配置全局 IN/OUT 回退回调；特化处理器与可选钩子省略）\nadpB = AdapterBuilder.Create(ctx)\nadpB.SetInChannelStep(|world, info, inScope| { inScope.Supply(min(10.0, info.budget)); inScope.Close() })\nadpB.SetOutChannelOpen(|world, info, openScope| { /* 可选配置 B_eff / outLocus / Close */ })\nadpB.SetOutChannelPulse(|world, info, outScope| { if outScope != none: outScope.Consume(info.budget) })\nadpB.SetOutChannelStream(|world, info, outScope| { if outScope != none: outScope.Consume(info.budget) })\nadpB.SetOutChannelClose(|world, info| { /* 撤销可逆宿主效果 */ })\nadapter = adpB.Build()                                           // 检查 status == OK\n\n// 5. 创建 Execution（0 回调），传入实时 world 步进并释放\nexec = Execution.Create(graph, adapter, desc = { initialLocus }) // 检查 status == OK\nwhile exec.GetState() == ACTIVE:\n    status = exec.Step(dTau = 0.016, world = myWorld)            // 首次 Step 时开启自动 IN 信道\n    if status != OK: break                                       // 遇错（如 OUT_OF_MEMORY）停止循环\n// 如需提前中止并触发关闭/余量回调，先调用 exec.Cancel(world = myWorld) 再 Release\nexec.Release()                                                   // 0 回调；释放顺序任意\n```"
  , ifaceSec1ProfilesHead    := "1.1 接口分层"
  , colProfileClass          := "接口层级"
  , colProfileScope          := "覆盖能力"
  , colProfileStatus         := "稳定性与验证要求"
  , ifaceSec2Heading         := "2. 对象模型、所有权与生命周期"
  , ifaceSec2OwnershipHead   := "2.1 三类所有权模型"
  , ifaceSec2OwnershipBody   := "OGMR 的所有对象归属三类可观测所有权模型：\n\n- **共享不可变资产**（`Context`、`Lexicon`、`Graph`、`Adapter`）：支持无锁并发读取，只要仍有依赖对象引用即保持存活。**释放顺序任意**——在 `Execution` 或父 `Graph` 存活期间提前释放 `Lexicon`、子 `Graph` 或 `Adapter` 均合法。嵌套子图实例构成无环 DAG，不会产生所有权环。\n- **独占可变对象**（`LexiconBuilder`、`GraphBuilder`、`AdapterBuilder`、`Execution`）：跨线程访问须外部同步。构建器在 `Build` 后保留暂存状态，经 `Clear` 重置且不回收上下文全局测度/概念 ID。`Execution.Create` 与 `Execution.Release` 触发**零次适配器回调**——需要关闭通知或余量排空时须在 `Release` 前调用 `Cancel(world)`——具体绑定须使已释放句柄失效，不得解引用已销毁对象。\n- **非拥有借用视图与栈帧令牌**：回调令牌（`OpenScope`、`InScope`、`OutScope`、`LocusSink`）与回调载荷视图（`inLocus`、`outLocus`、`locus`、`params`、`entries`）在回调返回时立即失效，需跨回调保存的数据须在回调内拷贝。缺失令牌返回 `INVALID_ARGUMENT`，过期令牌返回 `INVALID_STATE`。同样，`InstanceInfo.graph` 返回借用的子图视图，仅在父 `Graph` 存活期间有效，超出父生命周期存储前须保留独立所有权。"
  , ifaceSec2ObjectsHead     := "2.2 对象分类"
  , colObjName               := "对象"
  , colObjTier               := "所属层"
  , colObjOwner              := "职责、所有权与并发性"
  , ifaceSec2FormalHead      := "2.3 执行生命周期与多实例隔离"
  , ifaceSec2LifecycleIntro  := "```text\nExecution.Create（0 回调）\n          │\n          ▼\n    ┌──────────┐   自然排空（Stage 3：无保活源）                    ┌──────────┐\n    │  ACTIVE  │ ─────────────────────────────────────────────────▶ │ FINISHED │\n    └────┬─────┘                                                    └──────────┘\n         │  Step(dTau, world) [ACTIVE 期间循环步进；首次 Step 开启自动 IN]\n         │\n         │  Cancel(world) [1:1 关闭回调 + cancelResidual 余量排空]\n         ▼\n    ┌───────────┐\n    │ CANCELLED │   （对 FINISHED 或 CANCELLED 调用 Step/Cancel 返回 INVALID_STATE）\n    └───────────┘\n```\n\n每次调用 `Step` 和 `Cancel` 时现场传入 `world`，使 `Adapter` 保持无状态：同一个 `Adapter` 可同时服务多个世界与并发执行实例，宿主对象无需在步间固定内存地址。"
  , ifaceSec3ApiHeading      := "3. 抽象 API 参考"
  , ifaceSec3ApiIntro        := "本节定义从具体语言绑定抽象出的完整语言无关操作表面。各绑定的引用计数、RAII 或垃圾回收机制、指针/长度视图以及输出参数约定属于 Tier 3（[c-api.zh-CN.md](c-api.zh-CN.md)）。"
  , ifaceSec3ApiTypesHead    := "3.1 值类型、标识符与枚举"
  , ifaceSec3ApiTypesBody    := "#### 标识符与核心值类型\n\n| 类型 | 表示与语义 |\n|---|---|\n| `MeasureId` | 上下文全局 1 基单调标识符（`0` 表示无；在 `GraphBuilder.AddNode` 中，概念仅有一个允许测度时 `0` 自动继承该测度）。 |\n| `ConceptId` | 上下文全局 1 基单调标识符（`0` 表示无概念内部节点，或在输出回调中表示只读 `OUT(NONE)`）。 |\n| `NodeId` | 单个 `GraphBuilder` 或 `Graph` 内从 `1` 开始的统一节点标识符（`0` 表示无）。 |\n| `InstanceId` | 单个 `GraphBuilder` 或 `Graph` 内从 `1` 开始的直接子图实例标识符（`0` 表示直接本地节点或信道）。 |\n| `ChannelId` | 单个 `Execution` 内从 `1` 开始单调递增的边界信道关联键（`0` 表示无，亦用于 `ACTIVATION_LIMIT_HIT` 与 `OUT(NONE)` 的 `UNHANDLED_LOCUS`）。 |\n| `LocusTag` | 可选 `classifyLocus` 返回的 32 位无符号宿主分类标签（`0` 表示通配/未分类；非零值用于选择按 Locus 特化的处理器及 `mergeLociForLocus` 覆盖）。 |\n| `Locus` | 宿主世界自有的不透明字节序列（允许空序列）。在入口处（`Execution.Create`、`SetOutLocus`、`AddMatch`、`LocusSink.Write`）立即拷贝，在回调内只读借用。 |\n| `Range` | 概念参数的闭实数区间 `[min, max]`：`min` 允许 $-\\infty$（不允许 $+\\infty$），`max` 允许 $+\\infty$（不允许 $-\\infty$），两端均不可为 `NaN`，且 `min <= max`。 |\n| `ParamDesc` | 概念参数规格 `(name?, range)`：可选 UTF-8 参数名（空字符串表示纯位置参数；概念内非空名称须唯一）配对经校验的 `Range`。 |\n| `InHandler` | 经 `AdapterBuilder.SetInHandler` 注册的特化 `IN` 信道处理器包 `(open?, step, close?)`（`step` 必填，`open` 与 `close` 可选）。 |\n| `OutHandler` | 经 `AdapterBuilder.SetOutHandler` 注册的统一特化 `OUT` 处理器包 `(open?, pulse, stream, close?)`（`pulse` 与 `stream` 始终必填；`conceptId != 0` 时 `open` 与 `close` 必填，`conceptId = 0` 时禁止提供）。 |\n\n#### 枚举类型\n\n| 枚举 | 取值与语义摘要 |\n|---|---|\n| `Status` | `OK`、`INVALID_ARGUMENT`、`INVALID_STATE`、`VALIDATION_FAILED`、`ALREADY_EXISTS`、`REENTRANT_CALL`、`NOT_FOUND`、`OUT_OF_MEMORY`（详见第 5.1 节）。 |\n| `ExitKind` | `NONE`（无概念内部节点）、`FLOW`（静态预分流出口）、`MATCH`（目标耦合出口）、`REST`（未消耗/未匹配余量补集出口）。 |\n| `StepMode` | `FIXED`（步初统一 LIF 衰减）、`EXACT_SUBSTEP`（在步内 LIF 跨阈时刻 $\\tau_0$ 切分并向下游传播 $\\Delta\\tau - \\tau_0$）。 |\n| `ExecutionState` | `FINISHED`（自然排空终态）、`ACTIVE`（可接受 `Step`/`Cancel`）、`CANCELLED`（显式取消终态）。 |\n| `FlowKind` | `CONTINUOUS`（来自 `IN`、有限带宽管道或流式 `FLOW` 出口的连续流）、`PULSE`（来自 LIF 发放或关闭解封的离散脉冲）。 |\n| `CloseReason` | `DEPLETED`（自然排空或脉冲完成）、`BY_WORLD`（宿主经作用域令牌主动关闭）、`CANCELLED`（显式 `Execution.Cancel`）。 |\n| `DiagnosticCode` | `NONE`、`BANDWIDTH_CLAMPED`、`SUPPLIED_CLAMPED`、`CONSUMED_CLAMPED`、`MATCH_GAIN_CLAMPED`、`ACTIVATION_LIMIT_HIT`、`UNHANDLED_LOCUS`。 |\n| `JsonErrorCode` | `NONE`、`SYNTAX`、`SCHEMA_TYPE`、`MISSING_FIELD`、`UNKNOWN_FIELD`、`UNRESOLVED_REF`、`DUPLICATE_NAME`、`VALUE_OUT_OF_RANGE`、`VALIDATION_FAILED`。 |\n| `ValidationErrorCode` | `NONE`、`ARBITRAGE_CYCLE`、`EMPTY_GRAPH`、`EXIT_WEIGHT_OVERFLOW`、`ZERO_LATENCY_CYCLE`、`UNREACHABLE_CONVERSION`、`UNALLOWED_MEASURE`、`UNRESOLVED_MEASURE`、`INVALID_PARAM_COUNT`、`INVALID_EXIT_KIND`、`UNRESOLVED_CONCEPT`、`UNHANDLED_IN_MEASURE`、`UNHANDLED_OUT_CONCEPT`、`UNHANDLED_OUT_NONE`。 |\n| `AdapterStrictFlags` | 5 位掩码：`NONE`（`0`）、`IN`（`1`）、`OUT_CONCEPT`（`2`）、`OUT_CONCEPT_EXACT`（`4`）、`OUT_NONE`（`8`）、`LOCUS_TOTAL`（`16`）；预设 `DEFAULT`（`3` = `IN \\| OUT_CONCEPT`）与 `ALL`（`31`）。 |\n| `UnhandledLocusPolicy` | `REST`（`0`，发出 `UNHANDLED_LOCUS` 并保持原 `flowKind` 路由至 `REST`）、`OUT_NONE`（`1`，发出 `UNHANDLED_LOCUS` 并直接耗散至 `OUT(NONE)`，跳过 `REST`）。 |"
  , ifaceSec3ApiOpsHead      := "3.2 对象操作参考"
  , ifaceSec3ApiOpsBody      := "> **共享句柄生命周期**：具体绑定为四类共享不可变句柄（`Context`、`Lexicon`、`Graph`、`Adapter`）提供引用保留/释放（或语言原生的引用计数、RAII、垃圾回收）。所有可失败操作均在输出值之外返回 `Status`。\n\n#### `Context`\n\n| 操作 | 签名与行为 |\n|---|---|\n| `Context.Create` | `(config?) -> Context` — 创建根 `Context`。可选 `config`：`maxActivationsPerStep`（默认 `65536`；`0` 选用默认值）、`quantumEpsilon`（有限非负；`0` 选用默认 `1e-9`）以及可选自定义内存分配器策略。 |\n\n#### `LexiconBuilder` 与 `Lexicon`\n\n| 对象 | 操作 | 签名与行为 |\n|---|---|---|\n| `LexiconBuilder` | `Create` | `(ctx) -> LexiconBuilder` — 创建绑定至 `ctx` 的空构建器。 |\n| `LexiconBuilder` | `Import` | `(sourceLexicon) -> Status` — 原子合并同 `Context` `Lexicon` 的符号与转换边并保留 ID；菱形重导入幂等；不同 ID 同名冲突返回 `ALREADY_EXISTS`。 |\n| `LexiconBuilder` | `AddMeasure` | `(name) -> MeasureId` — 注册非空唯一 UTF-8 测度名并分配上下文全局 `MeasureId`。 |\n| `LexiconBuilder` | `AddConversion` | `(fromId, toId, rate, loss) -> Status` — 添加有向转换边（`rate > 0`，`loss` $\\in [0, 1)$）；允许平行边。 |\n| `LexiconBuilder` | `AddConcept` | `(name, allowedMeasures, params) -> ConceptId` — 注册唯一概念，指定无重复测度白名单（`[]` = 任意，`[m]` = 自动继承，$\\ge 2$ = 显式白名单）与 `ParamDesc` 列表。 |\n| `LexiconBuilder` | `LoadJson` | `(imports, json) -> (Status, JsonError)` — 解析 `ogmr-lexicon/1.0.0`，可选先合并 `imports`，成功时原子替换暂存内容（出错回滚暂存内容与 ID 分配器）。 |\n| `LexiconBuilder` | `Clear` | `() -> Status` — 清空暂存测度、概念与转换边，不回收上下文全局 ID。 |\n| `LexiconBuilder` | `Build` | `() -> Lexicon` — 在有理数算术下校验全局无套利并编译最优路由为不可变 `Lexicon`（构建器保持原状）。 |\n| `LexiconBuilder` | `GetLastError` | `() -> ValidationError` — 拷贝最近一次结构化校验错误，不修改构建器状态。 |\n| `LexiconBuilder` | `Release` | `()` — 销毁独占构建器，不影响已构建的词典。 |\n| `Lexicon` | `FindMeasure` / `FindConcept` | `(name) -> MeasureId` / `ConceptId` — 按 UTF-8 名称查找符号（不存在时返回 `NOT_FOUND`）。 |\n| `Lexicon` | `GetMeasureCount` / `GetMeasureAt` / `GetMeasureInfo` | `() -> count`；`(index) -> MeasureInfo`；`(id) -> MeasureInfo` — 只读测度查询（0 基 `index` 按 `MeasureId` 升序排列）。 |\n| `Lexicon` | `GetConceptCount` / `GetConceptAt` / `GetConceptInfo` | `() -> count`；`(index) -> ConceptInfo`；`(id) -> ConceptInfo` — 只读概念查询（0 基 `index` 按 `ConceptId` 升序排列）。 |\n| `Lexicon` | `GetConversionCount` / `GetConversionAt` | `() -> count`；`(index) -> ConversionInfo` — 只读查询原始有向转换边。 |\n| `Lexicon` | `GetConversionRoute` | `(fromId, toId) -> ConversionRoute` — 查询已编译的规范最优转换路由（`reachable`、`hops`、`rate`、`retention`）。 |\n| `Lexicon` | `DumpJson` | `() -> string` — 导出规范无损的 `ogmr-lexicon/1.0.0` UTF-8 JSON。 |\n\n*查询与诊断记录*：`MeasureInfo(id, name)`、`ConceptInfo(id, name, allowedMeasures, params)`、`ConversionInfo(fromMeasureId, toMeasureId, rate, loss)`、`ConversionRoute(reachable, hops, rate, retention)`、`ValidationError(code, instanceId, nodeId, exitKind, measureId, toMeasureId, conceptId, value)`、`JsonError(byteOffset, line, column, code)`。\n\n#### `GraphBuilder` 与 `Graph`\n\n| 对象 | 操作 | 签名与行为 |\n|---|---|---|\n| `GraphBuilder` | `Create` | `(lexicon) -> GraphBuilder` — 创建绑定至 `lexicon` 的空图构建器。 |\n| `GraphBuilder` | `AddNode` | `(measureId?, conceptId?, threshold, leak, params) -> NodeId` — 添加直接本地节点（`instanceId = 0`），校验概念白名单、参数个数与有限非负的 `threshold`/`leak`。 |\n| `GraphBuilder` | `AddInstance` | `(graph) -> InstanceId` — 将同 `Context` 已编译子图（`entryCount >= 0`）实例化为连续节点切片，校验全部符号均存在于目标 `Lexicon`。 |\n| `GraphBuilder` | `GetInstanceNode` | `(instanceId, childNodeId) -> NodeId` — 将 `instanceId` 内的 1 基子节点 ID 映射为父图中的统一 `NodeId`（`firstNodeId + childNodeId - 1`）。 |\n| `GraphBuilder` | `AddChannel` | `(fromNodeId, toNodeId, exitKind, weight, bandwidth) -> Status` — 在任意两个统一节点间添加直接信道（`instanceId = 0`；`weight` $\\in [0, 1]$，`bandwidth` $\\in [0, +\\infty]$ 且 `0` 降阶为 $+\\infty$）。 |\n| `GraphBuilder` | `LoadJson` | `(namedGraphs, json) -> (Status, JsonError)` — 解析递归 `ogmr-graph/1.0.0` 及外部 `(name, graph)` 资产，成功时原子替换暂存内容（出错回滚）。 |\n| `GraphBuilder` | `Clear` | `() -> Status` — 清空暂存节点、实例与信道，局部 `NodeId` 与 `InstanceId` 重新从 `1` 编号。 |\n| `GraphBuilder` | `Build` | `() -> Graph` — 校验并编译暂存拓扑、子图实例 DAG、溯源与（`entryCount >= 1` 时的）可执行 Core IR（构建器保持原状；0 节点空图报 `EMPTY_GRAPH`）。 |\n| `GraphBuilder` | `GetLastError` | `() -> ValidationError` — 拷贝最近一次结构化校验错误，不修改构建器状态。 |\n| `GraphBuilder` | `Release` | `()` — 销毁独占构建器，不影响已构建的图。 |\n| `Graph` | `GetNodeCount` / `GetNodeAt` / `GetNodeInfo` | `() -> count`；`(index) -> NodeInfo`；`(nodeId) -> NodeInfo` — 只读统一节点元数据与溯源（`id = index + 1`）。 |\n| `Graph` | `GetChannelCount` / `GetChannelAt` | `() -> count`；`(index) -> ChannelInfo` — 只读内部信道元数据与溯源。 |\n| `Graph` | `GetInstanceCount` / `GetInstanceAt` / `GetInstanceInfo` | `() -> count`；`(index) -> InstanceInfo`；`(instanceId) -> InstanceInfo` — 只读直接子图实例元数据（`id = index + 1`；`InstanceInfo.graph` 为借用视图）。 |\n| `Graph` | `GetEntryCount` / `GetEntryAt` | `() -> count`；`(index) -> GraphEntryInfo` — 按规范开启序只读查询自动 `IN` 入口（0 入口可复用图返回 `0`）。 |\n| `Graph` | `DumpJson` | `() -> string` — 导出规范扁平的 `ogmr-graph/1.0.0` UTF-8 JSON。 |\n\n*查询记录*：`NodeInfo(id, instanceId, sourceNodeId, measureId, conceptId, threshold, leak, params)`、`ChannelInfo(fromNodeId, toNodeId, exitKind, instanceId, weight, bandwidth)`、`InstanceInfo(id, firstNodeId, nodeCount, graph)`、`GraphEntryInfo(measureId, topologyBandwidth)`。\n\n#### `AdapterBuilder` 与 `Adapter`\n\n| 对象 | 操作 | 签名与行为 |\n|---|---|---|\n| `AdapterBuilder` | `Create` | `(ctx) -> AdapterBuilder` — 创建绑定至 `ctx` 的构建器，全部回调与特化处理器均为空，`strictFlags = NONE`，`unhandledLocusPolicy = REST`。 |\n| `AdapterBuilder` | 全局 `IN`/`OUT` 设置器（7 项） | `SetInChannelOpen`、`SetInChannelStep`、`SetInChannelClose`、`SetOutChannelOpen`、`SetOutChannelPulse`、`SetOutChannelStream`、`SetOutChannelClose` — 设置或清除全局回退回调（全局 `IN` 若设任一项须设 `inChannelStep`；构建时全局 4 项 `OUT` 回调须全设或全不设）。 |\n| `AdapterBuilder` | 全局钩子设置器（4 项） | `SetMergeLoci`、`SetDiagnostic`、`SetCancelResidual`、`SetClassifyLocus` — 设置或清除可选全局钩子（缺失 `classifyLocus` 时所有 Locus 视为标签 `0`）。 |\n| `AdapterBuilder` | `SetStrictFlags` | `(strictFlags) -> Status` — 设置 5 位 `AdapterStrictFlags` 掩码（默认 `NONE`；超出 `ALL` 的未知位返回 `INVALID_ARGUMENT`）。 |\n| `AdapterBuilder` | `SetUnhandledLocusPolicy` | `(policy) -> Status` — 设置运行时 `UnhandledLocusPolicy`（`REST` 或 `OUT_NONE`；默认 `REST`；未知枚举值返回 `INVALID_ARGUMENT`）。 |\n| `AdapterBuilder` | `SetInHandler` | `(locusTag, measureId, handler?) -> Status` — 注册、替换或移除（缺省）键为 `(locusTag, measureId)` 的特化 `InHandler`（`measureId` 须非零，`handler.step` 必填）。 |\n| `AdapterBuilder` | `SetOutHandler` | `(locusTag, measureId, conceptId, handler?) -> Status` — 注册、替换或移除（缺省）特化 `OutHandler`。`conceptId != 0` 要求 4 个回调均非空；`conceptId = 0`（`OUT(NONE)`）禁止 `(locusTag != 0, 0, 0)`，要求 `open`/`close` 缺省且 `pulse`/`stream` 必填。 |\n| `AdapterBuilder` | `SetMergeLociForLocus` | `(locusTag, fn?) -> Status` — 为非零 `locusTag` 注册、替换或移除（缺省）按 Locus 的 `mergeLoci` 覆盖（全部待合并条目分类为同一非零标签时优先调用）。 |\n| `AdapterBuilder` | `Clear` | `() -> Status` — 清除全部全局回调、特化处理器、`classifyLocus` 与 `mergeLociForLocus` 覆盖，并将 `strictFlags` 重置为 `NONE`、`unhandledLocusPolicy` 重置为 `REST`，同时保留 `Context` 绑定。 |\n| `AdapterBuilder` | `Build` | `() -> Adapter` — 校验全局 `IN` 合法（设 `inChannelStep`）或全空且至少注册一项 `SetInHandler`，且全局 `OUT` 4 项全设或全空（部分全局集或无 `IN` 覆盖返回 `VALIDATION_FAILED`），编译无状态不可变 `Adapter`（构建器保持原状）。 |\n| `AdapterBuilder` | `Release` | `()` — 销毁独占构建器，不影响已构建的适配器。 |\n| `Adapter` | `ValidateGraph` | `(graph) -> (Status, ValidationError)` — 纯只读、线程安全的前置校验，在投影图上执行与 `Execution.Create` 相同的静态覆盖检查（同 `Context`、`entryCount >= 1`、全部 `IN` 入口、`OUT(concept)` 节点以及全部 5 类静态 `OUT(NONE)` 发射源：投影后 `< 1` 路由分流、`threshold > 0` 或 `leak > 0`、含中间跳源测度的有损转换跳、（4a）非 LIF 零延迟环可达节点（量子截断）与（4b）正权重无穷带宽环上的概念节点（含经 LIF 介导环路，重入阻断），以及 `OUT_NONE` 策略旁路）。 |\n\n#### `Execution`\n\n| 操作 | 签名与行为 |\n|---|---|\n| `Execution.Create` | `(graph, adapter, desc?) -> Execution` — 绑定同 `Context` 的 `graph`（要求 `entryCount >= 1`）与 `adapter`，先执行与 `Adapter.ValidateGraph` 相同的静态覆盖校验（0 入口或覆盖不足返回 `VALIDATION_FAILED`），再创建 `ACTIVE` 运行实例。可选 `desc`：`initialLocus`（默认空）、`sourceTag`（默认 `0`）、`stepMode`（默认 `FIXED`）。拷贝 `initialLocus`；触发 **0 次回调**。 |\n| `Execution.Step` | `(dTau, world) -> Status` — 按有限 `dTau >= 0` 推进 `ACTIVE` 实例，将 `world` 传入本次触发的全部回调；执行按实例非重入保护。 |\n| `Execution.Cancel` | `(world) -> Status` — 以 `CANCELLED` 关闭所有开放的 `IN` 与 `OUT(concept)` 信道，按四阶段顺序经可选 `cancelResidual` 排空正量持仓余量、清零持仓并转入 `CANCELLED`。 |\n| `Execution.GetState` | `() -> ExecutionState` — 返回 `ACTIVE`、`FINISHED` 或 `CANCELLED`（抽象模型中哨兵 `0` 或不存在 ID 返回 `FINISHED`；不得对已释放句柄调用）。 |\n| `Execution.Release` | `()` — 销毁 `Execution` 并触发 **0 次回调**（如需关闭或余量通知，须先调用 `Cancel`）。 |\n\n#### 回调作用域令牌（`OpenScope`、`InScope`、`OutScope`、`LocusSink`）\n\n| 令牌 | 操作 | 签名与行为 |\n|---|---|---|\n| `OpenScope` | `SetBandwidth` | `(bandwidth) -> Status` — 设置边界有效带宽 $B_{\\text{eff}}$（最后写入生效；默认 $+\\infty$；`0` = 密封持仓；`< 0`/`NaN`/$-\\infty$ 钳制为 `0` 并报告 `BANDWIDTH_CLAMPED`）。 |\n| `OpenScope` | `SetOutLocus` | `(locus) -> Status` — 立即拷贝初始世界自有 `outLocus`（最后写入生效；与 `inLocus` 隔离）。 |\n| `OpenScope` | `Close` | `() -> Status` — 请求立即以 `BY_WORLD` 关闭（在 `outChannelOpen` 上保持原 `flowKind` 将到达测度导向 `REST`）。 |\n| `InScope` | `Supply` | `(amount) -> Status` — 提交连续外部供给（最后写入生效；默认 `0`；钳制至 `[0, budget]` 并报告 `SUPPLIED_CLAMPED`）。 |\n| `InScope` | `SetOutLocus` | `(locus) -> Status` — 立即拷贝更新后的持久 `outLocus`（最后写入生效；与 `inLocus` 隔离并随发射令牌传播）。 |\n| `InScope` | `Close` | `() -> Status` — 排期在当前 `inChannelStep` 结束时以 `BY_WORLD` 关闭（派发可选 `inChannelClose`）。 |\n| `OutScope` | `Consume` | `(amount) -> Status` — 提交从 `budget` 消耗的测度（最后写入生效；默认 `0`；钳制至 `[0, budget]` 并报告 `CONSUMED_CLAMPED`）。 |\n| `OutScope` | `AddMatch` | `(hitLocus, gain) -> Status` — 追加目标耦合份额并作用于未消耗余量池；`< 0` 或非有限 `gain` 返回 `INVALID_ARGUMENT`；单次回调内总和 `> 1` 按比例归一化并报告 `MATCH_GAIN_CLAMPED`。 |\n| `OutScope` | `SetOutLocus` | `(locus) -> Status` — 立即拷贝更新后的持久 `outLocus`（最后写入生效；与 `inLocus` 隔离并随后续回调与出口传播）。 |\n| `OutScope` | `Close` | `() -> Status` — 在 `outChannelStream` 中排期以 `BY_WORLD` 关闭并将 $q_{\\text{after}}$ 以 `PULSE` 解封；在 `outChannelPulse` 中为返回 `OK` 的空操作（脉冲恒以 `DEPLETED` 关闭）。 |\n| `LocusSink` | `Write` | `(locus) -> Status` — 在 `mergeLoci` 内拷贝合并后的 Locus 字节（最后一次成功写入生效）。 |"
  , ifaceSec3ApiCbsHead      := "3.3 适配器回调与触发时序"
  , ifaceSec3ApiCbsBody      := "每个回调均接收本次 `Execution.Step(dTau, world)` 或 `Execution.Cancel(world)` 传入的宿主 `world`。借用载荷视图（`inLocus`、`outLocus`、`locus`、`params`、`entries`）与作用域令牌在回调返回时立即失效。任何回调均不暴露图拓扑、节点 ID、实例 ID 或下游出口权重（`FLOW`、`MATCH`、`REST`）。注册特化处理器后，核心在信道开启时经可选 `classifyLocus` 对初始 `inLocus` 分类一次（未配置时为标签 `0`），按第 2.3 节优先级解析并将该处理器固定用于整条信道的 `open -> step -> close` 生命周期；后续连续再注水（可能更新 `inLocus`）或 `SetOutLocus` 更新均不会重新分类或切换已固定的处理器。若开启时无匹配处理器，核心发出 `UNHANDLED_LOCUS` 并按 `UnhandledLocusPolicy` 处理，不调用 `open` 或 `close`。\n\n| 回调 | 必填 | 触发时机 | 载荷字段 | 作用域令牌 | 默认行为（可选时）/ 宿主契约 |\n|---|---|---|---|---|---|\n| `inChannelOpen` | 可选 | 首次 `Step`（Stage 0）按规范顺序对每条自动 `IN` 入口调用一次。 | `channelId`、`measureId`、`entryIndex`（0 基）、`entryCount`、`topologyBandwidth`、`inLocus`、`sourceTag` | `OpenScope` | 默认：$B_{\\text{eff}} = +\\infty$，`outLocus = inLocus`，保持开放。 |\n| `inChannelStep` | **包内必填** | 每次 `Step`（Stage 1）对每条开放 `IN` 信道调用一次，含 $\\Delta\\tau = 0$（`budget = 0`）。 | `channelId`、`measureId`、`dTau`、`budget`、`inLocus`、`outLocus`、`sourceTag` | `InScope` | `InHandler` 与全局 `IN` 回退必填。通过 `InScope.Supply` 提交供给（默认 `0`，钳制至 `[0, budget]`），可选更新 `outLocus` 或 `Close`。 |\n| `inChannelClose` | 可选 | 开放 `IN` 信道关闭时调用一次（`BY_WORLD` 或 `CANCELLED`；`Release` 跳过）。 | `channelId`、`measureId`、`reason`、`inLocus`、`outLocus`、`sourceTag` | 无（只读） | 默认：空操作。 |\n| `outChannelOpen` | **包内必填** | 开启 `OUT(concept)` 信道时调用（Stage 0–2；`OUT(NONE)` 与连续 `StreamKey` 复用时不调用）。 | `channelId`、`flowKind`、`measureId`、`conceptId`、`params`、`topologyBandwidth`、`inLocus`、`sourceTag` | `OpenScope` | `OUT(concept)` `OutHandler` 与全局 `OUT` 回退必填（`OUT(NONE)` 禁止提供）。配置 $B_{\\text{eff}}$（默认 $+\\infty$；`0` = 密封持仓）、`outLocus` 或立即 `Close`（保持原 `flowKind` 导向 `REST`）。 |\n| `outChannelPulse` | **包内必填** | 瞬时 `OUT(concept)`（`PULSE` 且 $B_{\\text{eff}} = +\\infty$）或离散只读 `OUT(NONE)` 溢出（`conceptId = 0`）。 | `channelId`、`measureId`、`conceptId`、`params`、`budget`、`inLocus`、`outLocus`、`sourceTag` | `OutScope`（`OUT(NONE)` 为 `none`） | `OutHandler` 与全局 `OUT` 回退必填。`OUT(concept)` 上：`Consume` / `AddMatch` / `SetOutLocus`（`Close` 为空操作；恒以 `DEPLETED` 关闭）。`OUT(NONE)` 上：只读、不可拒收。 |\n| `outChannelStream` | **包内必填** | 按时间步进的 `OUT(concept)`（`CONTINUOUS` 或有限 $B_{\\text{eff}}$ 的 `PULSE`）或合并连续 `OUT(NONE)` 刷新（`conceptId = 0`，Stage 2 末每活跃流来源每步一次）。 | `channelId`、`measureId`、`conceptId`、`params`、`dTau`、`budget`、`inLocus`、`outLocus`、`sourceTag` | `OutScope`（`OUT(NONE)` 为 `none`） | `OutHandler` 与全局 `OUT` 回退必填。`OUT(concept)` 上：`Consume` / `AddMatch` / `SetOutLocus` / `Close`（以 `PULSE` 解封 $q_{\\text{after}}$ 并以 `BY_WORLD` 关闭）。`OUT(NONE)` 上：只读、不可拒收。 |\n| `outChannelClose` | **包内必填** | 在 `DEPLETED`、`BY_WORLD` 或 `CANCELLED` 下与 `outChannelOpen` 1:1 配对（`Release` 跳过；`OUT(NONE)` 不调用）。 | `channelId`、`measureId`、`conceptId`、`reason`、`params`、`inLocus`、`outLocus`、`sourceTag` | 无（只读） | `OUT(concept)` `OutHandler` 与全局 `OUT` 回退必填（`OUT(NONE)` 禁止提供）。清理信道绑定或可逆的宿主效果。 |\n| `classifyLocus` | 可选 | 信道开启、`OUT(NONE)` 分发与 `mergeLoci` 统一标签判断时调用（携带实时 `world`，受非重入保护）。 | `locus` | 无（只读） | 返回 `LocusTag`（`0` = 通配/未分类）。缺失时所有 Locus 映射为 `0`。 |\n| `mergeLoci` | 可选 | $\\ge 2$ 条正权重分支汇聚至共享池（LIF、正排放时的有限带宽管道，或连续 `OUT` 的 `inLocus`）时调用。 | `entries`：`(locus, weight)` 序列（`weight >= 0`；极小相对权重可能缩放为 `0`） | `LocusSink` | 若全部条目分类为同一非零标签 `L` 则优先检查 `SetMergeLociForLocus(L)`（若该覆盖返回 `false` 或未写入 `LocusSink`，直接回退至首现最大权重而不调用全局 `mergeLoci`）；否则调用全局 `mergeLoci` 及确定性首现最大权重回退。 |\n| `diagnostic` | 可选 | 发生任一边界钳制（`BANDWIDTH_CLAMPED`、`SUPPLIED_CLAMPED`、`CONSUMED_CLAMPED`、`MATCH_GAIN_CLAMPED`）、`ACTIVATION_LIMIT_HIT` 或 `UNHANDLED_LOCUS` 时调用。 | `code`、`channelId`（`ACTIVATION_LIMIT_HIT` 与 `OUT(NONE)` `UNHANDLED_LOCUS` 为 `0`）、`reported`（`UNHANDLED_LOCUS` 时为 `locusTag`）、`clamped`（`UNHANDLED_LOCUS` 时为 `0`）、`sourceTag` | 无（只读） | 默认：忽略。 |\n| `cancelResidual` | 可选 | `Execution.Cancel` 关闭全部开放信道后，按四阶段顺序（`outChannels`、`nodeAcc`、`intBufs`、`pendingTokens`）对每个正持仓余量槽位调用一次。 | `measureId`、`amount`、`locus`、`sourceTag` | 无（只读） | 默认：仅抑制余量通知（开放信道关闭回调仍执行）。 |\n\n#### 回调触发时序\n\n```text\nExecution.Create(graph, adapter, desc?)\n  └── 0 回调（执行 Adapter.ValidateGraph 静态覆盖校验）\n\nExecution.Step(dTau, world)\n  ├── Stage 0: 首步开启自动 IN -> 可选 classifyLocus -> inChannelOpen [可选, OpenScope]\n  │              （若无匹配处理器 -> diagnostic(UNHANDLED_LOCUS) 并以零供给关闭）\n  │              （可选 diagnostic(BANDWIDTH_CLAMPED)；若关闭 -> inChannelClose(BY_WORLD)）\n  │            解算残留工作与已达阈值 LIF 的初始级联 (*)\n  ├── Stage 1: 每条开放 IN -> 已固定的 inChannelStep [InScope]\n  │              （可选 diagnostic(SUPPLIED_CLAMPED)；若关闭 -> inChannelClose(BY_WORLD)）\n  │            FIXED 模式 LIF 衰减（dTau > 0）+ 零延迟输入级联 (*)\n  ├── Stage 2: 凝聚 DAG 因果波（每次派发后解算级联 (*)）：\n  │              • 有限带宽管道（dTau > 0；>= 2 条正权重时调用 mergeLoci）\n  │              • OUT(concept) 信道：已固定的 outChannelPulse 或 outChannelStream\n  │                -> diagnostic（发生钳制时）-> 离散 OUT(NONE) outChannelPulse\n  │                -> 已固定的 outChannelClose（脉冲为 DEPLETED；流关闭为 BY_WORLD）\n  │            EXACT_SUBSTEP 尾部 LIF 衰减（dTau > 0）+ 剩余级联 (*)\n  │            连续 OUT(NONE) 合并刷新 -> 已解析的 outChannelStream（OutScope = none）\n  │              （若无匹配处理器 -> diagnostic(UNHANDLED_LOCUS) 并直接记入 dissipated 账目）\n  │            触及激活上限且仍有剩余任务 -> diagnostic(ACTIVATION_LIMIT_HIT)\n  └── Stage 3: 关闭已排空 OUT(concept) -> 已固定的 outChannelClose(DEPLETED；连续信道仅在 dTau > 0 时关闭）\n               空 OUT(NONE) 汇内部静默退场（无回调）\n               无保活工作 -> 刷出死态无漏 LIF（outChannelPulse，OUT(NONE)）-> FINISHED\n\n(*) 令牌到达 / LIF 发放级联回调：mergeLoci（>= 2 条正权重；统一非零标签时优先检查 mergeLociForLocus）、\n    可选 classifyLocus -> outChannelOpen（新开启 OUT(concept)；若无匹配处理器则触发\n    diagnostic(UNHANDLED_LOCUS) 并按 UnhandledLocusPolicy 路由，跳过 open/close）\n    -> 可选 diagnostic(BANDWIDTH_CLAMPED) -> 若立即拒绝开启则 outChannelClose(BY_WORLD)，\n    以及离散 OUT(NONE) 的 outChannelPulse 溢出。\n\nExecution.Cancel(world)\n  ├── 关闭所有开放 IN -> 已固定的 inChannelClose(CANCELLED) [可选]\n  ├── 关闭所有开放 OUT(concept) -> 已固定的 outChannelClose(CANCELLED)（OUT(NONE) 静默退场）\n  └── 四阶段余量排空（outChannels -> nodeAcc -> intBufs -> pendingTokens）\n        -> cancelResidual [可选]（不触发步进、级联、mergeLoci 或 diagnostic）-> CANCELLED\n\nExecution.Release()\n  └── 0 回调（如需关闭或余量通知，须先调用 Cancel）\n```"
  , ifaceSec4Heading         := "4. 构建、嵌套组合与 JSON 互换"
  , ifaceSec4Intro           := "OGMR 提供三类可组合的构建流程，编译产出经校验的不可变资产：\n\n- **词典构建**：测度与概念使用独立 UTF-8 命名空间，经全局无套利校验编译最优转换路由，并支持原子且菱形幂等的 `Import`。\n- **统一 `GraphBuilder` 与 `Graph`**：支持直接添加节点与信道，或通过 `AddInstance` + `GetInstanceNode` 任意深度嵌套子图。非空 0 入口图可作为可复用片段构建（`Execution.Create` 要求 `entryCount >= 1`），冷路径溯源查询与运行期回调隔离。\n- **JSON 互换**：`ogmr-lexicon/1.0.0` 与递归 `ogmr-graph/1.0.0` 支持原子 `LoadJson` 替换与规范 `DumpJson` 导出（细则见第 4.2 节）。"
  , ifaceSec4JsonExHead      := "4.1 示例：嵌套图 JSON（`ogmr-graph/1.0.0`）"
  , ifaceSec4JsonExBody      := "假设目标 `Lexicon` 已定义测度 `mana` 与 `fire`、转换边 `mana -> fire` 以及唯一绑定于 `fire` 的零参数概念 `heat_wave`，下面的载荷组合了直接本地入口节点（`in_mana`）、内联 0 入口可复用子图（`sub.heat_sink`）、命名子图实例（`fire_branch`）、`channels` 中对称的本地/实例端点以及可选 `lexicon` 元数据：\n\n```json\n{\n  \"format\": \"ogmr-graph/1.0.0\",\n  \"lexicon\": \"demo.frostfire\",\n  \"subgraphs\": {\n    \"sub.heat_sink\": {\n      \"nodes\": [\n        { \"name\": \"heat\", \"concept\": \"heat_wave\" }\n      ]\n    }\n  },\n  \"nodes\": [\n    { \"name\": \"in_mana\", \"measure\": \"mana\" }\n  ],\n  \"instances\": [\n    { \"graph\": \"sub.heat_sink\", \"name\": \"fire_branch\" }\n  ],\n  \"channels\": [\n    {\n      \"from\": \"in_mana\",\n      \"to\": { \"instance\": \"fire_branch\", \"node\": \"heat\" },\n      \"weight\": 1.0,\n      \"bandwidth\": 10.0\n    }\n  ]\n}\n```\n\n`GraphBuilder.LoadJson` 原子校验并暂存该层级结构，同时保留供冷路径查询的实例溯源。`Graph.DumpJson` 导出规范扁平图（保留展平拓扑、作者权重、节点定义、`entryCount` 与可执行行为，省略 `subgraphs`、`instances` 与可选元数据）。"
  , ifaceSec4NormativeHead   := "4.2 构建、组合与互换契约"
  , ifaceSec5Heading         := "5. 状态码、标量值域与回调权限"
  , ifaceSec5Intro           := ""
  , ifaceSec5StatusHead      := "5.1 状态码"
  , ifaceSec5ScalarsHead     := "5.2 标量输入值域（拒绝与钳制对照）"
  , ifaceSec5ScalarsBody     := "作者层参数、步长与命中增益对越界或非有限值直接返回 `INVALID_ARGUMENT` 拒绝，而运行时开启带宽、供给与消耗回调对越界输入执行钳制并触发诊断事件：\n\n| 操作与参数 | 合法值域 | 特殊取值 | 越界行为 |\n|---|---|---|---|\n| `Context.Create`（`quantumEpsilon`） | 有限 $\\ge 0$ | `0` 选用默认值 `1e-9` | $< 0$、`NaN` 或 $\\pm\\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |\n| `Context.Create`（`maxActivationsPerStep`） | 非负整数 | `0` 选用默认值 `65536` | $< 0$ 或非整数时**拒绝**（`INVALID_ARGUMENT`；无符号整数类型下恒合法） |\n| `LexiconBuilder.AddConversion`（`rate`） | 有限 $> 0$ | — | $\\le 0$、`NaN` 或 $\\pm\\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |\n| `LexiconBuilder.AddConversion`（`loss`） | 有限 $[0, 1)$ | `0` = 无损 | $< 0$、$\\ge 1$、`NaN` 或 $\\pm\\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |\n| `LexiconBuilder.AddConcept`（`ParamDesc.range`） | `min <= max`，无 `NaN` | `min` 允许 $-\\infty$（不可 $+\\infty$）；`max` 允许 $+\\infty$（不可 $-\\infty$） | `NaN`、`min > max`、`min` $= +\\infty$ 或 `max` $= -\\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |\n| `GraphBuilder.AddNode`（`threshold`、`leak`） | 有限 $\\ge 0$ | `threshold = 0` 允许任意有限 `leak >= 0`（降阶时忽略） | $< 0$、`NaN` 或 $\\pm\\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |\n| `GraphBuilder.AddNode`（`params[i]`） | 任意有限 binary64 | 超出 `[min, max]` 的有限值会被接受并在编译期钳制 | `NaN` 或 $\\pm\\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |\n| `GraphBuilder.AddChannel`（`weight`） | 有限 $[0, 1]$ | 出边组和落在 $(1, 1 + n \\cdot 2^{-52}]$ 时于 `Build` 阶段在 Core IR 向下投影 | $< 0$、$> 1$、`NaN` 或 $\\pm\\infty$ 时**拒绝**（`INVALID_ARGUMENT`；组和 $> 1 + n \\cdot 2^{-52}$ 时 `Build` 返回 `VALIDATION_FAILED`） |\n| `GraphBuilder.AddChannel`（`bandwidth`）*（作者层内部）* | $[0, +\\infty]$（无 `NaN`） | **`0` 与 $+\\infty$ 均降阶为无界 $+\\infty$**（对照下方 `OpenScope.SetBandwidth`） | $< 0$、`NaN` 或 $-\\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |\n| `Execution.Step`（`dTau`） | 有限 $\\ge 0$ | `0` = 零时长步进（零有限带宽容量；瞬时工作与关闭仍可执行） | $< 0$、`NaN` 或 $\\pm\\infty$ 时**拒绝**（`INVALID_ARGUMENT`，在 `REENTRANT_CALL` 之后检查） |\n| `OpenScope.SetBandwidth`（`bandwidth`）*（运行时边界）* | $[0, +\\infty]$ | 默认 $+\\infty$；**`0` 将信道密封保持持仓**（对照上方作者层内部 `bandwidth`） | $< 0$、`NaN` 或 $-\\infty$ **钳制**为 `0`（`OK` + `BANDWIDTH_CLAMPED`） |\n| `InScope.Supply` / `OutScope.Consume`（`amount`） | 有限 $[0, \\text{budget}]$ | 默认 `0` | $< 0$ 或非有限**钳制**为 `0`，有限 $> \\text{budget}$ **钳制**为 `budget`（`OK` + `SUPPLIED_CLAMPED` / `CONSUMED_CLAMPED`） |\n| `OutScope.AddMatch`（`gain`） | 有限 $\\ge 0$ | 单次回调内总和 $> 1$ 时按比例归一化该次回调的全部增益（`MATCH_GAIN_CLAMPED`） | $< 0$、`NaN` 或 $\\pm\\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |"
  , ifaceSec5MatrixHead      := "5.3 回调作用域权限矩阵"
  , ifaceSec5FirewallHead    := "5.4 输入钳制与诊断"
  , ifaceSec5FirewallNote    := "输入钳制规则与诊断触发条件见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断)（第 4 节），`UnhandledLocusPolicy` 下的 `UNHANDLED_LOCUS` 分发见第 2.3 节。在抽象接口边界上，`OutScope.AddMatch` 在追加前即以 `INVALID_ARGUMENT` 拒绝负增益或非有限增益（见第 5.2 节），因此 `MATCH_GAIN_CLAMPED` 仅在单次回调内正增益之和 $> 1$ 时触发。"
  , ifaceSec5FormalHead      := "5.5 非重入与令牌隔离"
  , ifaceSec5ReentrancyIntro := ""
  , ifaceSec6Heading         := "6. 抽象接口投影要求"
  , ifaceSec6Intro           := ""
  , ifaceSec6Outro           := s!"> **具体二进制 ABI 投影**：覆盖 v{versionString} 核心的具体原生二进制 ABI 参考见 [c-api.zh-CN.md](c-api.zh-CN.md)。"
  , ifaceSec7VerifHeading    := "7. 形式化验证与宿主 TCB"
  , ifaceSec7VerifBody       := "Tier 2 抽象接口不变式由 Lean 4 定理证明，宿主运行时边界义务汇总于验证附录。\n\n- [Tier 2 宿主接口 TCB 清单 → verification.zh-CN.md#tcb-tier2](verification.zh-CN.md#tcb-tier2)\n- [Tier 2 表格证明追溯 → verification.zh-CN.md#backing-interface](verification.zh-CN.md#backing-interface)"
  -- 5. spec/c-api.zh-CN.md
  , capiTitle               := s!"OGMR C11 API 与二进制 ABI 参考（v{versionString}）"
  , capiSubtitle            := "> Tier 3 — `native/include/ogmr/ogmr.h` 接口参考与 64 位标准布局 ABI"
  , fmtCapiIntro            := fun nHandles nVIds nCbs nEnums nStructs nFns =>
      s!"本文档说明 [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h)（规范基线 `v{versionString}`）：{nHandles} 个不透明句柄、{nVIds} 个值标识符、{nCbs} 个回调类型定义、{nEnums} 个 4 字节枚举、{nStructs} 个 64 位标准布局结构体与 {nFns} 个导出函数。\n\n连续理论见 [theory.zh-CN.md](theory.zh-CN.md)，运行时语义见 [runtime.zh-CN.md](runtime.zh-CN.md)，抽象接口见 [interface.zh-CN.md](interface.zh-CN.md)，形式化证明与 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。"
  , capiSec1Heading         := "1. 头文件约定、通用契约与自定义分配器"
  , capiSec1GeneralHead     := "1.1 通用 ABI 契约"
  , capiSec1StatusHead      := "1.2 通用状态码约定"
  , capiSec1StatusBody      := "除第 6 节具体函数另有说明外，所有返回 `OgmrStatus` 的函数遵循以下四条通用规则：\n\n- **`OGMR_STATUS_OK`**：操作成功，所请求的输出槽均已写入。\n- **`OGMR_STATUS_INVALID_ARGUMENT`**：必填指针为 `NULL`、数组视图违反 `count == 0 || ptr != NULL`、标量为 `NaN` 或越界、标识符为哨兵 `0`，或跨 `OgmrContext` 混用资产。\n- **`OGMR_STATUS_REENTRANT_CALL`**：在分配器回调内重入同一可变构建器，或对当前正处于适配器回调中的 `OgmrExecution` 调用 `Step` / `Cancel`。\n- **`OGMR_STATUS_OUT_OF_MEMORY`**：当前 `OgmrAllocator` 分配返回 `NULL`。"
  , capiSec1AllocHead       := "1.3 自定义内存分配器（`OgmrAllocator`）"
  , capiSec2Heading         := "2. 不透明句柄、值标识符与回调类型定义"
  , fmtCapiSec2HandlesHead  := fun n => s!"2.1 不透明指针句柄（{n} 个）"
  , fmtCapiSec2ValueIdsHead := fun n => s!"2.2 值标识符类型（{n} 个）"
  , fmtCapiSec2CallbacksHead := fun n => s!"2.3 回调类型定义（{n} 个）"
  , capiSec3Heading         := "3. 回调作用域上下文与 C11 钳制差异"
  , capiSec3Intro           := "[interface.zh-CN.md](interface.zh-CN.md#53-回调作用域权限矩阵) 第 5.3 节与 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断) 第 4 节的 C11 投影。下列十一项作用域回调操作对 `NULL` 或来自其他 `OgmrContext` 的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`，对过期或错位作用域令牌返回 `OGMR_STATUS_INVALID_STATE`。"
  , capiSec3MatrixHead      := "3.1 回调作用域上下文映射"
  , capiSec3FirewallHead    := "3.2 IEEE-754 输入钳制与 C11 诊断码"
  , fmtCapiSec4Heading      := fun n => s!"4. 枚举定义（{n} 个 `*_FORCE32` 4 字节枚举）"
  , capiSec4Intro           := "每个枚举均包含 `0x7FFFFFFF` 哨兵成员，在 64 位 LP64/LLP64 C11/C++ 平台上固定占用 4 字节（`sizeof == 4`）。"
  , fmtCapiSec5Heading      := fun n => s!"5. 标准布局结构体与 64 位 ABI（{n} 个结构体）"
  , fmtCapiSec5Intro        := fun n => s!"全部 {n} 个公开结构体均为 C11 标准布局类型，要求自然平台对齐（禁止在 `#pragma pack(1)` 下包含 `ogmr.h`）。C11 `_Static_assert` 对照 Lean 4 布局模型校验 64 位 `sizeof`、`alignof` 与逐字段 `offsetof`，下表中的显式填充字节数由上述经校验的布局推导得出。"
  , capiSec5SummaryHead     := "5.1 64 位布局总览"
  , capiSec5DetailHead      := "5.2 逐结构体字段布局"
  , fmtCapiSec6Heading      := fun n => s!"6. 导出 C11 函数（{n} 个函数）"
  , fmtCapiSec6Intro        := fun n => s!"以下按功能分组列出 `ogmr.h` 全部 {n} 个导出函数的原型、前置条件、行为与 `OgmrStatus` 返回值。逐函数的 Lean 4 定理与 TCB 追溯见 [verification.zh-CN.md#backing-capi](verification.zh-CN.md#backing-capi)。"
  , capiSec6JumpLabel       := "**功能分组**"
  , capiSec7Heading         := "7. 最小 C11 调用示例"
  , capiSec7Intro           := "最小自包含 C11 示例：上下文创建、词典注册、二节点图编译、无状态适配器构建、单步执行循环与清理。"
  , capiSec8VerifHeading    := "8. 形式化验证与 ABI TCB"
  , capiSec8VerifBody       := "C11 枚举宽度、64 位结构体布局、宏定义以及导出函数与回调类型签名均连同 Lean 4 定理追溯和受审 ABI/宿主 TCB 义务一并记录于验证附录。\n\n- [Tier 3 C11 ABI TCB 清单 → verification.zh-CN.md#tcb-tier3](verification.zh-CN.md#tcb-tier3)\n- [逐函数证明与 TCB 追溯表 → verification.zh-CN.md#backing-capi](verification.zh-CN.md#backing-capi)"
  -- 6. spec/verification.zh-CN.md
  , verifDocTitle           := s!"OGMR 形式化验证附录（v{versionString}）"
  , verifDocSubtitle        := "> 验证附录 — Lean 4 定理索引、核验统计、定理签名与 TCB 清单"
  , verifDocIntro           := "本附录汇总 [theory.zh-CN.md](theory.zh-CN.md)、[runtime.zh-CN.md](runtime.zh-CN.md)、[interface.zh-CN.md](interface.zh-CN.md) 与 [c-api.zh-CN.md](c-api.zh-CN.md) 对应的机器验证记录。"
  , verifHeading            := "1. 验证摘要"
  , verifColMetric          := "核验项"
  , verifColValue           := "内核反射结果"
  , verifSpecUnits          := "规范单元与证明（`Def` / `Unit` / `Prop` / `Example`）"
  , verifTierBreakdown      := "分层条目数（Theory / Runtime / Interface / 示例）"
  , verifTcbBreakdown       := "受审 TCB 义务（Tier 0–1 / Tier 2 / Tier 3）"
  , verifUserThms           := "已验证用户定理（公开 / 全部）"
  , verifAxioms             := "基础公理"
  , verifAxiomsNone         := "仅标准逻辑内核（无额外公理）"
  , verifAbiCheck           := "C11 二进制 ABI 校验"
  , fmtVerifAbiCheckVal     := fun nEnums nStructs nFns nCbs =>
      s!"C11 `_Static_assert` 校验版本宏、{nEnums} 个枚举的取值与宽度以及 {nStructs} 个结构体的 64 位布局（`sizeof`、`alignof`、逐字段 `offsetof`）；类型化函数指针检查校验全部 {nFns} 个导出函数与 {nCbs} 个回调签名。"
  , fmtSpecUnitsSummary     := fun nDef nUnit nProp nEx => s!"`{nDef}` 定义 + `{nUnit}` 定理单元 + `{nProp}` 性质定理（外加 `{nEx}` 组非规范示例）"
  , fmtTierBreakdown        := fun t r i ex => s!"`{t}` / `{r}` / `{i}` / `{ex}`"
  , fmtTcbBreakdown         := fun t2 t3 => s!"Tier 0–1：`0` / Tier 2：`{t2}` 项宿主边界义务 / Tier 3：`{t3}` 项 ABI 与宿主边界义务"
  , tcbHeading              := "2. 受审计可信计算基（TCB 清单）"
  , tcbZeroTier01Note       := "> **验证范围与 Tier 0–1 零 TCB**：Tier 0 与 Tier 1 不含显式 TCB 义务。Lean 4 内核在各自前提下验证每条形式化命题，`ogmr_spec_gen` 检查分层无环依赖、公理纯净度与文档同步。仅抽象宿主接口（Tier 2）与具体 C11 ABI（Tier 3）引入下表列出的受审边界义务。"
  , tcbTier2SubHeading      := "2.1 Tier 2 — 语言无关宿主接口边界义务"
  , tcbTier3SubHeading      := "2.2 Tier 3 — C11 二进制 ABI 与运行时边界义务"
  , tcbColId                := "编号"
  , tcbColScope             := "对象 / API"
  , tcbColObligation        := "宿主 / ABI 边界义务"
  , tcbColGate              := "验证依据"
  , tcbGateShortAbi         := "C11 ABI 校验"
  , tcbGateShortConformance := "宿主一致性"
  , tcbEvidenceAbi          := "C11 ABI 静态校验（`native/tests/ogmr_abi_check.c`）"
  , tcbEvidenceJson         := "JSON Schema、测试向量与宿主一致性（`spec/schemas/*.json`、`spec/vectors/*.json`、`native/tests/test_c_api_gtest.cpp`）"
  , tcbEvidenceFuzz         := "宿主一致性与差分模糊测试（`native/tests/test_c_api_gtest.cpp`、`native/tests/test_conformance_scenarios.cpp`、`native/tests/test_differential_fuzz.cpp`）"
  , tcbEvidenceSanitizer    := "宿主一致性与内存检测构建（`native/tests/test_c_api_gtest.cpp`、`bindings/node/test/binding.test.ts`、AddressSanitizer）"
  , tcbEvidenceConformance  := "宿主一致性测试（`native/tests/test_c_api_gtest.cpp`、`native/tests/test_conformance_scenarios.cpp`、`bindings/node/test/binding.test.ts`）"
  , fmtTcbGateTag           := fun g => s!"TCB（{g}）"
  , fmtScopeOverflow        := fun head3 total full => s!"<details><summary>共 {total} 项：{head3} 等</summary>{full}</details>"
  , verifProofsHeading      := "3. 证明索引（Lean 4 定义与定理签名）"
  , fmtVerifProofsIntro     := fun pub tot => s!"第 3.1–3.5 节列出支撑 [theory.zh-CN.md](theory.zh-CN.md)、[runtime.zh-CN.md](runtime.zh-CN.md)、[interface.zh-CN.md](interface.zh-CN.md) 与 [c-api.zh-CN.md](c-api.zh-CN.md) 规范单元与表格的面向规范精选定理（每条 `#proof-<anchor>` 对应 Tier 0–2 中的证明链接）；第 3.6 节给出 `formal/OGMR/` 下全部 `{pub}` 条公开已验证用户定理（含私有辅助定理共 `{tot}` 条）的完整索引。"
  , verifTier0Head          := "3.1 Tier 0 — 连续核心理论（`theory.zh-CN.md`）"
  , verifTier1Head          := "3.2 Tier 1 — 运行时语义（`runtime.zh-CN.md`）"
  , verifTier2Head          := "3.3 Tier 2 — 抽象接口（`interface.zh-CN.md`）"
  , verifExamplesHead       := "3.4 Tier 1 参考场景证明（`runtime.zh-CN.md` 第 5 节）"
  , verifExtraThmsHead      := "3.5 补充引用定理签名"
  , verifExtraThmsIntro     := "第 4 节追溯矩阵引用的补充支撑定理与场景见证定理（未作为第 3.1–3.4 节主声明或核心性质列出）的 Lean 4 定理签名。"
  , verifAllPublicThmsHead  := "3.6 全部公开已验证定理索引"
  , fmtVerifAllPublicThmsSummary := fun nThms nMods => s!"全部 {nThms} 条公开已验证用户定理（分布在 {nMods} 个受审模块，按模块分组）"
  , verifPrimaryDecl        := "**主 Lean 4 声明**"
  , verifBackingHeading     := "4. 表格与 C11 API 证明追溯矩阵"
  , fmtVerifBackingIntro    := fun nFns => s!"列出附证明追溯的结构化表格与全部 {nFns} 个导出 C11 函数的 Lean 4 定理及受审验证依据。"
  , verifBackingT1Head      := "4.1 Tier 1 运行时表格（零 TCB）"
  , verifBackingExHead      := "4.2 参考场景与通用定理对照"
  , verifBackingT2Head      := "4.3 Tier 2 接口表格与投影准则"
  , verifBackingT2Note      := "[interface.zh-CN.md](interface.zh-CN.md#11-接口分层) 第 1.1 节（接口分层）、第 3.1–3.3 节（抽象 API 参考，投影至下方第 4.4 节）与第 5.2 节（标量输入值域，由 `INVALID_ARGUMENT` 及钳制条目支撑）汇总了接口表面；以下列出全部五项附形式化证明追溯的 Tier 2 表格与投影规则。"
  , verifBackingT3Head      := "4.4 Tier 3 C11 钳制表与导出函数追溯"
  , verifBackingT3FuncsHead := "导出 C11 函数"
  -- Table column headers & labels
  , colHandle               := "句柄类型"
  , colCategory             := "所属分组"
  , colRole                 := "职责"
  , colType                 := "类型名"
  , colUnderlying           := "底层 C 类型"
  , colAction               := "操作"
  , colFunction             := "函数"
  , colInCh                 := "`IN`"
  , colOutConcept           := "`OUT(concept)`"
  , colOutNone              := "`OUT(NONE)`"
  , colOutOfScope           := "作用域外"
  , colSource               := "输入来源"
  , colInvalidInput         := "越界 / 非法输入"
  , colCoreAction           := "核心强制动作"
  , colDiagEvent            := "诊断事件"
  , colDiagCode             := "C11 诊断码"
  , colEnumerator           := "枚举成员"
  , colValue                := "值"
  , colSemantics            := "语义"
  , colStruct               := "结构体"
  , colSize64               := "`sizeof`"
  , colAlign64              := "`alignof`"
  , colPadding              := "填充"
  , colPurpose              := "用途"
  , colOffset               := "`offsetof`"
  , colField                := "字段"
  , colCType                := "C11 类型"
  , colBytes                := "字节"
  , colDescription          := "说明"
  , lblPreconditions        := "**前置条件**"
  , lblStatusMatrix         := "**返回状态码**"
  , colStatus               := "状态码"
  , colCondition            := "触发条件"
  , fmtNonStatusReturn      := fun r => s!"**返回值**：`{r}`"
  }

end OGMR.Spec.I18nZh
