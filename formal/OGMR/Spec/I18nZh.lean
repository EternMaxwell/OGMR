import OGMR.Bindings.AbiSpec

/-!
  # OGMR.Spec.I18nZh — Isolated Chinese (`zh-CN`) Translation Registry (100% Coverage Enforced)

  This is the ONLY file in `formal/` containing Chinese prose, keeping all core proof modules,
  `InterfaceSpec.lean`, `AbiSpec.lean`, and `SpecGen.lean` strictly English (zero CJK).
  `ogmr_spec_gen` requires 100% lookup coverage for EVERY `@[ogmr_def]` / `@[ogmr_unit]` /
  `@[ogmr_prop]` / `@[ogmr_example]` Lean declaration, EVERY `InterfaceSpec` & `AbiSpec` entry,
  and EVERY CompCert-style `.tcb` obligation string, failing hard on any missing or orphan key.
-/

namespace OGMR.Spec.I18nZh

open OGMR.AbiSpec
open OGMR.Interface.Spec

/-! ## 1. Chinese Translations for All `@[ogmr_def]`, `@[ogmr_unit]`, `@[ogmr_prop]`, `@[ogmr_example]` Declarations -/

def declZhEntries : List (String × (String × String)) := [
  -- ==========================================================================
  -- TIER 0: spec/theory.zh-CN.md (Pure Continuous Core Theory & Bridge; 0 TCB)
  -- ==========================================================================
  -- §1 Closed Measure Lexicon
  ("OGMR.Lexicon", (
      "测度、概念、参数区间与有向转换边",
      "词典（`Lexicon`）定义封闭的标量**测度（Measure）**集合（每个测度在测度命名空间内命名）、**概念（Concept）**集合（每个概念在独立的概念命名空间内命名，含可选绑定测度及有序闭参数区间 `ParamRange` 列表），以及有向**转换边（Conversion）** `(u → v, rate, loss)`。\n\n当单跳转换将 $\\mu$ 单位测度 $u$ 转换为 $v$ 时：\n- $(1 - \\text{loss}) \\cdot \\mu$ 通过 `convOut(u)` 流出测度 $u$；\n- $\\text{loss} \\cdot \\mu$ 作为开放系统耗散直接计入 `diss(u)`；\n- $\\text{rate} \\cdot \\mu$ 通过 `convIn(v)` 流入测度 $v$。")),
  ("OGMR.validateLexicon_sound", (
      "双命名空间唯一性、参数区间合法性与估值完备性",
      "任何通过 `validateLexicon` 校验的词典均满足：测度名非空且单射、概念名非空且单射、每个概念参数区间满足 `lo ≤ hi`、所有转换边满足合法域，并存在严格正的 Bellman-Ford 李雅普诺夫估值。")),
  ("OGMR.ParamRange.clamp_contains", (
      "参数钳制区间包含性",
      "将任意有理数值 $v$ 钳制到任意合法闭区间 $r = [\\text{lo}, \\text{hi}]$（`r.valid = true`）后，结果必然落入该区间内（`r.contains (r.clamp v)`）。")),
  ("OGMR.ParamRange.clamp_eq_of_contains", (
      "区间内参数恒等性",
      "凡已落于 `ParamRange` $r$ 内的参数值 $v$，经钳制后保持严格恒等（`r.clamp v = v`）。")),
  ("OGMR.ParamRange.clamp_idempotent", (
      "参数钳制幂等性",
      "向任意合法 `ParamRange` 的参数钳制算子严格幂等（`r.clamp (r.clamp v) = r.clamp v`）。")),
  ("OGMR.validConvEdgeParams_iff", (
      "转换边参数域判定等价性",
      "由 Tier 0 校验与 Tier 2 构建器共同复用的可判定标量域谓词 `validConvEdgeParams` 成立，当且仅当转换边满足代数合法域 `ValidEdge`（$\\text{rate} > 0 \\land 0 \\le \\text{loss} < 1$）。")),
  ("OGMR.theorem2_no_arbitrage_iff", (
      "全局无套利与李雅普诺夫转换律",
      "**全局无套利充要定理**：词典转换图存在严格正的单位一致测度估值 $V : M \\to \\mathbb{R}_{>0}$，使得每条有向转换边 $e = (u \\to v)$（满足 $\\text{rate}(e) > 0$ 且 $0 \\le \\text{loss}(e) < 1$）均满足 $V(v) \\cdot \\text{rate}(e) \\le (1 - \\text{loss}(e)) \\cdot V(u)$，**当且仅当**任意有向环 $c$ 均满足：\n\n$$\\prod_{e \\in c} \\frac{\\text{rate}(e)}{1 - \\text{loss}(e)} \\le 1$$\n\n由于每个因子满足 $1 - \\text{loss}(e) \\in (0, 1]$，上述条件必然蕴含 $\\prod_{e \\in c} \\text{rate}(e) \\le \\prod_{e \\in c} (1 - \\text{loss}(e)) \\le 1$，从根本上杜绝任何循环转换凭空增殖测度。核心在词典构建期通过全局 Bellman-Ford 松弛严格判定该条件。")),
  ("OGMR.validateConversions_iff", (
      "Bellman-Ford 可判定性充要等价",
      "可执行 Bellman-Ford 校验 `validateConversions edges = true` 兼具健全性与完备性：它成立当且仅当所有边均满足 `ValidEdge` 且存在严格正的单位一致李雅普诺夫估值 `IsValidValuation`。")),
  ("OGMR.theorem2_multihop_lyapunov_monotone", (
      "多跳转换李雅普诺夫单调性",
      "沿任意合法多跳测度转换路径 $p : s \\leadsto t$，沿途累计耗散的估值总和与终点输出测度估值之和永不超过起点输入估值：\n\n$$\\text{waste}_V(p, \\mu) + V(t) \\cdot \\mu_{\\text{out}} \\le V(s) \\cdot \\mu$$\n\n因此，多跳转换的李雅普诺夫总估值单调不增，允许相等。")),
  ("OGMR.compileApsp_canonical_optimal_and_invariant", (
      "规范四元字典序全源最优转换路由",
      "对任意通过校验的转换图（`validateConversions edges = true`），精确有理数全源最优路径编译器 `compileApsp` 严格保证：\n\n1. **完备性与全局四元最优**：$(u, v)$ 存在路由当且仅当存在有向路径，且所选路由按四元字典序全局最优：（1）最大化累计转换率 $\\prod_e \\text{rate}(e)$，（2）最大化累计保留率 $\\prod_e (1 - \\text{loss}(e))$，（3）最小化跳数 $|w|$，（4）字典序最小的测度 ID 顶点序列；\n2. **完整规范唯一性**：任意两条全局最优路径（即便存在平行边）产生**完全恒等**的 `ConvRoute`（含精确边序列）；\n3. **严格自恒等路由**：任意同测度自路由 $(u, u)$ 恒为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`、`edges = []`）；\n4. **边序置换不变性**：对 `edges` 执行任意排列置换均保持校验结果一致且编译出**完全恒等**的路由表。")),
  ("OGMR.compileApsp_self_identity", (
      "零跳自转换恒等路由",
      "在 `validateConversions edges = true` 下，任意同测度自路由 $(u, u)$ 恒编译为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`、`edges = []`）。")),
  ("OGMR.CompiledLexicon.route_rateProd_pos", (
      "已编译路由累计转换率严格为正",
      "`CompiledLexicon` 中的每一条已编译全源最优转换路由均具有严格为正的累计转换率（`0 < rt.rateProd`）。")),

  -- §2 Continuous Conservative Transport Conduit
  ("OGMR.Theory.IsSkorokhodSolution", (
      "连续时间 Skorokhod 反射传输管",
      "对任意初始缓冲 $Q_0 \\ge 0$、任意单调非负累积流入轨迹 $A_{\\text{in}}(t)$（统一涵盖光滑连续流与瞬时 Dirac 脉冲）以及传输容量 $B \\in [0, +\\infty]$，连续轨迹对 $(Q, \\Phi)$ 构成**连续 Skorokhod 解**，当且仅当满足四条变分公理：\n\n1. **连续精确守恒**：$\\forall t \\ge 0,\\; Q(t) + \\Phi(t) = Q_0 + A_{\\text{in}}(t)$；\n2. **缓冲非负**：$\\forall t \\ge 0,\\; Q(t) \\ge 0$；\n3. **容量可行性**：有限容量 $B = b$ 下 $\\Phi(0) = 0$ 且 $\\Phi$ 为 $b$-Lipschitz 连续（$\\Phi(t) - \\Phi(s) \\le b(t - s)$）；无穷容量 $B = +\\infty$ 下允许瞬时传输；\n4. **功守恒极大性（互补原理）**：对任意可行累积流出 $\\Psi$（满足 `RateBounded Ψ B` 且 $\\Psi(t) \\le Q_0 + A_{\\text{in}}(t)$），恒有 $\\forall t \\ge 0,\\; \\Psi(t) \\le \\Phi(t)$。")),
  ("OGMR.Theory.continuous_skorokhod_unique_and_monotone", (
      "唯一性与容量单调性",
      "在任意线性有序域上，以下唯一性与单调性结论以相应解存在为前提。对任意初始缓冲 $Q_0 \\ge 0$、任意累积流入轨迹 $A_{\\text{in}}$（连续或脉冲）以及任意容量 $B \\in [0, +\\infty]$，连续 Skorokhod 反射解 $(Q, \\Phi)$ 在任意时刻 $t \\ge 0$ 均**严格唯一**。此外，提升容量 $B_1 \\le B_2$ 永不减少累积流出（$\\Phi_1(t) \\le \\Phi_2(t)$）且永不增加内部滞留缓冲（$Q_2(t) \\le Q_1(t)$）。")),
  ("OGMR.Theory.continuous_skorokhod_const_inflow_closed_form", (
      "常定流入闭式轨迹",
      "对任意初始缓冲 $Q_0 \\ge 0$、常定流入速率 $I \\ge 0$ 及有限容量 $b \\ge 0$（同时统一饱和态 $I \\ge b$ 与排空态 $I < b$），闭式连续轨迹：\n\n$$\\Phi^*(t) = \\min(Q_0 + I t,\\; b t), \\qquad Q^*(t) = (Q_0 + I t) - \\Phi^*(t)$$\n\n在全部连续时间 $t \\ge 0$ 上构成**唯一的连续 Skorokhod 解**。")),

  -- §3 Continuous LIF Dynamics
  ("OGMR.ExpSemigroup", (
      "连续指数衰减半群与 LIF 动力学",
      "任意线性有序域 $\\alpha$ 上 $x \\ge 0$ 的连续指数衰减半群 $\\text{decay}(x) = e^{-x}$，以零外部依赖的方式精确刻画连续指数衰减的分析性质：\n\n- **乘法半群律**：$\\text{decay}(0) = 1$ 且 $\\text{decay}(x + y) = \\text{decay}(x)\\,\\text{decay}(y)$；\n- **正性与压缩性**：$0 < \\text{decay}(x) \\le 1$；\n- **三阶泰勒包络**：对全部 $x \\ge 0$ 满足 $0 \\le 1 - \\text{decay}(x)\\,P_3(x) \\le \\frac{x^4}{24}$，其中 $P_3(x) = 1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}$。")),
  ("OGMR.Theory.continuous_lif_properties", (
      "连续 LIF 守恒律、半群复合与稳态上限",
      "对任意连续时间 $t, t_1, t_2 \\ge 0$、漏率 $\\gamma > 0$、初始累积量 $A_0 \\ge 0$ 及常定流入 $I \\ge 0$，连续漏积分发放（LIF）演化与累积漏出满足：\n\n1. **连续精确守恒**：$A_{\\text{LIF}}(t) + L_{\\text{LIF}}(t) = A_0 + I t$；\n2. **连续时间半群律**：先演化 $[0, t_1]$ 再演化 $[t_1, t_1 + t_2]$ 所得状态与累积漏出与整段 $[0, t_1 + t_2]$ 完全恒等；\n3. **稳态防刷上限**：若 $A_0 \\le I / \\gamma$，则对**一切**连续时刻 $t \\ge 0$ 恒有 $A_{\\text{LIF}}(t) \\le I / \\gamma$（故单源 $I / \\gamma < \\Theta$ 永不可能跨阈）。")),
  ("OGMR.Theory.continuous_lif_threshold_split", (
      "首次跨阈唯一性、下界与精确切分守恒",
      "当连续 LIF 累积在首次跨阈时刻 $\\tau_0 \\ge 0$（$\\gamma > 0, I \\ge 0, A_0 \\ge 0$）达到阈值 $\\Theta$ 时：\n\n1. **首次跨阈切分精确守恒**：在 $\\tau_0$ 处切分连续演化并发射量子 $\\Theta$，两段连续区间 $[0, \\tau_0]$ 与 $[\\tau_0, \\tau_0 + \\delta]$ 严格守恒：\n   $$L_{\\text{LIF}}(\\tau_0) + \\Theta + L_{\\text{LIF}}^{\\text{post}}(\\delta) + A_{\\text{LIF}}^{\\text{post}}(\\delta) = A_0 + I(\\tau_0 + \\delta)$$\n2. **漏出非负与解析下界**：累积漏出满足 $L_{\\text{LIF}}(\\tau_0) \\ge 0$，故对任意 $I > 0$ 跨阈时刻满足 $\\frac{\\Theta - A_0}{I} \\le \\tau_0$；\n3. **首次跨阈严格唯一性**：只要 $A_0 < I / \\gamma$，$A_{\\text{LIF}}(t)$ 在 $t \\ge 0$ 上严格递增，故任意满足 $A_{\\text{LIF}}(\\tau_1) = \\Theta = A_{\\text{LIF}}(\\tau_2)$ 的 $\\tau_1, \\tau_2 \\ge 0$ 必有 $\\tau_1 = \\tau_2$。")),

  -- §4 Open-System 3-Exit Boundary Operator & Global Thermodynamic Law
  ("OGMR.channelStep", (
      "统一三出口边界算子与密封缓冲律",
      "在任意开放系统边界交互处，给定缓冲测度 $Q \\ge 0$、生效时长 $\\Delta\\tau \\ge 0$、静态预分流比例 $W_{\\text{flow}} \\in [0, 1]$、世界消耗 $c \\in [0, (1 - W_{\\text{flow}})\\Delta q]$、归一化接触耦合比例 $g_k \\ge 0$（$\\sum_k g_k \\le 1$）、有效容量 $B \\in [0, +\\infty]$ 与关闭相位 $\\text{closing} \\in \\{\\text{false}, \\text{true}\\}$，统一三出口边界算子定义为：\n\n$$\\Delta q = \\begin{cases} \\min(Q, B \\cdot \\Delta\\tau) & B < +\\infty \\\\ Q & B = +\\infty \\end{cases}, \\qquad q_{\\text{after}} = Q - \\Delta q$$\n$$\\mu_{\\text{flow}} = W_{\\text{flow}} \\cdot \\Delta q, \\qquad \\text{budget} = (1 - W_{\\text{flow}}) \\cdot \\Delta q, \\qquad r_{\\text{slice}} = \\text{budget} - c$$\n$$P = \\begin{cases} r_{\\text{slice}} & \\text{当 } \\neg\\text{closing}\\; (q_{\\text{after}} \\text{ 严格密封}) \\\\ r_{\\text{slice}} + q_{\\text{after}} & \\text{当 } \\text{closing}\\; (q_{\\text{next}} = 0) \\end{cases}$$\n$$\\mu_{\\text{match}, k} = g_k \\cdot P, \\qquad \\mu_{\\text{rest}} = \\left(1 - \\sum_k g_k\\right) \\cdot P, \\qquad q_{\\text{next}} = \\begin{cases} q_{\\text{after}} & \\text{当 } \\neg\\text{closing} \\\\ 0 & \\text{当 } \\text{closing} \\end{cases}$$")),
  ("OGMR.theorem1_conservation", (
      "边界算子精确守恒恒等式",
      "无论处于开放相位还是关闭相位，统一三出口边界算子均严格满足测度守恒：\n\n$$\\mu_{\\text{flow}} + c + \\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} + q_{\\text{next}} = Q$$\n\n`MATCH` 或 `REST` 出口上任意未分配的次马尔可夫余量（$1 - W_{\\text{match}}$ 或 $1 - W_{\\text{rest}}$）直接进入开放系统耗散补集，绝不产生双重花费。")),
  ("OGMR.theorem1_capacity_continuity_and_lipschitz", (
      "有限容量到无穷容量的连续极限与 Lipschitz 稳定性",
      "有限容量与无穷容量构成单一连续代数族，不存在语义割裂：\n\n1. 只要 $b \\cdot \\Delta\\tau \\ge Q$，有限容量 $b$ 下的边界划分与 $B = +\\infty$ **完全恒等**；\n2. 对全部有限容量 $b_1 \\le b_2$ 与 $\\Delta\\tau \\ge 0$，切片量 $\\Delta q(b)$ 随 $b$ 单调非降且满足 Lipschitz 连续性：$0 \\le \\Delta q(b_2) - \\Delta q(b_1) \\le (b_2 - b_1) \\cdot \\Delta\\tau$。")),
  ("OGMR.channelStep_zero_bandwidth_open", (
      "零带宽开放态密封保持",
      "零带宽（$B = 0$）且处于开放相位（`closing = false`）时，切片量、流出口与预算均严格为零（$\\Delta q = \\mu_{\\text{flow}} = \\text{budget} = 0$），全部缓冲测度原封不动保持密封（$q_{\\text{next}} = Q$）。")),
  ("OGMR.channelStep_zero_bandwidth_close", (
      "零带宽关闭态完整解封",
      "零带宽（$B = 0$）且进入关闭相位（`closing = true`）时，$\\Delta q = \\mu_{\\text{flow}} = \\text{budget} = 0$，全部密封缓冲 $Q$ 完整解封进入 $\\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} = Q$，且 $q_{\\text{next}} = 0$。")),
  ("OGMR.theorem1_adversarial_safety", (
      "对抗性边界输入消毒防火墙",
      "即便外部世界在开放相位（`closing = false`）或关闭相位（`closing = true`）下返回任意越界有限或无穷带宽、负值或超额消耗，或累计接触增益之和超过 $1$，无条件边界消毒仍绝对保证：\n\n1. 全部输出分量严格非负；\n2. 精确边界守恒恒成立（$\\mu_{\\text{flow}} + c' + \\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} + q_{\\text{next}} = Q$）；\n3. 开放相位严格密封缓冲（$q_{\\text{next}} = q_{\\text{after}}$）且有限容量总流出 $\\le \\max(0, b)\\cdot\\max(0, \\Delta\\tau)$；关闭相位完全刷空缓冲（$q_{\\text{next}} = 0$）。")),
  ("OGMR.channelStep_scale_homogeneous", (
      "单位缩放下的正一次齐次性",
      "边界算子对任意正单位缩放 $m \\mapsto \\lambda m$（$\\lambda > 0$）满足严格的正一次齐次性：将 $(Q, c, B)$ 同乘 $\\lambda$，全部测度输出分量均严格按 $\\lambda$ 线性缩放。")),
  ("OGMR.Theory.continuous_global_lyapunov_bound", (
      "连续开放系统全局热力学定律",
      "将逐测度的连续开放系统守恒方程（$\\Phi_{\\text{in}, m}(t) + \\Phi_{\\text{convIn}, m}(t) = \\Phi_{\\text{abs}, m}(t) + H_m(t) + \\Phi_{\\text{diss}, m}(t) + \\Phi_{\\text{convOut}, m}(t)$）与任意合法无套利词典估值 $V : M \\to \\alpha_{>0}$ 结合，即得任意连续时刻 $t \\ge 0$ 的全局李雅普诺夫不等式：\n\n$$\\sum_{m \\in M} V(m)\\,\\Big(\\Phi_{\\text{abs}, m}(t) + H_m(t) + \\Phi_{\\text{diss}, m}(t)\\Big) \\;\\le\\; \\sum_{m \\in M} V(m)\\,\\Phi_{\\text{in}, m}(t)$$\n\n任何网络拓扑、测度转换环或世界边界交互在任意连续时刻均不可能凭空创造净估值测度。")),

  -- §5 Continuous-to-Discrete Exactness & Convergence Bridge
  ("OGMR.Theory.bridge_skorokhod_refill_then_slice_exact", (
      "Skorokhod 精确采样与变速率流入收敛界",
      "对任意初始缓冲 $Q_0 \\ge 0$、常定流入速率 $I \\ge 0$、有限容量 $b \\ge 0$ 与时间步长 $\\Delta\\tau_1, \\Delta\\tau_2 \\ge 0$：\n\n1. 单步离散**先注水后切片（Refill-Then-Slice）**（$\\Delta q = \\min(Q_0 + I\\Delta\\tau, b\\Delta\\tau)$）与**唯一连续 Skorokhod 解** $(\\Phi^*(\\Delta\\tau), Q^*(\\Delta\\tau))$ **完全恒等（零离散误差）**；\n2. 任意时间细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 所得累计流出（$\\Delta q_1 + \\Delta q_2 = \\Delta q_T$）与最终缓冲（$q_2 = q_T$）与整步执行严格相等。")),
  ("OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound", (
      "变速率流入单步离散夹逼界",
      "当连续流入轨迹 $A_{\\text{in}}(t)$ 在 $[0, \\Delta\\tau]$ 上满足速率包络 $I_{\\min} \\cdot t \\le A_{\\text{in}}(t) \\le I_{\\max} \\cdot t$（$0 \\le I_{\\min} \\le I_{\\max}$）时，真实连续 Skorokhod 流出 $\\Phi(\\Delta\\tau)$ 与单步离散先注水后切片近似 $\\Phi_{\\text{disc}}(\\Delta\\tau)$ 满足精确单步夹逼界：\n\n$$0 \\;\\le\\; \\Phi_{\\text{disc}}(\\Delta\\tau) - \\Phi(\\Delta\\tau) \\;\\le\\; (I_{\\max} - I_{\\min}) \\cdot \\Delta\\tau$$")),
  ("OGMR.Theory.bridge_lif_exact_semigroup", (
      "离散 LIF 采样与 Padé [0/3] 局部单步四阶误差",
      "以精确指数衰减因子 $\\alpha(\\Delta\\tau) = \\text{decay}(\\gamma\\Delta\\tau)$ 驱动离散 LIF 更新（`lifNext`、`lifLeak`）时，离散轨迹在任意步长细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 下与连续 LIF 解完全恒等。")),
  ("OGMR.Theory.bridge_pade03_local_error_and_damping", (
      "Padé [0/3] 局部四阶误差、LIF 状态误差界与正实轴阻尼",
      "对任意线性有序域及 `ExpSemigroup α` 上的全部无量纲刚度 $x = \\gamma\\Delta\\tau \\ge 0$，精确有理数 Padé `[0/3]` 衰减核 $\\alpha_{\\text{Padé}}(x) = \\frac{1}{1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}}$ 严格满足：\n\n1. **局部单步四阶衰减误差界**：$0 \\le \\alpha_{\\text{Padé}}(x) - \\text{decay}(x) \\le \\frac{x^4}{24}$；\n2. **完整 LIF 状态局部单步四阶误差界**：对任意 $|A_0 - I/\\gamma| \\le d$（$d \\ge 0$），$|\\text{lifNext}(\\gamma, I, A_0, \\alpha_{\\text{Padé}}(\\gamma\\Delta\\tau)) - A_{\\text{LIF}}(\\Delta\\tau)| \\le \\frac{(\\gamma\\Delta\\tau)^4}{24}\\,d$；\n3. **正实轴上单调衰减且趋于零**（对一切 $x > 0$）：$0 < \\alpha_{\\text{Padé}}(x) < \\frac{1}{1 + x} < 1$ 且 $\\beta_{\\text{Padé}}(x) = \\frac{1 - \\alpha_{\\text{Padé}}(x)}{x} \\in (0, 1]$。")),
  ("OGMR.Theory.bridge_collision_close_discretization_bound", (
      "飞行途中碰撞关闭步的 $O(\\Delta\\tau)$ 离散收敛界",
      "当有限容量边界在飞行途中因外部碰撞事件关闭（`closing = true`，$g = 1$）时，释放至碰撞分配池 $P = r_{\\text{slice}} + q_{\\text{after}}$ 超出离散切片余量 $q_{\\text{after}}$ 的附加量严格满足：\n\n$$0 \\;\\le\\; P - q_{\\text{after}} \\;\\le\\; (1 - W_{\\text{flow}}) \\cdot b \\cdot \\Delta\\tau$$\n\n将关闭步内切片周期带来的额外释放量严格限制在 $O(\\Delta\\tau)$ 范围内。")),

  -- ==========================================================================
  -- TIER 1: spec/runtime.zh-CN.md (Operational Runtime & World-Adapter Guide; 0 TCB)
  -- ==========================================================================
  -- §2 Core IR Lowering & Structural Compilation
  ("OGMR.FlowGraph", (
      "表面流图 $G = (V, E)$ 与静态校验",
      "表面流图采用无显式端口、无虚拟 `WORLD` 哨兵边、无边界容量字段的纯有向多重图 $G = (V, E)$：\n\n- 每个节点携带 `(measure, threshold Θ, leak γ, conceptId?, params[])`；\n- 每条内部传输边 `(fromNode, toNode, exit?, weight, B)` 严格连接 $V$ 内两个内部节点；\n- **出口约束**：无概念内部节点的出边标记 `exit = none`；绑定概念的外部动作节点将出边划分为三个互斥出口：`flow`（静态预分流）、`match_`（接触耦合）与 `rest`（余量补集）。")),
  ("OGMR.validatePattern_rejects_nonpos_bandwidth", (
      "拒绝非正内部带宽",
      "任何包含非正有限内部带宽边（$b \\le 0$）的表面流图均会被 `validatePattern` 与 `validateGraph` 普遍拒绝，从编译期根除内部僵尸死锁。")),
  ("OGMR.validatePattern_node_contracts_sound", (
      "严格参数个数与绑定概念测度一致性",
      "凡通过 `validatePattern` 的表面流图，每个节点均满足 $\\Theta \\ge 0$、$\\gamma \\ge 0$、无概念节点参数为空、带概念节点参数个数与词典声明严格一致，且绑定测度的概念与其节点测度精确吻合。")),
  ("OGMR.validateGraph_zeroLatencyCycles_contractive", (
      "零延迟子图严格压缩保证",
      "考虑由所有离开内部节点（或动作节点 `FLOW` 出口）且满足 $B = +\\infty, w > 0$ 的边构成的零延迟子图 $G_0$：\n\n1. **逐环严格压缩**：只要 `validateGraph clex g = true`，$G_0$ 中每一条非空有向闭合路径均满足 `zeroWalkGain c < 1`，编译期彻底拒绝无损无穷带宽死循环；\n2. **无环完备性与路径长度上界**：只要 $G_0$ 为有向无环图，规则 4 无条件放行且所有有向路径长度严格 $< |V|$。")),
  ("OGMR.CoreNode", (
      "三变体 Core IR 与确定性降阶",
      "编译阶段将每张通过静态校验的表面 `FlowGraph` 确定性降阶为仅含三种正交变体的核心中间表示 `CoreGraph`，在执行前彻底消除表面语法糖：\n\n1. **`.router (measure)`**：无状态零阈值内部路由器（$\\Theta = 0$，无概念）；\n2. **`.lif (measure, threshold, leak)`**：有状态漏积分发放（LIF）标量累积器（$\\Theta > 0, \\gamma \\ge 0$）；\n3. **`.worldOut (measure, conceptId, params, topoB)`**：零阈值世界动作输出节点，携带已钳制参数与核心推导的拓扑瓶颈带宽。\n\n任何同时配置阈值累积（$\\Theta > 0$）与世界概念（`conceptId = some c`）的表面节点，均被降阶为两个相连的 Core IR 节点：`.lif →(weight = 1, B = +∞) .worldOut`。\n\n起点、终点和出口均相同的 `B = +∞` 并行边在首条边的位置合并权重，并保留其 ID。有限带宽管道各自保留独立的 ID 和缓冲区。")),
  ("OGMR.lowerGraph_wellTyped", (
      "良类型降阶、唯一边 ID 与次马尔可夫权重",
      "静态图校验保证降阶得到的 `CoreGraph` 具备完整结构与类型健全性：所有内部边均具严格正带宽 $B \\in (0, +\\infty]$、非负权重、唯一 `edgeId` 及全源可达转换路由；各节点（按出口）出边权重和 $\\le 1$；所有动作节点参数个数严格匹配且钳制在 `[lo, hi]` 区间内；至少包含一个自动 `IN` 入口。")),
  ("OGMR.lowerGraph_zero_threshold_is_router", (
      "零阈值节点确定性降阶为无状态路由器",
      "任何满足 $\\Theta = 0$ 的无概念节点（无论 $\\gamma = 0$ 还是 $\\gamma > 0$）均确定性降阶为 `.router (g.nodes v).measure`。")),
  ("OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant", (
      "图同构等变的自动 `IN` 入口开启序",
      "每个无概念且总内部入度为 $0$ 的节点自动成为 `IN` 入口并按拓扑签名规范排序。对任意自动 `IN` 签名互异的图同构 $\\pi : G_1 \\cong G_2$，`canonicalAutoInNodes` 严格 $\\pi$-等变，降阶入口测度序列及首拍 Stage 0 实际开启的 `inChannels` 测度序列完全恒等。")),
  ("OGMR.lowerGraph_parallel_inf_merge", (
      "无穷带宽边并行细分下的精确降阶等价性",
      "将一条无穷带宽边替换为任意非空、相邻且权重之和相同的并行边序列，内部边列表和下一个可用 ID 均完全不变。若表面图的自动 `IN` 入口顺序不变，整个 Core IR 也完全相同。此时任意适配器观察到的执行过程和回调轨迹均相同，包括传给 `mergeLoci` 的加权列表。")),
  ("OGMR.topoInBandwidth", (
      "传递式单位一致拓扑瓶颈带宽",
      "核心跨无状态路由器推导只读、传递式且单位一致的拓扑瓶颈带宽 `topologyBandwidth` 并在 `openChannel` 中提示给适配器（适配器拥有返回任意 $B_{\\text{eff}} \\in [0, +\\infty]$ 的最终裁量权）：\n\n- **自动 `IN` 入口**：$\\in [0, +\\infty]$，跨无状态路由器与 APSP 转换率 $R^*$ 求取精确最大不动点活跃出边 $B_e / w_e$ 之最小值；\n- **外部动作 `OUT` 节点**：$\\in [0, +\\infty]$，取传递供给上限（每条活跃入边先取 $\\min(B_e,w_e S(u))$，再经 $R^*$ 换算求和，其中 $S(u)$ 为上游节点的供给上限）与传递 `FLOW` 排泄上限之最小值（死态无源纯路由器环精确保持不动点 $0$）。")),
  ("OGMR.lowerGraph_topoBandwidth_and_clamped_params", (
      "推导拓扑带宽非负/正性与参数钳制保证",
      "任意通过静态校验的 `FlowGraph` 降阶后，全部自动 `IN` 入口的 `topologyBandwidth` 均严格为正（$> 0$ 或 $+\\infty$），全部 `.worldOut` 节点的 `topologyBandwidth` 均非负（$\\ge 0$ 或 $+\\infty$），且全部 `.worldOut` 参数满足精确个数并落于对应概念的 `ParamRange` 内。")),
  ("OGMR.MetaTheorems.stateless_router_splice_topoB_invariant", (
      "精确不动点健全性与无状态路由器串联不变性",
      "在任意边权重 $\\le 1$ 且内部带宽为正的图上，`coreDrainCapExact` 无条件收敛至精确最大不动点且严格为正；`coreSupplyCapExact` 在活跃路由器满足供给不动点方程时于全部槽位成立，且在满足 `activeRoutersAcyclic` 与快速路径收敛前提时达到精确最大不动点；在任意图上串联单入单出无状态路由器满足零步偏精确不动点局部容量恒等式，降阶 `Node(Θ > 0, γ, c)` 生成精确单边桥接，且无环、有限/无穷带宽有环收缩自环及死态无源环图族均严格验证。")),
  ("OGMR.MetaTheorems.parallel_edge_superposition_equiv", (
      "平行边线性叠加等价性",
      "在任意出边列表 `pre ++ [e1, e2] ++ suf` 中将两条非负平行边合并为权重 $w_1 + w_2$ 的单边，无论处于次马尔可夫区还是归一化区，总分配量、余量、`FLOW` 总量及全部兄弟边份额均保持恒等，合并边份额精确等于 `d1 + d2`。")),

  -- §3 Operational Channel Roles & World-Adapter Collaboration
  ("OGMR.ChannelHandle", (
      "一等内存池归属信道身份与连续流持久化",
      "边界信道的一等不透明身份分配于所属 `Run` 内存池中（`(contextId, runId, slotId)`，`none` 表示空）。连续输出信道额外携带稳定代数流标识 `StreamKey` `(targetNode, parentChannelId, matchSlot)`，使同一连续流在跨拍传输中持续复用既有活跃信道。")),
  ("OGMR.channelHandle_disjoint_across_runs", (
      "跨 Run 信道句柄严格不相交",
      "归属不同并发 Run（`c1.getRun ≠ c2.getRun`）的信道句柄即便局部槽位号 `slotId` 相同也绝不碰撞。")),
  ("OGMR.engine_streamKey_reuse_and_matchSlot_isolation", (
      "连续流 `StreamKey` 复用与 `matchSlot` 槽位隔离",
      "命中开放输出信道 `(nodeId, measureId, streamKey)` 的连续令牌零 `openChannel` 回调直接续充原信道并置位 `fedThisTick = true`；已关闭或键不匹配的信道绝不会被劫持；不同命中索引 $i \\ne j$ 产生严格互异的 `StreamKey.matchSlot` 与 `UnhandledKey.matchSpill`。")),
  ("OGMR.Adapter", (
      "概念世界—适配器边界与图正交性",
      "概念适配器将纯粹的 OGMR 内核耦合至任意目标世界 $W$ 与上下文空间 `Locus`（$x$）。一切世界交互严格由 `(direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)` 决定，完全独立于图拓扑、模式实例 ID 或节点 ID：\n\n- **不可逆转移**：永久性世界效应在 `stepChannel` 中按吸收测度成比例生效；\n- **成对可逆调制**：持续性状态效应在 `openChannel` / `stepChannel` 中施加并在 `closeChannel`（`DEPLETED`、`BY_WORLD` 或 `CANCELLED`）中撤销；\n- **不可拒绝终端耗散**：`conceptId = none`（`OUT(NONE)`）代表返还环境的未处理测度。")),
  ("OGMR.theorem_coupled_continuous_system_invariance", (
      "耦合连续世界半群不变性",
      "任意满足二元半群流的世界状态空间 $W$ 与带有稳态消耗比例 $c_{\\text{ratio}} \\in [0, 1]$ 及任意归一化命中增益的开放密封缓冲信道耦合时，任意步长切分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 产生完全一致的最终世界状态、最终缓冲及累计 `FLOW`/`consumed`/`MATCH`/`REST`，并严格遵守逐子步带宽上限与精确守恒。")),
  ("OGMR.MetaTheorems.contract_joint_satisfiability_witnesses", (
      "核心与世界契约联合可满足性见证",
      "构造性见证证明全部静态词典与图校验规则、动态运行不变式（`RunInv`、`ChannelIdInv`）以及世界—适配器契约（`SymmetricMergeLoci`、`ScaleInvariantMergeLoci`、`DimensionallySoundUnbound`）同时可满足，排除条件空真或相互矛盾。")),
  ("OGMR.SymmetricMergeLoci", (
      "凸上下文空间（Locus）与 $N$ 元重心合并律",
      "多条测度流汇聚至共享标量池时，核心携原始正权重列表 $\\{(x_i, w_i)\\}_{i=1}^N$ 调用 `mergeLoci`。良态适配器满足置换对称性（`SymmetricMergeLoci`）与正一次齐次性（`ScaleInvariantMergeLoci`）；未提供自定义回调时核心使用默认最大权重选择器 `maxWeightLocus`。")),
  ("OGMR.maxWeightLocus_mem_and_max", (
      "默认最大权重位置极大性",
      "对任意非空加权位置列表，`maxWeightLocus` 所选元素必属于输入列表且其权重达到全表最大值。")),
  ("OGMR.maxWeightLocus_first_tie_break", (
      "确定性首现打破平局律",
      "当首项 `(loc0, w0)` 权重达到全表最大（$\\forall p \\in ps,\\; p.2 \\le w_0$）时，`maxWeightLocus` 确定性地优先选择首次出现的 `loc0`。")),
  ("OGMR.engine_resolvePoolLocus_exact_trace", (
      "$N$ 元 `mergeLoci` 精确调用次数（0 次 vs 1 次）",
      "`addToIntBuf` 接受未使用的适配器参数，只暂存原始加权位置，不调用回调。内部管道零排放时不合并。仅在正排放（`dq > 0`）时，`stepOneIntBufList` 与 `resolvePoolLocus` 遵循相同规则。正权重条目为 0 或 1 时不调用回调，至少 2 项时携带完整正权重列表调用恰好 1 次 `mergeLoci`。")),
  ("OGMR.DimensionallySoundUnbound", (
      "未绑定测度概念的量纲一致性",
      "未绑定特定测度的概念（`measure = none`）在任意正单位缩放 $m \\mapsto \\lambda m$（$\\lambda > 0$）下须满足正一次齐次性：`openChannel` 返回的有限带宽与 `stepChannel` 返回的消耗量随 $\\lambda$ 线性缩放，而 `matchList` 增益与关闭决策保持不变。")),
  ("OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant", (
      "缩放不变合并与未绑定概念的构造性见证",
      "构造性见证表明采用默认 `maxWeightLocus` 的 `dimensionlessUnboundAdapter` 对任意未绑定概念签名与有理直通比例 $k$ 同时满足 `ScaleInvariantMergeLoci` 与 `DimensionallySoundUnbound`。")),
  ("OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant", (
      "全引擎正一次齐次性与尺度不变微尘终止",
      "对任意正有理单位缩放因子 $\\lambda > 0$，无量纲 `quantumEpsilon` 微尘阈值判定严格不变，核心分配与边界算子线性缩放，任意 `ScaleInvariantMergeLoci` 适配器可构成规范缩放桥 `AdapterScalePair`，且全引擎 `cancelRunCore`、`stepRunCore` 与多拍 `runStepsCore` 在 `FIXED` 与 `EXACT_SUBSTEP` 两种模式下均产出完全恒等的最终世界与精确 $\\lambda$-缩放的运行态。")),

  -- §4 Deterministic Four-Stage Tick Pipeline & Lifecycle
  ("OGMR.MeasureLedger", (
      "开放系统守恒账本与归纳运行不变式",
      "运行时为词典中每种测度 $m$ 维护五个累计非负列（`inflow`、`convIn`、`convOut`、`absorbed`、`unhandled`）。瞬时持仓 `held` 绝不重复存储，而是直接由节点累积器、内部管道缓冲、开放输出缓冲与在途令牌实时求和导出：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{held}(m) + \\text{unhandled}(m) + \\text{convOut}(m)$$")),
  ("OGMR.engine_stepRun_preserves_inv", (
      "跨拍归纳保持 `RunInv` 不变式",
      "每一次 `stepRun` 步进均归纳保持统一强不变式 `RunInv`：针对实时导出物理 `held` 的逐测度账本精确守恒、全量非负性（含 `UnhandledNonneg`）、`ClosedOutZeroQ` 与 1-based 单调无碰撞 `ChannelIdInv`。")),
  ("OGMR.engine_runStepsCore_global_lyapunov_bound", (
      "端到端全局热力学李雅普诺夫界",
      "对任意已编译词典、Core IR 图、世界 $W$、任意（含对抗性）适配器、配置与有限多拍调度，词典的严格正 Bellman-Ford 估值 $V$ 针对实时物理 `held` 强制满足全局热力学李雅普诺夫界 $\\sum_m V(m)(\\text{absorbed}(m) + \\text{held}(m) + \\text{unhandled}(m)) \\le \\sum_m V(m)\\,\\text{inflow}(m)$。")),
  ("OGMR.ledger_primitives_monotone", (
      "累计账本计数器单调非降律",
      "全部四类原子账本变更原语（`ledgerInflow`、`ledgerUnhandled`、`ledgerWorldSettle`、`ledgerConvertHop`）在非负增量下均严格保持五项累计计数器单调非降。")),
  ("OGMR.engine_createRunCore_zero_callbacks", (
      "零回调 Run 创建与初始状态",
      "`createRunCore` 绝不触发任何适配器回调（`world = w0`），将状态初始化为 `.active`、`inEntriesOpened = false`、`nextChannelId = 1`，记录 `runId` 与 `sourceTag`，并将全部测度账本清零。")),
  ("OGMR.engine_autoIn_reopen_zero_callbacks", (
      "首拍自动 `IN` 开启幂等性（零重复开启）",
      "首拍自动 `IN` 入口开启完毕（`inEntriesOpened = true`）后，后续所有拍次调用 `vrEnsureInEntriesOpened` 均为严格空操作，产生零次适配器回调。")),
  ("OGMR.engine_openAutoInStep_exact_trace", (
      "自动 `IN` 规范开启回调轨迹与零带宽即时关闭",
      "`openAutoInStep` 对每条自动入口精确发出 1 次规范 `openChannel`，当且仅当返回负有限带宽时发出 `BANDWIDTH_CLAMPED`，当且仅当请求关闭或有效带宽钳制为 $0$ 时立即发出 `closeChannel(BY_WORLD)`，且产生零次 `stepChannel` 回调。")),
  ("OGMR.MetaTheorems.stage2_causal_rank_strict_order", (
      "因果波推进序、内部队列与步内子步精度",
      "在 Stage 2 中，就绪内部缓冲（`IntBuf`）与开放输出信道（`OutCh`）严格按凝聚 DAG 因果秩推进：\n\n1. **跨强连通分量严格增序**：跨任意正权重跨 SCC 边 $(u \\to v)$，因果秩满足 $2\\,r(u) < 2\\,r(u) + 1 < 2\\,r(v)$；\n2. **全局最小键可执行调度**：`pickNextStage2Item` 每次选出的候选必属于 `stage2Candidates` 且无任何更小 `(rank, priority)` 键的就绪项。")),
  ("OGMR.MetaTheorems.two_stage_skorokhod_semigroup", (
      "多级串联管道半群不变性",
      "两条有限带宽 Skorokhod 管道 $Q_1(b_1) \\to Q_2(b_2)$ 在常定流入下级联时，对任意时间细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 产出完全恒等的累计下游输出与两级最终缓冲状态。")),
  ("OGMR.engine_stepOneIntBuf_exact_law", (
      "Stage 2 内部队列精确切片律",
      "Stage 2 按到达边界和连续流终点分段积分。积压在区间内排空时分成两段输出，等速相邻段可合并。非零输出只归并一次位置池，扣除实际输出总量，然后清空本拍到达列表和时间窗。下一拍仅向非空积压队列授予整拍时间窗。")),
  ("OGMR.bisectLifCrossing_bounds_and_zero_leak_exact", (
      "步内 LIF 跨阈精度与 32 步端点夹逼",
      "`bisectLifCrossing` 在全部输入下满足 $0 \\le \\tau_0 \\le \\max(0, \\Delta\\tau)$；当 $\\gamma \\le 0$、$\\Delta\\tau > 0$、$\\text{amt} > 0$ 且 $a_0 \\le \\theta \\le a_0 + \\text{amt}$ 时，精确解析求解线性跨阈方程；对 $\\gamma > 0$ 且满足区间跨阈条件时在所配置 `DecayModel` 上产出宽度精确为 $\\Delta\\tau / 2^{32}$ 的合法求值器端点夹逼区间。")),
  ("OGMR.engine_splitHeadToken_exact", (
      "精确子步队头令牌切分律",
      "以任意 $0 \\le \\text{amt}_1 \\le t.\\text{amount}$ 切分队头令牌时，首段精确携带 `amount = amt1` 与 `remDt = tau0`，连续首段的 `spanDt = tau0`，连续尾段仅保留尚未消耗的活动时长，脉冲时长为零。全量消耗时不产生零额尾令牌，否则精确保持 `t1.amount + t2.amount = t.amount` 与 `t2.remDt = remDt2`。")),
  ("OGMR.engine_coalesceHeadTokens_exact", (
      "平行边同节点令牌精确合并律",
      "合并兼容的平行边队头令牌时，严格保留目标节点、测度与连续性标志，将全部匹配令牌数额精确求和，并取队头与全部匹配令牌的 `remDt` 与 `spanDt` 各自的最大值。连续 LIF 输入仅在起止时刻均相同，且访问记录同为空或同为非空时合并。")),
  ("OGMR.engine_worldOut_coalesce_dust", (
      "世界输出令牌合并时的循环判定与参考尺度",
      "在 `.worldOut` 节点，只有对 `zeroHops ≥ nCV` 的判定结果相同的令牌才能合并。满足 `zeroHops < nCV` 的队头令牌在合并后仍不受循环微量截断规则的影响。合并后的 `refScale` 取队头与所有匹配令牌的参考尺度最大值。因此，将一份流量拆分到携带相同参考尺度的多条平行边上，参考尺度保持不变。")),
  ("OGMR.engine_out_early_depletion_exact_time", (
      "提前排空精确耗时（$Q / B$）、回调轨迹与剩余关闭时间窗",
      "在执行层 `vrSettleOutChAt` 上直接证明：当离散脉冲的有限带宽 `OUT(concept)` 信道（$b > 0$）于拍内提前排空（$0 < Q < b \\cdot \\Delta\\tau$）且 `streamKey = none` 时，（1）精确活动耗时 $\\Delta\\tau_{\\text{actual}} = Q / b \\in (0, \\Delta\\tau)$ 严格排空信道（$\\Delta q = Q$、$q_{\\text{after}} = 0$），并产生严格为正的关闭剩余时间窗 $\\Delta\\tau_{\\text{close}} = \\Delta\\tau - Q / b > 0$；（2）可观测回调轨迹包含以精确 `dTau = Q / b` 与 `budget = (1 - W_flow) * Q` 调用的 `stepChannel` 以及对应的 `closeChannel`（`BY_WORLD` 或 `DEPLETED`）；（3）`outChannels` 中的该信道精确更新为 `q = 0, locus = finalLoc, closed = true, steppedThisTick = true, woken = false`；（4）`res.run.pendingTokens` 按精确位置分解为 `restToks ++ matchToks ++ flowToks ++ vr.run.pendingTokens`，其中每条 `FLOW` 令牌指向 `.flow` 出口并携带 `remDt = dt`、`spanDt = dtActual` 与 `ch.flowStreamKey`，每条 `MATCH` 令牌指向 `.match_` 出口并携带 `remDt = dtClose` 与 `StreamKey.matchSlot ch.channelId ch.flowStreamKey k`，每条 `REST` 令牌指向 `.rest` 出口并携带 `remDt = dtClose` 与 `ch.flowStreamKey`。")),
  ("OGMR.engine_out_stream_carry_early_depletion", (
      "连续 OUT 流的跨拍余额提前排空",
      "若连续流没有新到达量且 $0 < Q < b \\cdot dt$，有限带宽中继在单一区间 $[0, Q/b]$ 内排空全部余额，归一化排放量为一。活动时长和服务时长均为 $Q/b$，排放结束时剩余时间为 $dt - Q/b$。流完全排空时，FLOW、MATCH 和 REST 采用相同的排放区间。")),
  ("OGMR.engine_zero_step_no_internal_transfer", (
      "激活截断后的零时长续步",
      "对任意活跃 Run（包括上一拍达到激活上限的 Run），零时长续步的完整 Stage 2 因果波不会步进任何内部管道，每条有限带宽管道的切片容量均为零。瞬时路由仍可向队列注入测度。")),
  ("OGMR.engine_dt_zero_preserves_channels", (
      "零时间步（$\\Delta\\tau \\le 0$）多信道保活与零有限排泄",
      "当 $\\Delta\\tau \\le 0$ 时：（1）只要 `canFeedMore = true`，Stage 3 关闭零条 `OUT` 信道；（2）只要 `anyActiveSource = true`，`closeUnhandledStep` 关闭零条 `OUT(NONE)` 信道；（3）对**任意**所有开放 `IN` 信道均具有限带宽的多信道 Run，执行 `vrStepInChannels` 产生零次回调、零流入，完整保留全部信道的开闭状态与位置，并清除开放信道的 `woken` 标志。")),
  ("OGMR.engine_stepRunCore_finished_exact_conservation", (
      "正常终止、保活、慢流保护与微尘截断",
      "只要活跃 Run 自然转入终止态（`status = .finished`），**所有**边界信道（`IN`、`OUT(concept)` 与 `OUT(NONE)`）均已关闭，全部物理缓冲与节点累积器严格归零（`held = 0`），且每种测度 $m$ 的开放系统账本均零残差闭合：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{unhandled}(m) + \\text{convOut}(m)$$")),
  ("OGMR.engine_stage3_keepAlive_and_flush", (
      "Stage 3 保活（激活上限截断安全）与死态刷出",
      "只要任意保活条件成立（包括因 `ACTIVATION_LIMIT_HIT` 燃料耗尽而残留的 `pendingTokens` 或就绪 LIF 节点），`vrCheckTerminationAndFlush` 为严格空操作；仅当全部保活条件均为假时，将所有残留非漏出死态累积器刷入 `OUT(NONE)` 并干净终止（`AllBoundaryClosed`、`physicalHeld = 0`、`∀ v, nodeAcc v = 0`）。")),
  ("OGMR.engine_clean_firing_progress", (
      "发放节点自身的新鲜累积量",
      "若发放节点自身的新鲜累积量为正，每次正量发放都会严格减少该节点的新鲜累积量，即使它小于本次发放量。")),
  ("OGMR.engine_fire_totalCleanCharge", (
      "LIF 发放时的全局新鲜量",
      "逐度量汇总所有节点的新鲜累积量与待处理队列中有新鲜额度且拒绝记录为空的令牌量，发放不会增加该总量。混合发放使所属度量的总量严格减少。只要新鲜累积量不足以覆盖本次发放，所有新发出的令牌均无新鲜额度。")),
  ("OGMR.engine_route_totalCleanCharge", (
      "路由时的全局新鲜量",
      "即使触发微尘截断、沿多条边分流或转入有限带宽管道，路由也不会增加任何度量的全局新鲜量。")),
  ("OGMR.engine_accumulate_totalCleanCharge", (
      "LIF 积分时的全局新鲜量",
      "LIF 积分不会增加任何度量的全局新鲜量。没有新鲜额度的令牌即使拒绝记录为空，也不会改变任何节点的新鲜累积量。")),
  ("OGMR.engine_bridge_rejection_history", (
      "跨阈桥接保留零进展拒绝记录",
      "新鲜累积量耗尽后，跨单位权重、无限带宽桥发射的正脉冲完整继承节点的拒绝记录。节点排空时清空记录。")),
  ("OGMR.engine_mergeRejections_mem_iff", (
      "拒绝记录的并集",
      "合并两份正的被拒量后，记录恰好包含任一分支的所有访问项，即使两份记录互不相交。")),
  ("OGMR.engine_accumulate_rejected_clean_zero", (
      "被拒输入保持新鲜累积量为零",
      "若 LIF 节点的新鲜累积量为零，累积被拒令牌后该量仍为零。")),
  ("OGMR.engine_final_decay_dust", (
      "已用尽衰减时间时的微尘刷出",
      "正时长精确子步结束时，若漏出系数为正、上游已枯竭、节点累积量为正且低于阈值及正的相对微尘界，即使该节点已用尽整拍衰减时间，最终衰减遍历仍将其清零。")),
  ("OGMR.engine_lif_trickle_protection_exact", (
      "活跃上游下的次微尘 LIF 慢流保护",
      "对有正累积量且未达阈值的漏出型 LIF，若有效衰减时长为正且 `upstreamLiveFor` 成立，`decayVisit` 仅扣除模型给出的 `rawDelta`，即使余量低于相对微尘阈值也保留慢流。若上游已枯竭、相对微尘阈值为正且余量低于该阈值，则扣除全部 `curA`。两种情况均更新节点衰减时钟。")),
  ("OGMR.engine_quantumEpsilon_cycle_vs_dag", (
      "压缩环微尘截断与无环 DAG 微小切片保护",
      "当零延迟跳数 `t.zeroHops < nCV` 时，无论 `t.amount` 多小均绝不触发 `quantumEpsilon` 截断（完整保护无环 DAG 上的微小切片）；仅当 `t.zeroHops ≥ nCV` 且 `t.amount < qEps * t.refScale` 时方将该微尘令牌干净刷入 `OUT(NONE)` 并出队。")),
  ("OGMR.engine_cancelRun_exact_trace", (
      "立即取消、休眠持仓、唤醒与开启即拒绝",
      "显式取消任意活跃 Run 会立即转入 `CANCELLED` 并关闭全部边界信道（`AllBoundaryClosed`），对每个此前开放的 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道按其实时 `locus` 与已钳制参数**精确派发一次** `closeChannel(CANCELLED)`，产生**零次** `openChannel`、`stepChannel`、`mergeLoci` 或 `onDiagnostic` 回调，并完整冻结 `ledger`、`nodeAcc`、`intBufs`、`pendingTokens`、输出缓冲与 `physicalHeld`。")),
  ("OGMR.engine_immediateClose_and_zeroBwIn_sound", (
      "`OUT` 开启即拒绝与零带宽 `IN` 即时关闭",
      "`OUT(concept)` 在 `openChannel` 中主动关闭时标记关闭、不增加吸收量且严格跳过 Stage 2 `stepChannel`；每个返回 $B_{\\text{eff}} = 0$（含负值钳制）的自动 `IN` 入口立即关闭，若全部自动 `IN` 均为零带宽则首拍即零活动干净终止为 `FINISHED`。")),
  ("OGMR.engine_out_openShouldClose_exact_trace_and_rest", (
      "`OUT` 开启即关闭的精确开关轨迹与 `REST` 路由",
      "新建 `OUT(concept)` 信道在 `openChannel` 返回 `shouldClose = true` 时，可观测轨迹严格按 `[可选开前 mergeLoci（sPre）] → openCh → [可选诊断（零步进、零开关）] → closeCh(BY_WORLD) → [精确终端 OUT(NONE) 轨迹]` 顺序派发，`REST` 路由零回调（`sRest = []`）且零次概念 `stepChannel` 回调，未分配余量非正时终端轨迹为空。正的离散脉冲余量立即触发 `openCh`、`stepCh`（`dTau = avail0`）和 `closeCh(.depleted)`。正的连续余量按节点、流来源和度量开启或复用同一持久终端信道，仅在已有正待刷出量时合并位置。拍末步进沿用该信道 ID，活动时长取 `min(t.effSpan, avail0)`，多次补充取最大值。概念信道关闭且 `q = 0, streamKey = none`，吸收量不变，未分配 `REST` 余量精确计入 `ledger.unhandled`。")),
  ("OGMR.engine_dormant_zero_bw_out_and_wake", (
      "零带宽休眠 `OUT` 排除出 Stage 2 波推进",
      "任何有效带宽为 $B_{\\text{eff}} = 0$ 的休眠 `OUT` 信道被严格排除在 Stage 2 `stage2Candidates` 之外（绝不被动步进）；且当无开放 `OUT` 信道处于唤醒态时，`vrWakeOutChannels` 为零回调空操作。")),
  ("OGMR.engine_wakeIn_exact_trace_and_clamp", (
      "Stage 0 零预算 `IN` 唤醒轨迹与供给钳制",
      "Stage 0 `vrWakeInChannels` 仅以严格 `dTau = 0, budget = .finite 0` 步进开放的被唤醒 `IN` 信道，当且仅当返回非零数额时发出 `SUPPLIED_CLAMPED`，当且仅当请求关闭时发出 `closeChannel(BY_WORLD)`，清除 `woken` 标志且不改变任何账本与内部缓冲。")),
  ("OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick", (
      "不可拒绝终端耗散汇、状态守卫与对抗钳制",
      "连续未处理耗散按流来源共享持久终端 `OUT(NONE)` 信道。这包括开启 OUT 时立即拒绝后未分配的连续 REST 余量。补充时复用仍开放的信道 ID，活动时长按可用时间窗截取。若被拒绝的是离散脉冲，则正的 REST 余量立即依次触发 `openCh`、按可用时间窗步进的 `stepCh` 和 `closeCh(.depleted)`。在 Stage 2 末，`vrFlushPersistentUnhandled` 对每个不同的开放且待刷出量为正的持久耗散信道**每拍至多触发一次 `stepChannel`**（`(flushedUnhandledChannels vr.run).Nodup`），跨拍保持非负不变式，并在忽略适配器返回值的前提下将待刷出量精确清零（`u.pendingAmt = 0`）。")),
  ("OGMR.engine_unhandled_unrefusable_firewall", (
      "不可拒绝 `emitUnhandled` 返回值无关性",
      "无论任意两个适配器在 `emitUnhandled` 期间返回何种带宽、数额、位置变更、命中报告或关闭请求，核心的信道槽位计数与 `unhandledChs` 状态（ID、键、测度、关闭态、待刷出额）均严格恒等不变。")),
  ("OGMR.engine_emitUnhandled_discrete_exact_trace", (
      "离散终端耗散三事件精确轨迹",
      "当 `persistKey = none` 且 `amt > 0` 时，`emitUnhandled` 严格按序发出 `[openCh(OUT(NONE), B=∞), stepCh(OUT(NONE), budget=.finite amt), closeCh(OUT(NONE), DEPLETED)]` 三条回调，单调递增 `nextChannelId` 且不污染持久耗散列表。")),
  ("OGMR.engine_flushPersistentUnhandled_firewall_and_trace", (
      "持久耗散汇单拍合并防火墙与精确轨迹",
      "无论任意两个适配器返回何种 `StepReply`，`vrFlushPersistentUnhandled` 产出完全恒等的 `RunState`；且在 `traceAdapter` 下精确为每条开放活跃持久耗散汇发出 1 次 `stepChannel`，发出零次 `openChannel`、`closeChannel`、`mergeLoci` 或 `onDiagnostic`。")),
  ("OGMR.engine_conversion_terminal_trace", (
      "转换损耗的有效时长",
      "每一跳分别报告本跳的转换损耗。对连续输入，持久耗散汇记录有效时长与可用窗口的较小值。刷出回调使用该时长与同一汇已有待处理时长的最大值。")),
  ("OGMR.engine_router_terminal_trace", (
      "路由余量与微尘截断的有效时长",
      "路由器将分配余量或触发微尘截断时的全部令牌量送往同一流键对应的耗散汇。连续输入仅以裁剪后的有效时长参与计算刷出时报告的最大待处理时长。")),
  ("OGMR.engine_blocked_feed_trace", (
      "受阻 OUT 输入与终端通道复用",
      "受阻输入移除队首令牌，不触发概念回调。正量连续回流打开或复用 REST 耗散汇并按有效时长裁剪。正量离散脉冲立即触发终端打开、步进和关闭，步进时长为钳制后的可用窗口。")),
  ("OGMR.engine_blocked_pending_trace", (
      "受阻 OUT 调度优先于微尘截断",
      "令牌提升并合并后，调度受阻 OUT 队首令牌与直接送入的终端轨迹一致。受阻处理优先于微尘截断，移除队首令牌且不打开或步进概念通道。")),
  ("OGMR.engine_unhandled_entry_ledger_exact", (
      "漏出与丢弃路径的精确 `unhandled` 账本记账",
      "`vrLeakNode`（正 LIF 衰减漏出 $d > 0$）与 `vrDropHeadUnhandled`（未处理/微尘截断丢弃）均精确将 `(ledger m).unhandled` 递增对应耗散额。")),
  ("OGMR.engine_status_checks_exact", (
      "运行时状态校验与终态拒绝",
      "运行时入口在变更状态或触发回调前执行精确判别：负 $\\Delta\\tau$、空句柄、0 槽位或同一上下文中其他 Run 的句柄返回 `INVALID_ARGUMENT`；来自其他上下文的非零槽位句柄返回 `INVALID_STATE`，即使 Run 编号和槽位编号均相同；控制函数优先检查 `REENTRANT_CALL` 和 `INVALID_ARGUMENT`，非重入且参数合法时对终态（`FINISHED` / `CANCELLED`）Run 无副作用返回 `INVALID_STATE`；上下文和 Run 匹配且槽位非零时，活跃 Run 上的 `Wake` 成功当且仅当 `isOpenWakeTarget` 成立。")),
  ("OGMR.isOpenWakeTarget_false_of_closed_or_unhandled", (
      "已关闭与终端耗散信道的唤醒排除律",
      "在 `ChannelIdInv` 下，任意已关闭 `IN` 信道、任意已关闭 `OUT(concept)` 信道及任意终端 `OUT(NONE)` 信道（无论开闭）均满足 `isOpenWakeTarget r cid = false`，确保被 `Channel.Wake` 严格拒绝。")),
  ("OGMR.engine_normalizeMatches_ratio_exact", (
      "命中增益按比例归一化与两两比值不变性",
      "`normalizeMatches` 保持列表长度不变，在非负增益和 $\\le 1$ 时原样保留全部非负增益，且在总和 $> 1$ 触发按比例缩放时对任意非负对严格保持两两比值（$g_i' \\cdot g_j = g_j' \\cdot g_i$）。")),
  ("OGMR.engine_stepInChannel_supply_cap_clamped", (
      "Stage 1 多信道 `IN` 供给带宽上限钳制",
      "在任意（含对抗性）适配器下，对**任意**测度 $m$ 的全部开放 `IN` 信道均具非负有限带宽的多信道 Run 执行 `vrStepInChannels`，其 `(ledger m).inflow` 增量严格钳制于 $[0,\\; \\sum_{c \\in \\text{open}_m} b_c \\cdot \\max(0, \\Delta\\tau)]$ 内。")),
  ("OGMR.engine_diag_bandwidthClamped_on_outOpen", (
      "`OUT` 开启时 `BANDWIDTH_CLAMPED` 精确触发条件",
      "`OUT(concept)` 开启时发出 `BANDWIDTH_CLAMPED`（`clamped = 0`）当且仅当 `openChannel` 返回负有限带宽（`b < 0`）。")),
  ("OGMR.engine_diag_suppliedClamped_on_inStep", (
      "`IN` 步进时 `SUPPLIED_CLAMPED` 精确触发条件",
      "Stage 1 步进开放 `IN` 信道时发出 `SUPPLIED_CLAMPED` 当且仅当无穷带宽下返回负值，或有限正预算 $b \\cdot \\Delta\\tau > 0$ 下返回值 $< 0$ 或 $> b \\cdot \\Delta\\tau$。")),
  ("OGMR.engine_diag_suppliedClamped_on_inWake", (
      "`IN` 唤醒时 `SUPPLIED_CLAMPED` 精确触发条件",
      "Stage 0 以零预算唤醒开放 `IN` 信道时，发出 `SUPPLIED_CLAMPED`（`clamped = 0`）当且仅当 `stepChannel` 返回非零数额（`rep.amount ≠ 0`）。")),
  ("OGMR.engine_diag_activationLimitHit_iff", (
      "`ACTIVATION_LIMIT_HIT` 精确触发条件",
      "`vrEmitMaxActDiag` 发出 `ACTIVATION_LIMIT_HIT`（`channel = none`、`reported = clamped = maxActivationsPerStep`）当且仅当单步激活燃料归零且仍有未完成就绪工作。")),
  ("OGMR.engine_diag_outStep_consumed_and_matchGain_exact", (
      "`CONSUMED_CLAMPED` 与 `MATCH_GAIN_CLAMPED` 精确触发条件",
      "在任意活跃 `OUT(concept)` 步进（`vrCallOutStep`）中，`CONSUMED_CLAMPED` 精确于消耗越出 $[0, \\text{budget}]$ 时触发，`MATCH_GAIN_CLAMPED` 精确于存在负增益或非负增益之和超过 $1$ 时触发。")),

  -- §5 Non-Normative Illustrative World Scenarios (7 @[ogmr_example] Walkthroughs)
  ("OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact", (
      "场景 1：多测度转换菱形与限流连续传感",
      "**拓扑与机制**：三测度魔法词典（`mana`、`fire`、`ice`）经由全源最优转换路径 `fire → mana → ice` 驱动世界传感节点，其中 `sensor` 的 `MATCH` 出口连接 `shock`、`REST` 出口连接 `heat`，而 `heat` 的 `REST` 出口连接 `nova`。\n\n**示例运行结果**：\n- $B = +\\infty$ 离散执行与大有限带宽 $B = 10^6$ 的世界结果**完全一致**（`shock = 56`、`heat = 14`、`nova = 3`、`unhandled = (21/2 mana, 3 fire, 1 ice)`，`held = 0`，见下方代表定理）；\n- 伴随定理 `Ex1.ex1_continuous_2a1_verified`：连续流（$B_{\\text{in}} = 10$）跨拍保持单一持久信道，无反复开关抖动；\n- 伴随定理 `Ex1.ex1_throttled_sensor_p1_substep_invariant` 与 `Ex1.ex1_dt_zero_preserves_continuous_channels`：限流连续流（$B_{\\text{sensor}} = 4 < I = 10$）在 $1\\times 1.0$、$2\\times 0.5$、$4\\times 0.25$ 及穿插 $\\Delta\\tau = 0$ 调度下产出完全恒等的世界状态与 `held = 6`。")),
  ("OGMR.Examples.Ex2.ex2b_piercing_verified", (
      "场景 2：弹道载体、多目标穿透、自环与引爆",
      "**拓扑与机制**：火球弹道载体通过有限带宽推进信道（`propel`）建模，其 `FLOW` 出口维持持续治疗光环，`MATCH` 出口将撞击能量传递至穿透目标，`REST` 出口触发余量自爆或自环续飞。\n\n**示例运行结果**：\n- **多目标穿透**（见下方代表定理，单节点自环见伴随定理 `Ex2.ex2c_selfloop_piercing_verified`）：维持 `heal = 8`、`propel = 12`，对目标 1 与目标 2 分别造成 `36` 与 `44` 伤害（$8 + 12 + 36 + 44 = 100$）；\n- **裸弹道火球**（伴随定理 `Ex2.ex2a_bare_fireball_verified`）：推进消耗 `9`、持久 `OUT(NONE)` 尾迹火花 `4`、撞墙释放 `87`（$9 + 4 + 87 = 100$，正常 `FINISHED`）；\n- **最大射程与部分阈值引爆**（伴随定理 `Ex2.ex2b_maxrange_verified`、`Ex2.ex2b_partial_threshold_verified`）：飞行期间严格密封余量缓冲，关闭时完整释放剩余能量。")),
  ("OGMR.Examples.Ex3.ex3_all_three_scenarios_verified", (
      "场景 3：零带宽休眠托管（$B_{\\text{eff}} = 0$）与无载荷唤醒",
      "**拓扑与机制**：两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\\Theta = 100$），随后进入有效带宽 $B_{\\text{eff}} = 0$ 的休眠托管动作节点。等待期间执行**零次** `stepChannel` 轮询，仅通过无载荷 `Wake` 信号唤醒。\n\n**示例运行结果**：\n- 两路出资经单次 `mergeLoci` 合并位置权重（`mergeCalls = 1`、休眠期 `escrowStepCalls = 0`）；\n- **成交结算**：唤醒并匹配后将全部 `100` 支付给收款方 C（`FINISHED`）；\n- **取消退还**：唤醒并关闭后按 `(60, 40)` 原路退还出资方 A 与 B；\n- **筹款不足失败**：入口关闭后未达阈值的死态余额 `60` 自动刷回出资方 A。")),
  ("OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified", (
      "场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）",
      "**拓扑与机制**：极简二节点图（`N_Charge` 具 $\\Theta = 30, \\gamma = 0.1$，经有限带宽内部管道 $B = 10$ 连至 `N_Laser`）演示自动边界推导、传递式 `topologyBandwidth`、跨空管续流与步内跨阈。\n\n**示例运行结果**：\n- 核心为入口 `IN` 与 `N_Laser` 均推导出 `topologyBandwidth = 10`，而适配器自主裁定 $B_{\\text{in}} = 15$（见下方代表定理）；\n- 第 4 拍关闭 `IN` 后，Run 仍保持 `ACTIVE` 直至内部管道排空全部 `30` 单位能量（`laserOpens = 1`，跨拍空管续注零抖动）；\n- 伴随定理 `Ex4.ex4_n2_substep_fires_early_and_conserves`：`EXACT_SUBSTEP` 模式下，步内跨阈时刻 $\\tau_0 \\in (0, 1)$ 将精确余时 `remDt = 1 - τ₀` 向下游传播（$0 < \\text{emitted} < 10$），与 `FIXED` 模式（`emitted = 10`）形成精确对比并保持严格账本守恒。")),
  ("OGMR.Examples.Ex5.ex5_echo_feedback_verified", (
      "场景 5：压缩反馈回声环与死态刷出",
      "**拓扑与机制**：自动入口路由器 `N_In` 向压缩反馈分流节点 `N_A` 注入初始 `100` 魔力脉冲；`N_A` 将一半测度送往脉冲动作节点 `N_Pulse`，另一半经有限带宽内部管道（$B = 20$）送入零漏率 LIF 累积器 `N_B`（$\\Theta = 10, \\gamma = 0$）并回馈至 `N_A`，激发逐级衰减的回声序列。\n\n**示例运行结果**：\n- 确定性输出脉冲序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；\n- 末次发放后剩余的次阈值存量（`5` 单位）在无活跃上游后由 Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）并干净终止（`FINISHED`）。")),
  ("OGMR.Examples.Ex6.ex6_reversible_modulation_verified", (
      "场景 6：可逆维持护盾、破碎反噬与取消回滚",
      "**拓扑与机制**：可逆魔法护盾（`shield`）从 `50` 魔力缓冲中以 `10/s` 速率持续支付维持费，其 `REST` 出口连接反噬冲击节点。\n\n**示例运行结果**：\n- **自然耗尽**：支付全部 `50` 维持费，以 `DEPLETED` 关闭并撤销护盾状态，触发 `0` 反噬伤害；\n- **经 `Wake` 外部击碎**：在 $t = 2$ 唤醒关闭（无论 $\\Delta\\tau = 0$ 还是 $\\Delta\\tau = 1$）均支付 `20` 维持费，以 `BY_WORLD` 关闭撤销护盾，并将密封余量 `30` 导向 `bossRecoilDmg = 30`；\n- **显式 `Cancel`**：立即以 `CANCELLED` 关闭撤销护盾，且不触发任何反噬（零 `stepChannel`、零级联）。")),
  ("OGMR.Examples.Ex7.ex7_coincidence_summon_verified", (
      "场景 7：双源符合门、防刷漏出与时间窗激活",
      "**拓扑与机制**：两条独立测度来源（`spirit` 与 `lifespan`）转换汇聚至共享漏积分符合门（$\\Theta = 90, \\gamma = 0.5$）并驱动召唤节点。\n\n**示例运行结果**：\n- **双源符合时间窗**（见下方代表定理）：两路在时间窗内错峰到达（$\\Delta t = 0.5\\text{ s}$）可跨阈触发召唤（`energy = 90`，合并溯源 `[\"spirit\", \"lifespan\"]`），而间隔过宽（$\\Delta t = 5\\text{ s}$）则衰减至阈值以下（`summonCount = 0`）；\n- **单源防刷**（伴随定理 `Ex7.ex7_coincidence_join_verified`、`Ex7.ex7_single_source_cheat_impossible`）：仅反复灌注 `spirit` 时，其稳态极限 $I / \\gamma$ 严格低于 $\\Theta$，永不误触发（`summonCount = 0`）。")),

  -- ==========================================================================
  -- TIER 2: spec/interface.zh-CN.md (Language-Agnostic Abstract Interface)
  -- ==========================================================================
  -- §2 Object Model & Multi-Run Concurrency
  ("OGMR.ApiContract.MultiRunContext", (
      "多 Run 上下文与并发隔离",
      "共享令牌的上下文须使用不同的标识。同线程分配器回调重入可变构建器时返回 `REENTRANT_CALL`。单个 `Context` 可同时承载任意多个共享同一可变宿主世界 $W$ 的异构并发 `Run` 实例（各自拥有独立词典、图、适配器与配置）。每个 `Run` 持有独立执行状态、单调无碰撞信道内存池与各自的 `RunInv`，并由上下文维护按 `Run` 追踪的活跃回调栈 `activeCallbackRuns`。")),
  ("OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks", (
      "零回调 Run 创建与销毁",
      "`Run.Create` 与 `Run.Release` **绝不**调用任何适配器回调且绝不修改宿主世界 $W$；创建与释放（含 0 哨兵空操作）均严格保持 `ContextInv` 且不干扰任何其他并发 `Run`。自动 `IN` 信道于首次 `Run.Step` 开启；若需 `CANCELLED` 通知须在释放前显式调用 `Run.Cancel`。")),
  ("OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv", (
      "跨 Run 状态隔离与终态守卫",
      "对任一活跃 `Run` 执行 `Step`、`Cancel` 或 `Wake` 均严格保持 `ContextInv` 与每个 `Run` 的 `RunInv`，完全不触碰任何其他并发 `Run`；`Wake` 绝不修改 `world`；`Cancel` 立即将 `Run.GetState` 转入 `CANCELLED`；通过重入与参数检查后，终态（`FINISHED` / `CANCELLED`）`Run` 拒绝 `Step` 与 `Cancel` 并返回 `INVALID_STATE`。")),
  ("OGMR.ApiContract.api_runGetState_exact", (
      "`Run.GetState` 对哨兵、已释放与活跃 Run 的精确语义",
      "`Run.GetState` 对哨兵 `0` 或任意不存在/已释放的 `Run` ID 统一返回 `FINISHED`，对任意存活 `Run` 精确返回其当前生命周期状态（`ACTIVE`、`FINISHED` 或 `CANCELLED`）。")),
  ("OGMR.ApiContract.channelHandle_disjoint_across_contexts", (
      "跨上下文的信道身份",
      "即使两个内存池分配相同的运行编号和槽位编号，不同的上下文编号也能区分句柄。")),
  ("OGMR.ApiContract.ctxChannelWake_rejects_foreign_context", (
      "拒绝其他上下文的信道",
      "来自其他上下文的非零槽位句柄不能唤醒信道，也不能查询本地运行编号。")),
  ("OGMR.ApiContract.api_channelGetRun_exact", (
      "经 `Channel.GetRun` 直接投影所属 Run",
      "`Channel.GetRun` 对空哨兵或来自其他上下文的句柄返回 `none`，对本上下文的句柄无需扫描上下文即直接投影其所属 `runId`（具体宿主绑定将常数时间 $O(1)$ 查找与内存池有效性作为受审 TCB 义务加以保证）。")),
  ("OGMR.ApiContract.api_stepRun_cancelRun_guards_complete", (
      "零哨兵、负步长与缺失 Run 控制守卫",
      "`ctxStepRun` 与 `ctxCancelRun` 对零哨兵返回 `INVALID_ARGUMENT`，非重入下的负 $\\Delta\\tau$ 返回 `INVALID_ARGUMENT`，对非零标识先检查重入（`REENTRANT_CALL`），再检查参数（`INVALID_ARGUMENT`），通过后才对缺失或已释放的 Run 返回 `INVALID_STATE`。构建器查询未知非零资产标识时返回 `NOT_FOUND`。")),

  -- §3 Authoring Abstractions & Extension Lowering Soundness
  ("OGMR.lexiconBuilder_import_and_build_sound", (
      "多源词典构建、菱形导入与编译完备性",
      "跨领域词典作者层通过 `lexiconBuilderImport` 合并同一上下文的独立词典并经 `lexiconBuilderBuild` 编译：\n\n1. **跨上下文隔离**：导入不同 `Context` 的词典明确返回 `INVALID_ARGUMENT`；\n2. **命名空间冲突原子拒绝**：同一命名空间（测度或概念）内若不同上下文 ID 占用相同 UTF-8 名称，导入原子失败并返回 `ALREADY_EXISTS`；\n3. **菱形导入幂等**：重复导入同一源词典为严格恒等操作；\n4. **规范编译完备性**：`lexiconBuilderBuild` 将稀疏上下文测度 ID 严格升序映射为稠密 `Fin nM`（保持四元第四键规范性），并保证每条边满足 `ValidEdge` 及定理 2 全局无套利估值 `IsValidValuation`；\n5. **声明/导入序置换不变性**：任意排列测度、概念或转换边的声明顺序，均得到完全一致的符号索引与完全恒等的规范 `ConvRoute` 转换路由表。")),
  ("OGMR.builders_status_matrix_sound", (
      "全构建器状态码矩阵与 Tier 0/1 校验器复用健全性",
      "覆盖 `LexiconBuilder`、`PatternBuilder` 与 `CompositionBuilder` 的完整状态码与校验委托证明：哨兵 `0` ID 与标量域错误（`INVALID_ARGUMENT`）严格先于存在性/越界查找（`NOT_FOUND`）；节点阈值与漏率委托 Tier 1 共享 `validNodeBasic`（允许 $\\Theta = 0$ 配任意 $\\gamma \\ge 0$）；出口兼容性委托 `validChannelExit`；`CompositionBuilder.AddInstance` 强制跨上下文隔离；`CompositionBuilder.BuildGraph` 保证输出满足 `CoreGraphValid` 与 `CoreGraphWellTyped`。")),
  ("OGMR.authoring_builder_and_composition_sound", (
      "构建器到拓扑忠实性、模块化组合与置换不变性",
      "可复用模块化子图（`Pattern`，允许零个自动 `IN` 入口）、`PatternBuilder` 与多实例连线组合（`Composition`）无损降阶为统一 Core IR 且零来源 ID 泄露：\n\n1. **构建器到核心完备性**：`patternBuilderBuildPattern` 产出非空合法 `Pattern`，`patternBuilderBuildGraph` 产出满足 `CoreGraphValid` 与 `CoreGraphWellTyped` 的可执行 `CoreGraph`；\n2. **自动 `IN` 边界精确充要推导**：对任意多实例连线组合，解析节点成为自动 `IN` 入口**当且仅当**它既是源模式的自动 `IN` 节点且未接收任何跨实例连线；\n3. **一般多实例连线组合运行等价性**：只要多实例连线组合展平并通过静态图校验，即编译出完全恒等的 `CoreGraph`，在任意世界、适配器、配置及有限调度下产生完全恒等的最终 `(world, run)` 状态；\n4. **前两实例交换图同构**：交换前两个模式实例并重映射连线诱导图同构 `FlowGraphIso`。")),
  ("OGMR.patternBuilderBuild_sound", (
      "模式与独立图构建器编译健全性",
      "`patternBuilderBuildPattern` 保证产出满足 `validateModularPattern` 的非空模块化 `Pattern`（允许 0 自动 `IN`），`patternBuilderBuildGraph` 保证产出满足 `CoreGraphValid` 与 `CoreGraphWellTyped` 的非空独立可执行 `CoreGraph`。")),
  ("OGMR.extension_lowering_soundness", (
      "扩展与语法糖 API 降阶完备性契约",
      "`compileExtension clex lowerExt ext` 返回 `some cg` 当且仅当存在表面流图 `g`，使 `lowerExt ext = some g`、`validateGraph clex g = true` 且 `cg = lowerGraph clex g`。编译成功后自动继承全部 Core IR 结构不变式（`CoreGraphValid`、`CoreGraphWellTyped`）与全部运行时守恒、信道与全局热力学李雅普诺夫不变式（`RunInv`、`ChannelIdInv`、`LedgerLyapunov`），且降阶到同一流图的两种扩展在任意调度下观察等价。")),

  -- §4 Callback Firewall, Non-Reentrancy & Sanitization Contract
  ("OGMR.ApiContract.api_perRun_nonReentrancy_guard", (
      "按 `Run` 非重入防护与受保护回调派发",
      "非重入限制通过按 `Run` 维护的回调调用栈（`activeCallbackRuns`，由 `withCallbackGuard` 管理）动态强制执行：\n\n1. **任意嵌套深度（含 `A → B → A`）**：对位于活跃回调栈上的任意 Run `targetId`，调用 `Step`（优先于 `dTau < 0`）、`Cancel` 或 `Wake` 均返回 `REENTRANT_CALL` 且不修改状态；`ctxReleaseRun` 受保护为空操作；\n2. **跨 Run 独立性**：不在回调栈内的其他 Run 不受阻塞，可独立控制；\n3. **调用栈精确恢复**：退出 `withCallbackGuard` 无条件恢复外层栈。")),
  ("OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime", (
      "任意深度嵌套重入（`A → B → A`）与嵌套截留令牌作用域过期",
      "在 `ContextInv` 下，基于结构化可任意嵌套回调程序（`CallbackProg`）的受保护回调派发帧（`dispatchOpenFrame`、`dispatchStepFrame`、`dispatchMergeFrame`）退出时保持 `ContextInv`、精确恢复 `activeCallbackRuns` 与 `activeScopeIds`，并跨任意嵌套深度严格单调推进 `nextScopeId`（结构上杜绝外层回调回滚内层作用域 ID），使返回令牌立即失效（`active = false`）；即便外层或任意深层嵌套内层回调将活跃令牌（`active = true`，满足 `ctx.nextScopeId ≤ saved.scopeId < res.1.nextScopeId`）截留至 `world` 中，退出帧后以及进入任意后续回调帧时，经上下文存活性校验的作用域操作（`ctxOpenScope*`、`ctxStepScope*`、`ctxLocusSinkWrite`）仍无条件返回 `INVALID_STATE`（杜绝外层与内层作用域 ID 复用复活）；并在 `A → B → A` 嵌套栈中同时封锁 `A` 与 `B` 而放行独立的 `C`（回调入口压栈/出栈由受审 Tier 2/3 宿主义务保证）。")),
  ("OGMR.ApiContract.api_cross_context_token_isolation", (
      "跨上下文回调令牌隔离",
      "上下文标识不同时，六项操作均拒绝来自另一上下文的令牌并返回 INVALID_STATE。即使局部作用域编号相同，活跃帧也保持不变。")),
  ("OGMR.ApiContract.scoped_callback_firewall_exact", (
      "作用域回调令牌防火墙与信道角色权限矩阵",
      "`OpenScope`、`StepScope` 与 `LocusSink` 令牌状态机无条件强制执行作用域回调权限矩阵的每一个单元格：\n\n1. **已过期 / 作用域外令牌（`active = false`）**：全部六项作用域操作无条件返回 `INVALID_STATE`；\n2. **终端 `OUT(NONE)` 耗散汇**：全部五项信道作用域操作无条件返回 `INVALID_STATE`；\n3. **`IN` 供给信道**：允许 `SetLocus` 与 `Close`，以 `INVALID_STATE` 拒绝 `StepScope.AddMatch`；\n4. **`OUT(concept)` 动作信道**：允许 `SetLocus`、`Close` 及满足 `0 ≤ gain` 的 `StepScope.AddMatch`（负增益返回 `INVALID_ARGUMENT`）；\n5. **`LocusSink.Write`**：当且仅当在活跃 `mergeLoci` 帧（`active = true`）内调用时成功。")),
  ("OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState", (
      "已关闭信道与终端耗散汇的内存池安全拒绝",
      "**宿主绑定 ABI 义务与 `Channel.Wake` 严格错误优先级**：在具体裸指针语言绑定中，每个 `Channel` 均分配在所属 `Run` 的内存池内，使已关闭信道与终端 `OUT(NONE)` 耗散汇句柄在 `Run.Release` 之前始终保持内存有效。在形式化句柄模型 `ctxChannelWake` 中，守卫按严格顺序判别：\n\n1. 空哨兵 `none` 或 `ch.slotId = 0` 返回 `INVALID_ARGUMENT`；\n2. 若 `contextId` 不匹配，返回 `INVALID_STATE`。\n3. 否则若 `ch.runId ∈ ctx.activeCallbackRuns`，优先返回 `REENTRANT_CALL`。\n4. 否则，不存在/已释放的 `Run`、非 `ACTIVE` `Run`、已关闭信道或终端 `OUT(NONE)` 耗散汇均安全返回 `INVALID_STATE`。")),
  ("OGMR.ApiContract.api_channelWake_rejects_closed_and_unhandled_concrete", (
      "基于 `ChannelIdInv` 的具体已关闭与 `OUT(NONE)` 信道唤醒拒绝",
      "对任意非重入的存活 `RunEntry e`，经由 `ChannelIdInv` 保证调用 `ctxChannelWake` 针对其内部任意已关闭 `IN` 信道、任意已关闭 `OUT(concept)` 信道或任意终端 `OUT(NONE)` 信道（无论开闭）均无条件返回 `INVALID_STATE`。"))
]

def declZhKeys : List String := declZhEntries.map Prod.fst

def declZh (k : String) : Option (String × String) :=
  (declZhEntries.find? (fun p => p.1 == k)).map Prod.snd

/-! ## 2. Chinese Translations for `AbiSpec` Handles, IDs, Contracts & Firewall Tables -/

def handleCategoryZhEntries : List (String × String) := [
  ("Engine & Immutable Assets", "引擎上下文与不可变编译资产"),
  ("Authoring Builders",        "单持有者可变构建器"),
  ("Runtime & Channel",         "运行时实例与一等信道句柄"),
  ("Scoped Callback Tokens",    "回调栈帧作用域令牌")
]

def handleCategoryZh (k : String) : Option String :=
  (handleCategoryZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def handleDocZhEntries : List (String × String) := [
  ("OgmrContext",            "持有内存分配器配置、数值/激活上限守卫及上下文全局测度/概念 ID 分配器。"),
  ("OgmrLexicon",            "已编译的不可变无套利词典，内置规范四元全源转换路由；支持多线程无锁共享读取。"),
  ("OgmrPattern",            "已编译的不可变可复用纯子图 $G = (V, E)$（允许 0 个自动 IN 入口）；支持多线程无锁共享读取。"),
  ("OgmrGraph",              "已编译的不可变可执行 Core IR 图（至少包含 1 个自动 IN 入口）；支持多线程无锁共享读取。"),
  ("OgmrLexiconBuilder",     "单持有者可变词典构建器，支持原子性多源菱形导入；Build 后保持构建器完整可继续复用。"),
  ("OgmrPatternBuilder",     "单持有者可变模式构建器，可编译为可复用 OgmrPattern 或直接编译为可执行 OgmrGraph。"),
  ("OgmrCompositionBuilder", "单持有者可变组合构建器，将多实例模式与跨实例连线无损展平为可执行 OgmrGraph。"),
  ("OgmrRun",                "单持有者可变运行时实例，满足零回调 Create/Release 与按 Run 非重入约束。"),
  ("OgmrChannel",            "一等内存池归属边界信道句柄（NULL = 无；零引用计数；所属 Run 释放前始终内存有效）。"),
  ("OgmrOpenContext",        "仅在单次 openChannel 回调栈帧内有效的非拥有作用域令牌。"),
  ("OgmrStepContext",        "仅在单次 stepChannel 回调栈帧内有效的非拥有作用域令牌。"),
  ("OgmrLocusSink",          "仅在单次 mergeLoci 回调栈帧内有效的非拥有输出写入令牌。")
]

def handleDocZh (k : String) : Option String :=
  (handleDocZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def valueIdDocZhEntries : List (String × String) := [
  ("OgmrMeasureId",  "上下文全局单调递增的测度标识符（0 = OGMR_MEASURE_ID_NONE）。"),
  ("OgmrConceptId",  "上下文全局单调递增的概念标识符（0 = OGMR_CONCEPT_ID_NONE）。"),
  ("OgmrNodeId",     "单个 OgmrPattern 内的 1-based 局部节点标识符（0 = OGMR_NODE_ID_NONE）。"),
  ("OgmrInstanceId", "单个 OgmrComposition 内的 1-based 局部实例标识符（0 = OGMR_INSTANCE_ID_NONE）。")
]

def valueIdDocZh (k : String) : Option String :=
  (valueIdDocZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def generalContractZhEntries : List (String × (String × String)) := [
  ("outputClearing",  ("输出指针入口清零", "凡接收非 NULL 输出句柄或 ID 指针（`out*`）的函数，均在校验任何其他参数之前，于入口处无条件将其清零为 `NULL` 或 `0`（`OGMR_*_ID_NONE`）。")),
  ("nullSafeRelease", ("空安全释放与任意释放序", "全部 8 个 `ogmr*Release` 函数对 `NULL` 均为空操作。不可变编译资产（`OgmrLexicon`、`OgmrPattern`、`OgmrGraph`）由依赖对象内部保活，可按任意顺序释放。")),
  ("locusAlignment",  ("Locus 16 字节对齐保证", "核心传入适配器回调的每个非空 `OgmrBytesView.data` 均保证至少按 `max(16, alignof(max_align_t))` 字节对齐（64 位平台为 16 字节；`size == 0` 时 `data == NULL`），C/C++ 适配器可直接安全强转为标准布局结构体而无未对齐访问 UB。")),
  ("countBeforePtr",  ("计数在前指针在后约定", "所有数组视图统一遵循 `(count, ptr)` 顺序，且要求 `count == 0 || ptr != NULL`。")),
  ("concurrency",     ("并发与线程安全模型", "不可变编译资产（`OgmrLexicon`、`OgmrPattern`、`OgmrGraph`）支持跨线程无锁并发共享读取。可变构建器、`OgmrContext` ID 分配以及单个 `OgmrRun` 若跨线程共享须由调用方自行加锁同步。"))
]

def generalContractZh (k : String) : Option (String × String) :=
  (generalContractZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def allocatorContractZhEntries : List (String × String) := [
  ("allThreeRequired",  "当 `OgmrContextDesc.allocator` 非 `NULL` 时，三个回调（`allocate`、`reallocate`、`deallocate`）**必须**全部非 `NULL`，否则 `ogmrContextCreate` 返回 `OGMR_STATUS_INVALID_ARGUMENT`。"),
  ("powerOfTwoAlign",   "核心保证 `alignment` 恒为非零 2 的幂次；`size` 不保证是 `alignment` 的整数倍。"),
  ("nonZeroAndFailure", "核心绝不以 `size == 0` 或 `newSize == 0` 调用 `allocate` / `reallocate`；`reallocate` 必接收非 `NULL` 的 `ptr` 及原 `(oldSize, alignment)`，且失败返回 `NULL` 时必须保持原 `ptr` 内容完好；核心绝不以 `NULL` 调用 `deallocate`。"),
  ("userdataLifetime",  "`allocator.userdata` 的生命周期必须长于 `OgmrContext` 及由其派生的一切 Lexicon、Pattern、Graph、Builder 与 Run。")
]

def allocatorContractZh (k : String) : Option String :=
  (allocatorContractZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def scopedMatrixRowZhEntries : List (String × (String × String × String × String)) := [
  ("openSetLocus", ("允许", "允许", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("openClose",    ("允许（以 `BY_WORLD` 关闭）", "允许（跳过 step 直交 `REST`）", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("stepSetLocus", ("允许", "允许", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("stepAddMatch", ("`INVALID_STATE`", "允许（有限增益 $\\ge 0$）", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("stepClose",    ("允许（以 `BY_WORLD` 关闭）", "允许（解封 $q_{\\text{after}}$）", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("locusWrite",   ("不适用（仅 `mergeLoci`）", "不适用（仅 `mergeLoci`）", "不适用（仅 `mergeLoci`）", "`INVALID_STATE`"))
]

def scopedMatrixRowZh (k : String) : Option (String × String × String × String) :=
  (scopedMatrixRowZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def firewallRowZhEntries : List (String × (String × String × String)) := [
  ("bwClamped",   ("`openChannel` 返回值（`B_eff`）", "`NaN` 或 `< 0.0`", "钳制为 `0.0`（自动 `IN` 立即以 `BY_WORLD` 关闭）")),
  ("supClamped",  ("`IN` `stepChannel` 返回值（`supplied`）", "`NaN`、`+-INFINITY`、`< 0.0` 或 `> budget`", "非有限或 `< 0.0` 钳为 `0.0`；`> budget` 钳为 `budget`")),
  ("consClamped", ("`OUT(concept)` `stepChannel` 返回值", "`NaN`、`+-INFINITY`、`< 0.0` 或 `> budget`", "非有限或 `< 0.0` 钳为 `0.0`；`> budget` 钳为 `budget`")),
  ("matchClamp",  ("单步累计 `AddMatch` 增益", "同拍增益之和 `> 1.0`", "按比例归一化使总和等于 `1.0`，保持两两比值不变")),
  ("actLimit",    ("同步级联 / 波推进上限", "激活次数达到 `maxActivationsPerStep` 且仍有未完成就绪波任务", "剩余就绪令牌与 LIF 节点完好保留至下一拍 `ogmrRunStep`"))
]

def firewallRowZh (k : String) : Option (String × String × String) :=
  (firewallRowZhEntries.find? (fun p => p.1 == k)).map Prod.snd

/-! ## 3. Chinese Translations for All 7 Enums & Enumerators -/

def enumDocZhEntries : List (String × String) := [
  ("OgmrStatus",           "覆盖构建、作用域回调及运行时的统一 C11 状态码。"),
  ("OgmrExitKind",         "内部信道与组合连线的出边出口类别约束。"),
  ("OgmrStepMode",         "步内 LIF 跨阈时机处理模式。"),
  ("OgmrRunState",         "`OgmrRun` 生命周期状态（`0 = FINISHED` 保证零初始化安全）。"),
  ("OgmrChannelDirection", "边界信道相对于核心流图的方向。"),
  ("OgmrCloseReason",      "边界信道关闭时在 `closeChannel` 中报告的终止原因。"),
  ("OgmrDiagnosticCode",   "运行时钳制与激活上限诊断码。")
]

def enumDocZh (k : String) : Option String :=
  (enumDocZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def enumItemDocZhEntries : List (String × String) := [
  -- OgmrStatus
  ("OGMR_STATUS_OK",                "操作成功。"),
  ("OGMR_STATUS_INVALID_ARGUMENT",  "空指针、空名称、NaN/非法浮点数、非法区间或参数个数、B <= 0、负/非有限 dTau、跨上下文资产或 0 哨兵 ID。"),
  ("OGMR_STATUS_INVALID_STATE",     "回调令牌已过期、Run 非 ACTIVE、信道已关闭，或在 IN / 终端 OUT(NONE) 信道上调用了受限操作。"),
  ("OGMR_STATUS_VALIDATION_FAILED", "词典存在套利环、次马尔可夫权重和 > 1、测度转换不可达、非压缩无穷带宽环，或缺少自动 IN 入口。"),
  ("OGMR_STATUS_ALREADY_EXISTS",    "同一词典命名空间内测度/概念重名，或导入时不同 ID 发生同名冲突。"),
  ("OGMR_STATUS_REENTRANT_CALL",    "在某 Run 的适配器回调期间重入该 Run，或在同线程的分配器回调期间重入可变构建器。"),
  ("OGMR_STATUS_NOT_FOUND",         "未知非零测度/概念/节点/实例 ID。"),
  ("OGMR_STATUS_OUT_OF_MEMORY",     "内存分配失败（分配器返回 NULL）。"),
  ("OGMR_STATUS_FORCE32",           "强制 32 位枚举宽度。"),
  -- OgmrExitKind
  ("OGMR_EXIT_KIND_NONE",    "无概念内部节点（conceptId == 0）的出边。"),
  ("OGMR_EXIT_KIND_FLOW",    "世界动作节点（conceptId != 0）的静态预分流 FLOW 出边。"),
  ("OGMR_EXIT_KIND_MATCH",   "世界动作节点的客观接触/命中耦合 MATCH 出边。"),
  ("OGMR_EXIT_KIND_REST",    "世界动作节点的余量补集 REST 出边。"),
  ("OGMR_EXIT_KIND_FORCE32", "强制 32 位枚举宽度。"),
  -- OgmrStepMode
  ("OGMR_STEP_MODE_FIXED",         "单步先注水后切片。限定半群律要求常定流入、固定消耗比例及满足半群律的世界动作。"),
  ("OGMR_STEP_MODE_EXACT_SUBSTEP", "对 gamma <= 0 精确解析求解步内 LIF 跨阈时刻 tau0；当 dTau > 0、amt > 0、gamma > 0 且满足 evalAt(0) < theta <= evalAt(dTau) 时，原生运行时基于解析指数模型求根并迭代精化至 binary64 精度（Lean 4 有理数参考求值器则在所配置衰减模型上给出宽度为 dTau / 2^32 的 32 步端点夹逼区间），并向下游传播剩余时长 remDt = dTau - tau0（除 Stage-0 唤醒外，每条有限带宽信道每步至多触发 1 次常规 Stage-2 派发）。"),
  ("OGMR_STEP_MODE_FORCE32",       "强制 32 位枚举宽度。"),
  -- OgmrRunState
  ("OGMR_RUN_STATE_FINISHED",  "自然排空终止态（对 NULL 句柄亦返回此值）。"),
  ("OGMR_RUN_STATE_ACTIVE",    "活跃运行态，接受 ogmrRunStep、ogmrRunCancel 与 ogmrChannelWake。"),
  ("OGMR_RUN_STATE_CANCELLED", "经 ogmrRunCancel 显式取消的终态。"),
  ("OGMR_RUN_STATE_FORCE32",   "强制 32 位枚举宽度。"),
  -- OgmrChannelDirection
  ("OGMR_CHANNEL_DIRECTION_IN",      "自动开启的无概念 世界 → 流图 供给信道。"),
  ("OGMR_CHANNEL_DIRECTION_OUT",     "流图 → 世界 动作信道（conceptId != 0）或终端耗散汇（conceptId == 0）。"),
  ("OGMR_CHANNEL_DIRECTION_FORCE32", "强制 32 位枚举宽度。"),
  -- OgmrCloseReason
  ("OGMR_CLOSE_REASON_DEPLETED",  "测度自然排空或 Run 静默耗尽。"),
  ("OGMR_CLOSE_REASON_BY_WORLD",  "由适配器主动关闭（Open/StepContextClose），或 IN 信道 openChannel 返回 B_eff == 0。"),
  ("OGMR_CLOSE_REASON_CANCELLED", "宿主显式调用 ogmrRunCancel。"),
  ("OGMR_CLOSE_REASON_FORCE32",   "强制 32 位枚举宽度。"),
  -- OgmrDiagnosticCode
  ("OGMR_DIAGNOSTIC_CODE_NONE",                 "哨兵值 / 无诊断。"),
  ("OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED",    "openChannel 返回 NaN 或负带宽，已钳制为 0.0。"),
  ("OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED",     "IN stepChannel 返回 NaN、+-INFINITY、< 0.0 或 > budget，已钳制。"),
  ("OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED",     "OUT(concept) stepChannel 返回 NaN、+-INFINITY、< 0.0 或 > budget，已钳制。"),
  ("OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED",   "单步累计 AddMatch 增益之和超过 1.0，已按比例归一化。"),
  ("OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT", "触及 maxActivationsPerStep 上限且仍有未完成就绪波任务，剩余任务已顺延至下一拍。"),
  ("OGMR_DIAGNOSTIC_CODE_FORCE32",              "强制 32 位枚举宽度。")
]

def enumItemDocZh (k : String) : Option String :=
  (enumItemDocZhEntries.find? (fun p => p.1 == k)).map Prod.snd

/-! ## 4. Chinese Translations for All 16 Standard-Layout Structs & Every Field -/

def structDocZhEntries : List (String × String) := [
  ("OgmrBytesView",       "非拥有不透明字节切片，表示世界上下文 Locus x（核心传入非空切片时保证 16 字节对齐）。"),
  ("OgmrStringView",      "非拥有 UTF-8 字节切片（以 NUL 结尾的 C 字符串可传 OGMR_STRLEN）。"),
  ("OgmrRange",           "闭非空实数区间 [min, max]，支持 -INFINITY 与 +INFINITY 无界端点。"),
  ("OgmrAllocator",       "可选自定义对齐内存分配器（于 ogmrContextCreate 时按值拷贝）。"),
  ("OgmrContextDesc",     "引擎级数值与防 DoS 安全配置（全零初始化即采用安全默认值）。"),
  ("OgmrConceptDesc",     "词典概念描述符（32 字节，零填充）。"),
  ("OgmrNodeDesc",        "表面图节点描述符（40 字节）。"),
  ("OgmrChannelDesc",     "纯内部有向测度队列描述符（32 字节）。"),
  ("OgmrWireDesc",        "组合中跨模式直连边描述符（40 字节）。"),
  ("OgmrRunDesc",         "可选每 Run 配置，于 ogmrRunCreate 时按值拷贝（32 字节）。"),
  ("OgmrChannelOpen",     "纯信道创建载荷（64 字节单缓存行，零填充，不含任何图节点/实例来源标识）。"),
  ("OgmrChannelStep",     "覆盖全部有效带宽 [0, +INFINITY] 的统一测度传输载荷（72 字节，零填充）。"),
  ("OgmrChannelClose",    "必然送达的信道关闭载荷（64 字节单缓存行）。"),
  ("OgmrLocusMergeEntry", "传入 N 元 mergeLoci 的加权位置条目（24 字节，零填充）。"),
  ("OgmrDiagnostic",      "运行时钳制与激活上限诊断载荷（32 字节）。"),
  ("OgmrAdapter",         "纯回调适配器虚表，于 ogmrRunCreate 时按值拷贝（48 字节，零填充）。")
]

def structDocZh (k : String) : Option String :=
  (structDocZhEntries.find? (fun p => p.1 == k)).map Prod.snd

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
  -- OgmrConceptDesc
  ("OgmrConceptDesc.name",            "必填非空 UTF-8 概念名，在概念命名空间内唯一。"),
  ("OgmrConceptDesc.measureId",       "可选绑定测度（0 = 未绑定无量纲算子；非 0 则须已注册于构建器）。"),
  ("OgmrConceptDesc.paramRangeCount", "概念参数个数。"),
  ("OgmrConceptDesc.paramRanges",     "参数钳制区间数组（计数在前指针在后；仅 paramRangeCount == 0 时可为 NULL）。"),
  -- OgmrNodeDesc
  ("OgmrNodeDesc.measureId",  "0 = 继承自绑定概念（当 conceptId == 0 或概念未绑定测度时必填非 0）。"),
  ("OgmrNodeDesc.conceptId",  "0 = 内部/自动 IN 节点；非 0 = 自动世界 OUT 动作节点。"),
  ("OgmrNodeDesc.threshold",  "有限 LIF 阈值 Theta >= 0.0。"),
  ("OgmrNodeDesc.leak",       "有限 LIF 漏率 gamma >= 0.0（Theta == 0 时允许 > 0，降阶时忽略）。"),
  ("OgmrNodeDesc.paramCount", "conceptId == 0 时须为 0，否则须等于 concept.paramRangeCount。"),
  ("OgmrNodeDesc.params",     "有限参数值数组，编译期钳制至 concept.paramRanges。"),
  -- OgmrChannelDesc
  ("OgmrChannelDesc.fromNodeId", "1-based 起点节点 ID（须 != 0）。"),
  ("OgmrChannelDesc.toNodeId",   "1-based 终点节点 ID（须 != 0）。"),
  ("OgmrChannelDesc.exitKind",   "内部源节点须为 NONE；概念源节点须为 FLOW、MATCH 或 REST。"),
  ("OgmrChannelDesc.weight",     "有限次马尔可夫权重，取值 [0.0, 1.0]。"),
  ("OgmrChannelDesc.bandwidth",  "严格正信道容量，取值 (0.0, +INFINITY]。"),
  -- OgmrWireDesc
  ("OgmrWireDesc.fromInstanceId", "1-based 源实例 ID。"),
  ("OgmrWireDesc.fromNodeId",     "源模式内的 1-based 节点 ID。"),
  ("OgmrWireDesc.exitKind",       "按源节点 conceptId 校验出口类别。"),
  ("OgmrWireDesc.toInstanceId",   "1-based 目标实例 ID。"),
  ("OgmrWireDesc.toNodeId",       "目标模式内的 1-based 节点 ID。"),
  ("OgmrWireDesc.weight",         "有限次马尔可夫权重，取值 [0.0, 1.0]。"),
  ("OgmrWireDesc.bandwidth",      "严格正连线容量，取值 (0.0, +INFINITY]。"),
  -- OgmrRunDesc
  ("OgmrRunDesc.initialLocus", "由核心拷贝并传入规范自动 IN 信道开启的初始位置。"),
  ("OgmrRunDesc.sourceTag",    "宿主不透明施法者/归属标签（0 合法且核心不解释）。"),
  ("OgmrRunDesc.stepMode",     "FIXED（0）或 EXACT_SUBSTEP（1）。"),
  -- OgmrChannelOpen
  ("OgmrChannelOpen.channel",           "一等内存池归属信道句柄。"),
  ("OgmrChannelOpen.direction",         "IN 或 OUT。"),
  ("OgmrChannelOpen.measureId",         "上下文唯一测度 ID。"),
  ("OgmrChannelOpen.conceptId",         "0 = 自动 IN 或终端 OUT(NONE) 耗散汇。"),
  ("OgmrChannelOpen.paramCount",        "已钳制参数个数（IN 与 OUT(NONE) 为 0）。"),
  ("OgmrChannelOpen.params",            "不可变已钳制参数数组（paramCount == 0 时为 NULL）。"),
  ("OgmrChannelOpen.topologyBandwidth", "核心推导的传递式单位一致拓扑瓶颈，取值 [0.0, +INFINITY]（全部 IN 入口与可达 OUT 节点严格位于 (0.0, +INFINITY]；死态无源路由器环精确为 0.0；超出 binary64 范围的非零有限上界钳制到 [DBL_TRUE_MIN, DBL_MAX]；+INFINITY 严格保留给无界拓扑容量）。"),
  ("OgmrChannelOpen.locus",             "16 字节对齐的初始上下文位置。"),
  ("OgmrChannelOpen.sourceTag",         "所属 Run 的 sourceTag。"),
  -- OgmrChannelStep
  ("OgmrChannelStep.channel",    "一等内存池归属信道句柄。"),
  ("OgmrChannelStep.direction",  "IN 或 OUT。"),
  ("OgmrChannelStep.measureId",  "上下文唯一测度 ID。"),
  ("OgmrChannelStep.conceptId",  "0 = IN 或终端 OUT(NONE) 耗散汇。"),
  ("OgmrChannelStep.paramCount", "已钳制参数个数。"),
  ("OgmrChannelStep.params",     "不可变已钳制参数数组。"),
  ("OgmrChannelStep.dTau",       "精确生效时长（Stage-0 唤醒时为 0.0；EXACT_SUBSTEP 或提前排空时为子步时长）。"),
  ("OgmrChannelStep.budget",     "有限 IN 和 OUT(concept) 的预算为向下安全的有限 binary64 传输上限（不超过精确实数容量，且以 DBL_MAX 封顶）。无上限 IN 为 +INFINITY；Stage-0 唤醒为 0.0。对 OUT(NONE) 耗散汇，超出 DBL_MAX 的余量按精确 DBL_MAX 分片顺延至后续拍（每汇每拍至多 1 次步进），最终 <= DBL_MAX 的余量经 IEEE-754 RNE 投影为 double（当 0 < 余量 < 0.5 * DBL_TRUE_MIN 时仍派发 budget = 0.0 而绝不静默跳过回调）。"),
  ("OgmrChannelStep.locus",      "16 字节对齐的实时上下文位置。"),
  ("OgmrChannelStep.sourceTag",  "所属 Run 的 sourceTag。"),
  -- OgmrChannelClose
  ("OgmrChannelClose.channel",    "一等信道句柄（在 ogmrRunRelease 前保持内存有效）。"),
  ("OgmrChannelClose.direction",  "IN 或 OUT。"),
  ("OgmrChannelClose.measureId",  "上下文唯一测度 ID。"),
  ("OgmrChannelClose.conceptId",  "0 = IN 或终端 OUT(NONE) 耗散汇。"),
  ("OgmrChannelClose.reason",     "DEPLETED、BY_WORLD 或 CANCELLED。"),
  ("OgmrChannelClose.paramCount", "已钳制参数个数。"),
  ("OgmrChannelClose.params",     "不可变已钳制参数数组。"),
  ("OgmrChannelClose.locus",      "16 字节对齐的终态上下文位置。"),
  ("OgmrChannelClose.sourceTag",  "所属 Run 的 sourceTag。"),
  -- OgmrLocusMergeEntry
  ("OgmrLocusMergeEntry.locus",  "16 字节对齐的输入分支位置。"),
  ("OgmrLocusMergeEntry.weight", "未归一化的正标量测度权重（无需和为 1）。"),
  -- OgmrDiagnostic
  ("OgmrDiagnostic.code",     "诊断码（1..5）。"),
  ("OgmrDiagnostic.channel",  "触发诊断的信道句柄（ACTIVATION_LIMIT_HIT 时为 NULL）。"),
  ("OgmrDiagnostic.reported", "适配器返回的原始值、增益和或激活上限。"),
  ("OgmrDiagnostic.clamped",  "核心实际生效的消毒后数值。"),
  -- OgmrAdapter
  ("OgmrAdapter.userdata",     "宿主世界不透明指针（ogmrRunCreate 与 ogmrRunRelease 绝不访问）。"),
  ("OgmrAdapter.openChannel",  "必填：返回权威有效带宽 B_eff ∈ [0.0, +INFINITY]。"),
  ("OgmrAdapter.stepChannel",  "必填：返回有限供给或消耗量，取值 [0.0, budget]。"),
  ("OgmrAdapter.closeChannel", "必填：必然送达的信道关闭通知（在此撤销可逆世界调制）。"),
  ("OgmrAdapter.mergeLoci",    "可选：N 元加权重心合并（NULL = 选取最大权重分支）。"),
  ("OgmrAdapter.onDiagnostic", "可选：接收运行时钳制与激活上限诊断通知。")
]

def fieldDocZh (s f : String) : Option String :=
  (fieldDocZhEntries.find? (fun p => p.1 == s!"{s}.{f}")).map Prod.snd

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
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败，或上下文测度 ID 空间（`UINT32_MAX`）耗尽。")])),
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
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、空名称或非法 UTF-8 `name`、非零计数配空 `paramRanges`，或非法 `OgmrRange`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `desc->measureId` 未注册于 `builder`。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`builder` 中已存在精确同名的概念。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败，或上下文概念 ID 空间（`UINT32_MAX`）耗尽。")])),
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
       "若 `conceptId == 0`：`measureId != 0` 且 `paramCount == 0`；若 `conceptId != 0`：`paramCount == concept.paramRangeCount` 且全部 `params[i]` 必须有限（允许负数并将按所声明的 `OgmrRange` 钳制）。若 `concept` 已绑定测度，`measureId` 须为 `0`（继承）或等于 `concept.measureId`；若 `concept` 未绑定测度，`measureId` 必须为非零已注册测度 ID。"],
      [("OGMR_STATUS_OK", "节点添加成功并将 1-based ID 写入 `*outNodeId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、内部节点或未绑定概念节点缺测度、绑定测度冲突、参数个数不符、负/非有限 `threshold` 或 `leak`，或非有限概念参数 `params[i]`。"),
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
       ("OGMR_STATUS_OUT_OF_MEMORY", "步进过程中内存分配失败。核心在派发 `IN` 回调前会预先为 `IN` 步进令牌暂存区保留容量；若在已执行一次或多次适配器回调后发生 OOM，已提交的世界回调效果保持原样，Run 仍保持合法 `ACTIVE` 状态可供查询、重试或调用 `ogmrRunCancel`，且后续重试不会回滚此前已派发的世界副作用。")])),
  ("ogmrRunCancel", (
      "显式取消活跃 Run：直接向所有尚未关闭的 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道派发 `closeChannel(OGMR_CLOSE_REASON_CANCELLED)`（零 `stepChannel`、零级联）并转入 `OGMR_RUN_STATE_CANCELLED`。",
      ["`run != NULL` 且 `run` 处于 `OGMR_RUN_STATE_ACTIVE`。",
       "严禁在 `run` 正在执行的适配器回调内部重入调用。"],
      [("OGMR_STATUS_OK", "全部开放信道已以 `CANCELLED` 关闭，Run 转入 `CANCELLED`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`run == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "`run` 已进入 `FINISHED` 或 `CANCELLED` 终态。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在 `run` 当前回调栈内发生重入调用。")])),
  ("ogmrRunRelease", (
      "销毁 `run` 及其完整 `OgmrChannel` 内存池（`NULL` 安全空操作）。绝不调用任何适配器回调；若开放信道需要关闭通知，须先调用 `ogmrRunCancel`。严禁在 `run` 当前回调栈内调用；若违反，核心强制执行防御性空操作，保持 `run` 及其信道内存池完好无损。",
      ["`run` 可为 `NULL`；严禁在 `run` 当前回调栈内调用（若违反，核心强制执行防御性空操作，保持 `run` 及其信道内存池完好无损）。"],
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

def stabilityTierZhEntries : List (String × (String × String × String × String)) := [
  ("tier0", ("Tier 0（1.0 后冻结）",  "`theory.zh-CN.md`",    "理论研究者、形式化验证者、内核架构师", "纯连续数学核心与离散逼近桥接；零 TCB；数学形式化定型并发布 1.0 后冻结。")),
  ("tier1", ("Tier 1（高度稳定）",    "`runtime.zh-CN.md`",   "世界设计者、适配器作者、运行时使用者", "离散操作模型、信道角色与世界协作指南；零 TCB；全量示例无关通用定理证明。")),
  ("tier2", ("Tier 2（核心稳/可扩展）", "`interface.zh-CN.md`", "各语言绑定作者与上层扩展设计者",       "语言无关最小核心接口 + 经降阶证明的作者层/语法糖扩展，附显式宿主 TCB 清单。")),
  ("tier3", ("Tier 3（语言绑定 ABI）", "`c-api.zh-CN.md`",     "C11 / FFI 集成开发者",               "Tier 2 向 `ogmr.h` 与 64 位 ABI `_Static_assert` 的机械投影，附显式 ABI/宿主 TCB 清单。"))
]

def stabilityTierZh (k : String) : Option (String × String × String × String) :=
  (stabilityTierZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def versioningTrackZhEntries : List (String × (String × String × String × String)) := [
  ("specBaseline", (
      "协议与规范基线（`spec/*.md`、`spec/schemas/`）",
      "`MAJOR.MINOR`（如 `0.9`、`1.0`、`1.1`、`2.0`）",
      "**`MAJOR`**：Tier 0–3 任一层的破坏性语义或 ABI 变更；**`MINOR`**：Tier 0–1 兼容语义/性质变更并影响 Tier 2–3，或 Tier 2–3 新增向后兼容 API/扩展/语法糖（保持 Tier 0 冻结）。",
      "四层规范同步推进，并将下方两类独立修订位清零（`F = 0`、`P = 0`）。")),
  ("formalPatch", (
      "形式化证明套件（`formal/` 与规范文字勘误）",
      s!"`MAJOR.MINOR.F`（当前 `{formalVersionString}`，记录于 `formal/lakefile.toml` 与规范页脚）",
      "强化或新增 Lean 4 定理、重构证明、升级 Lean 工具链、加固 `SpecGen` 门禁或修复文档/翻译勘误（**零规范语义变更、零 ABI 变更**）。",
      "与原生实现解耦：**不触碰** `native/` 与 `ogmr.h`。")),
  ("implPatch", (
      "原生实现与 C11 表面（`native/` 与 `ogmr.h`）",
      "`MAJOR.MINOR.P`（`OGMR_VERSION_MAJOR` / `MINOR` / `PATCH`，12 位 `P`）",
      "原生实现 bug 修复、性能优化、分配器/编译器兼容修复或头文件非 ABI 注释/宏卫生修补（**零语义变更、零 ABI 变更**）。",
      "与形式化套件解耦：**不触碰** `formal/` 与 `spec/*.md`（Gate 3A 仅锁定 `MAJOR` 与 `MINOR`）。"))
]

def versioningTrackZh (k : String) : Option (String × String × String × String) :=
  (versioningTrackZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def theoryToRuntimeZhEntries : List (String × (String × String × String)) := [
  ("conduit", (
      "内部保守传输管（$B \\in (0, +\\infty]$）",
      "零延迟边（$B = +\\infty$）在 Stage 1 同步解算；有限带宽内部管道（`IntBuf`，$B < +\\infty$）在 Stage 2 按因果秩推进。",
      "常定流入下与连续解完全恒等（`Refill-Then-Slice`）；变速率流入满足 $(I_{\\max} - I_{\\min})\\Delta\\tau$ 误差界；零延迟环要求严格压缩（$< 1$）。")),
  ("boundaryIn", (
      "开放系统边界注入通量 $J_{\\text{in}}(t)$",
      "由无概念且总内部入度为 $0$ 的节点自动推导 `IN` 供给信道，首拍按规范拓扑序开启（当各入口拓扑签名互异时满足图同构等变性；相同签名按节点索引稳定打破平局）。",
      "适配器每拍供给有限测度 $\\le B_{\\text{eff}}\\Delta\\tau$；返回 $B_{\\text{eff}} = 0$ 时立即以 `BY_WORLD` 关闭，根除僵尸运行态。")),
  ("boundaryOut", (
      "开放系统三出口边界算子（$\\mu_{\\text{flow}}, c, \\mu_{\\text{match}}, \\mu_{\\text{rest}}$）",
      "`OUT(concept)` 世界动作信道，携带 `(measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`；开放期密封 $q_{\\text{after}}$，支持 $B_{\\text{eff}} = 0$ 休眠唤醒。",
      "每拍精确守恒；开放期密封消除跳变不连续性；在有限带宽、消耗有界（$0 \\le c \\le (1 - W_{\\text{flow}})\\,\\text{sliceQty}$）且单次单位增益碰撞（$g = 1$）的关闭步中，超额释放量满足 $0 \\le P - q_{\\text{after}} \\le (1 - W_{\\text{flow}}) B\\Delta\\tau$（$O(\\Delta\\tau)$ 单步边界误差界）；提前排空在精确时刻 $Q / B$ 结算。")),
  ("dissipation", (
      "开放系统守恒补集 / 耗散通量 $\\Phi_{\\text{diss}}(t)$",
      "不可拒绝终端 `OUT(NONE)` 耗散汇（`conceptId = none`），按流来源在 Stage 2 末合并（每信道每拍至多 1 次 `stepChannel`）。",
      "保证 `FINISHED` 时严格零持仓闭合（`held = 0`）；适配器依 `locus` 观测并具象化放热/余波/退款，但不可拒绝或拖延。")),
  ("lif", (
      "连续 LIF 累积器（$\\text{decay}(\\gamma t)$ 与首次跨阈 $\\tau_0$）",
      "Core IR `.lif` 节点按 `DecayModel` 参数化（浮点实现采用解析指数核 $e^{-\\gamma\\Delta\\tau}$，Lean 4 采用精确有理数 Padé `[0/3]` `defaultDecayModel`），支持 `FIXED` 与 `EXACT_SUBSTEP` 两种步内跨阈模式及相对 `quantumEpsilon` 微尘刷出。",
      "Padé `[0/3]` 在正实轴上保持正值并单调趋于零，局部单步截断误差 $\\le (\\gamma\\Delta\\tau)^4 / 24$；`EXACT_SUBSTEP` 对 $\\gamma \\le 0$ 精确解析求解跨阈，对 $\\Delta\\tau > 0$、$\\text{amt} > 0$、$\\gamma > 0$ 且 $\\text{evalAt}(0) < \\Theta \\le \\text{evalAt}(\\Delta\\tau)$ 在所配置 `DecayModel` 上产出 32 步有理数求值器端点夹逼区间（宽度 $\\Delta\\tau / 2^{32}$），向下游传播 $\\Delta\\tau_{\\text{rem}} = \\Delta\\tau - \\tau_0$；微尘刷出尺度不变。")),
  ("causalWave", (
      "多级连续系统同步耦合演化",
      "Stage 2 凝聚 DAG 因果秩波推进（`OutCh(u) < IntBuf(u→v) < OutCh(v)`），对有限带宽内部边与有限带宽 `OUT(concept)` 信道采用每拍至多步进一次调度（已步进有限边或信道上的后续到达缓冲至下一拍；压缩零延迟反馈环上的无限带宽 `OUT(concept)` 信道在 `quantumEpsilon` 与 `maxActivationsPerStep` 守卫下同步迭代）。",
      "常定流入二级串联管道严格满足半群不变性，跨强连通分量边严格按凝聚 DAG 最小键调度；含环反馈在每条有限带宽边与有限带宽 `OUT(concept)` 信道常规 Stage-2 派发每拍至多步进一次（除任意 Stage-0 唤醒外）及 `maxActivationsPerStep` 守卫下确定性推进。"))
]

def theoryToRuntimeZh (k : String) : Option (String × String × String) :=
  (theoryToRuntimeZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def operationalRoleZhEntries : List (String × (String × String × String)) := [
  ("roleIn", (
      "`IN` 供给信道（`conceptId = none`）",
      "首拍按规范拓扑序自动开启，持续向流图注入外部测度直至关闭。",
      "自主裁定 $B_{\\text{eff}} \\in [0, +\\infty]$（$0$ 立即关闭）；供给 $[0, B_{\\text{eff}}\\Delta\\tau]$；可更新 `locus`、唤醒或关闭。")),
  ("roleOutConcept", (
      "`OUT(concept)` 世界动作信道（`conceptId = some c`）",
      "测度抵达世界动作节点时开启，借助 `StreamKey` 跨拍持久复用；承载不可逆转移、成对可逆调制或 $B_{\\text{eff}} = 0$ 休眠托管。",
      "裁定 $B_{\\text{eff}} \\in [0, +\\infty]$；消耗 $[0, \\text{budget}]$；报告 $0..N$ 条无量纲 `match` 增益；可更新 `locus`、关闭（解封 $q_{\\text{after}}$）或经 1-bit 信号唤醒。")),
  ("roleOutNone", (
      "终端 `OUT(NONE)` 耗散汇（`conceptId = none`）",
      "承接次马尔可夫余量、转换损耗、LIF 漏出、未连边 `MATCH`/`REST` 溢出与死态刷出；每拍每汇至多合并步进 1 次。",
      "只读观测与环境具象化（放热、火花、溢出、退款）；**不可**设定带宽、拒绝、添加命中、修改位置、唤醒或关闭。"))
]

def operationalRoleZh (k : String) : Option (String × String × String) :=
  (operationalRoleZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def interfaceProfileZhEntries : List (String × (String × String × String)) := [
  ("coreMinimal", (
      "核心最小接口（Core Minimal）",
      "`Context`、`Lexicon` 注册与无套利构建、直接 `FlowGraph` 编译、`Run` 生命周期（`Create`、`Step`、`Cancel`、`Release`、`GetState`）、一等 `Channel`（`GetRun`、`Wake`）以及 `Adapter` 回调与作用域令牌。",
      "所有语言绑定必须实现的规范核心；进入 1.0 后保持长期稳定。")),
  ("stdAuthoring", (
      "标准作者层扩展（Standard Authoring）",
      "多源 `LexiconImport`（菱形幂等）、可复用 `Pattern` 子图（允许 0 个自动 `IN`）与多实例 `Composition` 连线组合。",
      "经 Lean（`OGMR.Interface.Authoring`）证明无损降阶至 Core IR，运行期零来源 ID 泄露。")),
  ("futureSugar", (
      "未来便利与领域语法糖（Future Sugar）",
      "更高层构建器、批处理辅助、强类型封装及各语言惯用简化 API。",
      "准入前必须在 Lean 中实例化 `extension_lowering_soundness` 证明降阶完备性。")),
  ("deferredNonCore", (
      "搁置的非核心扩展（JSON 与只读查询）",
      "JSON 数据交换 Schema/辅助库（`ogmr_json.h`、`spec/schemas/*.json`、`spec/vectors/*.json`）以及词典/图的只读反射查询接口（如按名查 ID 与结构自省）。",
      "明确不属于形式化核心；待核心定型后再以同等优先级独立纳入 Lean 形式化与生成流水线。"))
]

def interfaceProfileZh (k : String) : Option (String × String × String) :=
  (interfaceProfileZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def abstractObjectZhEntries : List (String × (String × String × String)) := [
  ("Context",        ("Context", "核心", "持有分配器策略、`maxActivationsPerStep`/`quantumEpsilon` 守卫及上下文全局测度/概念 ID 命名空间。")),
  ("Lexicon",        ("Lexicon", "核心", "不可变无套利词典，内置规范四元全源最优转换路由；支持多线程无锁共享读取。")),
  ("Graph",          ("Graph",   "核心", "不可变已编译 Core IR 可执行图（$\\ge 1$ 自动 `IN` 入口）；支持多线程无锁共享读取，由活跃 Run 内部保活。")),
  ("Run",            ("Run",     "核心", "单持有者可变运行时实例；零回调 `Create`/`Release`；严格按 Run 非重入。")),
  ("Channel",        ("Channel", "核心", "所属 `Run` 内存池持有的一等边界信道身份（`Run` 释放前始终有效；$O(1)$ 查所属 `Run`；无独立引用计数）。")),
  ("CallbackTokens", ("OpenScope / StepScope / LocusSink", "核心", "非拥有作用域令牌仅在签发上下文的所属适配器回调栈帧内有效。")),
  ("Pattern",        ("Pattern", "作者扩展", "不可变可复用纯子图 $G = (V, E)$（允许 0 个自动 `IN` 入口）；支持多线程无锁共享读取。")),
  ("Builders",       ("Lexicon / Pattern / Composition Builders", "作者扩展", "单持有者可变暂存构建器，Build 后保持完整可继续复用；跨线程共享需外部同步。"))
]

def abstractObjectZh (k : String) : Option (String × String × String) :=
  (abstractObjectZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def abstractStatusZhEntries : List (String × String) := [
  ("ok",               "操作成功。"),
  ("invalidArgument",  "缺少必填输入、空名称、越界或非有限标量、$B \\le 0$、负/非有限 $\\Delta\\tau$、跨上下文资产或哨兵 0 ID。"),
  ("invalidState",     "回调令牌已过期、终态 `Run`（`FINISHED`/`CANCELLED`）、信道已关闭，或在 `IN` / 终端 `OUT(NONE)` 上调用受限操作。"),
  ("validationFailed", "词典存在套利环、次马尔可夫权重和 $> 1$、测度转换不可达、非压缩零延迟环，或缺少自动 `IN` 入口。"),
  ("alreadyExists",    "同一词典命名空间内名称重复，或原子 `Import` 中不同 ID 占用相同名称。"),
  ("reentrantCall",    "在某 `Run` 正在执行适配器回调期间对其自身发起 `Step`、`Cancel` 或 `Wake`，或在同线程分配器回调中重入可变构建器。"),
  ("notFound",         "未知非零测度、概念、节点或实例 ID（或查询扩展中未找到符号）。"),
  ("outOfMemory",      "底层内存分配器无法满足内存分配请求。")
]

def abstractStatusZh (k : String) : Option String :=
  (abstractStatusZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def abstractScopedZhEntries : List (String × (String × String × String × String)) := [
  ("openSetLocus", ("允许", "允许", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("openClose",    ("允许（以 `BY_WORLD` 关闭）", "允许（跳过 step 直交 `REST`）", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("stepSetLocus", ("允许", "允许", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("stepAddMatch", ("`INVALID_STATE`", "允许（有限增益 $\\ge 0$）", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("stepClose",    ("允许（以 `BY_WORLD` 关闭）", "允许（解封 $q_{\\text{after}}$）", "`INVALID_STATE`", "`INVALID_STATE`")),
  ("locusWrite",   ("不适用（仅 `mergeLoci`）", "不适用（仅 `mergeLoci`）", "不适用（仅 `mergeLoci`）", "`INVALID_STATE`"))
]

def abstractScopedZh (k : String) : Option (String × String × String × String) :=
  (abstractScopedZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def abstractFirewallZhEntries : List (String × (String × String × String)) := [
  ("bwClamped",   ("`openChannel` 返回有效带宽 $B_{\\text{eff}}$", "`NaN` 或 $< 0$", "钳制为 $0$（自动 `IN` 立即以 `BY_WORLD` 关闭）")),
  ("supClamped",  ("`IN` `stepChannel` 返回供给量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$")),
  ("consClamped", ("`OUT(concept)` `stepChannel` 返回消耗量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$")),
  ("matchClamp",  ("单步累计 `AddMatch` 增益", "同拍增益和 $\\sum g_k > 1$", "按比例归一化使总和为 $1$，保持两两比值不变")),
  ("actLimit",    ("同步级联 / 波推进激活次数", "达到 `maxActivationsPerStep` 上限且仍有未完成波次工作", "剩余就绪令牌与 LIF 节点完好顺延至下一拍"))
]

def abstractFirewallZh (k : String) : Option (String × String × String) :=
  (abstractFirewallZhEntries.find? (fun p => p.1 == k)).map Prod.snd

def worldPatternCardZhEntries : List (String × (String × String × String)) := [
  ("sc1", ("转换菱形与限流传感", "全源最优 `fire → mana → ice`、持久 `StreamKey`、限流 $B < I$", "$B = +\\infty$ 与 $B = 10^6$ 完全一致；$1\\times 1, 2\\times 0.5, 4\\times 0.25$ 及 $\\Delta\\tau = 0$ 切步恒等。")),
  ("sc2", ("弹道载体、穿透与引爆", "有限带宽飞行信道（`FLOW` 光环、`MATCH` 穿透、`REST` 引爆/自环）", "裸弹道、多目标穿透、最大射程与部分阈值引爆全量 100 精确守恒。")),
  ("sc3", ("休眠托管与无载荷唤醒", "共享 LIF 池（$\\Theta = 100$）→ 休眠 $B_{\\text{eff}} = 0$ 托管 + 1-bit `Wake`", "等待期零轮询；成交（`100`）、取消退款 `(60, 40)`、筹款不足死态刷出（`60`）全验证。")),
  ("sc4", ("蓄能激光与步内跨阈", "`.lif`（$\\Theta = 30, \\gamma = 0.1$）→ `IntBuf(B = 10)` → `OUT`（`FIXED` vs `EXACT_SUBSTEP`）", "自动推导 `topologyBandwidth = 10`；`IN` 关闭后继续排空；跨空管零开关抖动（`opens = 1`）。")),
  ("sc5", ("压缩反馈回声环", "分流路由器 `N_A`（$w = 1/2$ 至 `N_Pulse`，$w = 1/2, B = 20$ 至 LIF `N_B`（$\\Theta = 10, \\gamma = 0$）并回馈至 `N_A`）", "确定性回声序列 `[50, 5, ..., 5]`（`absorbed = 95`），Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）。")),
  ("sc6", ("可逆护盾、破碎与回滚", "持续维持费（`10/s`）+ `REST` 破碎反噬 vs `Cancel` 回滚", "自然耗尽 `DEPLETED`（`0` 反噬）、`Wake` 击碎（`30` 反噬）、`Cancel` 回滚（`status = cancelled`、`shieldActive = false`、`upkeep = 20`、`0` 反噬、`reason = cancelled`）。")),
  ("sc7", ("双源符合门与防刷漏出", "双源（`spirit` + `lifespan`）→ 共享漏积分门（$\\Theta = 90, \\gamma = 0.5$）", "单源稳态 $I/\\gamma < \\Theta$ 永不误触发；错峰 $\\Delta t = 0.5$ 触发（`90`），$\\Delta t = 5$ 漏出归零。"))
]

def worldPatternCardZh (k : String) : Option (String × String × String) :=
  (worldPatternCardZhEntries.find? (fun p => p.1 == k)).map Prod.snd

/-! ## 6B. Chinese Translations for CompCert-Style Audited TCB Boundary Obligations -/

def tcbObligationZhEntries : List (String × String) := [
  ("Host memory allocator & thread-safe immutable handle sharing",
   "宿主内存分配器与不可变句柄的无锁跨线程共享"),
  ("Atomic refcount & lock-free concurrent read sharing",
   "原子引用计数与不可变资产的跨线程无锁共享读取"),
  ("Internal reference retention across arbitrary release orders",
   "依赖对象内部保活与任意释放顺序的内存安全"),
  ("Raw handle arena memory validity until `Run.Release` and $O(1)$ direct owning-Run lookup",
   "裸信道句柄在所属 `Run.Release` 前的内存池有效性及 $O(1)$ 直接所属 Run 查找"),
  ("Stack-frame host pointer/reference lifetime enforcement for scoped callback tokens",
   "回调栈帧内作用域令牌宿主指针/引用的瞬时生命周期约束"),
  ("NULL pointer & IEEE-754 `NaN`/`±INFINITY` input rejection",
   "空指针与 IEEE-754 `NaN`/`±INFINITY` 非法标量输入拒绝"),
  ("Host allocator `malloc`/`realloc` failure returns `OUT_OF_MEMORY` cleanly",
   "宿主分配器 `malloc`/`realloc` 失败时无损坏地返回 `OUT_OF_MEMORY`"),
  ("IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT`",
   "非有限 IEEE-754 `gain` 以 `INVALID_ARGUMENT` 严格拒绝"),
  ("IEEE-754 `NaN` bandwidth sanitized to `0`",
   "IEEE-754 `NaN` 带宽返回值消毒钳制为 `0`"),
  ("IEEE-754 `NaN`/`±INFINITY` supply sanitized to `0`",
   "IEEE-754 `NaN`/`±INFINITY` 供给返回值消毒钳制为 `0`"),
  ("IEEE-754 `NaN`/`±INFINITY` consumption sanitized to `0`",
   "IEEE-754 `NaN`/`±INFINITY` 消耗返回值消毒钳制为 `0`"),
  ("Output-pointer clearing to NULL / 0 on function entry",
   "全部输出句柄/ID 指针在函数入口先清零为 `NULL` / `0`"),
  ("NULL-safe release no-ops and order-independent internal refcounting",
   "`NULL` 安全释放空操作与无序释放下的内部引用计数保活"),
  ("Alignment >= max(16, alignof(max_align_t)) bytes for non-empty OgmrBytesView locus slices",
   "非空 `OgmrBytesView` 位置视图满足至少 `max(16, alignof(max_align_t))` 字节（64 位平台 16 字节）对齐"),
  ("Count-before-pointer span validation (count == 0 || ptr != NULL)",
   "计数在前数组视图（`count == 0 || ptr != NULL`）校验"),
  ("Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime",
   "自定义 `OgmrAllocator` 三回调完整性、2 的幂对齐、非零尺寸与 `userdata` 生命周期约束"),
  ("C11 macro, enum and layout assertions plus typed export and callback signature checks",
   "C11 宏、枚举和布局静态断言以及导出函数和回调的类型化签名检查"),
  ("Host NULL-pointer validation, IEEE-754 NaN/Inf screening, and OOM handling",
   "宿主空指针校验、IEEE-754 `NaN`/`Inf` 过滤与内存不足（OOM）安全返回"),
  ("UTF-8 OgmrStringView length resolution (OGMR_STRLEN) and non-empty check",
   "UTF-8 `OgmrStringView` 长度解析（`OGMR_STRLEN`）与非空校验"),
  ("Stack-frame C pointer lifetime enforcement for scoped callback contexts",
   "回调栈帧内作用域上下文 C 指针的瞬时生命周期约束"),
  ("Raw OgmrChannel arena memory validity until ogmrRunRelease and O(1) owning-Run pointer lookup",
   "裸 `OgmrChannel` 句柄在所属 `ogmrRunRelease` 前的内存池有效性及 $O(1)$ 所属 Run 指针查找"),
  ("Host runtime callback dispatch pushes/pops the owning Run on the per-Run active callback stack across every callback entry and exit",
   "宿主运行时回调派发在每次适配器回调入口与出口精确压栈/出栈所属 Run 的活跃回调栈")
]

def tcbGateLabelZh : OGMR.Spec.Attr.TcbGate → String
  | .gate3aC11Abi     => "门禁 3A（C11 ABI 检查）"
  | .gate4Conformance => "门禁 4（宿主一致性测试套件）"

def zeroTcbForbiddenTokensZh : List String :=
  ["门禁", "门禁 3A", "门禁 4", "受审", "可信计算基", "宿主义务", "宿主边界义务",
   "宿主绑定", "原生绑定", "信任绑定", "绑定层", "回调栈", "嵌入实现", "宿主实现",
   "宿主运行时", "abi 义务"]

def tcbObligationZhKeys : List String := tcbObligationZhEntries.map Prod.fst

def tcbObligationZh (k : String) : Option String :=
  (tcbObligationZhEntries.find? (fun p => p.1 == k)).map Prod.snd

/-! ## 7. Localized Chrome & Structural Headings for All 5 Documents (`SpecDocStrings`) -/

structure SpecDocStrings where
  -- Shared
  tocHeading            : String
  fmtDetailsExample     : String → String → String
  fmtDetailsDef         : String → String → Nat → String
  fmtDetailsUnit        : String → Nat → String
  lblVerifiedProps      : String
  lblMainTheorem        : String
  lblFormalBacking      : String
  lblProvenBy           : String
  lblAuditedTcb         : String
  colFormalBacking      : String
  kindStructure         : String
  kindInductive         : String
  kindTheorem           : String
  kindDef               : String
  kindClass             : String
  verifHeading          : String
  verifColMetric        : String
  verifColValue         : String
  verifSpecUnits        : String
  verifTierBreakdown    : String
  verifTcbBreakdown     : String
  verifUserThms         : String
  verifAxioms           : String
  verifAxiomsNone       : String
  verifAbiCheck         : String
  verifAbiCheckVal      : String
  autoGenFooter         : String
  fmtFooterWithAxioms   : String → String
  colonSep              : String
  fmtSpecUnitsSummary   : Nat → Nat → Nat → Nat → String
  fmtTierBreakdown      : Nat → Nat → Nat → Nat → String
  fmtTcbBreakdown       : Nat → Nat → String
  fmtStructSubtitle     : String → Nat → Nat → Nat → String
  -- CompCert-style TCB inventory chrome
  tcbHeading            : String
  tcbZeroTier01Note     : String
  tcbColScope           : String
  tcbColObligation      : String
  tcbColGate            : String
  fmtTcbGateTag         : String → String
  fmtScopeOverflow      : String → Nat → String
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
  readmeVerHeading      : String
  readmeVerIntro        : String
  colVerTrack           : String
  colVerFormat          : String
  colVerRule            : String
  colVerCoupling        : String
  readmeVerMilestone    : String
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
  runtimeScenariosNote  : String
  runtimePatternsHead   : String
  colPatternName        : String
  colCoreMech           : String
  colVerifiedOut        : String
  colIllustratesThms    : String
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
  ifaceSec6TcbHeading   : String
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
  capiSec8TcbHeading    : String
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
  , fmtDetailsExample    := fun kLbl nm => s!"说明性 Lean 4 示例定理（{kLbl} <code>{nm}</code>）"
  , fmtDetailsDef        := fun kLbl nm nProps => s!"形式化 Lean 4 规范（{kLbl} <code>{nm}</code> + {nProps} 条已证明性质定理）"
  , fmtDetailsUnit       := fun nm nExtra =>
      if nExtra == 0 then s!"形式化 Lean 4 证明（定理 <code>{nm}</code>）"
      else s!"形式化 Lean 4 证明（主定理 <code>{nm}</code> + {nExtra} 条附属性质定理）"
  , lblVerifiedProps     := "**已验证性质（Lean 4 定理）**"
  , lblMainTheorem       := "主定理"
  , lblFormalBacking     := "**形式化支撑 / TCB**"
  , lblProvenBy          := "已证明"
  , lblAuditedTcb        := "受审 TCB"
  , colFormalBacking     := "形式化支撑"
  , kindStructure        := "结构"
  , kindInductive        := "归纳类型"
  , kindTheorem          := "定理"
  , kindDef              := "定义"
  , kindClass            := "类型类"
  , verifHeading         := "形式化验证摘要"
  , verifColMetric       := "验证维度"
  , verifColValue        := "内核反射实测结果"
  , verifSpecUnits       := "规范单元与证明（`Def` / `Unit` / `Prop` / `Example`）"
  , verifTierBreakdown   := "分层规范条目分布（Theory / Runtime / Interface / 示例）"
  , verifTcbBreakdown    := "CompCert 式受审 TCB 边界（Tier 0–1 / Tier 2 / Tier 3）"
  , verifUserThms        := "具源码位置且排除投影及生成名称的定理（公开 / 全部）"
  , verifAxioms          := "基础公理集合"
  , verifAxiomsNone      := "仅标准逻辑内核（无额外公理）"
  , verifAbiCheck        := "C11 二进制 ABI 校验"
  , verifAbiCheckVal     := s!"`_Static_assert` 校验宏值、{allEnums.length} 个枚举的取值与宽度以及 64 位平台上 {allStructs.length} 个结构体的布局。严格编译器诊断下的类型化函数指针检查校验 {allFunctions.length} 个导出函数签名（`CheckFn_`）和 {allCallbackTypedefs.length} 个回调签名（`CheckCb_`）。"
  , autoGenFooter        := s!"本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v{formalVersionString}`）直接反射已编译的 Lean 4 四层内核环境自动生成。"
  , fmtFooterWithAxioms  := fun ax => s!"本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v{formalVersionString}`）直接反射已编译的 Lean 4 四层内核环境自动生成（基础公理集合：{ax}）。"
  , colonSep             := "："
  , fmtSpecUnitsSummary  := fun nDef nUnit nProp nEx => s!"`{nDef}` 定义 + `{nUnit}` 定理单元 + `{nProp}` 性质定理（外加 `{nEx}` 组非规范示例）"
  , fmtTierBreakdown     := fun t r i ex => s!"`{t}` / `{r}` / `{i}` / `{ex}`"
  , fmtTcbBreakdown      := fun t2 t3 => s!"Tier 0–1: `0`（严格零 TCB） / Tier 2: `{t2}` 项宿主边界义务 / Tier 3: `{t3}` 项 ABI 与宿主边界义务"
  , fmtStructSubtitle    := fun doc sz al pad => s!"{doc} 64 位二进制布局：`sizeof = {sz}`、`alignof = {al}`、填充字节 = `{pad}`。"
  , tcbHeading           := "受审计可信计算基（CompCert 式 TCB 边界清单）"
  , tcbZeroTier01Note    := "> **Tier 0 与 Tier 1 的显式 TCB 义务为零**。内核在所列前提下验证 `@[ogmr_prop]` 的形式命题，审计检查定理引用、来源层级及公理依赖。审计无法保证文字和表格涵盖全部运行时行为。"
  , tcbColScope          := "涉及对象 / API"
  , tcbColObligation     := "宿主 / ABI 边界义务"
  , tcbColGate           := "验证门禁"
  , fmtTcbGateTag        := fun g => s!"TCB（{g}）"
  , fmtScopeOverflow     := fun head3 total => s!"{head3} 等共 {total} 项"
  -- 1. spec/README.zh-CN.md
  , readmeTitle          := s!"OGMR 规范体系导读（v{versionString}）"
  , readmeSubtitle       := "> 开放图测度运行时（Open Graph Measure Runtime）——连续优先理论、离散运行时、抽象接口与 C11 ABI 四层规范总览"
  , readmeIntro          := "OGMR 将**纯连续数学核心**、**面向使用者的离散运行时与世界协作模型**、**语言无关抽象接口与扩展准入契约**以及**具体 C11 二进制 ABI** 清晰分离为四层单向依赖规范（`Theory → Runtime → Interface → Bindings`）。每层均以 Lean 4 `Definition + Properties` 形式化模块为单一真值源并由 `ogmr_spec_gen` 自动生成。"
  , readmeMapHeading     := "四层架构与演进边界"
  , readmeDiagram        := "```text\n┌── Tier 0: theory.zh-CN.md ──────────────────────────── [1.0 后冻结 · 0 TCB]\n│   纯连续核心理论与离散逼近桥接（传输管 + 三出口边界算子）\n└─────────────────────────┬───────────────────────────────────────────────────\n                          │  连续 → 离散采样与收敛桥接\n                          ▼\n┌── Tier 1: runtime.zh-CN.md ─────────────────────────── [高度稳定 · 0 TCB]\n│   离散运行时、信道角色（IN / OUT(concept) / OUT(NONE)）与世界协作指南\n└─────────────────────────┬───────────────────────────────────────────────────\n                          │  语言无关抽象接口与扩展降阶契约\n                          ▼\n┌── Tier 2: interface.zh-CN.md ───────────────────────── [核心稳 / 可扩展 · 显式 TCB]\n│   最小核心接口、Pattern/Composition 与扩展准入定理\n└─────────────────────────┬───────────────────────────────────────────────────\n                          │  C11 头文件与 64 位二进制 ABI 机械投影\n                          ▼\n┌── Tier 3: c-api.zh-CN.md ───────────────────────────── [C11 绑定 ABI · 显式 TCB]\n│   C11 表面 API（ogmr.h）与 _Static_assert 静态锁定布局\n└─────────────────────────────────────────────────────────────────────────────\n```"
  , readmeTiersHeading   := "按读者角色选择阅读入口"
  , colTier              := "稳定性层级"
  , colDocument          := "规范文档"
  , colAudience          := "目标读者"
  , colFreezePolicy      := "定位与演进边界"
  , readmeVerHeading     := "版本号与演进策略"
  , readmeVerIntro       := "OGMR 采用单一共享的协议/ABI 兼容主锚点（`MAJOR.MINOR`），其下将形式化证明套件修订（`F`）与原生实现修订（`P`）解耦独立演进："
  , colVerTrack          := "产物轨线"
  , colVerFormat         := "版本格式"
  , colVerRule           := "递增规则"
  , colVerCoupling       := "跨层联动"
  , readmeVerMilestone   := "> **1.0 定型里程碑**：当前 `0.9` 为 1.0 前的形式化规范与 C11 ABI 稳定基线；待原生 C++23 引擎实现、真实可执行示例与 Gate 4 宿主一致性测试套件全部完备后统一升级至 `1.0`（规范 `1.0`、形式化套件 `1.0.0`、原生实现 `1.0.0`），届时 Tier 0 数学核心进入长期冻结态。"
  , readmeNonCoreHeading := "非核心搁置模块说明"
  , readmeNonCoreBody    := "- **JSON 数据交换（Schema / 测试向量 / `ogmr_json.h`）** 与 **词典/图只读自省查询接口** 均不属于形式化核心，待核心体系定型后将以同等优先级独立纳入 Lean 验证与自动生成流水线。\n- 现存草稿级 Draft 2020-12 Schema 与 63 组一致性向量位于 `spec/schemas/` 与 `spec/vectors/`，供回归验证使用。"
  -- 2. spec/theory.zh-CN.md
  , theoryTitle          := s!"OGMR 纯连续核心理论规范（v{versionString}）"
  , theorySubtitle       := "> Tier 0（1.0 后冻结 · 纯内核证明）——纯连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近桥接定理"
  , theoryIntro          := "本文档定义 OGMR 内核的**纯连续数学本质**。全部核心性质均首先在连续时间 $t \\ge 0$ 与任意线性有序域上在各自前提下成立，涉及解的比较时假定相应解存在（零外部信任假设），随后在第 5 节严格建立离散步进模拟的精确性与收敛界桥接。\n\n如需了解图拓扑静态校验、Core IR 降阶与 `IN` / `OUT(concept)` / `OUT(NONE)` 信道协作语义，请参阅 [runtime.zh-CN.md](runtime.zh-CN.md)。"
  , theoryScopeNote      := "> **最小数学原语边界（纯内核证明）**：在纯理论层，OGMR 仅包含两类不可再简化的数学对象——**内部保守传输管**（Skorokhod 容量反射 + 词典无套利转换）与**开放系统三出口边界算子**（边界注入与三出口守恒划分）。表面图结构、运行期工程分类（`IN`、`OUT(concept)`、`OUT(NONE)`、`StreamKey`、`Stage 0..3`）与作者层语法糖（`Pattern`、`Composition`、`Import`）均严格位于下游层级。"
  , theorySec1Heading    := "1. 封闭测度词典与李雅普诺夫估值理论"
  , theorySec1Intro      := "封闭词典刻画运行时允许出现的所有标量测度、参数区间与有向耗散转换网络，通过全局无套利充要条件保证多跳转换的李雅普诺夫估值单调不增（输出与耗散之和 ≤ 输入），并确定唯一规范的全源最优路由。"
  , theorySec2Heading    := "2. 连续保守传输管与 Skorokhod 反射变分理论"
  , theorySec2Intro      := "任意线性有序域上的 Skorokhod 唯一性与容量单调性以解存在为前提。对一般可接受流入，完备有序域（如 ℝ）保证存在性。有限阶跃或有限分段常定流入可直接构造解。下文给出常定流入闭式解。"
  , theorySec3Heading    := "3. 连续漏积分发放（LIF）动力学"
  , theorySec3Intro      := "基于连续指数衰减半群 `ExpSemigroup`，连续 LIF 累积器在全部 $t \\ge 0$ 上满足精确守恒、乘法半群律、稳态防刷上限 $I / \\gamma$ 以及首次跨阈 $\\tau_0$ 瞬时切分守恒。"
  , theorySec4Heading    := "4. 开放系统三出口边界算子与全局热力学定律"
  , theorySec4Intro      := "开放系统与外部世界的一切测度交换均遵循统一三出口边界方程与密封缓冲律；与无套利估值联合后，在任意连续时刻推出全系统全局热力学第一+第二定律。"
  , theorySec5Heading    := "5. 连续到离散的精确性与收敛桥接定理"
  , theorySec5Intro      := "以下桥接定理严格界定离散步进模拟（步长 $\\Delta\\tau \\ge 0$）与连续核心理论之间的关系：涵盖先注水后切片精确性、变速率流入夹逼界、Padé `[0/3]` 正实轴单调阻尼（0 < R(x) ≤ 1，x → ∞ 时趋于零）、局部单步误差 O(x⁴) 与固定时段常系数情形下的全局三阶精度，以及碰撞关闭步的 $O(\\Delta\\tau)$ 收敛界。"
  -- 3. spec/runtime.zh-CN.md
  , runtimeTitle         := s!"OGMR 运行时语义与世界协作指南（v{versionString}）"
  , runtimeSubtitle      := "> Tier 1（高度稳定 · 纯内核证明）——离散步进模型、信道角色分类、示例无关通用定理与参考场景"
  , runtimeIntro         := "本文档面向**世界设计者、适配器开发者与运行时使用者**，说明如何将 [theory.zh-CN.md](theory.zh-CN.md) 中的连续数学核心落地到离散帧步进引擎中，以及宿主世界如何通过概念适配器安全、正交地与内核协作。内核在各自前提下验证 `@[ogmr_prop]` 形式命题；文字说明规范，定理覆盖范围以实际命题为准。第 5 节提供七组说明性参考场景。\n\n如需了解跨语言抽象接口与扩展准入规则，请参阅 [interface.zh-CN.md](interface.zh-CN.md)；具体原生二进制 ABI 绑定请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。"
  , runtimeSec1Heading   := "1. 运行时心智模型与连续—离散对照"
  , runtimeSec1Intro     := "真实仿真与游戏世界按离散时间步 $\\Delta\\tau$ 推进，且外部事件（命中、击碎、取消）发生在有限帧边界上。为便于使用者理解并清晰标明与连续理想的偏移，运行时将理论层的两个数学原语展开为清晰的信道角色与四阶段确定性流水线。"
  , runtimeDiagram       := "```text\n        ┌── 宿主世界 W\n        │\n        │  Stage 1: IN 供给（0 <= amt <= B_eff * dTau）\n        ▼\n  ┌ ··▶ ├── Core IR（.router / .lif / .worldOut）\n  ·     │\n  ·     ├── Stage 2 末合并（每拍至多 1 次）· OUT(NONE)\n  ·     │     └──▶ 不可拒绝耗散汇（放热 / 火花 / 溢出 / 退款）\n  ·     │\n  ·     └── Stage 2: 因果秩波 · OUT(concept)\n  ·           └──▶ 世界动作 / 可逆调制（open / step / match / close）\n  ·                 │\n  └·················┘  1-bit Wake（下拍 Stage 0 以 dTau = 0 结算）\n```"
  , runtimeCorrHeading   := "1.1 连续核心理论与离散运行时对照表"
  , colContPrim          := "Tier 0 连续理论原语"
  , colRuntimeReal       := "Tier 1 离散运行时实现"
  , colExactDev          := "精确一致性与离散偏移"
  , runtimeSec2Heading   := "2. 表面流图校验、Core IR 降阶与拓扑带宽"
  , runtimeSec2Intro     := "编译期校验纯有向多重图 $G = (V, E)$ 的带宽、参数个数、绑定测度一致性与零延迟环压缩性，将其无损降阶为三变体 Core IR，并推导规范自动入口顺序（当各入口签名互异时满足图同构等变性）与传递式单位一致拓扑瓶颈带宽。"
  , runtimeSec3Heading   := "3. 操作信道角色与世界—适配器协作模型"
  , runtimeSec3Intro     := "面向使用者时，所有边界交互清晰划分为三类角色：`IN` 供给信道、`OUT(concept)` 动作信道与 `OUT(NONE)` 不可拒绝耗散汇。适配器完全不感知图拓扑，仅凭信道局部元数据驱动世界状态演化。"
  , runtimeRolesHeading  := "3.1 三类边界信道操作角色总览"
  , colChannelRole       := "信道角色"
  , colLifecycleSem      := "生命周期与职责"
  , colAdapterAuth       := "适配器权限边界"
  , runtimeSec4Heading   := "4. 确定性四阶段步进流水线与账本生命周期"
  , runtimeSec4Intro     := "每拍依次处理唤醒、流入、级联、信道传输与终止。跨拍令牌的剩余时长以新拍时长为上限，活动时长以剩余时长为上限。已达阈值的 LIF 节点在待处理令牌消耗激活额度之前发放脉冲。\n\n在 `EXACT_SUBSTEP` 下，连续令牌的活动区间为 `[tickDt - remDt, tickDt - remDt + spanDt]`，脉冲时长为零。剩余时长最大的可调度事件最早发生。事件包括未达阈值的脉冲、跨阈以及输入开始或结束的边界。同一时刻优先处理严格上游没有待处理令牌的节点，再优先处理直接事件。\n\n管道补充时保存原始加权位置。仅当排放量为正（`dq > 0`）且至少两项权重为正时，调用一次 `mergeLoci`。OUT 中继为 FLOW 保留各段排放区间。MATCH 和 REST 在信道未关闭或流信道无积压关闭时保留相同的区间。若有限带宽中继在拍初有连续流余额 `Q > 0`、带宽 `b > 0` 且本拍无新到达量，则排放区间为 `[0, min(tickDt, Q/b)]`。若流提前排空，三个出口均从拍初开始排放。有限带宽的中继在关闭时若需刷出剩余积压量或脉冲，则 MATCH 和 REST 以最后一段排放的终点为时间戳。连续 MATCH 和 REST 即使在关闭时溢出，终端 `dTau` 仍取各段活动排放时长之和，排除间隔。关闭时的剩余时间窗用于调度下游令牌。\n\n若 `openChannel` 在开启 OUT 时立即拒绝，适配器会在任何溢出之前收到 `closeChannel`，且概念信道不会步进。REST 保留按可用时间窗截取的来流区间。未分配的正连续余量按节点、流来源和度量开启或复用同一持久 `OUT(NONE)` 信道。拍末刷出时使用截取后的活动时长，多次补充取最大值。路由脉冲的时长为零，其正终端余量立即依次触发 `openCh`、`stepCh`（`dTau = avail0`）和 `closeCh(.depleted)`。\n\n零耗时拒绝会标记动作节点。若结算耗时和消耗量均为零且 MATCH 有正输出，则 FLOW、MATCH 和 REST 的每个正份额均保留已有访问记录，并将动作节点分别与三个位置配对后去重。这三个位置依次为 `openChannel` 替换前的传入位置、步进前的信道位置和步进后的最终位置。空信道重新补充时更新传入位置。返回已标记的节点或已访问的节点与位置组合时，令牌溢出至 `OUT(NONE)`。不同节点或新位置仍可继续推进。新鲜令牌与返回令牌分别累积，同时到达的流共用跨阈时刻。返回令牌的记录取并集。正的新鲜累积量允许重试，节点排空时清空记录。补充正的新鲜量也允许再次尝试。\n\n有效衰减时长为正时，若 `upstreamLiveFor` 成立，`decayVisit` 对有正累积量且未达阈值的漏出型 LIF 仅扣除模型给出的 `rawDelta`。若上游已枯竭、相对微尘阈值为正且余量低于该阈值，则清空全部累积量。"
  , runtimeSec5Heading   := "5. 说明性世界建模参考场景（非规范示例）"
  , runtimeSec5Intro     := "以下七组端到端世界场景演示 OGMR 在典型游戏与仿真模式中的组合用法，所有场景本身也在 Lean 4 内核中机器验证通过。"
  , runtimeScenariosNote := "> **非规范说明性示例**：本节七组场景仅作为世界建模教学参考，不承担任何规范条文的唯一验证职责。第 5.1 节中的具体场景数值结果均由下方对应的 `Examples.lean` 示例定理直接证明，而最右列引用第 1–4 节中与之相关的通用 Tier 0–1 定理（由 `SpecGen` 校验其模块归属、层级上限与公理纯净度）。"
  , runtimePatternsHead  := "5.1 七大参考场景与相关通用定理速查表"
  , colPatternName       := "参考场景"
  , colCoreMech          := "核心图与信道机制"
  , colVerifiedOut       := "示例运行结果（`Examples.lean` 已证）"
  , colIllustratesThms   := "所演示的相关通用定理"
  -- 4. spec/interface.zh-CN.md
  , ifaceTitle           := s!"OGMR 抽象接口与扩展规范（v{versionString}）"
  , ifaceSubtitle        := "> Tier 2（语言无关接口规范 · 显式宿主 TCB）——对象模型、作者层抽象、回调防火墙与扩展 API 降阶准则"
  , ifaceIntro           := "本文档定义**语言无关**的 OGMR 抽象接口规范，用于指导各类宿主语言绑定以及未来各类简化/语法糖扩展 API 的设计与验证，并以 CompCert 风格明确列出全部宿主边界 TCB 义务。\n\n具体参考原生二进制 ABI 投影请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。"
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
  , ifaceSec3Intro       := "作者层抽象必须无损降阶，且不得泄露来源 ID。`compileExtension clex lowerExt ext` 返回 `some cg` 当且仅当存在图 `g`，使 `lowerExt ext = some g`、`validateGraph clex g = true` 且 `cg = lowerGraph clex g`。编译成功后保留核心图与执行不变式。降阶结果相同的扩展在相同调度下产生相同的运行轨迹。"
  , ifaceSec4Heading     := "4. 抽象状态码、回调防火墙与数值消毒契约"
  , ifaceSec4Intro       := "任何语言绑定在向宿主适配器暴露回调入口时，均必须强制实施以下状态码判别、按 Run 非重入保护、作用域权限矩阵、不可拒绝 `OUT(NONE)` 防火墙以及非有限/越界数值消毒。"
  , ifaceSec4StatusHead  := "4.1 语言无关状态结果集"
  , ifaceSec4MatrixHead  := "4.2 回调栈帧作用域权限矩阵"
  , ifaceSec4FirewallHead := "4.3 数值消毒与诊断事件防火墙"
  , ifaceSec4FormalHead  := "4.4 形式化非重入与防火墙定理"
  , ifaceSec5Heading     := "5. 语言绑定投影准则"
  , ifaceSec5Body        := "编写任意宿主语言绑定时均必须遵守以下投影准则：\n\n1. **忠实投影核心最小接口**：保留零回调 `Run.Create`/`Release`、一等内存池归属 `Channel`、按 `Run` 非重入与全部 8 个抽象状态结果；\n2. **严守图正交性**：禁止向适配器回调暴露 `Pattern` 实例 ID、节点 ID 或图拓扑结构；\n3. **扩展先证后加**：新增任何简化构建器、批处理语法糖或数据加载器时，先在 `formal/OGMR/Interface/` 证明其降阶满足 `extension_lowering_soundness`，再同步投影到绑定层；\n4. **参考绑定**：权威参考原生二进制 ABI 投影见 [c-api.zh-CN.md](c-api.zh-CN.md)。JSON 数据交换与只读词典/图查询接口暂缓，待核心锁定后作为独立扩展规范纳入 Lean 验证。"
  , ifaceSec6TcbHeading  := "6. 宿主接口层受审 TCB 边界清单"
  -- 5. spec/c-api.zh-CN.md
  , capiTitle            := s!"OGMR C11 表面 API 与二进制 ABI 规范（v{versionString}）"
  , capiSubtitle         := "> Tier 3（C11 绑定投影 · 显式 ABI/宿主 TCB）——`native/include/ogmr/ogmr.h` 权威接口契约与 64 位标准布局 ABI"
  , capiIntro            := s!"本文档是 [interface.zh-CN.md](interface.zh-CN.md) 向 C11 头文件 [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h)（规范基线 `v{versionString}`）的权威机械投影，完整规定 {opaqueHandles.length} 个不透明句柄、{valueIds.length} 个值标识符、C11 回调防火墙映射、{allEnums.length} 个 32 位定宽枚举、{allStructs.length} 个 64 位已证标准布局结构体及全部 {allFunctions.length} 个核心导出函数。\n\n协议数学本质见 [theory.zh-CN.md](theory.zh-CN.md)，运行时世界协作见 [runtime.zh-CN.md](runtime.zh-CN.md)，语言无关接口与形式化隔离定理见 [interface.zh-CN.md](interface.zh-CN.md)。"
  , capiVerifFunctions   := "导出 C11 函数数量"
  , capiVerifHandles     := "不透明句柄 / 值标识符"
  , capiVerifEnums       := "定宽 4 字节枚举（`*_FORCE32`）"
  , capiVerifStructs     := "标准布局结构体（64 位 `sizeof`/`offsetof` 已证）"
  , capiSec1Heading      := "1. 头文件约定、通用 ABI 契约与自定义分配器"
  , capiSec1HeaderBody   := s!"- **版本宏**：`OGMR_VERSION_MAJOR = {versionMajor}` 与 `OGMR_VERSION_MINOR = {versionMinor}` 由 Gate 3A `_Static_assert` 严格锁定至规范基线 `v{versionString}`；`OGMR_VERSION_PATCH` 为独立的 12 位（`0..4095`）原生实现修订位（初值 `0`），随 bug 修复与性能优化独立递增而不影响 `formal/`；\n- **调用与可见性宏**：导出函数统一声明为 `OGMR_API <ret> OGMR_CALL <name>(...)`；\n- **基础标量与哨兵**：`OgmrBool` 为 4 字节 `uint32_t`（`OGMR_FALSE = 0`、`OGMR_TRUE = 1`）；`OGMR_STRLEN = SIZE_MAX` 用于指示 `OgmrStringView` 按以 `\\0` 结尾的 C 字符串自动测长。"
  , capiSec1GeneralHead  := "1.1 通用 ABI 契约"
  , capiSec1AllocHead    := "1.2 自定义内存分配器契约（`OgmrAllocator`）"
  , capiSec2Heading      := "2. 不透明句柄与值标识符映射"
  , capiSec2HandlesHead  := s!"2.1 不透明指针句柄（{opaqueHandles.length} 个）"
  , capiSec2ValueIdsHead := s!"2.2 值标识符类型（{valueIds.length} 个）"
  , capiSec3Heading      := "3. C11 回调作用域矩阵与 IEEE-754 防火墙映射"
  , capiSec3Intro        := "下表机械投影自 [interface.zh-CN.md](interface.zh-CN.md) §4 的抽象回调权限与数值消毒契约，精确对应 C11 函数名与 `OgmrDiagnosticCode` 枚举值（形式化非重入与防火墙定理详见 [interface.zh-CN.md](interface.zh-CN.md) §4.4）。"
  , capiSec3MatrixHead   := "3.1 C11 回调栈帧作用域权限矩阵"
  , capiSec3FirewallHead := "3.2 C11 IEEE-754 数值消毒与诊断防火墙表"
  , capiSec4Heading      := s!"4. 权威枚举定义（{allEnums.length} 个 `*_FORCE32` 4 字节枚举）"
  , capiSec4Intro        := "所有枚举均包含 `0x7FFFFFFF` 哨兵成员以确保在主流 C11/C++ ABI 下固定占用 4 字节（`sizeof == 4`）。"
  , capiSec5Heading      := s!"5. 标准布局结构体与已验证 64 位二进制 ABI（{allStructs.length} 个结构体）"
  , capiSec5Intro        := s!"全部 {allStructs.length} 个公开结构体均采用零隐式依赖的 C11 标准布局；以下 `sizeof`、`alignof`、填充字节与逐字段 `offsetof` 均由 Lean 4 内核计算并通过 C11 `_Static_assert` 与 `ogmr.h` 逐一交叉锁定（LP64 / LLP64 64 位目标平台）。"
  , capiSec5SummaryHead  := "5.1 64 位布局总览"
  , capiSec5DetailHead   := "5.2 逐结构体字段与偏移定义"
  , capiSec6Heading      := s!"6. 完整核心导出函数参考（共 {allFunctions.length} 个函数）"
  , capiSec6Intro        := s!"以下按功能分组列出 `ogmr.h` 全部 {allFunctions.length} 个核心导出 C11 函数的精确原型、前置条件、语义契约、`OgmrStatus` 返回矩阵与形式化/TCB 支撑（只读符号自省查询与 JSON 辅助头均属非核心搁置扩展）。"
  , capiSec7Heading      := "7. 最小完整 C11 调用示例"
  , capiSec7Intro        := "以下片段演示从创建 `OgmrContext`、注册词典、构建二节点图、运行单脉冲步进循环到按序释放资源的完整最小流程。"
  , capiSec8TcbHeading   := "8. C11 绑定层受审 TCB 边界清单"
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
