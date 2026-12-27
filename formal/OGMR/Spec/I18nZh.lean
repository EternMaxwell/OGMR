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
      "测度、概念、参数区间与有向转换边",
      "词典（`Lexicon`）定义一个封闭的三元词汇表：\n\n- **测度（Measure）**：标量资源类型，各测度在独立的测度命名空间内拥有唯一非空名称；\n- **概念（Concept）**：世界动作标识，在独立的概念命名空间内拥有唯一非空名称，携带去重静态测度白名单 `allowedMeasures`（空表表示接受任意测度，单元素表示唯一绑定测度，两个及以上表示显式白名单）以及有序闭参数区间 `ParamRange` 列表（参数名可选且非空唯一）；\n- **转换边（Conversion）**：有向转换规则 `(u → v, rate, loss)`。\n\n当单跳转换将 $\\mu$ 单位测度 $u$ 转换为 $v$ 时：\n- $(1 - \\text{loss}) \\cdot \\mu$ 通过 `convOut(u)` 流出测度 $u$；\n- $\\text{loss} \\cdot \\mu$ 作为开放系统耗散直接计入 `diss(u)`；\n- $\\text{rate} \\cdot \\mu$ 通过 `convIn(v)` 流入测度 $v$。")),
  ("OGMR.validateLexicon_sound", (
      "词典校验完备性",
      "通过 `validateLexicon` 校验的词典满足：测度名与概念名各自非空且唯一、概念白名单无重复、参数区间合法且非空参数名不冲突、转换边均处于合法域，且存在严格正的李雅普诺夫估值。")),
  ("OGMR.ParamRange.clamp_contains", (
      "参数钳制闭区间约束",
      "任意有理数 $v$ 钳制到合法闭区间 $r = [\\text{lo}, \\text{hi}]$ 后均落于 $r$ 内。")),
  ("OGMR.ParamRange.clamp_eq_of_contains", (
      "区间内参数不变",
      "已位于闭区间 $r$ 内的参数值 $v$ 经钳制后保持不变。")),
  ("OGMR.ParamRange.clamp_idempotent", (
      "参数钳制幂等",
      "对任意合法闭区间，重复执行参数钳制与单次钳制结果相同。")),
  ("OGMR.validConvEdgeParams_iff", (
      "转换边参数域判定",
      "可判定谓词 `validConvEdgeParams` 成立，当且仅当转换边满足 $\\text{rate} > 0 \\land 0 \\le \\text{loss} < 1$。")),
  ("OGMR.theorem2_no_arbitrage_iff", (
      "全局无套利与李雅普诺夫转换律",
      "词典转换图存在严格正的单位一致估值 $V : M \\to \\mathbb{R}_{>0}$，使每条有向转换边 $e = (u \\to v)$（$\\text{rate}(e) > 0,\\; 0 \\le \\text{loss}(e) < 1$）满足 $V(v) \\cdot \\text{rate}(e) \\le (1 - \\text{loss}(e)) \\cdot V(u)$，**当且仅当**任意有向环 $c$ 满足：\n\n$$\\prod_{e \\in c} \\frac{\\text{rate}(e)}{1 - \\text{loss}(e)} \\le 1$$\n\n由于 $1 - \\text{loss}(e) \\in (0, 1]$，上式蕴含 $\\prod_{e \\in c} \\text{rate}(e) \\le 1$，避免循环转换凭空增加测度。该环条件可通过 Bellman-Ford 松弛算法判定。")),
  ("OGMR.validateConversions_iff", (
      "Bellman-Ford 无套利判定",
      "可执行 Bellman-Ford 校验返回真，当且仅当每条转换边参数合法且存在严格正的单位一致李雅普诺夫估值。")),
  ("OGMR.theorem2_multihop_lyapunov_monotone", (
      "多跳转换李雅普诺夫单调性",
      "沿任意合法多跳转换路径 $p : s \\leadsto t$，沿途累计耗散估值与终点输出估值之和不超过起点输入估值：\n\n$$\\text{waste}_V(p, \\mu) + V(t) \\cdot \\mu_{\\text{out}} \\le V(s) \\cdot \\mu$$\n\n总李雅普诺夫估值沿合法路径单调不增。")),
  ("OGMR.compileApsp_canonical_optimal_and_invariant", (
      "规范字典序最优转换路由",
      "对通过无套利校验的转换图，精确有理数全测度对最短路编译器按四级优先级选出唯一路由：（1）最大化累计转换率 $\\prod_e \\text{rate}(e)$，（2）最大化累计保留率 $\\prod_e (1 - \\text{loss}(e))$，（3）最小化跳数 $|w|$，（4）字典序最小的测度 ID 顶点序列。\n\n编译器满足四项性质：\n1. $(u, v)$ 存在路由当且仅当存在有向路径，且所选路由在上述四级优先级下全局最优；\n2. 任意两条全局最优路径（含平行边）产出相同的边序列与路由；\n3. 同测度路由 $(u, u)$ 为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`）；\n4. 任意重排输入转换边列表均得到相同的校验结果与路由表。")),
  ("OGMR.compileApsp_self_identity", (
      "自转换零跳恒等",
      "对合法转换图，任意同测度路由 $(u, u)$ 编译为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`）。")),
  ("OGMR.CompiledLexicon.route_rateProd_pos", (
      "已编译路由转换率为正",
      "已编译词典中每条最优转换路由的累计转换率均严格大于 $0$。")),

  -- §2 Continuous Conservative Transport Conduit
  ("OGMR.Theory.IsSkorokhodSolution", (
      "连续时间 Skorokhod 反射传输管",
      "给定初始缓冲 $Q_0 \\ge 0$、单调非负累积流入轨迹 $A_{\\text{in}}(t)$（涵盖光滑连续流与瞬时脉冲）以及容量 $B \\in [0, +\\infty]$，连续轨迹对 $(Q, \\Phi)$ 是**连续 Skorokhod 解**，当且仅当满足四条公理：\n\n1. 对一切 $t \\ge 0$，满足精确守恒 $Q(t) + \\Phi(t) = Q_0 + A_{\\text{in}}(t)$；\n2. 对一切 $t \\ge 0$，缓冲非负 $Q(t) \\ge 0$；\n3. 有限容量 $B = b$ 下 $\\Phi(0) = 0$ 且 $\\Phi$ 为 $b$-Lipschitz 连续（$\\Phi(t) - \\Phi(s) \\le b(t - s)$）；无穷容量 $B = +\\infty$ 下允许瞬时传输；\n4. 对任意满足上述容量可行性且 $\\Psi(t) \\le Q_0 + A_{\\text{in}}(t)$ 的累积流出 $\\Psi$，恒有 $\\Psi(t) \\le \\Phi(t)$（极大流出原理）。")),
  ("OGMR.Theory.continuous_skorokhod_unique_and_monotone", (
      "唯一性与容量单调性",
      "在任意线性有序域上，若连续 Skorokhod 解 $(Q, \\Phi)$ 存在，则它在每个时刻 $t \\ge 0$ 唯一。提高容量 $B_1 \\le B_2$ 不会减少累积流出（$\\Phi_1(t) \\le \\Phi_2(t)$），也不会增加内部滞留缓冲（$Q_2(t) \\le Q_1(t)$）。")),
  ("OGMR.Theory.continuous_skorokhod_const_inflow_closed_form", (
      "常定流入闭式解",
      "对任意初始缓冲 $Q_0 \\ge 0$、常定流入速率 $I \\ge 0$ 与有限容量 $b \\ge 0$（涵盖饱和态 $I \\ge b$ 与排空态 $I < b$），闭式轨迹：\n\n$$\\Phi^*(t) = \\min(Q_0 + I t,\\; b t), \\qquad Q^*(t) = (Q_0 + I t) - \\Phi^*(t)$$\n\n是 $t \\ge 0$ 上唯一的连续 Skorokhod 解。")),

  -- §3 Continuous LIF Dynamics
  ("OGMR.ExpSemigroup", (
      "连续指数衰减半群与 LIF 动力学",
      "在任意线性有序域 $\\alpha$ 上公理化定义连续指数衰减半群 $\\text{decay}(x) = e^{-x}$（$x \\ge 0$）：\n\n- 乘法半群律：$\\text{decay}(0) = 1$ 且 $\\text{decay}(x + y) = \\text{decay}(x)\\,\\text{decay}(y)$；\n- 正性与压缩性：$0 < \\text{decay}(x) \\le 1$；\n- 三阶泰勒包络：对一切 $x \\ge 0$，满足 $0 \\le 1 - \\text{decay}(x)\\,P_3(x) \\le \\frac{x^4}{24}$，其中 $P_3(x) = 1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}$。")),
  ("OGMR.Theory.continuous_lif_properties", (
      "连续 LIF 守恒、半群与稳态上界",
      "对任意时间 $t, t_1, t_2 \\ge 0$、漏率 $\\gamma > 0$、初始累积量 $A_0 \\ge 0$ 与常定流入 $I \\ge 0$，连续漏积分发放（LIF）演化满足：\n\n1. 精确守恒：$A_{\\text{LIF}}(t) + L_{\\text{LIF}}(t) = A_0 + I t$；\n2. 半群复合：分段演化 $[0, t_1]$ 与 $[t_1, t_1 + t_2]$ 所得状态与累计漏出与整段 $[0, t_1 + t_2]$ 相等；\n3. 稳态不变上界：若 $A_0 \\le I / \\gamma$，则对一切 $t \\ge 0$ 有 $A_{\\text{LIF}}(t) \\le I / \\gamma$（故满足 $I / \\gamma < \\Theta$ 的常定流入始终低于阈值）。")),
  ("OGMR.Theory.continuous_lif_threshold_split", (
      "首次跨阈唯一性、下界与切分守恒",
      "当连续 LIF 累积在首次跨阈时刻 $\\tau_0 \\ge 0$ 达到阈值 $\\Theta$ 时：\n\n1. 在 $\\tau_0$ 处发放量子 $\\Theta$ 并继续演化 $\\delta \\ge 0$，两段区间满足精确守恒：\n   $$L_{\\text{LIF}}(\\tau_0) + \\Theta + L_{\\text{LIF}}^{\\text{post}}(\\delta) + A_{\\text{LIF}}^{\\text{post}}(\\delta) = A_0 + I(\\tau_0 + \\delta)$$\n2. 累积漏出非负，对任意 $I > 0$ 有 $\\tau_0 \\ge \\frac{\\Theta - A_0}{I}$；\n3. 当 $A_0 < I / \\gamma$ 时，$A_{\\text{LIF}}(t)$ 严格递增，首次跨阈时刻 $\\tau_0$ 唯一。")),

  -- §4 Open-System Control-Volume 3-Exit Boundary Operator & Global Thermodynamic Law
  ("OGMR.controlVolumeStep", (
      "控制体三出口边界算子与密封缓冲律",
      "在控制体边界交互处，给定缓冲测度 $Q \\ge 0$、静态预分流比例 $W_{\\text{flow}} \\in [0, 1]$、所选排放量 $\\Delta q \\in [0, Q]$、外部消耗 $c \\in [0, (1 - W_{\\text{flow}})\\Delta q]$、归一化接触份额 $g_k \\ge 0$（$\\sum_k g_k \\le 1$）以及关闭标志 $\\text{closing}$，三出口边界算子定义为：\n\n$$q_{\\text{after}} = Q - \\Delta q, \\qquad \\mu_{\\text{flow}} = W_{\\text{flow}} \\cdot \\Delta q, \\qquad \\text{budget} = (1 - W_{\\text{flow}}) \\cdot \\Delta q, \\qquad r_{\\text{slice}} = \\text{budget} - c$$\n$$P = \\begin{cases} r_{\\text{slice}} & \\text{开放相位（}q_{\\text{after}}\\text{ 密封）} \\\\ r_{\\text{slice}} + q_{\\text{after}} & \\text{关闭相位（}q_{\\text{next}} = 0\\text{）} \\end{cases}$$\n$$\\mu_{\\text{match}, k} = g_k \\cdot P, \\qquad \\mu_{\\text{rest}} = \\left(1 - \\sum_k g_k\\right) \\cdot P, \\qquad q_{\\text{next}} = \\begin{cases} q_{\\text{after}} & \\text{开放相位} \\\\ 0 & \\text{关闭相位} \\end{cases}$$\n\n常速率容量受限传输是其特例，取 $\\Delta q = \\min(Q, B \\cdot \\Delta\\tau)$（$B = +\\infty$ 时取 $Q$）。")),
  ("OGMR.controlVolume_conservation", (
      "控制体精确守恒",
      "无论处于开放还是关闭相位，对任意排放量 $\\Delta q$ 与消耗量 $c$，三出口划分满足精确守恒：\n\n$$\\mu_{\\text{flow}} + c + \\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} + q_{\\text{next}} = Q$$\n\n下游未分配的次马尔可夫权重余量直接归入耗散补集，不重复计费。")),
  ("OGMR.controlVolume_hold_sealing", (
      "零排放持仓密封",
      "开放相位下提交零排放（$\\Delta q = 0, c = 0$）时，所有流出分量为零，缓冲测度保持密封（$q_{\\text{next}} = Q$）。")),
  ("OGMR.controlVolume_close_unsealing", (
      "零排放关闭解封",
      "关闭相位下提交零排放（$\\Delta q = 0, c = 0$）时，密封缓冲 $Q$ 全部解封至接触与余量分配池（$\\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} = Q$），终态缓冲清零（$q_{\\text{next}} = 0$）。")),
  ("OGMR.controlVolume_adversarial_safety", (
      "越界输入钳制与守恒保护",
      "即使外部提交越界输入（负值或超额排放/消耗、越界 $W_{\\text{flow}}$，或接触增益之和超过 $1$），钳制与按比例归一化仍保证：\n\n1. 所有输出分量非负且不超出合法预算；\n2. 边界精确守恒恒等式成立；\n3. 开放相位密封剩余缓冲（$q_{\\text{next}} = q_{\\text{after}}$），关闭相位清空缓冲（$q_{\\text{next}} = 0$）。")),
  ("OGMR.controlVolume_scale_homogeneous", (
      "单位缩放正一次齐次性",
      "将测度输入 $(Q, \\Delta q, c)$ 同乘任意缩放因子 $\\lambda > 0$，控制体边界算子的全部测度输出分量均按 $\\lambda$ 线性缩放。")),
  ("OGMR.theorem1_capacity_continuity_and_lipschitz", (
      "容量连续极限与 Lipschitz 稳定性",
      "常速率特化中的有限容量与无穷容量构成单一连续代数族：\n\n1. 当 $b \\cdot \\Delta\\tau \\ge Q$ 时，有限容量 $b$ 的边界划分与无穷容量 $B = +\\infty$ 相同；\n2. 对任意有限容量 $b_1 \\le b_2$ 与 $\\Delta\\tau \\ge 0$，切片量单调非降且满足 $0 \\le \\Delta q(b_2) - \\Delta q(b_1) \\le (b_2 - b_1) \\cdot \\Delta\\tau$。")),
  ("OGMR.Theory.continuous_global_lyapunov_bound", (
      "开放系统全局热力学定律",
      "将逐测度守恒方程（$\\Phi_{\\text{in}, m}(t) + \\Phi_{\\text{convIn}, m}(t) = \\Phi_{\\text{abs}, m}(t) + H_m(t) + \\Phi_{\\text{diss}, m}(t) + \\Phi_{\\text{convOut}, m}(t)$）与任意合法无套利估值 $V : M \\to \\alpha_{>0}$ 结合，对任意连续时刻 $t \\ge 0$ 有全局李雅普诺夫不等式：\n\n$$\\sum_{m \\in M} V(m)\\,\\Big(\\Phi_{\\text{abs}, m}(t) + H_m(t) + \\Phi_{\\text{diss}, m}(t)\\Big) \\;\\le\\; \\sum_{m \\in M} V(m)\\,\\Phi_{\\text{in}, m}(t)$$\n\n任何拓扑结构、转换环或边界交互都无法凭空产生净估值测度。")),

  -- §5 Continuous-to-Discrete Exactness & Convergence Bridge
  ("OGMR.Theory.bridge_skorokhod_refill_then_slice_exact", (
      "Skorokhod 精确采样与时间细分不变性",
      "在常定流入速率 $I \\ge 0$ 与有限容量 $b \\ge 0$ 下：\n\n1. 单步离散**先注水后切片（Refill-Then-Slice）**（$\\Delta q = \\min(Q_0 + I\\Delta\\tau, b\\Delta\\tau)$）与唯一连续 Skorokhod 解 $(\\Phi^*(\\Delta\\tau), Q^*(\\Delta\\tau))$ 相等；\n2. 任意时间细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 所得累计流出与最终缓冲与整步执行相等。")),
  ("OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound", (
      "变速率流入单步误差界",
      "当连续流入在 $[0, \\Delta\\tau]$ 上满足速率包络 $I_{\\min} t \\le A_{\\text{in}}(t) \\le I_{\\max} t$ 时，单步离散流出与连续解的偏差满足：\n\n$$0 \\;\\le\\; \\Phi_{\\text{disc}}(\\Delta\\tau) - \\Phi(\\Delta\\tau) \\;\\le\\; (I_{\\max} - I_{\\min}) \\cdot \\Delta\\tau$$")),
  ("OGMR.Theory.bridge_lif_exact_semigroup", (
      "离散 LIF 精确半群采样",
      "使用衰减因子 $\\alpha(\\Delta\\tau) = \\text{decay}(\\gamma\\Delta\\tau)$ 驱动离散 LIF 更新时，任意时间细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 下的离散轨迹与连续 LIF 解相等。")),
  ("OGMR.Theory.bridge_pade03_local_error_and_damping", (
      "Padé [0/3] 误差界与正实轴阻尼",
      "对任意无量纲刚度 $x = \\gamma\\Delta\\tau \\ge 0$，精确有理数 Padé `[0/3]` 衰减核 $\\alpha_{\\text{Padé}}(x) = \\frac{1}{1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}}$ 满足：\n\n1. 单步衰减误差：$0 \\le \\alpha_{\\text{Padé}}(x) - \\text{decay}(x) \\le \\frac{x^4}{24}$；\n2. 单步状态误差：若 $|A_0 - I/\\gamma| \\le d$，则单步 LIF 状态误差不超过 $\\frac{(\\gamma\\Delta\\tau)^4}{24}\\,d$（局部四阶误差，对应常系数固定时间区间上的三阶全局精度）；\n3. 正实轴阻尼：对一切 $x > 0$，有 $0 < \\alpha_{\\text{Padé}}(x) < \\frac{1}{1 + x} < 1$ 且 $\\beta_{\\text{Padé}}(x) = \\frac{1 - \\alpha_{\\text{Padé}}(x)}{x} \\in (0, 1]$。")),
  ("OGMR.Theory.bridge_collision_close_discretization_bound", (
      "碰撞关闭步的 $O(\\Delta\\tau)$ 误差界",
      "当有限容量边界因单次单位增益碰撞关闭（`closing = true`, $g = 1$）时，释放池 $P = r_{\\text{slice}} + q_{\\text{after}}$ 超出密封余量 $q_{\\text{after}}$ 的附加量满足：\n\n$$0 \\;\\le\\; P - q_{\\text{after}} \\;\\le\\; (1 - W_{\\text{flow}}) \\cdot b \\cdot \\Delta\\tau$$\n\n单步关闭离散误差为 $O(\\Delta\\tau)$。")),

  -- ==========================================================================
  -- TIER 1: spec/runtime.zh-CN.md (Operational Runtime Semantics; 0 TCB)
  -- ==========================================================================
  -- §2 Core IR Lowering & Structural Compilation
  ("OGMR.FlowGraph", (
      "表面流图 $G = (V, E)$ 与静态校验",
      "表面流图是由类型化节点与带权有界内部边构成的有向多重图 $G = (V, E)$；外部 `IN` 与 `OUT` 边界由节点定义与图拓扑自动推导：\n\n- **节点**：`(measure, threshold Θ, leak γ, conceptId?, params[])`；\n- **内部边**：`(fromNode, toNode, exit?, weight, B)` 连接 $V$ 内两个节点；\n- **出口约束**：无概念内部节点的出边标记 `exit = none`；绑定概念的世界动作节点将出边分为三个互斥出口：`flow`（静态预分流）、`match_`（接触耦合）与 `rest`（余量补集）。")),
  ("OGMR.validatePattern_rejects_nonpos_bandwidth", (
      "拒绝非正内部带宽",
      "编译期拒绝包含非正有限带宽内部边（$b \\le 0$）的流图，避免出现零容量停滞管道。作者层在进入 Tier 1 核心图校验前会将内部带宽 `0` 降阶为 $+\\infty$，因此归一化核心图中保留的有限带宽均须严格大于 $0$。")),
  ("OGMR.validatePattern_node_contracts_sound", (
      "参数个数与概念白名单校验",
      "通过静态校验的流图中，每个节点满足 $\\Theta \\ge 0$ 与 $\\gamma \\ge 0$；无概念节点参数为空；动作节点参数个数与词典声明一致，且节点测度落在概念的 `allowedMeasures` 白名单内。")),
  ("OGMR.validateGraph_zeroLatencyCycles_contractive", (
      "零延迟子图收缩条件",
      "考虑由离开内部节点或动作节点 `FLOW` 出口且满足 $B = +\\infty, w > 0$ 的边构成的零延迟子图 $G_0$：\n\n1. 通过静态校验后，$G_0$ 中每条非空有向闭合路径的累计权重与转换率乘积严格小于 $1$，编译期拒绝增益 $\\ge 1$ 的无穷带宽环；\n2. 当 $G_0$ 为有向无环图时，该检查自动通过，且所有有向路径长度严格小于节点数 $|V|$。")),
  ("OGMR.CoreNode", (
      "三变体 Core IR 与降阶规则",
      "编译阶段将合法表面流图确定性降阶为三种核心节点变体（Core IR）：\n\n1. `.router (measure)`：无状态零阈值内部路由器（$\\Theta = 0$，无概念）；\n2. `.lif (measure, threshold, leak)`：有状态漏积分发放（LIF）标量累积器（$\\Theta > 0, \\gamma \\ge 0$）；\n3. `.worldOut (measure, conceptId, params, topoB)`：零阈值世界动作节点，携带钳制后的参数与推导出的拓扑瓶颈带宽。\n\n同时配置阈值（$\\Theta > 0$）与世界概念的节点降阶为相连的两个核心节点：`.lif →(weight = 1, B = +∞) .worldOut`。起终点与出口相同的无穷带宽并行边合并权重并保留首边 ID；有限带宽管道保留独立缓冲。")),
  ("OGMR.lowerGraph_wellTyped", (
      "Core IR 良类型与权重界",
      "通过静态校验后，降阶所得 Core IR 结构良类型：每条内部边具备严格正带宽 $B \\in (0, +\\infty]$、非负权重、唯一 ID 与可达转换路由；各节点按出口的出边权重和不超过 $1$；动作节点测度符合白名单且参数落在区间 `[lo, hi]` 内；至少存在一个自动 `IN` 入口。")),
  ("OGMR.lowerGraph_zero_threshold_is_router", (
      "零阈值无概念节点降阶为路由器",
      "任意满足 $\\Theta = 0$ 的无概念节点（无论漏率 $\\gamma$ 是否为正）均降阶为无状态 `.router` 节点。")),
  ("OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant", (
      "自动 `IN` 入口的规范排序",
      "所有无概念且内部入度为 $0$ 的节点自动成为 `IN` 入口并按拓扑签名排序。入口签名互异时，图同构保持入口顺序及首步开启的 `IN` 测度序列不变。")),
  ("OGMR.lowerGraph_parallel_inf_merge", (
      "无穷带宽边并行细分等价",
      "将一条无穷带宽边拆分为权重之和相同的相邻并行边后，降阶得到的内部边列表与 ID 不变；若自动 `IN` 顺序未变，整个 Core IR 与观察到的回调轨迹（含 `mergeLoci` 权重列表）保持不变。")),
  ("OGMR.topoInBandwidth", (
      "传递式拓扑瓶颈带宽",
      "核心跨无状态路由器推导只读、单位一致的拓扑瓶颈带宽 `topologyBandwidth`，在 `inChannelOpen` / `outChannelOpen` 时作为结构性提示提供给适配器（适配器可在开启时自定有效带宽 $B_{\\text{eff}} \\in [0, +\\infty]$，并在 `inChannelStep` / `outChannelPulse` / `outChannelStream` 中上报本步供给或消耗）：\n\n- 自动 `IN` 入口：跨无状态路由器与最优转换率 $R^*$ 求取活跃出边 $B_e / w_e$ 的最大不动点下界；\n- 世界动作 `OUT` 节点：取上游传递供给上限与下游 `FLOW` 传递排泄上限之最小值（无源死环路由器收敛至 $0$）。")),
  ("OGMR.lowerGraph_topoBandwidth_and_clamped_params", (
      "拓扑带宽正性与参数钳制",
      "合法流图降阶后，所有自动 `IN` 入口的拓扑带宽严格为正（$> 0$ 或 $+\\infty$），所有动作节点的拓扑带宽非负，且动作参数个数匹配并落在概念参数区间内。")),
  ("OGMR.MetaTheorems.stateless_router_splice_topoB_invariant", (
      "不动点收敛与路由器串联不变性",
      "拓扑带宽求解在一般流图上保持三项性质：\n\n1. 任意边权 $\\le 1$ 且带宽为正的图上，排泄容量收敛至严格正的最大不动点；供给容量在满足无环快速路径前提时达到最大不动点；\n2. 串联单入单出无状态路由器不改变局部容量，组合节点（$\\Theta > 0$ 且带概念）降阶为单边桥接；\n3. 已覆盖四类拓扑族：无环管道、组合阈值动作节点、有源收缩自环与无源死环。")),
  ("OGMR.MetaTheorems.parallel_edge_superposition_equiv", (
      "平行边权重叠加等价",
      "将同一出边列表中两条非负平行边合并为权重 $w_1 + w_2$ 的单边，总分配量、余量、`FLOW` 总量与其余兄弟边份额不变，合并边份额等于两原边之和。")),

  -- §3 Operational Channel Roles & World-Adapter Collaboration
  ("OGMR.ChannelId", (
      "值类型信道标识与连续流关联",
      "在所属执行实例内唯一标识边界信道的纯值关联键（`0` 表示无信道；活跃信道按 `1, 2, 3, ...` 单调分配）。连续输出信道绑定稳定流键 `StreamKey`，使同一连续流跨步复用已有活跃 `ChannelId`，避免反复开关。")),
  ("OGMR.channelId_allocSeq_valid_and_distinct", (
      "信道 ID 单调且互异",
      "从任意合法计数器（`next ≥ 1`）分配的信道 ID 序列非零、两两互异，不与哨兵值 `0` 冲突，且在同一执行实例内不复用。")),
  ("OGMR.engine_streamKey_reuse_and_matchSlot_isolation", (
      "连续流 `StreamKey` 复用与命中槽位隔离",
      "命中已有开放 `OUT(concept)` 信道 `(nodeId, measureId, streamKey)` 的连续令牌直接续充原信道而不重新触发 `outChannelOpen`，保持世界自有 `outLocus` 不变；已关闭或流键不匹配的信道不会被占用；不同命中索引生成互异的下游流键与溢出键。")),
  ("OGMR.Adapter", (
      "世界—适配器边界与图正交性",
      "适配器通过九个拆分的纯回调将 OGMR 内核耦合至外部宿主世界 $W$ 与位置上下文空间 `Locus`（`inChannelOpen` / `inChannelStep` / `inChannelClose`、`outChannelOpen` / `outChannelPulse` / `outChannelStream` / `outChannelClose`、`mergeLoci`、`onDiagnostic`）。所有世界交互仅依赖边界载荷与值类型 `ChannelId`，独立于内部图拓扑与节点编号：\n\n- **位置隔离（`inLocus ⊥ outLocus`）**：`inLocus` 记录上游到达位置，`outLocus` 为世界自行维护的持久位置，可在 `inChannelOpen`/`outChannelOpen`/`inChannelStep`/`outChannelPulse`/`outChannelStream` 中写入（未写入前默认跟踪 `inLocus`，不覆盖 `inLocus`，在 `OUT(NONE)` 上只读）；\n- **图推导流态（`FlowKind`）**：`IN` 入口恒为 `CONTINUOUS`；`.lif` 发放与 `OUT` 关闭解封产出 `PULSE`；有限带宽管道平滑为 `CONTINUOUS`；\n- **按带宽切片的边界交换**：`inChannelOpen` / `outChannelOpen` 配置信道有效带宽 $B_{\\text{eff}} \\in [0, +\\infty]$（默认 $+\\infty$；显式 $0$ 为密封持仓）或即时关闭。对 `IN` 信道，`inChannelStep` 接收的供给上限 `budget` 在 $\\Delta\\tau = 0$ 时为 $0$，否则为 $B_{\\text{eff}}\\Delta\\tau$（无界时为 $+\\infty$）；对 `OUT(concept)` 信道，核心按剩余单步有限容量 $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}}\\Delta\\tau - \\text{dischargedThisTick}))$（$B_{\\text{eff}} = +\\infty$ 时为 $Q$）切片并预分流 `FLOW`，将 `budget = (1 - W_{\\text{flow}})\\,\\Delta q` 交付给 `outChannelPulse`（`PULSE` 且 $B_{\\text{eff}} = +\\infty$，不含 $\\Delta\\tau$）或 `outChannelStream`；\n- **成对可逆调制**：自然终止与取消使每个已开启的 `IN` / `OUT(concept)` 信道与 `inChannelClose` / `outChannelClose` 1:1 配对，持续性效果在 `outChannelClose`（`DEPLETED`、`BY_WORLD` 或 `CANCELLED`）撤销；通过 `Release` 销毁活跃执行实例会直接丢弃剩余状态且不触发适配器回调；\n- **不可拒收终端耗散**：`OUT(NONE)`（`conceptId = none`）不调用 `outChannelOpen`/`outChannelClose`，离散耗散直达 `outChannelPulse`，连续耗散在 Stage 2 末按流来源合并直达 `outChannelStream`（无写上下文）。")),
  ("OGMR.theorem_coupled_continuous_system_invariance", (
      "耦合连续世界半群不变性",
      "当满足二元半群流的世界状态空间 $W$ 与恒定消耗比例的开放控制体信道耦合时，任意时间切分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 产生相同的终态世界、最终缓冲与累计 `FLOW`/`consumed`/`MATCH`/`REST`，并满足逐子步带宽上限与精确守恒。")),
  ("OGMR.MetaTheorems.contract_joint_satisfiability_witnesses", (
      "核心与世界契约联合可满足性",
      "构造性见证表明词典与图静态校验、动态运行不变式与世界适配器契约（对称合并、尺度不变合并、未绑定量纲一致）同时可满足，不存在空真或矛盾。")),
  ("OGMR.SymmetricMergeLoci", (
      "凸 Locus 空间与 $N$ 元合并律",
      "多路测度流汇聚至共享标量池（`.lif` 累积器、有限带宽内部管道或连续 `OUT` 信道的到达 `inLocus`）时，核心携原始正权重列表 $\\{(x_i, w_i)\\}_{i=1}^N$ 调用 `mergeLoci`。良态适配器满足置换对称性与正一次齐次性；未提供自定义回调时采用默认最大权重选择器。")),
  ("OGMR.maxWeightLocus_mem_and_max", (
      "默认最大权重选择器极大性",
      "对任意非空加权 Locus 列表，默认选择器返回的元素属于输入列表且权重最大。")),
  ("OGMR.maxWeightLocus_first_tie_break", (
      "首现打破平局",
      "当多项条目共享最大权重时，默认选择器选取首次出现的条目。")),
  ("OGMR.engine_resolvePoolLocus_exact_trace", (
      "$N$ 元 `mergeLoci` 调用次数",
      "向有限带宽内部管道暂存流入仅记录原始加权 Locus，不触发适配器回调。管道零排放时不合并；正排放时，0 或 1 项正权重不调用回调，2 项及以上携带完整正权重列表调用 1 次 `mergeLoci`。")),
  ("OGMR.DimensionallySoundUnbound", (
      "未绑定测度概念的量纲一致性",
      "测度白名单为空的概念可用于任意测度与单位。在任意正单位缩放 $m \\mapsto \\lambda m$（$\\lambda > 0$）下，适配器满足正一次齐次性：`outChannelOpen` 在 `topologyBandwidth` 按 $\\lambda$ 缩放时将返回的有限 `bandwidth` 按 $\\lambda$ 线性缩放（保持 `newOutLocus` 与 `shouldClose` 不变）；`outChannelPulse` / `outChannelStream` 在 `budget` 按 $\\lambda$ 缩放时将 `consumed` 按 $\\lambda$ 线性缩放，其余决策不变。")),
  ("OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant", (
      "尺度不变合并与未绑定概念见证",
      "构造性见证表明采用默认最大权重选择器的无量纲适配器对任意未绑定概念签名同时满足尺度不变合并与量纲一致性。")),
  ("OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant", (
      "全引擎齐次性与尺度不变微尘终止",
      "在任意正单位缩放 $\\lambda > 0$ 下，相对 `quantumEpsilon` 微尘判定不变，核心分配与控制体算子线性缩放；在 `FIXED` 与 `EXACT_SUBSTEP` 两种模式下，单步、多步与取消均产出一致的终态世界与按 $\\lambda$ 缩放的内部状态。")),

  -- §4 Deterministic Four-Stage Tick Pipeline & Lifecycle
  ("OGMR.MeasureLedger", (
      "开放系统守恒记账与归纳不变式",
      "运行时为词典中每种测度 $m$ 维护五个累计非负计数器（`inflow`、`convIn`、`convOut`、`absorbed`、`unhandled`）。瞬时持仓 `held` 由节点累积器、有限带宽内部管道、开放输出缓冲与在途令牌实时求和得出：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{held}(m) + \\text{unhandled}(m) + \\text{convOut}(m)$$")),
  ("OGMR.engine_stepRun_preserves_inv", (
      "跨步归纳保持运行不变式",
      "每一步执行均保持逐测度精确守恒（对照实时物理持仓 `held`）、全量非负、已关闭输出缓冲归零以及单调无碰撞信道 ID 不变式。")),
  ("OGMR.engine_runStepsCore_global_lyapunov_bound", (
      "端到端全局李雅普诺夫界",
      "对任意词典、流图、世界、任意适配器与有限调度，词典的严格正估值 $V$ 满足全局李雅普诺夫界：$\\sum_m V(m)(\\text{absorbed}(m) + \\text{held}(m) + \\text{unhandled}(m)) \\le \\sum_m V(m)\\,\\text{inflow}(m)$。")),
  ("OGMR.ledger_primitives_monotone", (
      "累计计数器单调非降",
      "注入、耗散、世界吸收与转换跳四类记账原语在非负增量下均保持五项累计计数器单调非降。")),
  ("OGMR.engine_createRunCore_zero_callbacks", (
      "创建执行实例不触发回调",
      "创建执行实例不触发适配器回调，也不修改世界状态；实例初始化为 `ACTIVE`、未开启自动 `IN`、`nextChannelId = 1` 且计数器清零。")),
  ("OGMR.engine_autoIn_reopen_zero_callbacks", (
      "自动 `IN` 入口不重复开启",
      "首步自动 `IN` 入口开启完成后，后续步进不再重复开启，也不会再发出 `inChannelOpen` 或其他适配器回调。")),
  ("OGMR.engine_openAutoInStep_exact_trace", (
      "自动 `IN` 开启轨迹与位置隔离",
      "每条自动 `IN` 入口发出 1 次携带只读 `topologyBandwidth` 与 `inLocus` 的 `inChannelOpen`，将 `outLocus` 初始化为响应提供的 `newOutLocus`（或默认 `inLocus`）而不改变 `inLocus`，钳制负带宽为 `0`（发出 `BANDWIDTH_CLAMPED`），若响应请求即时关闭则立刻发出 `inChannelClose(BY_WORLD)`，并递增 `nextChannelId`。")),
  ("OGMR.engine_stepInChOne_exact_trace", (
      "Stage 1 `IN` 步进与供给钳制",
      "在任意步长 $\\Delta\\tau \\ge 0$ 下，每条开放 `IN` 信道步进一次：发出 1 次携带 `budget`（$\\Delta\\tau = 0$ 时为 $0$，否则为 $B_{\\text{eff}}\\Delta\\tau$）的 `inChannelStep`，供给越界时发出 `SUPPLIED_CLAMPED`，请求关闭时发出 `inChannelClose(BY_WORLD)`，将 `inflow` 递增钳制后的供给量，向流图发射 `CONTINUOUS` 令牌，并保持 `inLocus` 不变。")),
  ("OGMR.stepRunCore", (
      "四阶段步进流水线",
      "每次步进（$\\Delta\\tau \\ge 0$）按四个阶段依次推进：\n\n- **Stage 0（初始化与标志复位）**：首步按规范拓扑序开启全部自动 `IN` 信道（`inChannelOpen`）；复位本步内部步进标志与单步累计排放量，并将跨步残留令牌的剩余时长与活动窗口截断至本步时长。\n- **Stage 1（`IN` 供给与零延迟波）**：在任意 $\\Delta\\tau \\ge 0$ 下步进每条开放 `IN` 信道（`inChannelStep`，供给钳制至 `[0, budget]`），发射 `CONTINUOUS` 令牌并按确定性顺序传播零延迟级联（已达阈值的 LIF 优先发放 `PULSE` 脉冲）。\n- **Stage 2（凝聚 DAG 因果波与控制体结算）**：按凝聚 DAG 因果秩推进有限带宽管道与开放 `OUT(concept)` 控制体信道。核心按剩余单步有限容量 $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}}\\cdot\\text{availDt} - \\text{dischargedThisTick}))$（$B_{\\text{eff}} = +\\infty$ 时为 $Q$）切片并预分流 `FLOW`，对 `PULSE` 且 $B_{\\text{eff}} = +\\infty$ 派发 `outChannelPulse`（不含 $\\Delta\\tau$）并即刻 `outChannelClose(DEPLETED)`，其余派发 `outChannelStream`。持仓未关闭信道每步至多步进一次；已排空信道在同一时间步内仅当剩余单步有限带宽 $\\max(0, B_{\\text{eff}}\\cdot\\text{availDt} - \\text{dischargedThisTick}) > 0$（或 $B_{\\text{eff}} = +\\infty$）时才可参与收缩环重访，容量耗尽后的续充余量留待后续时间步且不触发多余回调；`EXACT_SUBSTEP` 模式下按最早跨阈与窗口边界切分演化。阶段末按流来源合并刷新待刷出的持久 `OUT(NONE)` 耗散汇（单次 `outChannelStream`，不调用 `outChannelOpen`/`outChannelClose`）。\n- **Stage 3（排空关闭、衰减与终止检查）**：关闭已排空的脉冲信道（$\\Delta\\tau > 0$ 时同步关闭未续充的连续信道，使 $\\Delta\\tau = 0$ 时连续流保持活跃）；执行带漏 LIF 衰减（上游活跃时保护次微尘慢流，上游枯竭时刷出微尘）；若无保活源，刷出不可达死态累积器并转入 `FINISHED`。")),
  ("OGMR.engine_runSteps_preserves_inv", (
      "多步调度保持运行不变式",
      "在任意有限多步调度与外部世界演化下，运行不变式始终保持。")),
  ("OGMR.engine_lifecycle_preserves_channelIdInv", (
      "全生命周期信道 ID 不变式",
      "步进与取消转移均保证所有已分配信道 ID 落在 `[1, nextChannelId)` 内且两两互异。")),
  ("OGMR.engine_dt_zero_preserves_channels", (
      "零时长步进（$\\Delta\\tau = 0$）保活连续信道",
      "当 $\\Delta\\tau = 0$ 时，运行时保留所有开放的连续 `OUT(concept)` 与持久 `OUT(NONE)` 信道，不误发 `DEPLETED` 关闭；仅关闭已排空的离散 `OUT(concept)` 信道。")),
  ("OGMR.engine_stepRunCore_finite_bandwidth_compliance", (
      "单步总有限带宽合规性",
      "在活跃执行实例上执行完整一步 `stepRunCore`（含 Stage 2 任意次收缩环重访与续充）后，每条具备有限有效带宽 $B_{\\text{eff}} = b$ 的 `OUT(concept)` 信道均满足 $0 \\le \\text{dischargedThisTick} \\le b \\cdot \\max(0, \\text{availDt}) \\le b \\cdot \\max(0, \\Delta\\tau)$ 且 $\\text{availDt} \\le \\max(0, \\Delta\\tau)$。一旦该信道本步累计排放量达到窗口容量上限（$\\text{dischargedThisTick} \\ge b \\cdot \\max(0, \\text{availDt})$ 且 $\\text{dischargedThisTick} > 0$），Stage 2 跳过该信道且后续 `sliceQtyRemaining` 为 `0`，超出容量的续充测度保留在缓冲中等待后续时间步。")),
  ("OGMR.MetaTheorems.stage2_causal_rank_strict_order", (
      "因果波推进序、内部队列与子步精度",
      "Stage 2 中，有限带宽内部管道与开放输出信道按凝聚 DAG 因果秩调度：\n\n1. 跨任意正权重跨 SCC 边 $(u \\to v)$，因果秩满足 $2\\,r(u) < 2\\,r(u) + 1 < 2\\,r(v)$；\n2. 每次选出的就绪候选在全局 `(rank, priority)` 序下最小。")),
  ("OGMR.MetaTheorems.two_stage_skorokhod_semigroup", (
      "串联管道半群不变性",
      "两条有限带宽 Skorokhod 管道串联并在常定流入下运行时，任意时间细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 产出相同的下游输出与两级最终缓冲。")),
  ("OGMR.engine_stepOneIntBuf_exact_law", (
      "Stage 2 内部队列切片律",
      "有限带宽管道在常速率区间上对跨步积压与本步到达执行先注水后切片分段积分；非零输出时至多合并一次 Locus 池，并仅向跨步积压授予完整时间窗。")),
  ("OGMR.bisectLifCrossing_bounds_and_zero_leak_exact", (
      "步内 LIF 跨阈精度与 32 步夹逼",
      "跨阈求解结果落在 $[0, \\max(0, \\Delta\\tau)]$ 内：无漏（$\\gamma = 0$）时解析求解线性方程；有漏（$\\gamma > 0$）时在所配置衰减求值器上产出宽度为 $\\Delta\\tau / 2^{32}$ 的夹逼区间。")),
  ("OGMR.engine_splitHeadToken_exact", (
      "子步队头令牌切分律",
      "切分队头令牌时，首段携带切分测度与跨阈时长 $\\tau_0$，连续尾段仅保留剩余活动窗口；全量消耗时不产生零测度尾令牌，两段测度之和精确守恒。")),
  ("OGMR.engine_coalesceHeadTokens_exact", (
      "平行边同节点令牌合并律",
      "合并同节点兼容令牌时，累加测度并取剩余时长与活动窗口的最大值；连续 LIF 输入仅在活动区间相同且访问记录类别一致时合并。")),
  ("OGMR.engine_worldOut_coalesce_dust", (
      "输出令牌合并的循环边界与参考尺度",
      "在世界动作节点上，仅同属无环前缀（`zeroHops < nCV`）或同属循环区的令牌可合并，使无环令牌不受循环微尘截断影响；合并后的参考尺度取最大值，使平行分流不改变微尘尺度。")),
  ("OGMR.engine_zero_step_no_internal_transfer", (
      "激活截断后的零时长续步",
      "对任意活跃执行实例（含上一步触及激活上限的实例），零时长步进的 Stage 2 因果波不推进有限带宽内部管道，仅允许瞬时路由继续投递。")),
  ("OGMR.engine_stepRunCore_finished_exact_conservation", (
      "正常终止、保活、慢流保护与微尘截断",
      "活跃执行实例自然转入 `FINISHED` 时，所有边界信道均已关闭，物理持仓归零（`held = 0`），每种测度的守恒方程零残差闭合：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{unhandled}(m) + \\text{convOut}(m)$$\n\n为防止零时长反馈环在阈值桥上产生活锁，运行时区分**新鲜累积量（clean charge）**与经零时长拒绝后回流的**已拒绝测度（rejection history）**：新鲜累积量耗尽后，跨阈桥接继承拒绝记录，避免无进展的零时长无限循环。")),
  ("OGMR.engine_stage3_keepAlive_and_flush", (
      "Stage 3 保活与死态刷出",
      "只要存在任意保活源（包括因 `ACTIVATION_LIMIT_HIT` 保留的待处理令牌或就绪 LIF），终止检查不关闭也不刷出；全部保活源耗尽后，将不可达死态累积器刷入 `OUT(NONE)` 并转入 `FINISHED`。")),
  ("OGMR.engine_lif_trickle_protection_exact", (
      "活跃上游下的 LIF 慢流保护",
      "只要漏出型 LIF 仍有活跃上游，即使当前余量低于相对微尘阈值，衰减也仅扣除模型计算量而保留慢流；仅当上游全部枯竭且余量低于微尘阈值时才刷空。")),
  ("OGMR.engine_final_decay_dust", (
      "衰减时间用尽后的微尘刷出",
      "正时长精确子步结束时，若漏出型 LIF 的上游已全部枯竭且余量低于阈值与相对微尘界，即使节点已耗尽整步衰减时间，末次衰减遍历仍会将其清零。")),
  ("OGMR.engine_quantumEpsilon_cycle_vs_dag", (
      "收缩环微尘截断与无环切片保护",
      "无环前缀（`zeroHops < nCV`）上的令牌无论多小都不触发 `quantumEpsilon` 截断；仅当零延迟跳数进入循环区且测度低于相对微尘界时，才将微尘刷入 `OUT(NONE)`。")),
  ("OGMR.engine_clean_firing_progress", (
      "发放节点的局部新鲜量递减",
      "若发放节点的新鲜累积量为正，每次正量发放均严格减少该节点的新鲜累积量。")),
  ("OGMR.engine_bridge_rejection_history", (
      "跨阈桥接继承拒绝记录",
      "节点新鲜累积量耗尽后，经单位权重无穷带宽桥发出的正脉冲继承节点的拒绝记录；节点排空时清空该记录。")),
  ("OGMR.engine_mergeRejections_mem_iff", (
      "拒绝记录合并取并集",
      "合并两份正量被拒测度时，合并后的拒绝记录为两条分支的并集。")),
  ("OGMR.engine_accumulate_rejected_clean_zero", (
      "被拒输入不恢复新鲜累积量",
      "若 LIF 节点的新鲜累积量为零，继续累积已携带拒绝记录的令牌不会恢复新鲜累积量。")),
  ("OGMR.engine_fire_totalCleanCharge", (
      "LIF 发放时的全局新鲜量单调性",
      "按测度汇总所有节点的新鲜累积量与未拒新鲜令牌量，LIF 发放不增加该总量；混合发放使所属测度总量严格减少；新鲜量不足时新发令牌不再携带新鲜额度。")),
  ("OGMR.engine_route_totalCleanCharge", (
      "路由时的全局新鲜量单调性",
      "无论触发微尘截断、多边分流还是进入有限带宽管道，路由都不增加任何测度的全局新鲜量。")),
  ("OGMR.engine_accumulate_totalCleanCharge", (
      "LIF 积分时的全局新鲜量单调性",
      "LIF 积分不增加任何测度的全局新鲜量；无新鲜额度的令牌不会增加任何节点的新鲜累积量。")),
  ("OGMR.engine_cancelRun_exact_trace", (
      "立即取消、控制体持仓与关闭解封",
      "显式取消活跃执行实例会立即转入 `CANCELLED` 并关闭全部开放 `IN` 与 `OUT(concept)` 信道，按其实时 `(inLocus, outLocus)` 与钳制后的参数派发一次 `inChannelClose(CANCELLED)` 或 `outChannelClose(CANCELLED)`（终端 `OUT(NONE)` 不触发关闭回调），不触发开启、步进、`mergeLoci` 或诊断回调，并冻结全部计数器与缓冲状态。")),
  ("OGMR.engine_controlVolume_hold_and_close_unseal_exact", (
      "控制体持仓密封与关闭解封",
      "控制体 `OUT(concept)` 结算遵循两项缓冲规则：\n\n1. 以 $B_{\\text{eff}} = 0$ 开启并保持开放时，本步切片量为 $0$，全部缓冲 `Q` 保持密封，不修改计数器或下游队列，本步不再重复步进该信道；\n2. 在 `outChannelStream` 中请求关闭后信道转闭且缓冲清零；零切片关闭时零吸收，全部密封缓冲 `Q` 以 `PULSE` 流态解封进入 `MATCH` 与 `REST`。")),
  ("OGMR.engine_settleOutChAt_exact_trace", (
      "Stage 2 控制体 `OUT` 结算轨迹",
      "每次 `OUT(concept)` 结算按剩余单步有限容量切片 $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}}\\Delta\\tau - \\text{dischargedThisTick}))$（$B_{\\text{eff}} = +\\infty$ 时为 $Q$），预分流 `FLOW` 后发出 1 次 `outChannelPulse`（`PULSE` 且 $B_{\\text{eff}} = +\\infty$）或 `outChannelStream`，按序跟以可选钳制诊断、可选终端 `OUT(NONE)` 溢出以及关闭时的 `outChannelClose`（`outChannelPulse` 恒以 `DEPLETED` 关闭，`outChannelStream` 请求关闭时以 `BY_WORLD` 关闭）；保持 `inLocus` 不变、更新 `outLocus`，将 `absorbed` 递增钳制后的 `consumed` 并将 `dischargedThisTick` 递增 $\\Delta q$。")),
  ("OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick", (
      "不可拒收终端耗散汇、状态守卫与越界钳制",
      "连续未处理耗散按流来源合并并在 Stage 2 末每汇每步至多发出 1 次只读 `outChannelStream`；离散未处理脉冲直接发出 1 次只读 `outChannelPulse`。两者均不调用 `outChannelOpen` 或 `outChannelClose`，忽略任何响应并清空待刷出量。")),
  ("OGMR.engine_unhandled_unrefusable_firewall", (
      "终端耗散汇返回值无关性",
      "无论适配器在 `OUT(NONE)` 的 `outChannelPulse` / `outChannelStream` 回调中返回何种响应，核心的信道 ID 分配与耗散汇状态均不受影响。")),
  ("OGMR.engine_emitUnhandled_discrete_exact_trace", (
      "离散终端耗散单事件轨迹",
      "正量离散未处理耗散直接发出 1 次 `conceptId = none` 的 `outChannelPulse` 回调（不触发 `outChannelOpen` 或 `outChannelClose`），单调递增信道 ID 且不写入持久耗散表。")),
  ("OGMR.engine_flushPersistentUnhandled_firewall_and_trace", (
      "持久耗散汇合并刷新",
      "Stage 2 末的持久耗散汇刷新忽略适配器响应，为每条有正待刷出量的开放耗散汇发出 1 次 `conceptId = none` 的 `outChannelStream` 回调，不触发其他回调。")),
  ("OGMR.engine_unhandled_entry_ledger_exact", (
      "漏出与丢弃的 `unhandled` 记账",
      "LIF 正衰减漏出与未处理/微尘丢弃均累加至对应测度的 `unhandled` 计数列。")),
  ("OGMR.engine_status_checks_exact", (
      "状态校验与终态拒绝",
      "负步长返回 `INVALID_ARGUMENT`；终态实例（`FINISHED` 或 `CANCELLED`）拒绝 `Step` 与 `Cancel` 并无副作用返回 `INVALID_STATE`；活跃实例正常执行。")),
  ("OGMR.engine_conversion_terminal_trace", (
      "转换损耗的有效时长",
      "每跳转换分别报告本跳损耗；对连续输入，持久耗散汇取有效时长与可用窗口的较小值，刷新时取同一汇累计待处理时长的最大值。")),
  ("OGMR.engine_router_terminal_trace", (
      "路由余量与微尘截断的有效时长",
      "路由器的未分配余量与微尘截断均送往对应流键的耗散汇；连续输入按裁剪后的有效时长参与刷新最大时长计算。")),
  ("OGMR.engine_blocked_feed_trace", (
      "受阻 `OUT` 输入与终端信道复用",
      "受阻输入移除队首令牌而不触发概念回调，且 `OUT(NONE)` 从不调用 `outChannelOpen` 或 `outChannelClose`：正量连续回流直接分配或复用 `REST` 耗散汇并按有效时长裁剪；正量离散脉冲直接发出单次只读 `outChannelPulse`（`conceptId = none`），不触发开启或关闭回调。")),
  ("OGMR.engine_blocked_pending_trace", (
      "受阻 `OUT` 优先于微尘截断",
      "令牌提升合并后，受阻 `OUT` 队首令牌的处理优先于微尘截断，直接移除队首令牌且不打开或步进概念信道。")),
  ("OGMR.engine_out_locus_fiber_isolation", (
      "位置隔离（`inLocus ⊥ outLocus`）",
      "上下游位置上下文保持分离：\n\n1. 开启或步进 `IN` 与 `OUT(concept)` 信道时，无论回调返回何种 `newOutLocus`，均不修改信道的上游 `inLocus`；\n2. 续充连续 `OUT(concept)` 信道仅更新 `inLocus`，不覆盖世界已设置的自定义 `outLocus`。")),
  ("OGMR.engine_normalizeMatches_ratio_exact", (
      "命中增益归一化与比值不变",
      "非负命中增益之和不超过 $1$ 时原样保留；超过 $1$ 时按比例归一化至总和为 $1$，保持任意两项增益比值不变（$g_i' g_j = g_j' g_i$）。")),
  ("OGMR.engine_stepInChannel_supply_clamped", (
      "Stage 1 `IN` 供给钳制与流入记账",
      "任意步长下，`IN` 信道的供给量均钳制至 `[0, budget]`（$\\Delta\\tau = 0$ 时 `budget = 0`，否则为 $B_{\\text{eff}}\\Delta\\tau$），`inflow` 递增钳制后的供给量且零供给不注入令牌；多入口步进不减少任何测度的累计流入。")),
  ("OGMR.engine_diag_bandwidthClamped_on_open", (
      "`BANDWIDTH_CLAMPED` 触发条件",
      "在 `inChannelOpen` 或 `outChannelOpen` 中，发出 `BANDWIDTH_CLAMPED` 诊断当且仅当提交的有限带宽小于 $0$（此时钳制为 $0$，即密封持仓）。")),
  ("OGMR.engine_diag_suppliedClamped_on_inStep", (
      "`SUPPLIED_CLAMPED` 触发条件",
      "在 Stage 1 `IN` 步进中（含 $\\Delta\\tau = 0$），发出 `SUPPLIED_CLAMPED` 诊断当且仅当提交的供给量小于 $0$ 或超出本步 `budget`。")),
  ("OGMR.engine_diag_activationLimitHit_iff", (
      "`ACTIVATION_LIMIT_HIT` 触发条件",
      "发出 `ACTIVATION_LIMIT_HIT` 诊断当且仅当单步激活额度耗尽且仍有未完成的就绪波任务。")),
  ("OGMR.engine_diag_outStep_consumed_and_matchGain_exact", (
      "`OUT` 步进两项钳制诊断条件",
      "对 `OUT(concept)` 单步结算（`outChannelPulse` / `outChannelStream`）中的 `CONSUMED_CLAMPED` 与 `MATCH_GAIN_CLAMPED` 按固定顺序给出各自的充要触发条件。")),

  -- §5 Non-Normative Illustrative World Scenarios (7 @[ogmr_example] Walkthroughs)
  ("OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact", (
      "场景 1：多测度转换菱形与限流连续传感",
      "**拓扑与机制**：三测度词典（`mana`、`fire`、`ice`）经最优路径 `fire → mana → ice` 驱动世界传感节点，`MATCH` 连至 `shock`，`REST` 连至 `heat`，`heat` 的 `REST` 再连至 `nova`。\n\n**验证结果**：\n- 无节流 `outChannelPulse`（$B_{\\text{eff}} = +\\infty$）与大有限带宽 `outChannelStream`（$B_{\\text{eff}} = 10^6/\\text{s}$）结果一致（`shock = 56`、`heat = 14`、`nova = 3`、`unhandled = (21/2 mana, 3 fire, 1 ice)`，`held = 0`）；\n- 连续供给（`10·dTau`）跨步复用单一持久信道，不会反复开关；\n- 开窗限流（$B_{\\text{eff}} = 4$）在 $1\\times 1.0$、$2\\times 0.5$、$4\\times 0.25$ 及穿插 $\\Delta\\tau = 0$ 调度下产出一致的世界状态与 `held = 6`。")),
  ("OGMR.Examples.Ex2.ex2b_piercing_verified", (
      "场景 2：弹道载体、多目标穿透与脉冲/连续流对偶",
      "**拓扑与机制**：同一 `ballistic` 概念在 `outChannelOpen` 依据图推导的 `flowKind` 自动分化行为：经 `.lif` 触发的 `PULSE` 设为 $B_{\\text{eff}} = 10$ 成为弹道火球，直接来自 `IN` 的 `CONTINUOUS` 保持 $B_{\\text{eff}} = +\\infty$ 成为连续火焰喷射。弹道火球以 `FLOW` 驱动治疗光环、`MATCH` 驱动穿透、`REST` 驱动引爆或自环，并在持久 `outLocus` 上更新轨迹。\n\n**验证结果**：\n- 多目标穿透与单节点自环：维持 `heal = 8`、`propel = 12`，通过 `outChannelPulse` 对两名目标分别造成 `36` 与 `44` 伤害（合计 `100`，关闭距离 `40`）；\n- 裸弹道火球：推进消耗 `9`、尾迹火花 `4`（复用单一连续 `OUT(NONE)` 流）、撞墙通过 `outChannelPulse` 释放 `87`（合计 `100`，自然 `FINISHED`）；\n- 最大射程与部分阈值引爆：飞行期间密封余量缓冲，关闭时释放剩余能量；\n- 同概念对偶：无 `.lif` 直连触发 `CONTINUOUS` 火焰喷射（`flameJetDmg = 100`），加 `.lif` 触发 `PULSE` 弹道火球。")),
  ("OGMR.Examples.Ex3.ex3_all_three_scenarios_verified", (
      "场景 3：控制体持仓托管（零带宽密封）与延迟结算",
      "**拓扑与机制**：两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\\Theta = 100$），进入控制体托管节点 `escrow`。`outChannelOpen` 显式设置 $B_{\\text{eff}} = 0$ 将全部 `100` 密封在缓冲内；成交或取消时在 `outChannelStream` 中请求关闭，将缓冲解封进入 `MATCH` 或 `REST`。\n\n**验证结果**：\n- 两路出资经单次 `mergeLoci` 合并位置权重，持仓期间 `held = 100` 保持密封，不提前支付；\n- 成交结算：携 `matchList` 关闭，将全部 `100` 支付给收款方 C；\n- 取消退还：无命中关闭后按 `(60, 40)` 比例退还出资方 A 与 B；\n- 筹款不足：入口关闭后未达阈值的死态余额 `60` 自动刷回出资方 A。")),
  ("OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified", (
      "场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）",
      "**拓扑与机制**：二节点图（`N_Charge` 具 $\\Theta = 30, \\gamma = 0.1$，经有限带宽管道 $B = 10$ 连至 `N_Laser`）演示自动边界推导、`topologyBandwidth`、流持久化与步内跨阈。\n\n**验证结果**：\n- 核心为 `IN` 与 `N_Laser` 推导出 `topologyBandwidth = 10`，适配器按 `15/s` 动态供给；\n- 第 4 步关闭 `IN` 后实例保持 `ACTIVE` 直至管道排空全部 `30` 单位能量（`laserOpens = 1`，跨空管不会反复开关）；\n- `EXACT_SUBSTEP` 模式下，步内跨阈时刻 $\\tau_0 \\in (0, 1)$ 将剩余时长 `1 - τ₀` 向下游传播（$0 < \\text{emitted} < 10$），与 `FIXED` 模式（`emitted = 10`）对照并保持精确守恒。")),
  ("OGMR.Examples.Ex5.ex5_echo_feedback_verified", (
      "场景 5：收缩反馈回声环与死态刷出",
      "**拓扑与机制**：自动入口路由器 `N_In` 向反馈分流节点 `N_A` 注入初始 `100` 魔力脉冲；`N_A` 将一半送往 `N_Pulse`，另一半经有限带宽管道（$B = 20$）送入零漏率 LIF 累积器 `N_B`（$\\Theta = 10, \\gamma = 0$）并回馈至 `N_A`，形成衰减回声序列。\n\n**验证结果**：\n- 输出脉冲序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；\n- 末次发放后剩余的次阈值存量（`5` 单位）在无活跃上游后由 Stage 3 刷出（`unhandled = 5`、`held = 0`）并转入 `FINISHED`。")),
  ("OGMR.Examples.Ex6.ex6_reversible_modulation_verified", (
      "场景 6：可逆维持护盾、破碎反噬与取消回滚",
      "**拓扑与机制**：可逆魔法护盾（`arcane_shield`）在 `outChannelOpen` 设定有效带宽 $B_{\\text{eff}} = 10$，使核心在激活期按 $\\min(Q, 10\\cdot\\Delta\\tau)$ 从 `50` 魔力池切片并持续消耗维持费，`REST` 出口连接反噬节点（`shatter_nova`）。\n\n**验证结果**：\n- 自然耗尽：支付全部 `50` 维持费，以 `DEPLETED` 关闭并撤销护盾，触发 `0` 反噬；\n- 外部击碎：在 $t = 2$（无论 $\\Delta\\tau = 0$ 还是 $\\Delta\\tau = 1$）以零消耗请求关闭，支付 `20` 维持费并撤销护盾，将剩余 `30` 解封导向反噬伤害；\n- 显式 `Cancel`：立即以 `CANCELLED` 关闭撤销护盾，不触发步进回调与反噬。")),
  ("OGMR.Examples.Ex7.ex7_coincidence_summon_verified", (
      "场景 7：双源符合门、稳态漏出抑制与时间窗激活",
      "**拓扑与机制**：两路独立测度来源（`spirit` 与 `lifespan`）转换汇聚至共享漏积分符合门（$\\Theta = 90, \\gamma = 0.5$）并驱动召唤节点。\n\n**验证结果**：\n- 双源符合时间窗：两路在窗内错峰到达（$\\Delta t = 0.5\\text{ s}$）跨阈触发召唤（`energy = 90`，合并溯源 `[\"spirit\", \"lifespan\"]`）；间隔过宽（$\\Delta t = 5\\text{ s}$）则衰减至阈值以下（`0`）；\n- 单源频率抑制：离散递推上界（始终 $\\le 59 < 90$，对应连续稳态上界 $I / \\gamma < \\Theta$）保证仅反复灌注 `spirit` 不会触发召唤。")),

  -- ==========================================================================
  -- TIER 2: spec/interface.zh-CN.md (Language-Agnostic Abstract Interface)
  -- ==========================================================================
  -- §2 Object Model & Multi-Execution Concurrency
  ("OGMR.ApiContract.MultiRunContext", (
      "多执行实例上下文与并发隔离",
      "单个 `Context` 可并发管理多个异构 `Execution` 实例（各自拥有独立词典、图、无状态不可变 `Adapter` 与配置），可变宿主世界 $W$ 在每次 `Step` / `Cancel` 调用时传入。跨上下文共享令牌时须具备不同上下文标识。每个 `Execution` 拥有独立运行状态、从 `1` 开始单调递增的值类型 `ChannelId` 序列（`0` 表示无信道）与独立不变式；上下文同时维护活跃回调栈与单调递增的作用域编号。")),
  ("OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks", (
      "创建与销毁不触发回调",
      "`Execution.Create` 与 `Execution.Release` 不调用适配器回调，也不修改宿主世界 $W$。创建时绑定无状态 `Adapter` 并分配不冲突的实例标识；销毁（含哨兵 `0` 空操作）不影响其他并发 `Execution`。自动 `IN` 信道在首次 `Execution.Step` 时开启；如需 `CANCELLED` 关闭通知，须在销毁前显式调用 `Execution.Cancel`。")),
  ("OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv", (
      "跨执行实例状态隔离与终态守卫",
      "在多执行实例 `Context` 中对任一活跃 `Execution` 执行 `Step` 或 `Cancel`，保持上下文及全部执行实例不变式，不触碰其他并发 `Execution`。`Cancel` 将实例状态转为 `CANCELLED`；对非零实例 ID，重入检查（`REENTRANT_CALL`）优先于负步长检查（`INVALID_ARGUMENT`），终态实例（`FINISHED` / `CANCELLED`）返回 `INVALID_STATE`。")),
  ("OGMR.ApiContract.api_runGetState_exact", (
      "`Execution.GetState` 状态查询",
      "`Execution.GetState` 对哨兵 `0` 或已销毁/不存在的实例返回 `FINISHED`，对存活实例返回当前生命周期状态（`ACTIVE`、`FINISHED` 或 `CANCELLED`）。")),
  ("OGMR.ApiContract.api_stepRun_cancelRun_guards_complete", (
      "控制调用守卫优先级",
      "哨兵 `0` 返回 `INVALID_ARGUMENT`。对非零实例 ID，守卫按以下顺序生效：重入返回 `REENTRANT_CALL` → 负 `Step` 步长返回 `INVALID_ARGUMENT` → 不存在或已销毁实例返回 `INVALID_STATE`。构建器查找未知非零资产 ID 时返回 `NOT_FOUND`。")),

  -- §3 Authoring Abstractions, JSON Codec & Extension Lowering Soundness
  ("OGMR.lexiconBuilder_import_and_build_sound", (
      "多源词典构建、菱形导入与编译",
      "跨领域词典作者层通过 `Import` 合并同一 `Context` 下的独立词典并编译：\n\n1. 导入不同 `Context` 的词典返回 `INVALID_ARGUMENT`；\n2. 同一命名空间（测度或概念）内若不同 ID 占用相同 UTF-8 名称，导入原子失败并返回 `ALREADY_EXISTS`；\n3. 重复导入同一源词典为恒等操作（菱形导入幂等）；\n4. 编译按上下文测度 ID 升序映射为稠密索引（保持字典序决胜顺序一致），保留 `allowedMeasures` 白名单与命名参数区间，并验证转换边合法及全局无套利估值（`IsValidValuation`，见 Tier 0 第 1 节）；\n5. 任意重排测度、概念或转换边的声明顺序，编译得到相同的符号索引与规范转换路由表。")),
  ("OGMR.builders_status_matrix_sound", (
      "构建器状态码优先级与校验委托",
      "`LexiconBuilder`、`PatternBuilder` 与 `GraphBuilder` 遵循统一的校验规则与错误优先级：\n\n- 哨兵 `0` ID、重复白名单项、非法参数区间、重名参数及越界标量（`INVALID_ARGUMENT`）先于存在性查找（`NOT_FOUND`）；\n- 概念测度白名单解析：空表需显式测度，单元素支持自动继承或匹配，两个及以上需显式白名单成员；\n- 节点阈值/漏率委托 Tier 1 基础节点校验（$\\Theta = 0$ 时允许任意 $\\gamma \\ge 0$），出口兼容性委托 Tier 1 出口规则；表面内部信道带宽拒绝 $< 0$ 并将 `0` 降阶为 $+\\infty$，使暂存信道满足 Core IR 的 `validInternalBandwidth` 约束；\n- `GraphBuilder.AddInstance` 要求同上下文资产，`GraphBuilder.Build` 保证产物结构合法且良类型。")),
  ("OGMR.builders_clear_preserves_inv", (
      "构建器 `Clear` 重置与单调上下文 ID",
      "对任意构建器调用 `Clear` 仅清空本地暂存条目，保留所属 `Context` / 已编译词典绑定且幂等：\n\n1. `LexiconBuilder.Clear` 清空暂存测度、概念与转换边，不回退上下文全局单调 ID 计数器（后续注册不复用旧 ID）；\n2. `PatternBuilder.Clear` 清空暂存节点与内部信道，后续 `AddNode` 从 `1` 重新分配局部节点 ID；\n3. `GraphBuilder.Clear` 清空暂存实例与跨实例信道，后续 `AddInstance` 从 `1` 重新分配局部实例 ID。")),
  ("OGMR.authoring_builder_and_composition_sound", (
      "构建器、模块化组合与置换不变性",
      "可复用流图片段（`Pattern`）、`PatternBuilder` 与多实例 `GraphBuilder` 均降阶为统一的 Core IR，运行期行为与回调独立于作者层组合来源（图正交性）：\n\n1. `PatternBuilder` 编译产出合法非空 `Pattern`，或直接编译出包含至少一个自动 `IN` 入口的可执行 `Graph`；\n2. 多实例组合中，某节点成为自动 `IN` 入口当且仅当它是源 `Pattern` 的零入度无概念节点且未接收任何跨实例连线；\n3. 多实例组合展平并通过静态校验后，与手写等价图编译得到相同的 Core IR，在任意调度下运行结果一致；\n4. 交换前两个实例并重映射跨实例信道保持图同构。")),
  ("OGMR.patternBuilderBuild_sound", (
      "Pattern 与独立 Graph 编译",
      "`PatternBuilder` 编译 `Pattern` 产出合法非空的可复用流图片段；直接编译独立 `Graph` 时额外校验至少存在一个自动 `IN` 入口，产出良类型的可执行 Core IR。")),
  ("OGMR.extension_lowering_soundness", (
      "扩展与语法糖降阶契约",
      "上层扩展编译成功，当且仅当它降阶为通过静态校验的合法流图并生成对应 Core IR。编译产物继承全部 Core IR 结构不变式与运行时守恒、信道及全局李雅普诺夫定理；降阶为同一流图的两种扩展在任意调度下观察等价。")),
  ("OGMR.JsonLexicon", (
      "类型化 JSON 互换与精确往返",
      "类型化 JSON 互换模型（`JsonLexicon`、`JsonPattern`、`JsonGraph`）定义 JSON 与核心结构之间的降阶、原子替换与规范导出：\n\n- 词法解析与结构 Schema 校验先于类型化降阶执行，失败时报告结构化 `JsonErrorCode`；\n- 降阶过程解析符号引用（含外部与内联 `Pattern`、命名实例与跨实例信道）、自动继承唯一绑定测度、支持位置或命名参数、将缺失、`null` 或 `0` 带宽映射为 $+\\infty$（负带宽返回 `valueOutOfRange`），并委托 Tier 0–1 核心校验器完成语义验证；\n- 构建器 `LoadJson` 仅在全部语义校验通过时替换暂存状态，错误时原状态不变；\n- `DumpJson` 保留测度、原始转换边、概念白名单、命名参数区间、节点顺序与内部信道，使已编译词典与合法 `Pattern` 精确往返。")),
  ("OGMR.json_pattern_graph_lowering_sound", (
      "Pattern JSON 向可执行 Graph 降阶",
      "Pattern JSON 成功编译为可执行 `CoreGraph` 时，产物满足全部 Tier 0–1 静态与良类型不变式。")),
  ("OGMR.lexicon_json_roundtrip_complete", (
      "词典 JSON 精确往返",
      "任意已编译词典经规范 JSON 导出再重新加载均会成功，且测度、概念（含白名单与命名参数区间）、原始转换边与编译所得最优路由表保持一致。")),
  ("OGMR.pattern_json_roundtrip_complete", (
      "Pattern JSON 精确往返",
      "任意合法 `Pattern` 经规范 JSON 导出再重新加载均会成功，且节点数、各索引位置节点定义（保持节点顺序）及完整内部信道列表保持一致。")),
  ("OGMR.json_graph_lowering_sound", (
      "模块化 Graph JSON 解析与展平",
      "包含外部/内联 `Pattern`、命名实例与跨实例信道的模块化 Graph JSON 降阶展平后，产物满足全部 Tier 0–1 静态与良类型不变式。")),
  ("OGMR.json_builder_load_atomic_sound", (
      "构建器 JSON 原子替换与回滚",
      "三类构建器（`LexiconBuilder`、`PatternBuilder`、`GraphBuilder`）的 `LoadJson` 满足原子替换语义：\n\n1. 成功时保留所属 `Context` / 词典绑定并更新暂存状态（`LexiconBuilder` 单调推进上下文 ID 计数器）；\n2. 语法、Schema 或语义错误时保持构建器原有暂存状态与 ID 分配器不变。")),

  -- §4 Callback Permissions, Non-Reentrancy & Input Clamping
  ("OGMR.ApiContract.api_perRun_nonReentrancy_guard", (
      "按执行实例非重入保护",
      "非重入限制通过按 `Execution` 维护的活跃回调调用栈动态执行：\n\n1. 任意嵌套深度（含 `A → B → A`）下，对处于活跃回调栈中的实例调用 `Step`（优先于负步长检查）或 `Cancel` 均返回 `REENTRANT_CALL` 且不修改状态；`Release` 为空操作；\n2. 不在活跃回调栈中的其他执行实例不受阻塞；\n3. 退出回调帧时恢复调用栈与活跃作用域集合，作用域编号单调递增不回退。")),
  ("OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime", (
      "嵌套重入保护与作用域令牌过期",
      "受保护回调派发帧在任意嵌套深度下保持三条隔离性质：\n\n- 退出 `inChannelOpen`、`outChannelOpen`、`inChannelStep`、`outChannelPulse`、`outChannelStream` 或 `mergeLoci` 回调帧时恢复活跃栈、推进单调作用域编号，并立即使该帧签发的作用域令牌失效（只读 `OUT(NONE)` 不签发写令牌，`outChannelPulse` 的 `Close` 不改变关闭状态）；\n- 即使外层或深层嵌套回调保存了 `OpenScope`、`InScope`、`OutScope` 或 `LocusSink` 令牌，在退出原帧后或后续任意回调帧内使用均返回 `INVALID_STATE`；\n- 在 `A → B → A` 嵌套回调中封锁 `A` 与 `B` 的控制重入，同时允许控制其他实例 `C`。")),
  ("OGMR.ApiContract.scoped_callback_firewall_exact", (
      "作用域回调权限与信道角色限制",
      "四组作用域令牌（`OpenScope`、`InScope`、`OutScope`、`LocusSink`）按回调种类限制十一项作用域操作：\n\n1. 已过期令牌与未提供写令牌：所有操作均返回 `INVALID_STATE`；\n2. `OpenScope`（`inChannelOpen` / `outChannelOpen`）：允许 `SetBandwidth`、`SetOutLocus` 与 `Close`；`OUT(NONE)` 不触发 `outChannelOpen`；\n3. `InScope`（`inChannelStep`）：允许 `Supply`、`SetOutLocus` 与 `Close`；\n4. `OutScope`（`outChannelPulse` / `outChannelStream`）：在 `OUT(concept)` 上允许 `Consume`、非负 `AddMatch`（负增益返回 `INVALID_ARGUMENT`）、`SetOutLocus` 与 `Close`（其中 `outChannelPulse` 的 `Close` 为返回 `OK` 的纯空操作，`outChannelStream` 的 `Close` 解封剩余缓冲并以 `BY_WORLD` 关闭）；在只读 `OUT(NONE)` 上不签发写令牌；\n5. `LocusSink`（`mergeLoci`）：仅在活跃 `mergeLoci` 帧内允许 `Write`。")),
  ("OGMR.ApiContract.api_cross_context_token_isolation", (
      "跨上下文回调令牌隔离",
      "来自不同 `Context` 的活跃作用域令牌（`active = true`）在全部十一项操作上均返回 `INVALID_ARGUMENT`，即使局部作用域编号恰好相同也不影响目标上下文的活跃帧；已过期令牌（`active = false`）无论原属哪个上下文均返回 `INVALID_STATE`。"))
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
  ("OgmrPattern",        "已编译的不可变可复用子图 G = (V, E)，用于 OgmrGraphBuilder 组合，支持只读查询与规范 JSON 导出。"),
  ("OgmrGraph",          "已编译的不可变可执行图（要求至少 1 个自动 IN 入口），支持自动入口只读预览。"),
  ("OgmrAdapter",        "无状态不可变回调分发表，可跨执行实例与世界并发复用；世界 userdata 在每次 Step/Cancel 调用时传入。"),
  ("OgmrLexiconBuilder", "可变词典构建器，支持原子菱形导入、原子 LoadJson 与 Clear 复用；Build 后保持暂存状态不变。"),
  ("OgmrPatternBuilder", "可变 Pattern 构建器，支持原子 LoadJson 与 Clear 复用，可编译为 OgmrPattern 或直接编译为 OgmrGraph。"),
  ("OgmrGraphBuilder",   "可变图组合构建器，支持多实例连线、原子 LoadJson 与 Clear 复用，展平编译为可执行 OgmrGraph。"),
  ("OgmrAdapterBuilder", "可变适配器构建器，支持回调配置与 Clear 复用；Build 后保持配置不变。"),
  ("OgmrExecution",      "可变执行实例；每次调用 Step/Cancel 时传入世界 userdata，Create/Release 不触发回调，禁止对同一实例重入。"),
  ("OgmrChannelOpenContext",    "仅在当前活跃 inChannelOpen 或 outChannelOpen 回调内有效的非拥有作用域令牌。"),
  ("OgmrInChannelContext",      "仅在当前活跃 inChannelStep 回调内有效的非拥有作用域令牌。"),
  ("OgmrOutChannelContext",     "仅在当前活跃 OUT(concept) 的 outChannelPulse 或 outChannelStream 回调内有效的非拥有作用域令牌（只读 OUT(NONE) 上为 NULL）。"),
  ("OgmrLocusSink",      "仅在当前活跃 mergeLoci 回调内有效的非拥有 Locus 写入槽。")
]

@[ogmr_zh_registry valueIdDocZh]
def valueIdDocZhEntries : List (String × String) := [
  ("OgmrMeasureId",  "上下文全局单调递增的测度标识符（0 = OGMR_MEASURE_ID_NONE）。"),
  ("OgmrConceptId",  "上下文全局单调递增的概念标识符（0 = OGMR_CONCEPT_ID_NONE）。"),
  ("OgmrNodeId",     "单个 OgmrPattern 内从 1 开始的局部节点标识符（0 = OGMR_NODE_ID_NONE）。"),
  ("OgmrInstanceId", "单个 OgmrGraphBuilder 内从 1 开始的局部实例标识符（0 = OGMR_INSTANCE_ID_NONE）。"),
  ("OgmrChannelId",  "单个执行实例内从 1 开始单调递增的 64 位信道关联键（0 = OGMR_CHANNEL_ID_NONE）。")
]

@[ogmr_zh_registry abiHeaderConventionZh]
def abiHeaderConventionZhEntries : List (String × (String × String)) := [
  ("versionMacros",
   ("版本宏",
    s!"`OGMR_VERSION_MAJOR = {versionMajor}` 与 `OGMR_VERSION_MINOR = {versionMinor}` 锁定至规范基线 `v{versionString}`；`OGMR_VERSION_PATCH` 为独立的 12 位（`0..4095`）原生实现修订号，仅随缺陷修复与性能优化递增，不影响规范与 ABI 兼容性。")),
  ("linkageAndCallConv",
   ("调用与可见性宏",
    "导出函数统一声明为 `OGMR_API <ret> OGMR_CALL <name>(...)`。")),
  ("scalarSentinels",
   ("基础标量与哨兵",
    "`OgmrBool` 为 4 字节 `uint32_t`（`OGMR_FALSE = 0`、`OGMR_TRUE = 1`）；`OGMR_STRLEN = SIZE_MAX` 表示按 NUL 结尾的 C 字符串自动测长；五类值标识符均以 `0`（`OGMR_*_ID_NONE`）作为缺失哨兵（其中 `OgmrChannelId` 为 64 位 `uint64_t`）。"))
]

@[ogmr_zh_registry generalContractZh]
def generalContractZhEntries : List (String × (String × String)) := [
  ("outputClearing",  ("输出指针入口清零", "凡接收非 NULL 输出指针（指向句柄、值标识符或输出结构体 `out*`，含 `*Info`、`OgmrConversionRoute` 与 `OgmrJsonError`）的函数，均在参数校验前先将其清零或全零初始化。")),
  ("nullSafeRelease", ("NULL 安全引用计数与任意释放顺序", "全部 `ogmr*AddRef` 与 `ogmr*Release` 函数对 `NULL` 均为空操作。共享不可变句柄采用原子引用计数并由依赖对象内部保活，可按任意顺序释放。")),
  ("locusAlignment",  ("Locus 16 字节对齐保证", "核心传入适配器回调的每个非空 `OgmrBytesView.data` 至少按 `max(16, alignof(max_align_t))` 字节对齐（64 位平台为 16 字节；`size == 0` 时 `data == NULL`）。")),
  ("countBeforePtr",  ("数组视图（计数在前、指针在后）约定", "所有数组视图统一采用 `(count, ptr)` 顺序，并要求 `count == 0 || ptr != NULL`。")),
  ("concurrency",     ("并发与线程安全", "共享不可变句柄（`OgmrContext`、`OgmrLexicon`、`OgmrPattern`、`OgmrGraph`、`OgmrAdapter`）支持跨线程无锁并发读取（`OgmrAdapter` 无状态，世界 `userdata` 在每次 `Step`/`Cancel` 调用时传入并只需在单次调用期间有效）。独占所有权的可变构建器与 `OgmrExecution` 跨线程访问须外部加锁。")),
  ("borrowedViews",   ("借用视图与回调载荷生命周期", "只读查询返回的 `*Info` 借用视图执行零堆分配，在所属 `OgmrLexicon` 或 `OgmrPattern` 存活期间持续有效。`DumpJson` 传给 `OgmrStringSinkFn` 的 UTF-8 切片仅在同步回调期间有效。回调载荷指针及其内嵌视图（`inLocus`、`outLocus`、`params`、`entries`）仅在当前回调执行期间借用有效。")),
  ("compileTimeExactness",
   ("编译期精确有理数校验",
    "构建期校验与图编译（权重和、无套利环、规范最优路由、平行无限边合并、零延迟收缩环与拓扑带宽求解）均对传入的 IEEE-754 输入执行精确有理数运算；有限正 `topologyBandwidth` 以单次就近偶舍入物化并钳制至 `[DBL_TRUE_MIN, DBL_MAX]`。")),
  ("runtimeBinary64Boundary",
   ("运行期 IEEE-754 Binary64 边界与不造量",
    "`ogmrExecutionStep` 保证单步有界终止、不造量与回调后零分配提交。回调边界上的 `budget` 对 `OUT(concept)` 公布向下安全的非 `FLOW` 预算（上限 `DBL_MAX`），对 `OUT(NONE)` 公布离散或合并耗散量，对 `IN` 公布本步供给上限（`dTau == 0.0` 时为 `0.0`，否则为 `B_eff * dTau`）。极端溢出按 `DBL_MAX` 分片排空（每汇每步至多 20 次回调，超过 `16 * DBL_MAX` 时有界饱和）。回调量化向下舍入 `< 1 ULP`，小于 `DBL_TRUE_MIN` 的边界量不改变内部路由。")),
  ("runtimePrecisionAndDecay",
   ("运行期定宽精度与解析指数衰减",
    "运行期数值算术采用无堆分配的定宽扩展精度表示；核心在回调结算前预先保留可失败的暂存存储，并以零堆分配提交结果状态（与 `OUT_OF_MEMORY` 契约一致）。在可表达域内保留余量且不造量，不将正缓冲余额当作微尘丢弃。对正漏率 LIF 节点（`leak > 0`），原生运行时使用解析指数衰减 `exp(-leak * dTau)`，Lean 4 参考模型使用有理 Padé `[0/3]`；两者在临界阈值处的微小差异及超出定宽可表达域的极端大数抵消均受向下不造量保护。定宽运行期算术在有界相对指数窗口内工作；超出该动态范围的超稀疏子窗口余量将保守暂存至后续步长排空，严格守住不造量与因果容量约束（对子窗口补数与余量采用有界向下安全舍入，而非无界精确有理数守恒）。"))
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
  ("openSetBandwidth", ("允许（`inChannelOpen`，默认 $+\\infty$，$0$ = 持仓）", "允许（`outChannelOpen`，默认 $+\\infty$，$0$ = 持仓）", "不调用（无 `outChannelOpen`）", "`INVALID_STATE`")),
  ("openSetOutLocus",  ("允许（`inChannelOpen`）", "允许（`outChannelOpen`）", "不调用（无 `outChannelOpen`）", "`INVALID_STATE`")),
  ("openClose",        ("允许（`inChannelOpen`，以 `BY_WORLD` 关闭）", "允许（`outChannelOpen`，导向 `REST` 并关闭）", "不调用（无 `outChannelOpen`）", "`INVALID_STATE`")),
  ("inSupply",         ("允许（`inChannelStep`，钳制至 `[0, budget]`）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`INVALID_STATE`")),
  ("inSetOutLocus",    ("允许（`inChannelStep`）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`INVALID_STATE`")),
  ("inClose",          ("允许（`inChannelStep`，以 `BY_WORLD` 关闭）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`INVALID_STATE`")),
  ("outConsume",       ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（钳制至 `[0, budget]`）", "传入 `NULL`（传 `NULL` 返回 `INVALID_ARGUMENT`，过期句柄返回 `INVALID_STATE`）", "`INVALID_STATE`")),
  ("outAddMatch",      ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（有限增益 $\\ge 0$）", "传入 `NULL`（传 `NULL` 返回 `INVALID_ARGUMENT`，过期句柄返回 `INVALID_STATE`）", "`INVALID_STATE`")),
  ("outSetOutLocus",   ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许", "传入 `NULL`（传 `NULL` 返回 `INVALID_ARGUMENT`，过期句柄返回 `INVALID_STATE`）", "`INVALID_STATE`")),
  ("outClose",         ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（`outChannelStream` 解封 $q_{\\text{after}}$ 并以 `BY_WORLD` 关闭；`outChannelPulse` 为返回 `OK` 的空操作）", "传入 `NULL`（传 `NULL` 返回 `INVALID_ARGUMENT`，过期句柄返回 `INVALID_STATE`）", "`INVALID_STATE`")),
  ("locusWrite",       ("允许（仅 `mergeLoci`）", "允许（仅 `mergeLoci`）", "允许（仅 `mergeLoci`）", "`INVALID_STATE`"))
]

@[ogmr_zh_registry firewallRowZh]
def firewallRowZhEntries : List (String × (String × String × String)) := [
  ("bwClamped",   ("`IN` `inChannelOpen` 或 `OUT(concept)` `outChannelOpen` 带宽 $B_{\\text{eff}}$", "`NaN`、$-\\infty$ 或 $< 0$", "钳制为 $0$（密封持仓）；$+\\infty$ 与默认值保持无界")),
  ("supClamped",  ("`IN` `inChannelStep` 供给量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$（$\\Delta\\tau = 0$ 时为 $0$）")),
  ("consClamped", ("`OUT(concept)` `outChannelPulse` / `outChannelStream` 消耗量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$")),
  ("matchClamp",  ("单步累计 `ogmrOutChannelContextAddMatch` 增益", "单步累计增益和 $\\sum g_k > 1$", "按比例归一化至总和为 $1$，保持两两比值不变")),
  ("actLimit",    ("同步级联 / 因果波激活次数", "达到 `maxActivationsPerStep` 且仍有未完成任务", "剩余就绪令牌与 LIF 节点保留至下一步"))
]

/-! ## 3. Chinese Translations for All 8 Enums & Enumerators -/

@[ogmr_zh_registry enumDocZh]
def enumDocZhEntries : List (String × String) := [
  ("OgmrStatus",           "覆盖构建、JSON 互换、只读查询、作用域回调及执行的统一 C11 状态码。"),
  ("OgmrExitKind",         "Pattern 与图组合中内部信道的出边出口类别。"),
  ("OgmrStepMode",         "步内 LIF 跨阈时机处理模式。"),
  ("OgmrExecutionState",   "`OgmrExecution` 生命周期状态（`0 = FINISHED` 保证零初始化安全）。"),
  ("OgmrFlowKind",         "由图拓扑推导并在 `outChannelOpen` 报告给 `OUT(concept)` 信道的流态类别。"),
  ("OgmrCloseReason",      "边界信道关闭时在 `inChannelClose` / `outChannelClose` 中报告的终止原因。"),
  ("OgmrDiagnosticCode",   "运行时钳制与激活上限诊断码。"),
  ("OgmrJsonErrorCode",    "构建器 `LoadJson` 操作在 `OgmrJsonError` 中报告的结构化错误码。")
]

@[ogmr_zh_registry enumItemDocZh]
def enumItemDocZhEntries : List (String × String) := [
  -- OgmrStatus
  ("OGMR_STATUS_OK",                "操作成功。"),
  ("OGMR_STATUS_INVALID_ARGUMENT",  "空必填指针、空名称、NaN/非法浮点数、非法区间/白名单/参数个数、索引越界、bandwidth < 0.0、负/非有限 dTau、跨上下文资产或活跃外部回调令牌，或哨兵 0 ID。"),
  ("OGMR_STATUS_INVALID_STATE",     "回调令牌已过期（无论原属哪个上下文），或终态执行实例（FINISHED/CANCELLED）。"),
  ("OGMR_STATUS_VALIDATION_FAILED", "词典存在套利环、次马尔可夫权重和 > 1、测度转换不可达、非收缩零延迟环、缺少自动 IN 入口、缺少必填适配器回调，或非法 JSON 载荷。"),
  ("OGMR_STATUS_ALREADY_EXISTS",    "同一词典命名空间内测度/概念重名，或原子导入时不同 ID 发生同名冲突。"),
  ("OGMR_STATUS_REENTRANT_CALL",    "在执行实例的适配器回调期间重入该实例，或在同线程的分配器回调期间重入可变构建器。"),
  ("OGMR_STATUS_NOT_FOUND",         "未知非零测度/概念/节点/实例 ID，或只读查询中未找到符号名。"),
  ("OGMR_STATUS_OUT_OF_MEMORY",     "内存分配失败（分配器返回 NULL）。"),
  ("OGMR_STATUS_FORCE32",           "强制 32 位枚举宽度。"),
  -- OgmrExitKind
  ("OGMR_EXIT_KIND_NONE",    "无概念内部节点（conceptId == 0）的出边。"),
  ("OGMR_EXIT_KIND_FLOW",    "世界动作节点（conceptId != 0）的静态预分流 FLOW 出边（按 dq 切分，受 Q 与单步剩余有限容量 B_eff * dTau 约束）。"),
  ("OGMR_EXIT_KIND_MATCH",   "世界动作节点的接触/命中耦合 MATCH 出边。"),
  ("OGMR_EXIT_KIND_REST",    "世界动作节点的余量补集 REST 出边。"),
  ("OGMR_EXIT_KIND_FORCE32", "强制 32 位枚举宽度。"),
  -- OgmrStepMode
  ("OGMR_STEP_MODE_FIXED",         "单步先注水后切片（Refill-Then-Slice）执行，并在步初统一计算 LIF 衰减。"),
  ("OGMR_STEP_MODE_EXACT_SUBSTEP", "在步内 LIF 跨阈时刻 tau0 处切分演化，并将剩余步长（dTau - tau0）向下游传播（leak == 0.0 时精确求解线性跨阈时刻；leak > 0.0 时求解解析指数跨阈时刻）。"),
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
  ("OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED",   "单步累计 ogmrOutChannelContextAddMatch 增益之和超过 1.0，已按比例归一化并保持两两比值不变。"),
  ("OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT", "触及 maxActivationsPerStep 上限且仍有未完成就绪任务，剩余任务顺延至下一步。"),
  ("OGMR_DIAGNOSTIC_CODE_FORCE32",              "强制 32 位枚举宽度。"),
  -- OgmrJsonErrorCode
  ("OGMR_JSON_ERROR_NONE",               "无错误（零初始化哨兵）。"),
  ("OGMR_JSON_ERROR_SYNTAX",             "RFC-8259 词法或语法 JSON 解析错误。"),
  ("OGMR_JSON_ERROR_SCHEMA_TYPE",        "JSON 值的结构类型或基本类型不符。"),
  ("OGMR_JSON_ERROR_MISSING_FIELD",      "缺少必填 JSON 对象字段或不可自动继承的测度/参数。"),
  ("OGMR_JSON_ERROR_UNKNOWN_FIELD",      "未识别的 JSON 对象字段或未知命名概念参数。"),
  ("OGMR_JSON_ERROR_UNRESOLVED_REF",     "未知测度、概念、Pattern、实例或节点引用。"),
  ("OGMR_JSON_ERROR_DUPLICATE_NAME",     "重复的测度名、概念名、白名单项、参数名、局部节点名或实例名。"),
  ("OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE", "空名称、非法区间、非有限标量、权重超出 [0, 1]、带宽 < 0，或负阈值/漏率。"),
  ("OGMR_JSON_ERROR_VALIDATION_FAILED",  "图/词典语义不变式违反（如参数个数不符、exitKind 不兼容或静态校验失败）。"),
  ("OGMR_JSON_ERROR_FORCE32",            "强制 32 位枚举宽度。")
]

/-! ## 4. Chinese Translations for All 29 Standard-Layout Structs & Every Field -/

@[ogmr_zh_registry structDocZh]
def structDocZhEntries : List (String × String) := [
  ("OgmrBytesView",        "非拥有不透明字节切片，表示位置上下文（Locus）；核心传入非空切片时保证 16 字节对齐。"),
  ("OgmrStringView",       "非拥有 UTF-8 字节切片（以 NUL 结尾的 C 字符串可传 OGMR_STRLEN）。"),
  ("OgmrRange",            "闭非空实数区间 [min, max]，支持 -INFINITY 与 +INFINITY 无界端点。"),
  ("OgmrAllocator",        "可选自定义对齐内存分配器，在 ogmrContextCreate 时按值拷贝。"),
  ("OgmrContextDesc",      "引擎级数值精度与单步激活上限配置（全零初始化即采用安全默认值）。"),
  ("OgmrParamDesc",        "概念参数描述符，含可选 UTF-8 名称与闭钳制区间。"),
  ("OgmrConceptDesc",      "词典概念描述符，含静态测度白名单与参数描述。"),
  ("OgmrNodeDesc",         "Pattern 节点描述符。"),
  ("OgmrChannelDesc",      "Pattern 内连接两个节点的有向内部信道描述符。"),
  ("OgmrGraphChannelDesc", "OgmrGraphBuilder 中的跨实例内部信道描述符。"),
  ("OgmrNamedPattern",     "传给 ogmrGraphBuilderLoadJson 的命名已编译 Pattern 条目。"),
  ("OgmrJsonError",        "纯值 JSON 解析/校验诊断输出结构体。"),
  ("OgmrExecutionDesc",    "单个执行实例的可选配置（ogmrExecutionCreate 会拷贝 *desc 及 initialLocus 字节内容）。"),
  ("OgmrMeasureInfo",      "借自 OgmrLexicon 的只读测度元数据。"),
  ("OgmrConceptInfo",      "借自 OgmrLexicon 的只读概念元数据。"),
  ("OgmrConversionInfo",   "来自 OgmrLexicon 的只读原始有向转换边元数据。"),
  ("OgmrConversionRoute",  "已编译的规范最优转换路由摘要。"),
  ("OgmrNodeInfo",         "借自 OgmrPattern 的只读节点元数据。"),
  ("OgmrChannelInfo",      "来自 OgmrPattern 的只读内部信道元数据。"),
  ("OgmrGraphEntryInfo",   "来自已编译 OgmrGraph 的只读自动 IN 入口预览。"),
  ("OgmrInChannelOpenInfo",           "传给可选 inChannelOpen 回调的自动 IN 边界信道开启载荷。"),
  ("OgmrInChannelStepInfo",           "传给 inChannelStep 回调的连续 IN 供给步进载荷。"),
  ("OgmrInChannelCloseInfo",          "传给可选 inChannelClose 回调的 IN 边界信道关闭载荷。"),
  ("OgmrOutChannelOpenInfo",          "传给 outChannelOpen 回调的 OUT(concept) 边界信道开启载荷（OUT(NONE) 不调用）。"),
  ("OgmrOutChannelPulseInfo",         "传给 outChannelPulse 回调的瞬时脉冲结算载荷（不含 dTau；conceptId == 0 表示离散只读 OUT(NONE) 耗散）。"),
  ("OgmrOutChannelStreamInfo",        "传给 outChannelStream 回调的时间步进输出载荷（CONTINUOUS、有限带宽 PULSE 或合并的连续 OUT(NONE)）。"),
  ("OgmrOutChannelCloseInfo",         "传给 outChannelClose 回调的 OUT(concept) 关闭载荷（自然终止与取消时与 outChannelOpen 1:1 配对；Release 跳过回调；OUT(NONE) 不调用）。"),
  ("OgmrLocusMergeEntry",  "传入 N 元 mergeLoci 的加权 Locus 条目。"),
  ("OgmrDiagnostic",       "运行时钳制与激活上限诊断载荷。")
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
  ("OgmrChannelDesc.fromNodeId", "从 1 开始的起点节点 ID（须 != 0）。"),
  ("OgmrChannelDesc.toNodeId",   "从 1 开始的终点节点 ID（须 != 0）。"),
  ("OgmrChannelDesc.exitKind",   "内部源节点须为 NONE；概念源节点须为 FLOW、MATCH 或 REST。"),
  ("OgmrChannelDesc.weight",     "有限次马尔可夫权重，取值 [0.0, 1.0]。"),
  ("OgmrChannelDesc.bandwidth",  "非负信道容量，取值 [0.0, +INFINITY]（0.0 与 +INFINITY 均表示无限带宽）。"),
  -- OgmrGraphChannelDesc
  ("OgmrGraphChannelDesc.fromInstanceId", "从 1 开始的源实例 ID（须 != 0）。"),
  ("OgmrGraphChannelDesc.fromNodeId",     "源 Pattern 内从 1 开始的节点 ID（须 != 0）。"),
  ("OgmrGraphChannelDesc.exitKind",       "按源节点 conceptId 校验出口类别。"),
  ("OgmrGraphChannelDesc.toInstanceId",   "从 1 开始的目标实例 ID（须 != 0）。"),
  ("OgmrGraphChannelDesc.toNodeId",       "目标 Pattern 内从 1 开始的节点 ID（须 != 0）。"),
  ("OgmrGraphChannelDesc.weight",         "有限次马尔可夫权重，取值 [0.0, 1.0]。"),
  ("OgmrGraphChannelDesc.bandwidth",      "非负信道容量，取值 [0.0, +INFINITY]（0.0 与 +INFINITY 均表示无限带宽）。"),
  -- OgmrNamedPattern
  ("OgmrNamedPattern.name",    "必填非空唯一 UTF-8 Pattern 标识符，供图 JSON 实例引用。"),
  ("OgmrNamedPattern.pattern", "必填非 NULL 的同上下文已编译 OgmrPattern 句柄。"),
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
  ("OgmrNodeInfo.id",         "Pattern 内从 1 开始的局部节点标识符。"),
  ("OgmrNodeInfo.measureId",  "已解析的上下文唯一测度标识符。"),
  ("OgmrNodeInfo.conceptId",  "内部节点为 0，否则为上下文唯一概念标识符。"),
  ("OgmrNodeInfo.paramCount", "参数个数（内部节点为 0）。"),
  ("OgmrNodeInfo.threshold",  "LIF 阈值（>= 0.0）。"),
  ("OgmrNodeInfo.leak",       "LIF 漏率（>= 0.0）。"),
  ("OgmrNodeInfo.params",     "借用参数数组，在所属 OgmrPattern 存活期间有效（paramCount == 0 时为 NULL）。"),
  -- OgmrChannelInfo
  ("OgmrChannelInfo.fromNodeId", "从 1 开始的起点节点标识符。"),
  ("OgmrChannelInfo.toNodeId",   "从 1 开始的终点节点标识符。"),
  ("OgmrChannelInfo.exitKind",   "出口类别（NONE、FLOW、MATCH 或 REST）。"),
  ("OgmrChannelInfo.weight",     "次马尔可夫边权重，取值 [0.0, 1.0]。"),
  ("OgmrChannelInfo.bandwidth",  "正内部信道容量，取值 (0.0, +INFINITY]。"),
  -- OgmrGraphEntryInfo
  ("OgmrGraphEntryInfo.measureId",         "自动 IN 入口的上下文唯一测度标识符。"),
  ("OgmrGraphEntryInfo.topologyBandwidth", "核心推导的正传递式瓶颈带宽，取值 (0.0, +INFINITY]。"),
  -- OgmrInChannelOpenInfo
  ("OgmrInChannelOpenInfo.channelId",         "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrInChannelOpenInfo.measureId",         "上下文唯一测度 ID。"),
  ("OgmrInChannelOpenInfo.topologyBandwidth", "核心推导的下游传递排泄瓶颈容量，取值 (0.0, +INFINITY]。"),
  ("OgmrInChannelOpenInfo.inLocus",           "16 字节对齐的执行实例初始到达 Locus（与 outLocus 隔离）。"),
  ("OgmrInChannelOpenInfo.sourceTag",         "执行实例的 sourceTag。"),
  -- OgmrInChannelStepInfo
  ("OgmrInChannelStepInfo.channelId", "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrInChannelStepInfo.measureId", "上下文唯一测度 ID。"),
  ("OgmrInChannelStepInfo.dTau",      "以 binary64 表示的步长（>= 0.0）。"),
  ("OgmrInChannelStepInfo.budget",    "本步供给上限：dTau == 0.0 时为 0.0，否则为 B_eff * dTau（B_eff == +INFINITY 且 dTau > 0.0 时为 +INFINITY）。"),
  ("OgmrInChannelStepInfo.inLocus",   "16 字节对齐的固定初始到达 Locus（不被 outLocus 覆盖）。"),
  ("OgmrInChannelStepInfo.outLocus",  "16 字节对齐的持久世界自有 outLocus（写入前跟踪 inLocus）。"),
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
  ("OgmrOutChannelPulseInfo.budget",     "OUT(concept) 为向下安全的非 FLOW 预算 (1 - flowWeight) * Q；离散 OUT(NONE) 为 Q。"),
  ("OgmrOutChannelPulseInfo.flowWeight", "静态预分流 FLOW 比例，取值 [0.0, 1.0]（OUT(NONE) 上为 0.0）。"),
  ("OgmrOutChannelPulseInfo.inLocus",    "16 字节对齐的上游到达 Locus（不被 outLocus 覆盖）。"),
  ("OgmrOutChannelPulseInfo.outLocus",   "16 字节对齐的持久世界自有 outLocus（OUT(NONE) 上等于 inLocus）。"),
  ("OgmrOutChannelPulseInfo.sourceTag",  "执行实例的 sourceTag。"),
  -- OgmrOutChannelStreamInfo
  ("OgmrOutChannelStreamInfo.channelId",  "单个执行实例内从 1 开始单调递增的信道关联键。"),
  ("OgmrOutChannelStreamInfo.measureId",  "上下文唯一测度 ID。"),
  ("OgmrOutChannelStreamInfo.conceptId",  "OUT(concept) 为非零概念 ID；连续只读 OUT(NONE) 耗散为 OGMR_CONCEPT_ID_NONE（0）。"),
  ("OgmrOutChannelStreamInfo.paramCount", "已钳制参数个数（OUT(NONE) 为 0）。"),
  ("OgmrOutChannelStreamInfo.params",     "不可变已钳制参数数组（paramCount == 0 时为 NULL）。"),
  ("OgmrOutChannelStreamInfo.dTau",       "以 binary64 表示的有效步进时长（>= 0.0；EXACT_SUBSTEP 下为剩余子步时长）。"),
  ("OgmrOutChannelStreamInfo.budget",     "OUT(concept) 为向下安全的非 FLOW 切片预算 (1 - flowWeight) * dq（受 Q 与单步剩余有限容量 B_eff * dTau 约束）；OUT(NONE) 为合并耗散量。"),
  ("OgmrOutChannelStreamInfo.flowWeight", "静态预分流 FLOW 比例，取值 [0.0, 1.0]（OUT(NONE) 上为 0.0）。"),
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
  ("OgmrLocusMergeEntry.weight", "未归一化的正标量测度权重（无需和为 1）。"),
  -- OgmrDiagnostic
  ("OgmrDiagnostic.code",      "诊断码（1..5）。"),
  ("OgmrDiagnostic.channelId", "触发诊断的信道关联 ID（ACTIVATION_LIMIT_HIT 时为 OGMR_CHANNEL_ID_NONE）。"),
  ("OgmrDiagnostic.reported",  "适配器提交的原始值、增益和或激活上限。"),
  ("OgmrDiagnostic.clamped",   "核心实际生效的钳制后数值。")
]

/-! ## 5. Chinese Translations for All 7 Function Groups & All 84 Core Exported Functions -/

def funcGroupLabelZh : CFuncGroup → String
  | .context         => "上下文管理（Context）"
  | .lexicon         => "词典构建、查询与生命周期（Lexicon）"
  | .pattern         => "Pattern 构建、查询与生命周期（Pattern）"
  | .graph           => "图组合、入口查询与生命周期（Graph）"
  | .adapter         => "无状态适配器构建与生命周期（Adapter）"
  | .scopedCallbacks => "回调作用域操作（Scoped Callbacks）"
  | .execution       => "执行实例生命周期（Execution）"

/-- Structured table of `(fnName, docZh, preconditionsZh, statusMatrixZh)` for all 84 exported C11 functions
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

  -- 5.2 LexiconBuilder (9)
  ("ogmrLexiconBuilderCreate", (
      "创建关联至 `context` 的可变 `OgmrLexiconBuilder`。",
      ["`context` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "词典构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderImport", (
      "将 `sourceLexicon` 的全部测度、概念与转换边原子导入 `builder` 并保留上下文唯一 ID。相同 ID 的菱形重复导入幂等合并；不同 ID 同名冲突时原子失败且保持 `builder` 不变。",
      ["`builder` 与 `sourceLexicon` 必须非 `NULL` 且同属一个 `OgmrContext`。"],
      [("OGMR_STATUS_OK", "符号与转换边合并完成。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、`sourceLexicon == NULL` 或跨上下文不匹配。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "测度或概念命名空间内存在不同 ID 同名冲突（`builder` 保持未修改）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败（`builder` 保持未修改）。")])),
  ("ogmrLexiconBuilderAddMeasure", (
      "在测度命名空间中注册非空唯一 UTF-8 测度名，并写入上下文唯一的 `OgmrMeasureId`。",
      ["`builder` 与 `outMeasureId` 必须非 `NULL`（入口处 `*outMeasureId` 清零为 `0`）。",
       "`name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。"],
      [("OGMR_STATUS_OK", "测度注册成功并写入 `*outMeasureId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空句柄/输出指针，或 `name` 为空/非法。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`builder` 中已存在同名的测度。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败，或上下文测度 ID 空间（`UINT32_MAX`）耗尽。")])),
  ("ogmrLexiconBuilderAddConversion", (
      "添加有向转换边 `(fromId -> toId)`，指定转换率 `rate` 与损耗比例 `loss`（允许同对测度间多条平行边，编译期自动择优）。",
      ["`builder != NULL`、`fromId != 0`、`toId != 0`。",
       "`rate` 有限且 `> 0.0`；`loss` 有限且 `0.0 <= loss < 1.0`。"],
      [("OGMR_STATUS_OK", "转换边添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、哨兵 `0` ID，或 `rate` / `loss` 超出合法值域。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "`fromId` 或 `toId` 未注册于 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrLexiconBuilderAddConcept", (
      "在 `builder` 中注册具备非空唯一名称、可选测度白名单与参数描述的概念（详见 `OgmrConceptDesc`），并写入上下文唯一的 `OgmrConceptId`。",
      ["`builder`、`desc` 与 `outConceptId` 必须非 `NULL`（入口处 `*outConceptId` 清零为 `0`）。",
       "`desc->name` 必须非空；`desc->allowedMeasureCount == 0 || desc->allowedMeasures != NULL`；`desc->paramCount == 0 || desc->params != NULL`。",
       "`desc->allowedMeasures` 中的每项均须非零、互异且已注册于 `builder`。",
       "每个 `desc->params[i].range` 须合法（非 `NaN`、无非法无穷端点且 `min <= max`），且概念内非空参数名须唯一。"],
      [("OGMR_STATUS_OK", "概念注册成功并写入 `*outConceptId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、空/非法 `name`、非零计数配空指针、`allowedMeasures` 含 0 或重复项、非法 `OgmrRange`，或非空参数名重复。"),
       ("OGMR_STATUS_NOT_FOUND", "`desc->allowedMeasures` 中的某非零测度 ID 未注册于 `builder`。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`builder` 中已存在同名的概念。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败，或上下文概念 ID 空间（`UINT32_MAX`）耗尽。")])),
  ("ogmrLexiconBuilderLoadJson", (
      "解析 UTF-8 词典 JSON（可选先导入 `imports[0..importCount-1]`）并原子替换 `builder` 的暂存内容；失败时 `builder` 保持不变，若 `outError` 非 `NULL` 则写入结构化错误。",
      ["`builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。",
       "`importCount == 0 || imports != NULL`；每个 `imports[i]` 必须非 `NULL` 且与 `builder` 同属一个 `OgmrContext`。",
       "`json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。"],
      [("OGMR_STATUS_OK", "JSON 解析、校验并原子加载至 `builder`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、非法 `imports` 视图或空/跨上下文导入句柄，或非法 `json` 视图（`length > 0 && data == NULL`）。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "JSON 语法、Schema、引用、重名、值域或语义校验错误（`outError` 非 `NULL` 时填充；`builder` 保持未修改）。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`imports` 之间存在不同 ID 同名冲突（`builder` 保持未修改）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败（`builder` 保持未修改）。")])),
  ("ogmrLexiconBuilderClear", (
      "清空全部暂存测度、概念与转换边以供复用，保留 `OgmrContext` 绑定；全局测度/概念 ID 永不回收，已构建的 `OgmrLexicon` 不受影响。",
      ["`builder` 必须非 `NULL`。"],
      [("OGMR_STATUS_OK", "构建器已清空待复用。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrLexiconBuilderBuild", (
      "校验全局无套利条件（任意环满足 `prod(rate / (1 - loss)) <= 1`）并预计算规范最优转换路由，生成不可变 `OgmrLexicon`。构建器保持暂存状态不变。",
      ["`builder` 与 `outLexicon` 必须非 `NULL`（入口处 `*outLexicon` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "不可变 `OgmrLexicon` 构建成功并写入 `*outLexicon`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outLexicon == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "转换图中存在套利环（`prod(rate / (1 - loss)) > 1`）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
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
      "原子递减不可变 `OgmrLexicon` 的引用计数（`NULL` 安全空操作；由依赖的 Pattern、图与构建器内部保活）。",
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
      "将 `lexicon` 序列化为规范 UTF-8 JSON，同步传入字符串输出回调 `sink(userdata, text)`（仅在回调期间有效，返回前释放临时缓冲区）。",
      ["`lexicon` 与 `sink` 必须非 `NULL`（`userdata` 原样透传给 `sink`）。"],
      [("OGMR_STATUS_OK", "规范 JSON 已同步交付至 `sink`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` 或 `sink == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "序列化 JSON 期间内存分配失败（不调用 `sink`）。")])),

  -- 5.4 PatternBuilder (8)
  ("ogmrPatternBuilderCreate", (
      "创建绑定至已编译 `lexicon` 的 `OgmrPatternBuilder`。",
      ["`lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "Pattern 构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderAddNode", (
      "向 `builder` 添加节点（校验概念测度白名单与参数个数，详见 `OgmrNodeDesc`），并写入从 1 开始的局部 `OgmrNodeId`。",
      ["`builder`、`desc` 与 `outNodeId` 必须非 `NULL`（入口处 `*outNodeId` 清零为 `0`）。",
       "`threshold` 与 `leak` 必须为有限非负数。",
       "若 `conceptId == 0`：`measureId != 0` 且 `paramCount == 0`；若 `conceptId != 0`：`paramCount == concept.paramCount`、全部 `params[i]` 必须有限（构建期钳制至 `concept.params[i].range`），且 `measureId` 必须满足概念白名单（仅当 `allowedMeasureCount == 1` 时允许 `0` 自动继承）。"],
      [("OGMR_STATUS_OK", "节点添加成功并将局部 ID 写入 `*outNodeId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、非唯一自动继承时缺测度、测度不在概念白名单内、`paramCount` 不符、负/非有限 `threshold` 或 `leak`，或非有限概念参数 `params[i]`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `measureId` 或 `conceptId` 不存在于构建器绑定的 `OgmrLexicon`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderAddChannel", (
      "在 `builder` 中添加有向内部信道 `(fromNodeId -> toNodeId)`，要求 `bandwidth >= 0.0`（`0.0` 与 `+INFINITY` 均表示无限带宽）且次马尔可夫权重位于 `[0.0, 1.0]`。",
      ["`builder` 与 `desc` 必须非 `NULL`；`fromNodeId != 0` 且 `toNodeId != 0`。",
       "`exitKind == OGMR_EXIT_KIND_NONE` 当且仅当源节点 `conceptId == 0`，否则为 `FLOW`、`MATCH` 或 `REST`。",
       "`weight` 有限且位于 `[0.0, 1.0]`；`bandwidth >= 0.0`（`0.0` 与 `+INFINITY` 降阶为无限带宽，`< 0.0` 或 `NaN` 拒绝）。"],
      [("OGMR_STATUS_OK", "内部信道添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、哨兵 `0` 节点 ID、`exitKind` 不匹配、非法权重，或 `bandwidth < 0.0` / `NaN`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "`fromNodeId` 或 `toNodeId` 在 `builder` 中不存在。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderLoadJson", (
      "对照绑定的 `OgmrLexicon` 解析 UTF-8 Pattern JSON 并原子替换 `builder` 的暂存内容；失败时 `builder` 保持不变，若 `outError` 非 `NULL` 则写入结构化错误。",
      ["`builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。",
       "`json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。"],
      [("OGMR_STATUS_OK", "JSON 解析、校验并原子加载至 `builder`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或非法 `json` 视图（`length > 0 && data == NULL`）。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "JSON 语法、Schema、引用、重名、值域或语义校验错误（`outError` 非 `NULL` 时填充；`builder` 保持未修改）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败（`builder` 保持未修改）。")])),
  ("ogmrPatternBuilderClear", (
      "清空全部暂存节点与内部信道以供复用，保留 `OgmrLexicon` 绑定；局部 `OgmrNodeId` 重新从 `1` 开始编号，已构建的句柄不受影响。",
      ["`builder` 必须非 `NULL`。"],
      [("OGMR_STATUS_OK", "Pattern 构建器已清空待复用。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrPatternBuilderBuild", (
      "校验并将暂存节点与内部信道编译为可复用的不可变 `OgmrPattern` 以供图组合（不要求包含自动 `IN` 入口）。构建器保持暂存状态不变。",
      ["`builder` 与 `outPattern` 必须非 `NULL`（入口处 `*outPattern` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "不可变 `OgmrPattern` 编译成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outPattern == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "空 Pattern、出边权重和 `> 1.0`、测度转换不可达，或存在非收缩无穷带宽环。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderBuildGraph", (
      "将暂存内容直接编译为可执行 `OgmrGraph`：推导自动 `IN` 入口（要求 `>= 1`）与世界动作节点，校验权重和、转换可达性与零延迟收缩环，并计算传递式 `topologyBandwidth`。构建器保持暂存状态不变。",
      ["`builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "可执行 `OgmrGraph` 编译成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outGraph == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "缺少自动 `IN` 入口、出边权重和 `> 1.0`、转换不可达，或存在非收缩无穷带宽环。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrPatternBuilderRelease", (
      "释放 `OgmrPatternBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])),

  -- 5.5 Pattern Lifecycle, Read-Only Queries & JSON Dump (8)
  ("ogmrPatternAddRef", (
      "原子递增不可变 `OgmrPattern` 的引用计数（`NULL` 安全空操作）。",
      ["`pattern` 可为 `NULL`。"],
      [])),
  ("ogmrPatternRelease", (
      "原子递减不可变 `OgmrPattern` 的引用计数（`NULL` 安全空操作；由依赖的 `OgmrGraphBuilder` 内部保活）。",
      ["`pattern` 可为 `NULL`。"],
      [])),
  ("ogmrPatternGetNodeCount", (
      "返回 `pattern` 中的节点总数；若 `pattern == NULL` 则返回 `0`。",
      ["`pattern` 可为 `NULL`。"],
      [])),
  ("ogmrPatternGetNodeAt", (
      "按索引（从 0 开始，`id = index + 1`）读取节点元数据并写入 `*outInfo`；借用的 `params` 在 `pattern` 存活期间有效。",
      ["`pattern` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrPatternGetNodeCount(pattern)`。"],
      [("OGMR_STATUS_OK", "节点元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`pattern == NULL`、`outInfo == NULL`，或 `index` 越界。")])),
  ("ogmrPatternGetNodeInfo", (
      "读取 `nodeId`（从 1 开始）对应节点的只读元数据并写入 `*outInfo`；借用的 `params` 在 `pattern` 存活期间有效。",
      ["`pattern` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`nodeId != OGMR_NODE_ID_NONE`。"],
      [("OGMR_STATUS_OK", "节点元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`pattern == NULL`、`outInfo == NULL`，或 `nodeId == OGMR_NODE_ID_NONE`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `nodeId` 超出 `ogmrPatternGetNodeCount(pattern)`。")])),
  ("ogmrPatternGetChannelCount", (
      "返回 `pattern` 中的内部信道总数；若 `pattern == NULL` 则返回 `0`。",
      ["`pattern` 可为 `NULL`。"],
      [])),
  ("ogmrPatternGetChannelAt", (
      "按索引（从 0 开始）读取内部信道元数据并写入 `*outInfo`。",
      ["`pattern` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrPatternGetChannelCount(pattern)`。"],
      [("OGMR_STATUS_OK", "信道元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`pattern == NULL`、`outInfo == NULL`，或 `index` 越界。")])),
  ("ogmrPatternDumpJson", (
      "将 `pattern` 序列化为规范 UTF-8 JSON（保留节点顺序与内部信道），同步传入字符串输出回调 `sink(userdata, text)`（仅在回调期间有效，返回前释放临时缓冲区）。",
      ["`pattern` 与 `sink` 必须非 `NULL`（`userdata` 原样透传给 `sink`）。"],
      [("OGMR_STATUS_OK", "规范 JSON 已同步交付至 `sink`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`pattern == NULL` 或 `sink == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "序列化 JSON 期间内存分配失败（不调用 `sink`）。")])),

  -- 5.6 GraphBuilder (7)
  ("ogmrGraphBuilderCreate", (
      "创建绑定至目标已编译 `lexicon` 的 `OgmrGraphBuilder`。",
      ["`lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "图构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrGraphBuilderAddInstance", (
      "在 `builder` 中实例化 `pattern` 并写入从 1 开始的局部 `OgmrInstanceId`；`pattern` 使用的全部测度与概念须同上下文且存在于目标 `OgmrLexicon` 中。",
      ["`builder`、`pattern` 与 `outInstanceId` 必须非 `NULL`（入口处 `*outInstanceId` 清零为 `0`）。"],
      [("OGMR_STATUS_OK", "Pattern 实例化成功并写入 `*outInstanceId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针或跨上下文 `pattern`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "`pattern` 引用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrGraphBuilderAddChannel", (
      "添加跨实例内部信道 `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)`，要求 `bandwidth >= 0.0`（`0.0` 与 `+INFINITY` 均表示无限带宽）。",
      ["`builder` 与 `desc` 必须非 `NULL`；四个实例/节点 ID 均须非零。",
       "`exitKind`、`weight ∈ [0.0, 1.0]` 与 `bandwidth >= 0.0`（`0.0` 等同 `+INFINITY`）遵循与 `ogmrPatternBuilderAddChannel` 相同的校验规则。"],
      [("OGMR_STATUS_OK", "跨实例信道添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、哨兵 `0` ID、`exitKind` 不匹配、非法权重，或 `bandwidth < 0.0` / `NaN`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_NOT_FOUND", "未知实例 ID 或对应 Pattern 中不存在该节点 ID。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrGraphBuilderLoadJson", (
      "解析引用 `patterns[0..patternCount-1]` 的 UTF-8 图组合 JSON 并原子替换 `builder` 的暂存内容；失败时 `builder` 保持不变，若 `outError` 非 `NULL` 则写入结构化错误。",
      ["`builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。",
       "`patternCount == 0 || patterns != NULL`；每项 `patterns[i]` 须具备非空唯一 UTF-8 `name` 及同上下文非 `NULL` 的 `pattern` 句柄。",
       "`json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。"],
      [("OGMR_STATUS_OK", "JSON 解析、校验并原子加载至 `builder`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、非法 `patterns` 视图、空/重复 Pattern 名、空/跨上下文句柄，或非法 `json` 视图。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "JSON 语法、Schema、引用、重名、值域或语义校验错误（`outError` 非 `NULL` 时填充；`builder` 保持未修改）。"),
       ("OGMR_STATUS_NOT_FOUND", "所引用 Pattern 使用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中（`builder` 保持未修改）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败（`builder` 保持未修改）。")])),
  ("ogmrGraphBuilderClear", (
      "清空全部暂存实例与跨实例信道以供复用，保留 `OgmrLexicon` 绑定；局部 `OgmrInstanceId` 重新从 `1` 开始编号，已构建的 `OgmrGraph` 不受影响。",
      ["`builder` 必须非 `NULL`。"],
      [("OGMR_STATUS_OK", "图构建器已清空待复用。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrGraphBuilderBuild", (
      "将全部暂存实例与跨实例信道展平为屏蔽作者拓扑细节的可执行 `OgmrGraph`，在目标词典下统一校验合并权重和、转换可达性、自动 `IN` 入口（`>= 1`）与零延迟收缩环。构建器保持暂存状态不变。",
      ["`builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "可执行 `OgmrGraph` 编译成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outGraph == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "无实例、缺少自动 `IN` 入口、合并权重和 `> 1.0`、跨实例转换不可达，或存在非收缩无穷带宽环。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrGraphBuilderRelease", (
      "释放 `OgmrGraphBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])),

  -- 5.7 Graph Lifecycle & Entry Preview (4)
  ("ogmrGraphAddRef", (
      "原子递增不可变 `OgmrGraph` 的引用计数（`NULL` 安全空操作）。",
      ["`graph` 可为 `NULL`。"],
      [])),
  ("ogmrGraphRelease", (
      "原子递减不可变 `OgmrGraph` 的引用计数（`NULL` 安全空操作；由活跃执行实例内部保活）。",
      ["`graph` 可为 `NULL`。"],
      [])),
  ("ogmrGraphGetEntryCount", (
      "返回 `graph` 中规范自动 `IN` 入口总数；若 `graph == NULL` 则返回 `0`。",
      ["`graph` 可为 `NULL`。"],
      [])),
  ("ogmrGraphGetEntryAt", (
      "按规范开启序（索引从 0 开始）读取自动 `IN` 入口元数据（`measureId` 与 `topologyBandwidth`）并写入 `*outInfo`。",
      ["`graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。",
       "`index < ogmrGraphGetEntryCount(graph)`。"],
      [("OGMR_STATUS_OK", "自动 `IN` 入口元数据已写入 `*outInfo`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`graph == NULL`、`outInfo == NULL`，或 `index` 越界。")])),

  -- 5.8 AdapterBuilder & Stateless Immutable Adapter (15)
  ("ogmrAdapterBuilderCreate", (
      "创建关联至 `context` 的 `OgmrAdapterBuilder`（所有回调初始为 `NULL`）。",
      ["`context` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "适配器构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrAdapterBuilderSetInChannelOpen", (
      "在 `builder` 上设置或清除（`NULL` 表示默认 `+INFINITY` 带宽、`outLocus = inLocus`、保持开放）可选 `inChannelOpen` 回调。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以使用默认开启行为）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetInChannelStep", (
      "在 `builder` 上设置或清除（`NULL`）必填 `inChannelStep` 回调。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetInChannelClose", (
      "在 `builder` 上设置或清除（`NULL` 表示空操作）可选 `inChannelClose` 回调。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以忽略 `IN` 关闭事件）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetOutChannelOpen", (
      "在 `builder` 上设置或清除（`NULL`）必填 `outChannelOpen` 回调（仅在 `conceptId != 0` 的 `OUT(concept)` 上调用）。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetOutChannelPulse", (
      "在 `builder` 上设置或清除（`NULL`）必填 `outChannelPulse` 回调（处理 `PULSE` 且 `B_eff == +INFINITY` 的瞬时脉冲以及离散 `OUT(NONE)`）。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetOutChannelStream", (
      "在 `builder` 上设置或清除（`NULL`）必填 `outChannelStream` 回调（处理 `CONTINUOUS`、有限带宽 `PULSE` 以及合并的连续 `OUT(NONE)`）。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetOutChannelClose", (
      "在 `builder` 上设置或清除（`NULL`）必填 `outChannelClose` 回调（自然终止与取消时与 `outChannelOpen` 1:1 配对；`ogmrExecutionRelease` 跳过回调；`OUT(NONE)` 不调用）。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetMergeLoci", (
      "在 `builder` 上设置或清除（`NULL` 表示默认最大权重回退）可选 N 元 `mergeLoci` 回调。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 使用默认最大权重回退）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderSetDiagnostic", (
      "在 `builder` 上设置或清除（`NULL`）可选运行时诊断回调。",
      ["`builder` 必须非 `NULL`（`fn` 可为 `NULL` 以关闭诊断）。"],
      [("OGMR_STATUS_OK", "回调更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderClear", (
      "将 `builder` 上所有已配置回调清零为 `NULL` 并保留 `OgmrContext` 绑定；已构建的 `OgmrAdapter` 不受影响。",
      ["`builder` 必须非 `NULL`。"],
      [("OGMR_STATUS_OK", "适配器构建器已清空待复用。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`。"),
       ("OGMR_STATUS_REENTRANT_CALL", "同线程分配器回调重入该 `builder`。")])),
  ("ogmrAdapterBuilderBuild", (
      "校验 `inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream` 与 `outChannelClose` 均已配置，并编译无状态不可变 `OgmrAdapter`。构建器保持配置不变。",
      ["`builder` 与 `outAdapter` 必须非 `NULL`（入口处 `*outAdapter` 清零为 `NULL`）。",
       "`inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream` 与 `outChannelClose` 均须非 `NULL`（`inChannelOpen`、`inChannelClose`、`mergeLoci` 与 `diagnostic` 可选）。"],
      [("OGMR_STATUS_OK", "无状态不可变 `OgmrAdapter` 编译成功并写入 `*outAdapter`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outAdapter == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "至少一个必填回调（`inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream`、`outChannelClose`）为 `NULL`。"),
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
  ("ogmrAdapterRelease", (
      "原子递减无状态不可变 `OgmrAdapter` 的引用计数（`NULL` 安全空操作；由活跃执行实例内部保活）。",
      ["`adapter` 可为 `NULL`。"],
      [])),

  -- 5.9 Scoped Callback Context Actions (11)
  ("ogmrChannelOpenContextSetBandwidth", (
      "在 `inChannelOpen` 或 `outChannelOpen` 回调中设置边界信道有效带宽 `B_eff`（最后一次写入生效；默认 `+INFINITY`；显式 `0.0` 为密封持仓）。负值、`-INFINITY` 或 `NaN` 钳制为 `0.0` 并报告 `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED`。",
      ["`context` 必须为当前活跃 `inChannelOpen` 或 `outChannelOpen` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "有效带宽已记录（`< 0.0`、`-INFINITY` 或 `NaN` 已钳制为 `0.0`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。")])),
  ("ogmrChannelOpenContextSetOutLocus", (
      "在 `inChannelOpen` 或 `outChannelOpen` 回调中初始化持久世界自有 `outLocus`（核心立即拷贝字节；最后一次写入生效），与上游 `inLocus` 隔离。",
      ["`context` 必须为当前活跃 `inChannelOpen` 或 `outChannelOpen` 调用的有效令牌。",
       "`outLocus.size == 0 || outLocus.data != NULL`。"],
      [("OGMR_STATUS_OK", "初始持久 `outLocus` 已记录。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `outLocus.size > 0 && outLocus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝 Locus 缓冲区失败。")])),
  ("ogmrChannelOpenContextClose", (
      "请求在开启阶段立即以 `OGMR_CLOSE_REASON_BY_WORLD` 关闭信道：`inChannelOpen` 跳过步进并派发 `inChannelClose`；`outChannelOpen` 跳过步进、将到达测度保持原 `flowKind` 导向 `REST` 并派发 `outChannelClose`。",
      ["`context` 必须为当前活跃 `inChannelOpen` 或 `outChannelOpen` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "已排期立即关闭。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。")])),
  ("ogmrInChannelContextSupply", (
      "在 `IN` 信道的 `inChannelStep` 回调中提交连续外部供给量（最后一次写入生效；默认 `0.0`）。负值、非有限值或超出 `budget` 时钳制至 `[0.0, budget]` 并报告 `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED`。",
      ["`context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "供给量已记录（越界或非有限值已钳制至 `[0.0, budget]`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `inChannelStep` 作用域外调用。")])),
  ("ogmrInChannelContextSetOutLocus", (
      "在 `inChannelStep` 回调中更新持久世界自有 `outLocus`（核心立即拷贝字节；最后一次写入生效），与上游 `inLocus` 隔离并随发射令牌向下游传递。",
      ["`context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。",
       "`outLocus.size == 0 || outLocus.data != NULL`。"],
      [("OGMR_STATUS_OK", "持久 `outLocus` 更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `outLocus.size > 0 && outLocus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `inChannelStep` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝 Locus 缓冲区失败。")])),
  ("ogmrInChannelContextClose", (
      "请求在当前 `inChannelStep` 结束时关闭 `IN` 信道，并派发可选 `inChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`。",
      ["`context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "已排期于本步结束时关闭。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `inChannelStep` 作用域外调用。")])),
  ("ogmrOutChannelContextConsume", (
      "在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 回调中提交从 `budget` 消耗的测度（最后一次写入生效；默认 `0.0`）。负值、非有限值或超出 `budget` 时钳制至 `[0.0, budget]` 并报告 `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED`。",
      ["`context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌（只读 `OUT(NONE)` 上为 `NULL`）。"],
      [("OGMR_STATUS_OK", "消耗量已记录（越界或非有限值已钳制至 `[0.0, budget]`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`（含只读 `OUT(NONE)` 调用）。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。")])),
  ("ogmrOutChannelContextAddMatch", (
      "在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 中追加无量纲接触/命中增益（`gain >= 0.0`，保序），作用于本步未消耗余量池（关闭时含解封的缓冲余量）。累计增益和超过 `1.0` 时按比例归一化并报告 `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`。",
      ["`context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。",
       "`hitLocus.size == 0 || hitLocus.data != NULL`；`gain` 有限且 `>= 0.0`。"],
      [("OGMR_STATUS_OK", "命中条目追加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`、非法 `hitLocus`，或 `gain` 为 `NaN`、`+-INFINITY` 或 `< 0.0`。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "追加命中条目失败。")])),
  ("ogmrOutChannelContextSetOutLocus", (
      "在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 回调中更新持久世界自有 `outLocus`（核心立即拷贝字节；最后一次写入生效），与上游 `inLocus` 隔离并随后续回调及下游出口传递。",
      ["`context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。",
       "`outLocus.size == 0 || outLocus.data != NULL`。"],
      [("OGMR_STATUS_OK", "持久 `outLocus` 更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `outLocus.size > 0 && outLocus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝 Locus 缓冲区失败。")])),
  ("ogmrOutChannelContextClose", (
      "在 `outChannelStream` 中请求于本步结束时关闭信道，将未消耗缓冲余量 `q_after` 以 `PULSE` 流态解封至 `MATCH`/`REST` 分配池并派发 `outChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`。在 `outChannelPulse` 中为纯空操作并返回 `OGMR_STATUS_OK`（脉冲信道恒以 `OGMR_CLOSE_REASON_DEPLETED` 关闭）。",
      ["`context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。"],
      [("OGMR_STATUS_OK", "已排期关闭（`outChannelStream`）或接受空操作（`outChannelPulse`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`（含只读 `OUT(NONE)` 调用）。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。")])),
  ("ogmrLocusSinkWrite", (
      "在 `mergeLoci` 回调中向活跃 `OgmrLocusSink` 写入合并后的 Locus 字节（核心立即拷贝；最后一次写入生效；若 `mergeLoci` 返回 `OGMR_FALSE` 则忽略）。",
      ["`sink` 必须为当前活跃 `mergeLoci` 调用的有效非 `NULL` 令牌。",
       "`locus.size == 0 || locus.data != NULL`。"],
      [("OGMR_STATUS_OK", "Locus 已写入 Locus 写入槽。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`sink == NULL` 或 `locus.size > 0 && locus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在活跃 `mergeLoci` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝 Locus 缓冲区失败。")])),

  -- 5.10 Execution Lifecycle (5)
  ("ogmrExecutionCreate", (
      "绑定同上下文的 `graph` 与 `adapter` 并拷贝 `*desc`（含 `initialLocus` 字节），创建 `ACTIVE` 态 `OgmrExecution`。不触发任何回调；自动 `IN` 信道于首次 `ogmrExecutionStep` 开启。",
      ["`graph`、`adapter` 与 `outExecution` 必须非 `NULL`（入口处 `*outExecution` 清零为 `NULL`），且 `graph` 与 `adapter` 须同属一个 `OgmrContext`。",
       "`desc` 可为 `NULL`（默认空 `initialLocus`、`sourceTag = 0`、`OGMR_STEP_MODE_FIXED`）；若非 `NULL`，其 `initialLocus` 与 `stepMode` 须合法。"],
      [("OGMR_STATUS_OK", "活跃执行实例创建成功并写入 `*outExecution`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空必填指针、跨上下文 `graph`/`adapter`、非法 `initialLocus` 或未知 `stepMode`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])),
  ("ogmrExecutionStep", (
      "以有限时间步长 `dTau >= 0.0` 推进活跃 `OgmrExecution`（Stage 0–3），将 `userdata` 传入本步全部适配器回调；`dTau == 0.0` 执行瞬时步进并保持有限带宽管道与连续信道完好。",
      ["`execution != NULL`、`execution` 处于 `OGMR_EXECUTION_STATE_ACTIVE` 且 `dTau` 有限非负。",
       "`userdata` 原样透传给适配器回调，只需在本次调用期间保持有效。",
       "不得在 `execution` 正在执行的适配器回调内部重入调用。"],
      [("OGMR_STATUS_OK", "本步执行完成（执行实例保持 `ACTIVE` 或转入 `FINISHED`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`execution == NULL`，或 `dTau` 为 `NaN`、负数或无穷大。"),
       ("OGMR_STATUS_INVALID_STATE", "`execution` 已进入 `FINISHED` 或 `CANCELLED` 终态。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在 `execution` 当前回调栈内发生重入调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "步进过程中内存分配失败。核心在派发 `IN` 回调前预先保留 `IN` 步进令牌暂存空间；若在一次或多次适配器回调执行后发生 OOM，已提交的世界副作用不回滚，实例仍保持合法 `ACTIVE` 状态可供检查、重试或调用 `ogmrExecutionCancel`。")])),
  ("ogmrExecutionCancel", (
      "显式取消活跃执行实例：携带 `userdata` 直接向所有未关闭 `IN` 与 `OUT(concept)` 信道派发 `inChannelClose` / `outChannelClose`（`OGMR_CLOSE_REASON_CANCELLED`，不触发步进或级联）并转入 `OGMR_EXECUTION_STATE_CANCELLED`。",
      ["`execution != NULL` 且 `execution` 处于 `OGMR_EXECUTION_STATE_ACTIVE`。",
       "`userdata` 在本次调用期间原样透传给 `inChannelClose` / `outChannelClose` 回调。",
       "不得在 `execution` 正在执行的适配器回调内部重入调用。"],
      [("OGMR_STATUS_OK", "全部开放信道已以 `CANCELLED` 关闭，执行实例转入 `CANCELLED`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`execution == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "`execution` 已进入 `FINISHED` 或 `CANCELLED` 终态。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在 `execution` 当前回调栈内发生重入调用。")])),
  ("ogmrExecutionGetState", (
      "查询执行实例状态：对 `NULL` 或自然排空终态返回 `OGMR_EXECUTION_STATE_FINISHED`（`0`），否则返回 `ACTIVE`（`1`）或 `CANCELLED`（`2`）。",
      ["`execution` 可为 `NULL`。"],
      [])),
  ("ogmrExecutionRelease", (
      "销毁 `execution`（`NULL` 安全空操作），不调用任何适配器回调；如需关闭通知，须先调用 `ogmrExecutionCancel`。",
      ["`execution` 可为 `NULL`；不得在 `execution` 当前回调栈内调用（若违反，核心执行空操作并保持 `execution` 不变）。"],
      []))
]

/-! ## 6. Chinese Translations for `OGMR.Interface.Spec` Tables -/

@[ogmr_zh_registry stabilityTierZh]
def stabilityTierZhEntries : List (String × (String × String × String × String)) := [
  ("tier0", ("Tier 0", "`theory.zh-CN.md`",    "连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近误差界。", "1.0 冻结")),
  ("tier1", ("Tier 1", "`runtime.zh-CN.md`",   "表面流图、Core IR、边界信道语义、四阶段步进与参考场景。",     "1.x 稳定")),
  ("tier2", ("Tier 2", "`interface.zh-CN.md`", "语言无关接口、模块化作者层、JSON 互换与回调权限。",           "1.x 稳定（可扩展）")),
  ("tier3", ("Tier 3", "`c-api.zh-CN.md`",     "C11 头文件（`ogmr.h`）与 64 位标准布局 ABI。",                 "1.x ABI 稳定"))
]

@[ogmr_zh_registry versioningTrackZh]
def versioningTrackZhEntries : List (String × (String × String × String × String)) := [
  ("specBaseline", (
      "协议与规范基线（`spec/*.md`、`spec/schemas/`）",
      "`MAJOR.MINOR`（如 `1.0`、`1.1`、`2.0`）",
      "**`MAJOR`**：Tier 0–3 破坏性语义或 ABI 变更；**`MINOR`**：向后兼容的语义细化或 Tier 2–3 增量扩展（Tier 0 保持冻结）。",
      "同步推进全部四层规范，并将 `F` 与 `P` 修订位清零。")),
  ("formalPatch", (
      "形式化证明套件（`formal/` 与文档勘误）",
      s!"`MAJOR.MINOR.F`（当前 `{formalVersionString}`）",
      "强化 Lean 4 定理、证明重构、工具链升级或文档勘误，不改变规范语义与 ABI。",
      "与原生实现解耦，不修改 `native/src/` 与 `ogmr.h` 二进制布局。")),
  ("implPatch", (
      "原生运行时与 C11 表面（`native/` 与 `ogmr.h`）",
      "`MAJOR.MINOR.P`（`OGMR_VERSION_MAJOR`/`MINOR`/`PATCH`，12 位 `P`）",
      "缺陷修复、性能优化、编译器适配或不影响 ABI 的头文件注释与格式维护。",
      "与 `formalRev` 及规范正文解耦，仅递增 `OGMR_VERSION_PATCH`。"))
]

@[ogmr_zh_registry theoryToRuntimeZh]
def theoryToRuntimeZhEntries : List (String × (String × String × String)) := [
  ("conduit", (
      "保守传输管（$B \\in (0, +\\infty]$）",
      "零延迟边（$B = +\\infty$）在因果级联（Stage 1–2）中同步解算；有限带宽管道（$B < +\\infty$）在 Stage 2 推进。",
      "常定流入下精确（先注水后切片）；变速率流入误差界为 $(I_{\\max} - I_{\\min})\\Delta\\tau$；零延迟环须严格收缩（$< 1$）。")),
  ("boundaryIn", (
      "边界注入通量 $J_{\\text{in}}(t)$",
      "由无概念零入度节点自动推导 `IN` 信道，首步按规范拓扑序作为连续流开启，隔离 `inLocus` 与 `outLocus`。",
      "可选 `inChannelOpen` 设置有效带宽 $B_{\\text{eff}} \\in [0, +\\infty]$（默认 $+\\infty$；$< 0$ 钳制为 $0$ 并报告 `BANDWIDTH_CLAMPED`）或即时关闭；`inChannelStep` 供给钳制至 `[0, budget]`（`SUPPLIED_CLAMPED`），并通过 `InScope.Close` 显式关闭（`BY_WORLD`）。")),
  ("boundaryOut", (
      "控制体三出口边界算子（$\\mu_{\\text{flow}}, c, \\mu_{\\text{match}}, \\mu_{\\text{rest}}$）",
      "`OUT(concept)` 信道在 `outChannelOpen` 接收图推导的 `FlowKind` 并隔离 `inLocus` 与 `outLocus`；核心按剩余单步有限容量 $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}}\\Delta\\tau - \\text{dischargedThisTick}))$（$B_{\\text{eff}} = +\\infty$ 时为 $Q$）切片并预分流 `FLOW`，分别派发 `outChannelPulse`（`PULSE` 且 $B_{\\text{eff}} = +\\infty$）或 `outChannelStream`。",
      "每步对任意合法消耗量守恒并满足单步总排放 $\\le B_{\\text{eff}}\\Delta\\tau$；$B_{\\text{eff}} = 0$ 保持缓冲密封。在 `outChannelOpen` 即时关闭时保留传入的 `FlowKind` 并直接导向 `REST`；在 `outChannelStream` 请求关闭且存在未解封正余量时，将 $q_{\\text{after}}$ 以 `PULSE` 源解封至 `MATCH` + `REST`（单步关闭误差 $O(\\Delta\\tau)$）。")),
  ("dissipation", (
      "开放系统耗散通量 $\\Phi_{\\text{diss}}(t)$",
      "不可拒收的终端 `OUT(NONE)` 耗散汇不调用 `outChannelOpen`/`outChannelClose`：离散耗散直达 `outChannelPulse`，连续耗散在 Stage 2 末按流来源合并为至多 1 次 `outChannelStream`。",
      "保证 `FINISHED` 时零持仓闭合；适配器只读观测 `(inLocus, outLocus)` 且无写上下文，不可消耗、拒收、添加命中、修改 `outLocus` 或关闭。")),
  ("lif", (
      "连续 LIF 累积器（$\\text{decay}(\\gamma t)$ 与首次跨阈 $\\tau_0$）",
      "`.lif` 节点按衰减模型演化（浮点实现采用 $e^{-\\gamma\\Delta\\tau}$，参考模型采用有理 Padé `[0/3]`），支持 `FIXED` 与 `EXACT_SUBSTEP` 模式。",
      "Padé `[0/3]` 局部单步误差 $\\le (\\gamma\\Delta\\tau)^4 / 24$；`EXACT_SUBSTEP` 传播剩余步长 $\\Delta\\tau - \\tau_0$；微尘刷出尺度不变。")),
  ("causalWave", (
      "多级连续系统同步耦合",
      "按凝聚 DAG 因果秩推进 Stage 2：有限管道与持仓控制体每正步长至多推进一次；排空反馈环受 `maxActivationsPerStep` 守卫。",
      "二级串联常定流入管道满足精确半群不变性；$\\Delta\\tau = 0$ 步进完整保留开放连续信道而不排空有限管道。"))
]

@[ogmr_zh_registry operationalRoleZh]
def operationalRoleZhEntries : List (String × (String × String × String)) := [
  ("roleIn", (
      "`IN` 供给信道（`conceptId = none`，恒为 `CONTINUOUS`）",
      "首步按规范拓扑序经可选 `inChannelOpen` 自动开启，接收只读 `topologyBandwidth` 与到达 `inLocus`，持续通过 `inChannelStep` 注入连续外部测度直至 `inChannelClose`。",
      "在 `inChannelOpen` 设置可选 `bandwidth`（$B_{\\text{eff}} \\in [0, +\\infty]$，默认 $+\\infty$）、初始 `outLocus` 或即时关闭；在 `inChannelStep` 提交钳制至 `[0, budget]` 的供给（$\\Delta\\tau = 0$ 时为 $0$，否则为 $B_{\\text{eff}}\\Delta\\tau$）、更新 `outLocus` 或关闭（`BY_WORLD`）。")),
  ("roleOutConcept", (
      "`OUT(concept)` 控制体信道（`conceptId = some c`）",
      "经 `outChannelOpen` 开启并接收图推导的 `FlowKind`（`CONTINUOUS` 或 `PULSE`）与隔离的 `inLocus`/`outLocus`；`CONTINUOUS` 按 `StreamKey` 复用信道，`PULSE` 每次开启独立信道；自然终止与取消使 `outChannelOpen` 与 `outChannelClose` 1:1 配对，释放活跃执行实例则直接丢弃剩余状态且不触发适配器回调。",
      "在 `outChannelOpen` 设置可选 `bandwidth`（默认 $+\\infty$；显式 $0$ 为密封持仓）、`outLocus` 或即时关闭（导向 `REST`）；在 `outChannelPulse`（瞬时无 $\\Delta\\tau$）或 `outChannelStream` 提交 `consumed`、`matchList`、`outLocus`，以及（仅 `outChannelStream` 生效的）关闭解封。")),
  ("roleOutNone", (
      "终端 `OUT(NONE)` 耗散汇（`conceptId = none`）",
      "收集次马尔可夫余量、转换损耗、LIF 漏出、未连边 `MATCH`/`REST` 溢出与死态刷出；不调用 `outChannelOpen`/`outChannelClose`：离散直达 `outChannelPulse`，连续每汇每步至多合并 1 次 `outChannelStream`。",
      "只读观测且无写上下文，供宿主呈现或记录（放热、火花、溢出、退款）；不可消耗、添加命中、修改 `outLocus` 或关闭。"))
]

@[ogmr_zh_registry interfaceProfileZh]
def interfaceProfileZhEntries : List (String × (String × String × String)) := [
  ("coreMinimal", (
      "核心最小接口（Core Minimal）",
      "`Context`、`Lexicon` 注册与编译、`Graph` 编译、无状态 9 回调不可变 `Adapter`、`Execution` 生命周期（按次传入世界状态）、值类型 `ChannelId`、4 组作用域回调令牌（`OpenScope` / `InScope` / `OutScope` / `LocusSink`）与只读自省查询。",
      "所有语言绑定必须实现的 v1.0 核心；在 1.x 系列保持稳定。")),
  ("stdAuthoring", (
      "模块化作者层扩展（Modular Authoring）",
      "多源 `LexiconImport`（菱形幂等）、可复用 `Pattern` 流图片段、多实例 `GraphBuilder` 组合，以及支持 `Clear` 复用的构建器。",
      "经 Lean（`OGMR.Interface.Authoring`）证明保语义降阶至 Core IR 并保持图正交性。")),
  ("jsonInterchange", (
      "内置 JSON 互换配置（Integrated JSON Interchange）",
      "类型化 JSON 互换模型（`JsonLexicon`、`JsonPattern`、`JsonGraph`）、构建器原子替换 `LoadJson` 与规范 `DumpJson` 导出。",
      "经 Lean（`OGMR.Interface.JsonCodec`）证明降阶健全性与精确往返完备性；词法解析与 Schema 校验列为受审宿主 TCB。")),
  ("futureSugar", (
      "未来便利与领域语法糖（Future Sugar）",
      "更高层构建器、批处理辅助、强类型封装及各语言惯用 API。",
      "准入核心前须先证明 `extension_lowering_soundness`。"))
]

@[ogmr_zh_registry abstractObjectZh]
def abstractObjectZhEntries : List (String × (String × String × String)) := [
  ("Context",        ("Context", "核心", "管理内存分配策略、精度/激活上限配置与全局测度/概念 ID 命名空间；共享不可变根对象。")),
  ("Lexicon",        ("Lexicon", "核心", "不可变无套利词汇表与全测度对规范最优转换路由表；支持跨线程无锁并发读取。")),
  ("Pattern",        ("Pattern", "作者扩展", "用于模块化组合的不可变可复用流图片段 $G = (V, E)$；支持跨线程无锁并发读取。")),
  ("Graph",          ("Graph",   "核心", "已编译的可执行 Core IR 图（编译要求至少包含 1 个自动 `IN` 入口）；支持并发读取并由活跃执行实例内部保活。")),
  ("Adapter",        ("Adapter", "核心", "无状态不可变回调分发表，可跨多执行实例并发共享；在每次 `Step`/`Cancel` 调用时接收世界状态。")),
  ("Execution",      ("Execution", "核心", "独占所有权的可变执行实例，在每次 `Step`/`Cancel` 调用时接收世界状态；`Create`/`Release` 不触发回调，并按实例强制非重入。")),
  ("CallbackTokens", ("OpenScope / InScope / OutScope / LocusSink", "核心", "非拥有栈帧作用域令牌，仅在签发上下文的当前 `inChannelOpen`/`outChannelOpen`、`inChannelStep`、`outChannelPulse`/`outChannelStream`（`OUT(NONE)` 不签发）或 `mergeLoci` 回调期间有效。")),
  ("Builders",       ("Lexicon / Pattern / Graph / Adapter Builders", "核心 / 作者扩展", "独占所有权的可变暂存构建器，Build 后保持不变、支持 `Clear` 重置与原子 `LoadJson`；跨线程访问须外部同步。"))
]

@[ogmr_zh_registry abstractStatusZh]
def abstractStatusZhEntries : List (String × String) := [
  ("ok",               "操作成功。"),
  ("invalidArgument",  "缺少必填输入、空名称、越界或非有限标量、$B < 0$（注：$B = 0$ 默认降阶为 $+\\infty$）、负/非有限 $\\Delta\\tau$、跨上下文资产或活跃外部回调令牌，或哨兵 0 ID。"),
  ("invalidState",     "回调令牌已过期（无论原属哪个上下文）、终态 `Execution`（`FINISHED`/`CANCELLED`），或在当前信道角色下不允许的操作。"),
  ("validationFailed", "词典存在套利环、次马尔可夫权重和 $> 1$、测度转换不可达、非收缩零延迟环、缺少自动 `IN` 入口，或非法 JSON 载荷。"),
  ("alreadyExists",    "同一词典命名空间内名称重复，或原子 `Import` 中不同 ID 占用相同名称。"),
  ("reentrantCall",    "对正在执行适配器回调的 `Execution` 发起 `Step`/`Cancel`，或在同线程分配器回调中重入可变构建器。"),
  ("notFound",         "未知非零测度、概念、节点或实例 ID，或只读查询中符号不存在。"),
  ("outOfMemory",      "底层内存分配器无法满足内存分配请求。")
]

@[ogmr_zh_registry abstractScopedZh]
def abstractScopedZhEntries : List (String × (String × String × String × String)) := [
  ("openSetBandwidth", ("允许（`inChannelOpen`，默认 $+\\infty$，$0$ = 持仓）", "允许（`outChannelOpen`，默认 $+\\infty$，$0$ = 持仓）", "不调用（无 `outChannelOpen`）", "`INVALID_STATE`")),
  ("openSetOutLocus",  ("允许（`inChannelOpen`）", "允许（`outChannelOpen`）", "不调用（无 `outChannelOpen`）", "`INVALID_STATE`")),
  ("openClose",        ("允许（`inChannelOpen`，以 `BY_WORLD` 关闭）", "允许（`outChannelOpen`，导向 `REST` 并关闭）", "不调用（无 `outChannelOpen`）", "`INVALID_STATE`")),
  ("inSupply",         ("允许（`inChannelStep`，钳制至 `[0, budget]`）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`INVALID_STATE`")),
  ("inSetOutLocus",    ("允许（`inChannelStep`）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`INVALID_STATE`")),
  ("inClose",          ("允许（`inChannelStep`，以 `BY_WORLD` 关闭）", "不适用（仅 `inChannelStep`）", "不适用（仅 `inChannelStep`）", "`INVALID_STATE`")),
  ("outConsume",       ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（钳制至 `[0, budget]`）", "只读（不签发写上下文）", "`INVALID_STATE`")),
  ("outAddMatch",      ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（有限增益 $\\ge 0$）", "只读（不签发写上下文）", "`INVALID_STATE`")),
  ("outSetOutLocus",   ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许", "只读（不签发写上下文）", "`INVALID_STATE`")),
  ("outClose",         ("不适用（仅 `outChannelPulse`/`outChannelStream`）", "允许（`outChannelStream` 解封 $q_{\\text{after}}$ 并以 `BY_WORLD` 关闭；`outChannelPulse` 为返回 `OK` 的空操作）", "只读（不签发写上下文）", "`INVALID_STATE`")),
  ("locusWrite",       ("允许（仅 `mergeLoci`）", "允许（仅 `mergeLoci`）", "允许（仅 `mergeLoci`）", "`INVALID_STATE`"))
]

@[ogmr_zh_registry abstractFirewallZh]
def abstractFirewallZhEntries : List (String × (String × String × String)) := [
  ("bwClamped",   ("`IN` `inChannelOpen` 或 `OUT(concept)` `outChannelOpen` 带宽 $B_{\\text{eff}}$", "`NaN`、$-\\infty$ 或 $< 0$", "钳制为 $0$（密封持仓）；$+\\infty$ 与默认值保持无界")),
  ("supClamped",  ("`IN` `inChannelStep` 供给量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$（$\\Delta\\tau = 0$ 时为 $0$）")),
  ("consClamped", ("`OUT(concept)` `outChannelPulse` / `outChannelStream` 消耗量", "`NaN`、$\\pm\\infty$、$< 0$ 或 $> \\text{budget}$", "非有限或 $< 0 \\to 0$；$> \\text{budget} \\to \\text{budget}$")),
  ("matchClamp",  ("单步累计 `AddMatch` 增益", "单步累计增益和 $\\sum g_k > 1$", "按比例归一化至总和为 $1$，保持两两比值不变")),
  ("actLimit",    ("同步级联 / 因果波激活次数", "达到 `maxActivationsPerStep` 且仍有未完成任务", "剩余就绪令牌与 LIF 节点保留至下一步"))
]

@[ogmr_zh_registry bindingProjectionRuleZh]
def bindingProjectionRuleZhEntries : List (String × (String × String)) := [
  ("faithfulCore",
   ("保留核心最小接口语义",
    "保留无回调 `Execution.Create`/`Release`、在 `Step`/`Cancel` 按次接收世界状态的无状态不可变 `Adapter`、值类型 `ChannelId`（`0` 表示无信道）、按执行实例非重入与全部 8 个抽象状态码。")),
  ("graphOrthogonality",
   ("保持图正交性",
    "禁止向适配器回调暴露 `Pattern` 实例 ID、节点 ID 或内部图拓扑，并保持上游 `inLocus` 与世界自有 `outLocus` 隔离（$x_{\\text{in}} \\perp x_{\\text{out}}$）。")),
  ("jsonInterchange",
   ("规范 JSON 互换与原子加载",
    "将 `LoadJson` 实现为暂存构建器上的原子替换，将 `DumpJson` 实现为保持词典与 `Pattern` 精确往返的规范导出；语法与 Schema 错误不得修改构建器状态。")),
  ("proveBeforeExtending",
   ("扩展先证后加",
    "新增任何简化构建器、领域语法糖或数据加载器时，须先证明 `extension_lowering_soundness`，再暴露公开 API。"))
]

@[ogmr_zh_registry worldPatternCardZh]
def worldPatternCardZhEntries : List (String × (String × String × String)) := [
  ("sc1", ("转换菱形与限流传感", "最优路由 `fire → mana → ice`、持久 `StreamKey`、有限内部管道 $B < I$ 与开窗带宽限流（$B_{\\text{eff}} = 4$）", "无节流 `outChannelPulse` 与大 $B_{\\text{eff}}$ `outChannelStream` 一致；$1\\times 1, 2\\times 0.5, 4\\times 0.25$ 及 $\\Delta\\tau = 0$ 切步恒等。")),
  ("sc2", ("弹道载体、穿透与脉冲/流对偶", "同一 `ballistic` 概念在 `PULSE`（$B_{\\text{eff}} = 10$ 火球）与 `CONTINUOUS`（$B_{\\text{eff}} = +\\infty$ 火焰喷射）间切换，含 `FLOW` 光环、`MATCH` 穿透与 `REST` 引爆", "裸弹道、多目标穿透、最大射程、部分阈值引爆与同概念脉冲/连续流对偶均满足守恒（合计 100）。")),
  ("sc3", ("密封控制体托管", "共享 LIF 池（$\\Theta = 100$）→ 零带宽持仓控制体（$B_{\\text{eff}} = 0$，开放）直至结算或关闭", "持仓期保持密封；成交（`100`）、比例退款 `(60, 40)` 与筹款不足死态刷出（`60`）均已验证。")),
  ("sc4", ("蓄能激光与步内跨阈", "`.lif`（$\\Theta = 30, \\gamma = 0.1$）→ 有限管道（$B = 10$）→ `OUT`（`FIXED` vs `EXACT_SUBSTEP`）", "推导 `topologyBandwidth = 10`；`IN` 关闭后继续排空；跨空管保持单信道（`opens = 1`）。")),
  ("sc5", ("收缩反馈回声环", "分流路由器 `N_A`（$w = 1/2$ 至 `N_Pulse`；$w = 1/2, B = 20$ 至 LIF `N_B`，$\\Theta = 10, \\gamma = 0$，并回馈至 `N_A`）", "回声序列 `[50, 5, ..., 5]`（`absorbed = 95`），Stage 3 自动刷出死态余量（`unhandled = 5`）。")),
  ("sc6", ("可逆护盾、破碎与回滚", "开窗设定 $B_{\\text{eff}} = 10$ 按 $\\min(Q, 10\\cdot\\Delta\\tau)$ 切片持续维持 + 零消耗击碎关闭 `REST` 反噬 vs `Cancel` 回滚", "自然耗尽（`0` 反噬）、击碎关闭（`30` 反噬）与 `Cancel` 回滚（`upkeep = 20`、`0` 反噬）均已验证。")),
  ("sc7", ("双源符合门与稳态漏出抑制", "双源（`spirit` + `lifespan`）→ 共享漏积分门（$\\Theta = 90, \\gamma = 0.5$）", "单源连发受稳态上界阻断（`0`）；错峰 $\\Delta t = 0.5$ 触发（`90`），$\\Delta t = 5$ 漏出归零。"))
]

/-! ## 6B. Chinese Translations for CompCert-Style Audited TCB Boundary Obligations -/

@[ogmr_zh_registry tcbObligationZh]
def tcbObligationZhEntries : List (String × String) := [
  ("Absent required input reference & IEEE-754 `NaN`/`±INFINITY` input rejection",
   "缺失必填输入引用与 IEEE-754 `NaN`/`±INFINITY` 非法标量输入拒绝"),
  ("Alignment >= max(16, alignof(max_align_t)) bytes for non-empty OgmrBytesView locus slices",
   "非空 `OgmrBytesView` 位置视图满足至少 `max(16, alignof(max_align_t))` 字节（64 位平台 16 字节）对齐"),
  ("Atomic refcount & lock-free concurrent read sharing",
   "原子引用计数与不可变资产的跨线程无锁共享读取"),
  ("C11 macro, enum and layout assertions plus typed export and callback signature checks",
   "C11 宏、枚举和布局静态断言以及导出函数和回调的类型化签名检查"),
  ("Concrete host-binding callback payloads omit Pattern instance IDs, node IDs, and internal graph topology",
   "具体宿主绑定回调载荷不包含模式实例 ID、节点 ID 与内部图拓扑"),
  ("Count-before-pointer span validation (count == 0 || ptr != NULL)",
   "计数在前数组视图（`count == 0 || ptr != NULL`）校验"),
  ("Custom OgmrAllocator callback validation, power-of-two alignment, non-zero size, and userdata lifetime",
   "自定义 `OgmrAllocator` 三回调完整性、2 的幂对齐、非零尺寸与 `userdata` 生命周期约束"),
  ("Exact rational build-time validation, APSP, topology bandwidth solver, and single-rounding binary64 materialization",
   "构建期精确有理数校验、规范 APSP、拓扑带宽求解与单次偶舍入 binary64 物化"),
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
  ("IEEE-754 `NaN`/`±INFINITY` consumption clamped to `0`",
   "IEEE-754 `NaN`/`±INFINITY` 消耗量钳制为 `0`"),
  ("IEEE-754 `NaN`/`-INFINITY` open bandwidth clamped to `0`",
   "IEEE-754 `NaN`/`-INFINITY` 开启带宽钳制为 `0`"),
  ("IEEE-754 `NaN`/`±INFINITY` supply clamped to `0`",
   "IEEE-754 `NaN`/`±INFINITY` 供给量钳制为 `0`"),
  ("IEEE-754 non-finite `gain` rejected with `INVALID_ARGUMENT`",
   "非有限 IEEE-754 `gain` 返回 `INVALID_ARGUMENT`"),
  ("Internal reference retention across arbitrary release orders",
   "依赖对象内部保活与任意释放顺序的内存安全"),
  ("NULL-safe AddRef/Release no-ops and order-independent atomic reference counting",
   "`NULL` 安全 `AddRef`/`Release` 空操作与无序释放下的原子引用计数保活"),
  ("Output-pointer clearing to NULL / 0 / zero-initialized struct on function entry",
   "全部输出句柄、值 ID 与输出结构体指针在函数入口先清零或全零初始化"),
  ("Read-only query bounds checks and borrowed view lifetime tied to owning immutable handle",
   "只读查询越界检查以及绑定至所属不可变句柄生命周期的借用视图安全"),
  ("Runtime binary64 ABI boundary: bounded termination, strict non-creation, downward-safe budget/dTau projection, zero-allocation post-callback commit, <=20-callback overflow saturation, and <1 ULP callback quantization",
   "运行期 binary64 ABI 边界：有界终止、不造量、向下安全的 `budget`/`dTau` 投影、回调后零分配提交、至多 20 次回调溢出饱和及 `< 1 ULP` 回调量化"),
  ("Stack-frame C pointer lifetime enforcement for scoped callback contexts",
   "回调栈帧内作用域上下文 C 指针的瞬时生命周期约束"),
  ("Stack-frame host reference lifetime enforcement for scoped callback tokens",
   "回调栈帧内作用域令牌宿主引用的瞬时生命周期约束"),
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
  , fmtProofPointerDef      := fun declNm nProps anchor =>
      s!"> **形式化证明**：[`{declNm}` 及 {nProps} 条性质定理 → verification.zh-CN.md#{anchor}](verification.zh-CN.md#{anchor})"
  , fmtProofPointerUnit     := fun declNm nProps anchor =>
      if nProps == 0 then
        s!"> **形式化证明**：[`{declNm}` → verification.zh-CN.md#{anchor}](verification.zh-CN.md#{anchor})"
      else
        s!"> **形式化证明**：[`{declNm}` 及 {nProps} 条性质定理 → verification.zh-CN.md#{anchor}](verification.zh-CN.md#{anchor})"
  , fmtProofPointerExample  := fun declNm anchor =>
      s!"> **示例证明**：[`{declNm}` → verification.zh-CN.md#{anchor}](verification.zh-CN.md#{anchor})"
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
  , colAuditedGates         := "受审验证方式"
  , colSpecItem             := "规范条目"
  , colProperty             := "性质"
  , colLeanTheorem          := "Lean 4 定理"
  , kindStructure           := "结构"
  , kindInductive           := "归纳类型"
  , kindTheorem             := "定理"
  , kindDef                 := "定义"
  , kindClass               := "类型类"
  , autoGenFooter           := s!"本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v{formalVersionString}`）从 Lean 4 形式化源码自动生成。"
  , fmtFooterWithAxioms     := fun ax => s!"本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v{formalVersionString}`；基础公理：{ax}）从 Lean 4 形式化源码自动生成。"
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
  , readmeVerMilestone      := s!"> **v1.0.0 基线**：`Spec {versionString}`（`formal {formalVersionString}`、`native 1.0.0`）冻结 Tier 0（[theory.zh-CN.md](theory.zh-CN.md)），并包含只读自省查询、`LoadJson` / `DumpJson` 互换、Draft 2020-12 Schema 与 69 组一致性测试向量。"
  , readmeNonCoreHeading    := "核心范围与外部扩展"
  , readmeNonCoreBody       := "- **v1.0.0 核心**：连续理论、离散运行时、抽象接口、C11 ABI（`ogmr.h`）、只读自省查询与 JSON 互换（`LoadJson` / `DumpJson`，配套 `spec/schemas/` 与 `spec/vectors/`）。\n- **核心之外**：引擎插件、语言绑定、可视化与外部编排工具。新增图降阶语法糖进入核心前须先证明 `extension_lowering_soundness`。"
  , readmeVerifCalloutHead  := "形式化验证"
  , fmtReadmeVerifSummary   := fun nDef nUnit nProp totalThms t2 t3 ax =>
      s!"全部规范文档及 `native/include/ogmr/ogmr.h` 均由 Lean 4 形式化源码生成（`{nDef}` 条定义、`{nUnit}` 组定理单元、`{nProp}` 条性质定理；共 `{totalThms}` 条已验证用户定理；基础公理：{ax}）。Tier 0–1 不含显式 TCB 义务；Tier 2–3 记录 `{t2}` 项宿主接口边界义务与 `{t3}` 项 C11 ABI 边界义务。\n\n详见 [verification.zh-CN.md](verification.zh-CN.md)。"
  -- 2. spec/theory.zh-CN.md
  , theoryTitle             := s!"OGMR 连续核心理论规范（v{versionString}）"
  , theorySubtitle          := "> Tier 0 — 连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近误差界"
  , theoryIntro             := "本文档定义 OGMR 的连续时间数学模型：无套利封闭测度词典、保守 Skorokhod 传输管、连续漏积分发放（LIF）累积器、开放系统控制体三出口边界算子，以及连续到离散的误差界。\n\n流图编译、离散步进与信道语义见 [runtime.zh-CN.md](runtime.zh-CN.md)；Lean 4 定理签名见 [verification.zh-CN.md](verification.zh-CN.md)。"
  , theoryScopeNote         := "> **范围**：Tier 0 仅规定连续数学定律与离散逼近桥接。表面流图、边界信道角色（`IN` / `OUT(concept)` / `OUT(NONE)`）与作者层抽象（`Pattern`、`GraphBuilder`、JSON）在 Tier 1–2 中定义。"
  , theorySec1Heading       := "1. 封闭测度词典与李雅普诺夫估值"
  , theorySec1Intro         := ""
  , theorySec2Heading       := "2. 连续保守传输管（Skorokhod 反射）"
  , theorySec2Intro         := ""
  , theorySec3Heading       := "3. 连续漏积分发放（LIF）动力学"
  , theorySec3Intro         := ""
  , theorySec4Heading       := "4. 控制体三出口边界算子与全局守恒定律"
  , theorySec4Intro         := ""
  , theorySec5Heading       := "5. 连续到离散的精确性与误差界"
  , theorySec5Intro         := ""
  -- 3. spec/runtime.zh-CN.md
  , runtimeTitle            := s!"OGMR 运行时语义规范（v{versionString}）"
  , runtimeSubtitle         := "> Tier 1 — 表面流图、边界信道、四阶段步进与参考场景"
  , runtimeIntro            := "本文档规定 OGMR 如何编译有向流图、如何按离散步长 $\\Delta\\tau \\ge 0$ 推进演化，以及如何通过边界信道与外部宿主世界交换守恒测度。\n\n连续数学基础见 [theory.zh-CN.md](theory.zh-CN.md)，语言无关接口见 [interface.zh-CN.md](interface.zh-CN.md)，原生二进制 ABI 见 [c-api.zh-CN.md](c-api.zh-CN.md)，Lean 4 证明见 [verification.zh-CN.md](verification.zh-CN.md)。"
  , runtimeSec1Heading      := "1. 基本概念"
  , runtimeSec1Intro        := "一次 OGMR 执行将已编译的有向流图与宿主世界耦合，核心包含四个部分："
  , runtimeGlossary         := "- **流图（Flow Graph）**：由类型化节点（无状态路由器、带阈值 LIF 累积器、世界动作节点）与带权有界内部边构成的有向多重图。\n- **边界信道（`IN`、`OUT(concept)`、`OUT(NONE)`）**：运行时与宿主世界的交互边界——外部供给入口（`IN`）、控制体动作信道（`OUT(concept)`）以及不可拒收耗散汇（`OUT(NONE)`）。\n- **位置隔离（`inLocus ⊥ outLocus`）**：每条边界信道将只读的上游到达位置上下文（`inLocus`）与世界自行维护的持久输出上下文（`outLocus`）分开保存。\n- **四阶段步进（$\\Delta\\tau \\ge 0$，Stage 0–3）**：**Stage 0** 于首步开启自动 `IN` 信道；**Stage 1** 收集 `IN` 供给并传播零延迟级联；**Stage 2** 按因果波次序推进有限带宽管道与 `OUT(concept)` 控制体，并在阶段末合并刷新 `OUT(NONE)` 耗散汇；**Stage 3** 检查保活条件并刷出不可达死态余量。"
  , runtimeDiagram          := "```text\n                 ┌───────────────────────────── 宿主世界 W（inLocus ⊥ outLocus）──────────────────────────┐\n                 │                                                                                        │\n  Stage 1: IN    │ inChannelOpen(可选, B_eff) -> inChannelStep(supply ∈ [0, budget]) -> inChannelClose    │\n                 ▼                                                                                        │\n       ┌─── Core IR 图（.router / .lif / .worldOut；FlowKind: CONTINUOUS | PULSE）                        │\n       │         │                                                                                        │\n       │         ├── Stage 2: OUT(concept) 控制体                                                         │\n       │         │     outChannelOpen(flowKind) -> outChannelPulse(PULSE, B_eff=+∞, 无 dTau)              │\n       │         │                              或 outChannelStream(CONTINUOUS 或有限 B_eff)              │\n       │         │     -> outChannelClose（排空/取消 1:1；关闭解封 q_after 至 M/R）                       │\n       │         │                                                                                        │\n       │         └── Stage 2 末: OUT(NONE) 耗散汇（无 outChannelOpen / outChannelClose）                  │\n       │               只读 outChannelPulse（离散）/ outChannelStream（按步合并连续流）                   │\n       │                                                                                                  │\n       └───────────────────────── FLOW / MATCH / REST 回流与 outLocus 传播 ───────────────────────────────┘\n```"
  , runtimeRolesHeading     := "1.1 边界信道角色"
  , runtimeSupplyDischargeNote := "> **`supply`、`B_eff` 与 `consumed`**：所有 `IN` 入口均为 `CONTINUOUS` 连续源；可选 `inChannelOpen` 设置有效带宽 $B_{\\text{eff}} \\in [0, +\\infty]$（默认 $+\\infty$），`inChannelStep` 提交的供给量钳制至 `[0, budget]`（$\\Delta\\tau = 0$ 时为 $0$，否则为 $B_{\\text{eff}}\\Delta\\tau$）。在 `OUT(concept)` 上，`outChannelOpen` 接收图推导的 `FlowKind`（`CONTINUOUS` 或 `PULSE`）并设置 $B_{\\text{eff}}$（默认 $+\\infty$；显式 $0$ 保持缓冲 $Q$ 密封）。核心按剩余单步有限容量 $\\Delta q = \\min(Q, \\max(0, B_{\\text{eff}}\\Delta\\tau - \\text{dischargedThisTick}))$（$B_{\\text{eff}} = +\\infty$ 时为 $Q$）切片并预分流 `FLOW`，将 `budget = (1 - W_flow) * dq` 交付 `outChannelPulse`（瞬时 `PULSE` 且 $B_{\\text{eff}} = +\\infty$，不含 $\\Delta\\tau$）或 `outChannelStream`，再将 `budget - consumed`（关闭时另加解封余量 $q_{\\text{after}}$）分配至 `MATCH` 与 `REST`。"
  , colChannelRole          := "信道角色"
  , colLifecycleSem         := "生命周期与行为"
  , colAdapterAuth          := "适配器权限"
  , runtimeCorrHeading      := "1.2 连续理论与离散运行时对应关系"
  , colContPrim             := "Tier 0 连续原语"
  , colRuntimeReal          := "Tier 1 离散实现"
  , colExactDev             := "精确性与误差界"
  , runtimeSec2Heading      := "2. 流图校验、Core IR 降阶与拓扑带宽"
  , runtimeSec2Intro        := ""
  , runtimeSec3Heading      := "3. 信道标识、世界—适配器边界与 Locus 几何"
  , runtimeSec3Intro        := ""
  , runtimeSec4Heading      := "4. 四阶段步进流水线与守恒生命周期"
  , runtimeSec4Intro        := ""
  , runtimeSec5Heading      := "5. 世界建模参考场景（非规范示例）"
  , runtimeSec5Intro        := ""
  , runtimeScenariosNote    := "> **非规范示例**：以下七组场景仅用于说明如何组合运用第 1–4 节的规则，不属于规范要求。"
  , runtimePatternsHead     := "5.1 场景速查表"
  , colPatternName          := "参考场景"
  , colCoreMech             := "图与信道机制"
  , colVerifiedOut          := "验证结果"
  , runtimeExamplesPtrLabel := "相关通用定理与示例证明索引"
  -- 4. spec/interface.zh-CN.md
  , ifaceTitle              := s!"OGMR 抽象接口规范（v{versionString}）"
  , ifaceSubtitle           := "> Tier 2 — 对象模型、模块化作者层、JSON 互换与回调权限"
  , ifaceIntro              := "本文档定义语言无关的 OGMR 抽象接口契约，用于约束宿主语言绑定与后续扩展 API。\n\n运行时语义见 [runtime.zh-CN.md](runtime.zh-CN.md)，原生二进制 ABI 见 [c-api.zh-CN.md](c-api.zh-CN.md)，Lean 4 定理签名与宿主 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。"
  , ifaceSec1Heading        := "1. 接口分层"
  , ifaceSec1Intro          := ""
  , colProfileClass         := "接口层级"
  , colProfileScope         := "覆盖能力"
  , colProfileStatus        := "稳定性与验证要求"
  , ifaceSec2Heading        := "2. 对象模型与多执行实例隔离"
  , ifaceSec2ObjectsHead    := "2.1 对象分类"
  , colObjName              := "对象"
  , colObjTier              := "所属层"
  , colObjOwner             := "职责、所有权与并发性"
  , ifaceSec2FormalHead     := "2.2 多执行实例上下文与隔离"
  , ifaceSec3Heading        := "3. 模块化作者层、JSON 互换与扩展"
  , ifaceSec3Intro          := ""
  , ifaceSec4Heading        := "4. 状态码、回调权限与输入钳制"
  , ifaceSec4Intro          := ""
  , ifaceSec4StatusHead     := "4.1 状态码"
  , ifaceSec4MatrixHead     := "4.2 回调作用域权限矩阵"
  , ifaceSec4FirewallHead   := "4.3 输入钳制与诊断"
  , ifaceSec4FormalHead     := "4.4 非重入与令牌隔离"
  , ifaceSec5Heading        := "5. 语言绑定投影准则"
  , ifaceSec5Intro          := "将 Tier 2 投影到具体宿主语言绑定时，须满足以下四条规则："
  , ifaceSec5Outro          := "> **原生绑定**：覆盖 v1.0.0 核心的原生二进制 ABI 投影见 [c-api.zh-CN.md](c-api.zh-CN.md)。"
  , ifaceSec6VerifHeading   := "6. 形式化验证与宿主 TCB"
  , fmtIfaceSec6VerifBody   := fun t2 =>
      s!"Tier 2 抽象接口的核心不变式均由 Lean 4 定理证明；其余 `{t2}` 项宿主运行时边界义务（分配失败、并发线程安全、回调栈帧生命周期以及 JSON 词法/Schema 校验）列为受审 TCB。\n\n- [Tier 2 宿主接口 TCB 清单 → verification.zh-CN.md#tcb-tier2](verification.zh-CN.md#tcb-tier2)\n- [Tier 2 表格证明追溯 → verification.zh-CN.md#backing-interface](verification.zh-CN.md#backing-interface)"
  -- 5. spec/c-api.zh-CN.md
  , capiTitle               := s!"OGMR C11 API 与二进制 ABI 参考（v{versionString}）"
  , capiSubtitle            := "> Tier 3 — `native/include/ogmr/ogmr.h` 接口参考与 64 位标准布局 ABI"
  , fmtCapiIntro            := fun nHandles nVIds nEnums nStructs nFns =>
      s!"本文档说明 [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h)（规范基线 `v{versionString}`）：{nHandles} 个不透明句柄、{nVIds} 个值标识符、{nEnums} 个 4 字节枚举、{nStructs} 个 64 位标准布局结构体与 {nFns} 个导出函数。\n\n连续理论见 [theory.zh-CN.md](theory.zh-CN.md)，运行时语义见 [runtime.zh-CN.md](runtime.zh-CN.md)，抽象接口见 [interface.zh-CN.md](interface.zh-CN.md)，形式化证明与 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。"
  , capiSec1Heading         := "1. 头文件约定、通用契约与自定义分配器"
  , capiSec1GeneralHead     := "1.1 通用 ABI 契约"
  , capiSec1StatusHead      := "1.2 通用状态码约定"
  , capiSec1StatusBody      := "除第 6 节具体函数另有说明外，所有返回 `OgmrStatus` 的函数遵循以下四条通用规则：\n\n- **`OGMR_STATUS_OK`**：操作成功，所请求的输出槽均已写入。\n- **`OGMR_STATUS_INVALID_ARGUMENT`**：必填指针为 `NULL`、数组视图违反 `count == 0 || ptr != NULL`、标量为 `NaN` 或越界、标识符为哨兵 `0`，或跨 `OgmrContext` 混用资产。\n- **`OGMR_STATUS_REENTRANT_CALL`**：在分配器回调内重入同一可变构建器，或对当前正处于适配器回调中的 `OgmrExecution` 调用 `Step` / `Cancel`。\n- **`OGMR_STATUS_OUT_OF_MEMORY`**：当前 `OgmrAllocator` 分配返回 `NULL`。"
  , capiSec1AllocHead       := "1.3 自定义内存分配器（`OgmrAllocator`）"
  , capiSec2Heading         := "2. 不透明句柄与值标识符"
  , fmtCapiSec2HandlesHead  := fun n => s!"2.1 不透明指针句柄（{n} 个）"
  , fmtCapiSec2ValueIdsHead := fun n => s!"2.2 值标识符类型（{n} 个）"
  , capiSec3Heading         := "3. C11 回调权限与输入钳制"
  , capiSec3Intro           := "下表将 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节投影为 C11 函数与 `OgmrDiagnosticCode` 枚举值。"
  , capiSec3MatrixHead      := "3.1 回调作用域权限矩阵"
  , capiSec3FirewallHead    := "3.2 IEEE-754 输入钳制与诊断"
  , fmtCapiSec4Heading      := fun n => s!"4. 枚举定义（{n} 个 `*_FORCE32` 4 字节枚举）"
  , capiSec4Intro           := "每个枚举均包含 `0x7FFFFFFF` 哨兵成员，在 64 位 LP64/LLP64 C11/C++ 平台上固定占用 4 字节（`sizeof == 4`）。"
  , fmtCapiSec5Heading      := fun n => s!"5. 标准布局结构体与 64 位 ABI（{n} 个结构体）"
  , fmtCapiSec5Intro        := fun n => s!"全部 {n} 个公开结构体均为 C11 标准布局类型，要求自然平台对齐（禁止在 `#pragma pack(1)` 下包含 `ogmr.h`）。所有 64 位 `sizeof`、`alignof`、填充字节数及字段 `offsetof` 均经 Lean 4 与 C11 `_Static_assert` 校验。"
  , capiSec5SummaryHead     := "5.1 64 位布局总览"
  , capiSec5DetailHead      := "5.2 逐结构体字段布局"
  , fmtCapiSec6Heading      := fun n => s!"6. 导出 C11 函数（{n} 个函数）"
  , fmtCapiSec6Intro        := fun n => s!"以下按功能分组列出 `ogmr.h` 全部 {n} 个导出函数的原型、前置条件、行为与 `OgmrStatus` 返回值。逐函数的 Lean 4 定理与 TCB 追溯见 [verification.zh-CN.md#backing-capi](verification.zh-CN.md#backing-capi)。"
  , capiSec6JumpLabel       := "**功能分组**"
  , capiSec7Heading         := "7. 最小 C11 调用示例"
  , capiSec7Intro           := "最小自包含 C11 示例：上下文创建、词典注册、二节点图编译、无状态适配器构建、单步执行循环与清理。"
  , capiSec8VerifHeading    := "8. 形式化验证与 ABI TCB"
  , fmtCapiSec8VerifBody    := fun nFns nCbs nEnums nStructs t3 =>
      s!"全部 `{nFns}` 个导出 C11 函数、{nCbs} 个回调签名、{nEnums} 个枚举宽度与 {nStructs} 个结构体布局均经 Lean 4 与 C11 `_Static_assert` 校验，并登记 `{t3}` 项 ABI 与宿主边界义务。\n\n- [Tier 3 C11 ABI TCB 清单 → verification.zh-CN.md#tcb-tier3](verification.zh-CN.md#tcb-tier3)\n- [逐函数证明与 TCB 追溯表 → verification.zh-CN.md#backing-capi](verification.zh-CN.md#backing-capi)"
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
  , tcbColScope             := "对象 / API"
  , tcbColObligation        := "宿主 / ABI 边界义务"
  , tcbColGate              := "验证方式"
  , fmtTcbGateTag           := fun g => s!"TCB（{g}）"
  , fmtScopeOverflow        := fun head3 total => s!"{head3} 等共 {total} 项"
  , verifProofsHeading      := "3. 证明索引（Lean 4 定义与定理签名）"
  , verifProofsIntro        := "下方每条 `#proof-<unitKey>` 锚点与 [theory.zh-CN.md](theory.zh-CN.md)、[runtime.zh-CN.md](runtime.zh-CN.md) 与 [interface.zh-CN.md](interface.zh-CN.md) 中的证明链接一一对应。"
  , verifTier0Head          := "3.1 Tier 0 — 连续核心理论（`theory.zh-CN.md`）"
  , verifTier1Head          := "3.2 Tier 1 — 运行时语义（`runtime.zh-CN.md`）"
  , verifTier2Head          := "3.3 Tier 2 — 抽象接口（`interface.zh-CN.md`）"
  , verifExamplesHead       := "3.4 Tier 1 参考场景证明（`runtime.zh-CN.md` 第 5 节）"
  , verifPrimaryDecl        := "**主 Lean 4 声明**"
  , verifBackingHeading     := "4. 表格与 C11 API 证明追溯矩阵"
  , fmtVerifBackingIntro    := fun nFns => s!"列出全部规范表格与 {nFns} 个导出 C11 函数的 Lean 4 定理及受审验证方式。"
  , verifBackingT1Head      := "4.1 Tier 1 运行时表格（零 TCB）"
  , verifBackingExHead      := "4.2 参考场景与通用定理对照"
  , verifBackingT2Head      := "4.3 Tier 2 接口表格与投影准则"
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
  , lblNoStatusReturn       := "**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。"
  }

end OGMR.Spec.I18nZh
