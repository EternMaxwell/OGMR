import OGMR.AbiSpec

/-!
  # OGMR.SpecI18nZh — Isolated Chinese (`zh-CN`) Translation Registry (100% Coverage Enforced)

  This is the ONLY file in `formal/` containing Chinese prose, keeping all core proof modules and
  `AbiSpec.lean` strictly English. `ogmr_spec_gen` requires 100% lookup coverage for every
  `@[ogmr_spec]` Lean declaration and every `AbiSpec` handle, value ID, enum, enumerator,
  struct, field, restriction row, and exported function, failing with a non-zero exit code if
  any entry is untranslated.
-/

namespace OGMR.SpecI18nZh

open OGMR.AbiSpec

/-! ## 1. Chinese Translations for All `@[ogmr_spec]` Declarations (Keyed by Exact Lean Name) -/

def declZh : String → Option (String × String)
  -- Part I, §1.1 Core Lexicon
  | "OGMR.ParamRange" => some (
      "参数区间与钳制语义",
      "概念参数的值域为闭非空实数区间 $[\\text{lo}, \\text{hi}] \\subseteq [-\\infty, +\\infty]$，允许单侧或双侧无界端点（在 C11 `OgmrRange` 中使用 `-INFINITY` / `+INFINITY`，在 JSON 中通过省略字段或 `null` 表示）。当图节点传入有限参数值时，核心在图编译阶段将每个参数值确定性地钳制至对应概念已校验的 `ParamRange` 内。")
  | "OGMR.Lexicon" => some (
      "测度、概念与有向转换边",
      "词典（`Lexicon`）定义封闭的标量**测度（Measure）**集合（每个测度在测度命名空间内拥有唯一的非空 UTF-8 名称）、**概念（Concept）**集合（每个概念在独立的概念命名空间内拥有唯一的非空 UTF-8 名称、可选绑定测度及有序参数区间列表），以及有向**转换边（Conversion）** $(u \\to v,\\; \\text{rate} > 0,\\; 0 \\le \\text{loss} < 1)$。\n\n当单跳转换将 $\\mu$ 单位测度 $u$ 转换为 $v$ 时：\n- $(1 - \\text{loss}) \\cdot \\mu$ 通过 `convOut(u)` 流出测度 $u$；\n- $\\text{loss} \\cdot \\mu$ 作为未处理耗散直接计入 `unhandled(u)`；\n- $\\text{rate} \\cdot \\mu$ 通过 `convIn(v)` 流入测度 $v$。")
  | "OGMR.lexiconBuilderImport_diamond_idempotent" => some (
      "多源词典导入与符号解析",
      "跨领域词典组合通过将同一 `OgmrContext` 下的已有词典导入合并词典构建器，再补充桥接转换边来完成：\n\n- **菱形导入幂等**：通过多条依赖路径重复导入同一词典（因而携带相同上下文唯一 ID）为严格幂等合并；\n- **命名冲突原子拒绝**：同一命名空间（测度或概念）内若出现不同 ID 占用相同名称，导入原子失败并返回 `ALREADY_EXISTS`，构建器保持原状不变；\n- **唯一名称精确解析**：由于每个命名空间内名称严格唯一，精确 UTF-8 符号查询（`ogmrLexiconFindMeasure` / `ogmrLexiconFindConcept`）可唯一解析任意已注册符号。")
  | "OGMR.theorem2_no_arbitrage_iff" => some (
      "全局无套利充要等价定理",
      "**全局无套利充要定理**：词典转换图存在严格正的单位一致测度估值 $V : M \\to \\mathbb{R}_{>0}$，使得每条有向转换边 $e = (u \\to v)$（满足 $\\text{rate}(e) > 0$ 且 $0 \\le \\text{loss}(e) < 1$）均满足 $V(v) \\cdot \\text{rate}(e) \\le (1 - \\text{loss}(e)) \\cdot V(u)$，**当且仅当**任意有向环 $c$ 均满足：\n\n$$\\prod_{e \\in c} \\frac{\\text{rate}(e)}{1 - \\text{loss}(e)} \\le 1$$\n\n由于每个因子满足 $1 - \\text{loss}(e) \\in (0, 1]$，上述条件必然蕴含 $\\prod_{e \\in c} \\text{rate}(e) \\le \\prod_{e \\in c} (1 - \\text{loss}(e)) \\le 1$，从根本上杜绝任何循环转换凭空增殖测度。核心在词典构建期通过全局 Bellman-Ford 松弛严格判定该条件。")
  | "OGMR.theorem2_multihop_lyapunov_monotone" => some (
      "多跳转换李雅普诺夫单调性",
      "沿任意合法多跳测度转换路径 $p : s \\leadsto t$，沿途累计耗散的估值总和与终点输出测度估值之和永不超过起点输入估值：\n\n$$\\text{waste}_V(p, \\mu) + V(t) \\cdot \\mu_{\\text{out}} \\le V(s) \\cdot \\mu$$\n\n因此，测度转换网络构成词典上的严格李雅普诺夫（Lyapunov）单调耗散泛函。")
  | "OGMR.compileApsp_complete_and_optimal" => some (
      "规范四元字典序全源最优转换路由",
      "词典通过全局无套利校验后，核心为所有可达的有序测度对 $(u, v)$ 预计算唯一规范的最优转换路由，在全部有向路径上按如下四元字典序最大化目标：\n\n1. **最大化累计转换率** $\\prod_e \\text{rate}(e)$（主序）；\n2. **最小化累计耗散损耗**——等价于最大化累计保留率 $\\prod_e (1 - \\text{loss}(e))$；\n3. **最小化跳数** $|w|$；\n4. **字典序最小的测度 ID 顶点序列**（当上述三项完全相等时，保证结果严格独立于导入与注册顺序）。\n\n同测度自路由 $(m, m)$ 恒为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`）。")

  -- Part I, §1.2 Core Graph
  | "OGMR.FlowGraph" => some (
      "纯 $G = (V, E)$ 图表面模型与出口约束",
      "表面流图采用纯粹的有向多重图 $G = (V, E)$，不包含任何显式端口（Port）声明、虚拟 `WORLD` 哨兵边或边界带宽字段。\n\n- 每个节点携带 `(measure, threshold Θ ≥ 0, leak γ ≥ 0, conceptId?, params[])`；\n- 每条内部信道 `(fromNode, toNode, exit?, weight ∈ [0, 1], B ∈ (0, +∞])` 严格连接 $V$ 内两个节点，且带宽严格为正（$B > 0$）；\n- **出口约束（Exit Discipline）**：无概念内部节点（`conceptId = none`）的出边必须标记为 `exit = none`；绑定概念的外部动作节点（`conceptId = some c`）的出边划分为三个互斥出口：`flow`（静态预分流）、`match_`（目标接触/命中耦合）与 `rest`（余量补集）。")
  | "OGMR.CoreNode" => some (
      "代数纯净核心中间表示（Core IR）与确定性降阶",
      "编译阶段将每张通过静态校验的表面 `FlowGraph` 确定性降阶为仅含三种正交变体的核心中间表示 `CoreGraph`，在执行前彻底消除表面语法糖：\n\n1. **`.router (measure)`**：无状态零阈值内部路由器（$\\Theta = 0$，无概念）；\n2. **`.lif (measure, threshold, leak)`**：有状态漏积分发放（LIF）标量累积器（$\\Theta > 0, \\gamma \\ge 0$）；\n3. **`.worldOut (measure, conceptId, params, topoB)`**：零阈值世界动作输出节点，携带已钳制参数与核心推导的拓扑瓶颈带宽。\n\n任何同时配置阈值累积（$\\Theta > 0$）与世界概念（`conceptId = some c`）的表面节点，均会被确定性展开为两个相连的 Core IR 节点：`.lif →(weight = 1, B = +∞) .worldOut`。")
  | "OGMR.lowerGraph_wellTyped" => some (
      "静态校验与良类型降阶完备性",
      "静态图校验保证在创建任何运行时实例前，降阶得到的 `CoreGraph` 满足以下全部结构与类型不变式：\n\n1. 每条内部边具有严格正带宽 $B \\in (0, +\\infty]$、非负权重，且两端点测度之间存在词典全源可达的转换路由；\n2. 每个节点的出边权重和满足次马尔可夫约束（$\\le 1$；世界动作节点按 `FLOW` / `MATCH` / `REST` 三个出口分别 $\\le 1$）；\n3. 每个世界动作节点与所引用概念的绑定测度一致，且参数数量严格匹配并已钳制在概念的 `[lo, hi]` 区间内；\n4. 每张可执行图至少包含一个自动 `IN` 入口，且所有内部边具有严格唯一的 `edgeId`。")
  | "OGMR.validateGraph_zeroLatencyCycles_contractive" => some (
      "零延迟子图严格压缩保证",
      "考虑由所有离开内部节点（或世界动作节点 `FLOW` 出口）且满足 $B = +\\infty, w > 0$ 的边构成的零延迟子图 $G_0$。静态校验通过强连通分量谱分析强制要求：$G_0$ 中的**每一个**非空有向环均为严格压缩环（环上边权重与测度转换率之乘积严格 $< 1$）。因此，无损无穷带宽死循环在编译期即被拒绝，而所有合法的零延迟反馈环均以几何级数收敛至零。")
  | "OGMR.MetaTheorems.composition_single_instance_runtime_equiv" => some (
      "模块化模式与组合的无损展平透明性",
      "可复用的模块化子图（`Pattern`，允许零个自动 `IN` 入口）与多实例组合（`Composition`）在编译期无损展平为一张纯 Core IR 图，运行期零额外开销、零来源标识（`instanceId`/`nodeId`）泄露。将任意独立 `Pattern` 包装为单实例无连线 `Composition` 后，所得 Core IR 与任意世界、适配器、配置及调度下的运行轨迹完全恒等。")
  | "OGMR.MetaTheorems.parallel_edge_superposition_equiv" => some (
      "平行边线性叠加等价性",
      "对任意满足 $w_1, w_2 \\ge 0$ 且 $w_1 + w_2 \\le 1$ 的平行内部边，在内部边分配与 `FLOW` 预分流中，按 $(w_1, w_2)$ 拆分流出的总量 $(w_1 + w_2)\\Delta q$ 与剩余量 $(1 - (w_1 + w_2))\\Delta q$ 与单条合并边 $w_1 + w_2$ 完全相等。")

  -- Part I, §1.3 Core Dynamics
  | "OGMR.Continuity.theorem_open_queue_semigroup_invariance" => some (
      "Skorokhod 有限带宽队列半群不变性",
      "对任意持续供给的有限带宽 Skorokhod 管道（任意初始缓冲 $Q_0 \\ge 0$、常定流入速率 $I \\ge 0$、有限带宽 $b \\ge 0$，同时涵盖饱和态 $I \\ge b$ 与排空态 $I < b$），执行**先注水后切片（Refill-Then-Slice）**（$Q_{\\text{in}} = Q + I\\Delta\\tau$，$\\Delta q = \\min(Q_{\\text{in}}, b\\Delta\\tau)$，$q' = Q_{\\text{in}} - \\Delta q$）时，将任意时间步细分为 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 所得累计输出（$\\Delta q_1 + \\Delta q_2 = \\Delta q_T$）与最终缓冲（$q_2 = q_T$）与整步执行完全恒等。")
  | "OGMR.MetaTheorems.two_stage_skorokhod_semigroup" => some (
      "多级串联管道半群不变性",
      "两条有限带宽 Skorokhod 管道 $Q_1(b_1) \\to Q_2(b_2)$ 在常定流入 $I$ 下级联时，在任意步长细分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 下满足严格的二级半群不变性：两子步后的累计下游输出以及两级最终缓冲状态与整步 $\\Delta\\tau_1 + \\Delta\\tau_2$ 执行完全相等。")
  | "OGMR.Continuity.theorem_lif_semigroup_invariance" => some (
      "连续漏积分发放（LIF）动力学与步内跨阈切分",
      "带有阈值 $\\Theta > 0$ 与漏率 $\\gamma \\ge 0$ 的次阈值累积节点遵循连续漏积分发放（LIF）常微分方程：\n\n$$\\frac{dA}{d\\tau} = I - \\gamma A, \\qquad A(\\Delta\\tau) = \\alpha(\\gamma\\Delta\\tau)\\,A(0) + \\beta(\\gamma\\Delta\\tau)\\,I\\,\\Delta\\tau$$\n\n其中 $\\alpha(x) = e^{-x}$、$\\beta(x) = \\frac{1 - \\alpha(x)}{x}$（且 $\\alpha(0) = \\beta(0) = 1$）。对任意满足乘法半群律 $\\alpha_1 \\cdot \\alpha_2 = \\alpha_{1+2}$ 的衰减因子，状态更新与积分漏出在任意步长拆分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 下严格不变。在 `EXACT_SUBSTEP` 模式下，当连续流入使 $A(\\tau)$ 于步内时刻 $\\tau_0 \\in [0, \\Delta\\tau]$ 跨过 $\\Theta$ 时，引擎在 $\\tau_0$ 处切分区间，以精确余时 $\\Delta\\tau_{\\text{rem}} = \\Delta\\tau - \\tau_0$ 向下游发射离散量子 $\\Theta$，并保证两段子区间严格守恒。")
  | "OGMR.pade03_l_stable" => some (
      "单调 L-稳定 Padé [0/3] 衰减核",
      "核心默认的精确有理数 LIF 衰减核采用 $e^{-x}$ 的 `[0/3]` Padé 逼近：\n\n$$\\alpha(x) = \\frac{1}{1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}}, \\qquad \\beta(x) = \\frac{1 - \\alpha(x)}{x} = \\frac{1 + \\frac{x}{2} + \\frac{x^2}{6}}{1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}}$$\n\n对任意 $x = \\gamma\\Delta\\tau > 0$，$\\alpha(x)$ 与 $\\beta(x)$ 均严格位于 $(0, 1)$ 内且随 $x$ 严格单调递减，满足 L-稳定上界 $\\alpha(x) < \\frac{1}{1+x} \\to 0$（$x \\to +\\infty$），完全消除振荡与负值反弹。")
  | "OGMR.MetaTheorems.stage2_causal_rank_strict_order" => some (
      "凝聚 DAG 因果波推进序",
      "在 Stage 2 中，就绪的内部有限带宽缓冲（`IntBuf`）与开放输出信道（`OutCh`）严格按**凝聚 DAG 因果秩**顺序推进：\n\n$$\\text{rank}(\\text{OutCh}(u)) = 2\\,r(u) \\;<\\; \\text{rank}(\\text{IntBuf}(u \\to v)) = 2\\,r(u) + 1 \\;<\\; \\text{rank}(\\text{OutCh}(v)) = 2\\,r(v)$$\n\n跨越任意跨强连通分量边 $(u \\to v)$ 时，上游阶段总在同一时间拍内先向下游注水，下游再执行切片，从而在保持强连通反馈环双缓冲语义的同时实现跨多拍的严格切步不变性。")

  -- Part II, §2.1 Coupling Boundary
  | "OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant" => some (
      "自动入口推导与图同构等变开启序",
      "编译可执行图时，每个无概念且总内部入度为 $0$ 的节点自动成为一个 `IN` 输入边界信道。为保证首拍开启顺序确定且与节点/边的编写顺序无关，核心仅依据图拓扑、测度、概念、权重与带宽为各自动 `IN` 节点计算规范拓扑签名并排序。对任意入口签名互异的图同构 $\\pi : G_1 \\cong G_2$，自动 `IN` 开启序列严格等变（$\\text{entries}(G_2) = \\pi(\\text{entries}(G_1))$），且开启的入口测度序列完全相同。")
  | "OGMR.topoInBandwidth" => some (
      "传递式单位一致拓扑瓶颈带宽",
      "核心跨无状态路由器推导只读、传递式且单位一致的拓扑瓶颈带宽 `topologyBandwidth` $\\in (0, +\\infty]$，并在 `openChannel` 回调中作为参考提示提供给适配器（适配器拥有最终裁量权，可返回任意有效带宽 $B_{\\text{eff}} \\in [0, +\\infty]$）：\n\n- **自动 `IN` 入口节点**：对所有活跃出边计算 $B_e / w_e$ 的最小值（递归穿透无状态路由器，并按规范 APSP 转换率 $R^*$ 跨测度换算）；\n- **外部动作 `OUT` 节点**：取传递供给上限与传递 `FLOW` 排泄上限之最小值，其中供给上限将各入边带宽通过 $R^*(m_u \\to m_v)$ 换算为本节点测度单位后求和（无上游限流时为 $+\\infty$）。")
  | "OGMR.MetaTheorems.stateless_router_splice_topoB_invariant" => some (
      "结构等价重构下的拓扑带宽不变性",
      "不改变有效传输能力的图结构重构严格保持核心推导的 `topologyBandwidth` 不变：\n\n- 在入口与动作节点之间插入无状态 `.router` 节点（串联带宽 $b_1$ 与 $b_2$），其入口与出口拓扑瓶颈带宽均恒等于单条直连边 $\\min(b_1, b_2)$；\n- 将带阈值的动作语法糖节点 `Node(Θ > 0, γ, concept c)` 显式展开为 `Lif(Θ > 0, γ) →(B = +∞) WorldOut(c)` 后，入口与出口拓扑瓶颈带宽完全恒等。")
  | "OGMR.StreamKey" => some (
      "连续流代数标识与单信道持久复用",
      "每条连续测度流均携带代数流标识 `StreamKey`，精确区分其因果来源：开放入口信道（`inCh`）、内部有限带宽管道（`intEdge`）、外部输出 `FLOW` 流（`outFlow`）、离散 LIF 脉冲（`lifPulse`）以及同拍多命中槽位（`matchSlot`）。\n\n共享同一 `(nodeId, measureId, streamKey)` 的连续令牌在多拍间自动续充同一活跃 `OUT` 信道，杜绝反复开关抖动（即使上游 `IntBuf` 在某拍排空并于后续脉冲重新注入）；同拍内触发的多个不同 `MATCH` 目标则通过 `matchSlot` 自动隔离为互不干扰的下游信道。")

  -- Part II, §2.2 Three-Exit Equation
  | "OGMR.channelStep" => some (
      "统一三出口方程与密封缓冲律",
      "对任意缓冲存量 $Q \\ge 0$、时间步长 $\\Delta\\tau \\ge 0$、静态预分流比例 $W_{\\text{flow}} \\in [0, 1]$、实际消耗 $c \\in [0, (1 - W_{\\text{flow}})\\Delta q]$、归一化命中增益 $g_k \\ge 0$（$\\sum_k g_k \\le 1$）、有效带宽 $B \\in [0, +\\infty]$ 及关闭标志 $\\text{closing} \\in \\{\\text{false}, \\text{true}\\}$，单拍边界信道结算遵循统一三出口方程：\n\n$$\\Delta q = \\begin{cases} \\min(Q, B \\cdot \\Delta\\tau) & B < +\\infty \\\\ Q & B = +\\infty \\end{cases}, \\qquad q_{\\text{after}} = Q - \\Delta q$$\n$$\\mu_{\\text{flow}} = W_{\\text{flow}} \\cdot \\Delta q, \\qquad \\text{budget} = (1 - W_{\\text{flow}}) \\cdot \\Delta q, \\qquad r_{\\text{slice}} = \\text{budget} - c$$\n$$P = \\begin{cases} r_{\\text{slice}} & \\text{当 } \\neg\\text{closing}\\; (q_{\\text{after}} \\text{ 严格密封}) \\\\ r_{\\text{slice}} + q_{\\text{after}} & \\text{当 } \\text{closing}\\; (q_{\\text{next}} = 0) \\end{cases}$$\n$$\\mu_{\\text{match}, k} = g_k \\cdot P, \\qquad \\mu_{\\text{rest}} = \\left(1 - \\sum_k g_k\\right) \\cdot P, \\qquad q_{\\text{next}} = \\begin{cases} q_{\\text{after}} & \\text{当 } \\neg\\text{closing} \\\\ 0 & \\text{当 } \\text{closing} \\end{cases}$$\n\n信道保持开放期间，余量缓冲 $q_{\\text{after}}$ 对适配器及全部下游出口严格密封；仅当信道关闭时，$q_{\\text{after}}$ 才并入出口分配池 $P$。")
  | "OGMR.theorem1_conservation" => some (
      "单步精确守恒与未连边耗散路由",
      "无论处于开放步还是关闭步，统一三出口方程均严格满足单步精确守恒：\n\n$$\\mu_{\\text{flow}} + c + \\sum_k \\mu_{\\text{match}, k} + \\mu_{\\text{rest}} + q_{\\text{next}} = Q$$\n\n此外，`MATCH` 或 `REST` 出口上任意未被连边权重覆盖的次马尔可夫余量（$1 - W_{\\text{match}}$ 或 $1 - W_{\\text{rest}}$）直接进入终端未处理耗散信道，绝不篡改 `FLOW` 分配，亦不存在双重花费。")
  | "OGMR.theorem1_exact_limit_at_large_B" => some (
      "有限带宽到无穷带宽的连续极限与 Lipschitz 稳定性",
      "有限带宽与无穷带宽构成连续统一的代数族，二者之间不存在语义割裂：只要有限带宽满足 $b \\cdot \\Delta\\tau \\ge Q$，有限带宽 $b$ 下的 `channelStep` 输出与 $B = +\\infty$ **完全恒等**。在更小带宽下，切片量 $\\Delta q(b)$ 随 $b$ 单调非降且满足 Lipschitz 连续性 $|\\Delta q(b_2) - \\Delta q(b_1)| \\le |b_2 - b_1| \\cdot \\Delta\\tau$。同时，开放期无条件密封 $q_{\\text{after}}$ 消除了基于 $q_{\\text{after}} = 0$ 分支所必然引发的阈值跳变不连续性。")
  | "OGMR.theorem1_adversarial_open_safety" => some (
      "对抗性输入安全防火墙与比例增益归一化",
      "即便任意或对抗性适配器返回越界带宽、负值或超额消耗，或单步累计命中增益之和超过 $1$，核心执行的无条件消毒（钳制 $b \\ge 0$、$\\Delta\\tau \\ge 0$、$W_{\\text{flow}} \\in [0, 1]$、$c \\in [0, \\text{budget}]$，并在 $\\sum_k \\max(0, g_k) > 1$ 时按比例归一化增益同时保持两两比值不变）仍可绝对保证：\n\n1. 全部输出分量严格非负（$\\mu_{\\text{flow}}, c', \\mu_{\\text{match}, k}, \\mu_{\\text{rest}}, q_{\\text{next}} \\ge 0$）；\n2. 精确守恒恒成立；\n3. 开放步总流出量严格受限于 $\\max(0, b) \\cdot \\max(0, \\Delta\\tau)$ 且 $q_{\\text{next}} = q_{\\text{after}}$。")
  | "OGMR.Continuity.theorem_collision_step_discretization_bound" => some (
      "碰撞关闭步的 $O(\\Delta\\tau)$ 离散收敛界",
      "当有限带宽信道在飞行途中因外部碰撞事件关闭（`closing = true`，$g = 1$）时，释放至碰撞分配池 $P = r_{\\text{slice}} + q_{\\text{after}}$ 超出瞬时剩余缓冲 $q_{\\text{after}}$ 的离散误差严格满足：\n\n$$0 \\le P - q_{\\text{after}} \\le (1 - W_{\\text{flow}}) \\cdot b \\cdot \\Delta\\tau$$\n\n保证随 $\\Delta\\tau \\to 0$ 以 $O(\\Delta\\tau)$ 速率严格收敛至连续碰撞极限。")

  -- Part II, §2.3 Runtime Semantics
  | "OGMR.MeasureLedger" => some (
      "开放系统全局守恒账本",
      "运行时为已编译词典中的每种测度 $m$ 维护五个累计非负的边界与转换列（`inflow`、`convIn`、`convOut`、`absorbed`、`unhandled`）。瞬时持仓 `held` **绝不**作为独立可变计数器重复存储，而是直接由节点累积器、内部有限带宽缓冲、开放外部输出缓冲及在途令牌中的物理存量实时求和导出：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{held}(m) + \\text{unhandled}(m) + \\text{convOut}(m)$$\n\n该守恒等式在每一次原子状态迁移（流入、单跳转换、漏出、路由、世界结算与终止）后均严格保持。")
  | "OGMR.RunInv" => some (
      "四阶段确定性步进流水线与归纳不变式",
      "每次步进将活跃 Run 确定性地推进四个阶段：\n\n- **Stage 0（开启、重置与唤醒）**：首拍按规范拓扑序开启全部自动 `IN` 信道；重置本拍标志位；以 $\\Delta\\tau = 0, \\text{budget} = 0$ 结算所有被唤醒的 `IN`/`OUT` 信道并解算直接级联；\n- **Stage 1（流入与同步级联）**：步进全部开放 `IN` 信道（强制 $0 \\le \\text{supplied} \\le B_{\\text{eff}} \\cdot \\Delta\\tau$），在 `FIXED` 模式下执行次阈值 LIF 衰减，并推进零延迟转换、路由与阈值发放；\n- **Stage 2（凝聚 DAG 因果波与持久耗散刷出）**：按凝聚 DAG 因果秩顺序推进就绪 `IntBuf` 与开放 `OUT` 信道（每项每拍至多一次），在 `EXACT_SUBSTEP` 模式下补齐节点剩余衰减，并统一刷出合并后的持久 `OUT(NONE)` 耗散信道；\n- **Stage 3（排空关闭与终止判定）**：关闭已自然排空的边界信道；若无开放信道、缓冲存量、就绪 LIF 节点或持续衰减累积器，则将不可达的非漏出死态存量刷入 `OUT(NONE)` 并转入 `FINISHED`。\n\n每一个原语与阶段均归纳保持统一强不变式 `RunInv`：开放系统账本守恒（以物理 `held` 导出）、全量非负性、`ClosedOutZeroQ` 以及 1-based 单调无碰撞信道槽位不变式（`ChannelIdInv`）。")
  | "OGMR.engine_stepRunCore_finished_exact_conservation" => some (
      "正常终止、死态刷出与零持仓精确闭合",
      "只要活跃 Run 自然转入终止态（`status = .finished`），**所有**边界信道（`IN`、`OUT(concept)` 与 `OUT(NONE)`）均已关闭，全部物理缓冲与节点累积器严格归零（`held = 0`），且每种测度 $m$ 的开放系统账本均零残差闭合：\n\n$$\\text{inflow}(m) + \\text{convIn}(m) = \\text{absorbed}(m) + \\text{unhandled}(m) + \\text{convOut}(m)$$")
  | "OGMR.engine_cancelRun_all_closed" => some (
      "立即取消与可逆调制干净回滚",
      "显式取消活跃 Run 会立即转入 `CANCELLED`，并携各信道当前实时 `locus` 向**每一个**尚未关闭的 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道派发 `closeChannel(CANCELLED)`。取消过程执行零次 `stepChannel` 回调、触发零次下游级联，确保成对可逆世界调制安全回滚，同时保持冻结存量的精确守恒。")
  | "OGMR.engine_openClose_skips_concept_step" => some (
      "开启即关闭与零带宽入口即时收口",
      "两条即时关闭边界规则用于消除多余回调并根除僵尸运行态：\n\n1. **`OUT(concept)` 开启即关闭**：若适配器在 `openChannel` 期间主动关闭信道（例如目标无效或完全免疫），核心完全跳过 `stepChannel`（零 `FLOW`、零吸收），将到达的测度 $Q$ 直接转交 `REST` 出口（未连边则走耗散），并立即派发 `closeChannel(BY_WORLD)`；\n2. **零带宽 `IN` 入口即时关闭**：若 `openChannel` 对自动 `IN` 入口返回 $B_{\\text{eff}} = 0$（包含负值或 `NaN` 钳制后的 `0`），核心立即以 `BY_WORLD` 关闭该 `IN` 信道，避免零容量源头使 Run 永久卡死在 `ACTIVE`（若返回 $B_{\\text{eff}} = +\\infty$ 且未主动关闭，则保持该入口为持续供给流）。")
  | "OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick" => some (
      "不可拒绝终端耗散汇与单拍单步合并",
      "连续未处理耗散（如 LIF 衰减漏出、连续转换损耗或未连边连续 `MATCH`/`REST` 溢出）按流来源共享持久终端 `OUT(NONE)` 信道。同一时间拍内到达同一持久耗散汇的多次分块通过 `mergeLoci` 合并，并于 Stage 2 末**每信道每拍至多触发一次 `stepChannel`**，不遗留未刷出积压，且适配器无权拒绝或拖延交付。")
  | "OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant" => some (
      "多测度单位缩放齐次性与尺度不变微尘终止",
      "核心全部数值算子对任意正单位缩放 $m \\mapsto \\lambda m$（$\\lambda > 0$）均满足正一次齐次性：`sliceQty`、`channelStep`、`allocateEdges` 与 `allocateFlow` 均随 $\\lambda$ 线性缩放。同时，微尘终止阈值采用纯无量纲相对比率（`quantumEpsilon` $\\varepsilon \\ge 0$）：\n\n- **零延迟压缩环**：当 $\\text{amount} < \\varepsilon \\cdot \\text{refScale}$ 时刷出微尘；\n- **次阈值 LIF 衰减尾迹**（仅当无可达上游活跃源时）：当 $\\text{rem} < \\varepsilon \\cdot \\Theta_v$ 时刷出尾迹。\n\n因不等式两侧同乘 $\\lambda$，微尘终止判定在不同物理量级（如焦耳与微焦耳）间严格保持尺度不变。")

  -- Part III, World & Adapter Model
  | "OGMR.Adapter" => some (
      "概念世界—适配器边界与图正交性",
      "概念适配器将纯粹的 OGMR 核心耦合至任意目标世界 $W$ 与上下文空间 `Locus`（$x$）。核心绝不向适配器暴露图拓扑、模式实例 ID 或节点 ID；一切世界行为仅由 `(direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)` 决定。\n\n- **不可逆转移**：永久性世界效应（如能量消耗、伤害、冲量）在 `stepChannel` 中按吸收测度成比例生效；\n- **成对可逆调制**：持续性状态效应（如护盾、增益、力场）在 `openChannel` / `stepChannel` 中施加，并在必然送达的 `closeChannel` 回调中干净撤销（无论原因为 `DEPLETED`、`BY_WORLD` 还是 `CANCELLED`）；\n- **不可拒绝终端耗散**：`conceptId = none`（`OUT(NONE)`）的信道代表返还环境的未处理测度（放热、余波、溢出、退款）；适配器可依 `locus` 观测并具象化其效应，但不可拒绝或截留交付。")
  | "OGMR.SymmetricMergeLoci" => some (
      "凸上下文空间（Locus）与重心合并律",
      "当多条测度流汇聚至同一共享标量池（带阈值 `.lif` 累积器、有限带宽内部管道或活跃连续 `OUT` 信道）时，核心携原始正标量测度权重 $\\{(x_i, w_i)\\}_{i=1}^N$ 调用适配器的 $N$ 元重心算子 `mergeLoci`。\n\n良态适配器应满足两条凸空间公理：\n1. **置换对称性（`SymmetricMergeLoci`）**：合并结果与输入分支的排列顺序无关；\n2. **正一次齐次性（`ScaleInvariantMergeLoci`）**：所有权重同乘任意 $\\lambda > 0$ 时合并后的 `Locus` 保持不变。\n\n当未提供自定义 `mergeLoci` 回调时，核心采用权重最大分支作为规范回退（`maxWeightLocus`，同权按确定顺序打破平局），该回退自身已证明严格满足正缩放不变性。")
  | "OGMR.DimensionallySoundUnbound" => some (
      "未绑定测度概念的量纲一致性契约",
      "未绑定特定测度的概念（`measure = none`）可挂载在携带任意用户自定义测度及单位的图节点上。为在单位缩放（$m \\mapsto \\lambda m$，$\\lambda > 0$）下维持物理一致性，实现未绑定概念的适配器**必须**将其视为**无量纲 / 正一次齐次算子**：\n\n- `openChannel` 返回的有效带宽只能为 $0$、$+\\infty$，或与 `topologyBandwidth` 成线性比例（随 $\\lambda$ 线性缩放）；\n- `stepChannel` 返回的消耗只能为 $0$，或与 `budget` 成比例（随 $\\lambda$ 线性缩放）；\n- `matchList` 增益及位置/关闭决策在 $\\lambda$ 缩放下保持不变。")
  | "OGMR.Continuity.theorem_coupled_continuous_system_invariance" => some (
      "耦合连续世界半群不变性",
      "当任意连续目标世界 $W$ 按二元半群流 $\\text{step}_W(\\Delta\\tau_1 + \\Delta\\tau_2, c_1 + c_2, w) = \\text{step}_W(\\Delta\\tau_2, c_2, \\text{step}_W(\\Delta\\tau_1, c_1, w))$ 演化，并与带有稳态消耗比例 $c_{\\text{ratio}} \\in [0, 1]$ 及任意归一化命中增益的开放密封缓冲信道耦合时，任意步长切分 $\\Delta\\tau = \\Delta\\tau_1 + \\Delta\\tau_2$ 均满足：\n\n1. 最终世界状态完全一致（$w_2 = w_T$），最终信道缓冲完全一致（$q_2 = q_T$）；\n2. 累计 `FLOW`、已消耗量、逐目标 `MATCH` 向量与 `REST` 完全一致；\n3. 每个子步均严格遵守带宽上限（$\\le b \\cdot \\Delta\\tau_i$）与开放系统精确守恒。")
  | "OGMR.MetaTheorems.contract_joint_satisfiability_witnesses" => some (
      "核心与世界契约联合可满足性见证",
      "通过构造性实例证明全部静态词典与图规则（`validateLexicon`、`validateGraph`、`CoreGraphValid`、`CoreGraphWellTyped`）、动态运行不变式（`RunInv`、`ChannelIdInv`）以及概念世界—适配器契约（`SymmetricMergeLoci`、`ScaleInvariantMergeLoci`、`DimensionallySoundUnbound`）可同时满足，从根本上排除条件空真或相互矛盾的规范条款。")

  -- Part IV, Scenarios
  | "OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact" => some (
      "场景 1：多测度转换菱形与限流连续传感",
      "**拓扑与机制**：三测度魔法词典（`mana`、`fire`、`ice`）经由全源最优转换路径 `fire → mana → ice` 驱动世界传感节点，其 `FLOW`、`MATCH`、`REST` 分别连接电击、炽热与冰霜新星动作。\n\n**已验证性质**：\n- $B = +\\infty$ 离散执行与大有限带宽 $B = 10^6$ 的世界结果**完全一致**（`shock = 56`、`heat = 14`、`nova = 3`、`unhandled = (21/2 mana, 3 fire, 1 ice)`，`held = 0`）；\n- 连续流（$B_{\\text{in}} = 10$）跨拍保持单一持久信道，无反复开关抖动；\n- 限流连续流（$B_{\\text{sensor}} = 4 < I = 10$）在 $1\\times 1.0$、$2\\times 0.5$、$4\\times 0.25$ 及穿插 $\\Delta\\tau = 0$ 调度下产出完全恒等的世界状态与 `held = 6`。")
  | "OGMR.Examples.Ex2.ex2b_piercing_verified" => some (
      "场景 2：弹道载体、多目标穿透、自环与引爆",
      "**拓扑与机制**：火球弹道载体通过有限带宽推进信道（`propel`）建模，其 `FLOW` 出口维持持续治疗光环，`MATCH` 出口将撞击能量传递至穿透目标，`REST` 出口触发余量自爆或自环续飞。\n\n**已验证性质**：\n- **裸弹道火球**：推进消耗 `9`、持久 `OUT(NONE)` 尾迹火花 `4`、撞墙释放 `87`（$9 + 4 + 87 = 100$，正常 `FINISHED`）；\n- **多目标穿透（显式链与单节点自环）**：维持 `heal = 8`、`propel = 12`，对目标 1 与目标 2 分别造成 `36` 与 `44` 伤害（$8 + 12 + 36 + 44 = 100$）；\n- **最大射程与部分阈值引爆**：飞行期间严格密封余量缓冲，关闭时完整释放剩余能量。")
  | "OGMR.Examples.Ex3.ex3_all_three_scenarios_verified" => some (
      "场景 3：零带宽休眠托管（$B_{\\text{eff}} = 0$）与无载荷唤醒",
      "**拓扑与机制**：两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\\Theta = 100$），随后进入有效带宽 $B_{\\text{eff}} = 0$ 的休眠托管动作节点。因 $B_{\\text{eff}} = 0$，等待期间执行**零次** `stepChannel` 轮询，仅通过无载荷 `ogmrChannelWake` 信号唤醒。\n\n**已验证性质**：\n- 两路出资经单次 `mergeLoci` 合并位置权重（`mergeCalls = 1`、休眠期 `escrowStepCalls = 0`）；\n- **成交结算**：唤醒并匹配后将全部 `100` 支付给收款方 C（`FINISHED`）；\n- **取消退还**：唤醒并关闭后按 `(60, 40)` 原路退还出资方 A 与 B；\n- **筹款不足失败**：入口关闭后未达阈值的死态余额 `60` 自动刷回出资方 A。")
  | "OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified" => some (
      "场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）",
      "**拓扑与机制**：极简二节点图（`N_Charge` 具 $\\Theta = 30, \\gamma = 0.1$，经有限带宽内部管道 $B = 10$ 连至 `N_Laser`）演示自动边界推导、传递式 `topologyBandwidth`、跨空管续流与步内跨阈。\n\n**已验证性质**：\n- 核心为入口 `IN` 与 `N_Laser` 均推导出 `topologyBandwidth = 10`，而适配器自主裁定 $B_{\\text{in}} = 15$；\n- 第 4 拍施法者被沉默关闭 `IN` 后，Run 仍保持 `ACTIVE` 直至内部管道排空全部 `30` 单位能量（`laserOpens = 1`，跨拍空管续注零抖动）；\n- `EXACT_SUBSTEP` 模式下，步内跨阈时刻 $\\tau_0 \\in (0, 1)$ 将精确余时 `remDt = 1 - τ₀` 向下游传播（$0 < \\text{emitted} < 10$），与 `FIXED` 模式（`emitted = 10`）形成精确对比并保持严格账本守恒。")
  | "OGMR.Examples.Ex5.ex5_echo_feedback_verified" => some (
      "场景 5：压缩反馈回声环与死态刷出",
      "**拓扑与机制**：压缩反馈环将动作节点的 `REST` 出口经有限带宽内部管道回馈至带阈值累积器（$\\Theta = 5$），由初始 `100` 魔力脉冲激发逐级衰减的回声序列。\n\n**已验证性质**：\n- 确定性输出脉冲序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；\n- 当末次脉冲后剩余的次阈值存量（`5` 单位）既无法再触发又无活跃上游源时，Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）并干净终止（`FINISHED`）。")
  | "OGMR.Examples.Ex6.ex6_reversible_modulation_verified" => some (
      "场景 6：可逆维持护盾、破碎反噬与取消回滚",
      "**拓扑与机制**：可逆魔法护盾（`shield`）从 `50` 魔力缓冲中以 `10/s` 速率持续支付维持费，其 `REST` 出口连接反噬冲击节点。\n\n**已验证性质**：\n- **自然耗尽**：支付全部 `50` 维持费，以 `DEPLETED` 关闭并撤销护盾状态，触发 `0` 反噬伤害；\n- **经 `ogmrChannelWake` 外部击碎**：在 $t = 2$ 唤醒关闭（无论 $\\Delta\\tau = 0$ 还是 $\\Delta\\tau = 1$）均支付 `20` 维持费，以 `BY_WORLD` 关闭撤销护盾，并将密封余量 `30` 导向 `bossRecoilDmg = 30`；\n- **显式 `ogmrRunCancel`**：立即以 `CANCELLED` 关闭撤销护盾，且不触发任何反噬（零 `stepChannel`、零级联）。")
  | "OGMR.Examples.Ex7.ex7_coincidence_summon_verified" => some (
      "场景 7：双源符合门、防刷漏出与时间窗激活",
      "**拓扑与机制**：两条独立测度来源（`spirit` 与 `lifespan`）转换汇聚至共享漏积分符合门（$\\Theta = 90, \\gamma = 0.5$）并驱动召唤节点。\n\n**已验证性质**：\n- **单源防刷**：仅反复灌注 `spirit` 时，其稳态极限 $I / \\gamma$ 严格低于 $\\Theta$，永不误触发（`summonCount = 0`）；\n- **双源符合时间窗**：两路在时间窗内错峰到达（$\\Delta t = 0.5\\text{ s}$）可跨阈触发召唤（`energy = 90`，合并溯源 `[\"spirit\", \"lifespan\"]`），而间隔过宽（$\\Delta t = 5\\text{ s}$）则衰减至阈值以下（`summonCount = 0`）。")

  -- C11 API §2 Object Model
  | "OGMR.ChannelHandle" => some (
      "一等内存池归属 `OgmrChannel` 句柄",
      "`OgmrChannel` 为由所属 `OgmrRun` 内存池持有的一等不透明指针句柄（`NULL` 表示空句柄，无独立引用计数）。句柄在整个所属 `OgmrRun` 存活期间（直至调用 `ogmrRunRelease`）始终保持内存有效；`ogmrChannelGetRun` 以 $O(1)$ 解析其所属 `OgmrRun`（`NULL → NULL`），且不同并发 Run 分配的信道句柄永不冲突。")
  | "OGMR.ApiContract.MultiRunContext" => some (
      "多 Run 上下文与并发隔离",
      "单个 `OgmrContext` 可同时承载任意多个共享同一可变宿主世界 $W$ 的并发 `OgmrRun` 实例。每个 Run 拥有独立执行状态、单调无碰撞的专属 `OgmrChannel` 内存池及各自的 `RunInv`。针对某一 Run 的步进或唤醒操作绝不会读写或干扰任何其他并发 Run 的内部状态。")
  | "OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks" => some (
      "零回调 Run 创建与销毁",
      "`ogmrRunCreate` 与 `ogmrRunRelease` **绝不**调用任何适配器回调（包括 `openChannel`、`stepChannel`、`closeChannel`、`mergeLoci` 或 `onDiagnostic`），亦不解引用 `adapter.userdata`。自动 `IN` 信道于首次 `ogmrRunStep` 调用时按规范拓扑序开启；若需在销毁前向开放信道派发 `CANCELLED` 关闭通知，调用方应在 `ogmrRunRelease` 前显式调用 `ogmrRunCancel`。该契约彻底消除构造/析构顺序相关的重入与悬垂指针风险。")
  | "OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv" => some (
      "步进与唤醒的跨 Run 严格状态隔离",
      "在多 Run 上下文中对任一活跃 Run 执行 `ogmrRunStep` 或 `ogmrChannelWake` 时，上下文级不变式（`ContextInv`）与每个 Run 自身的 `RunInv` 均严格保持，且所有其他并发 Run（`otherId ≠ targetRunId`）的状态完全不受影响。")

  -- C11 API §3 Callback Firewall
  | "OGMR.ApiContract.api_channelWake_reentrant_sameRun_rejected" => some (
      "按 `OgmrRun` 作用域的非重入防护",
      "非重入限制按单个 `OgmrRun` 实例强制执行：在某 Run 正在执行适配器回调期间，若回调内部针对**同一个** `OgmrRun` 调用 `ogmrRunStep`、`ogmrRunCancel` 或 `ogmrChannelWake`，核心无条件返回 `OGMR_STATUS_REENTRANT_CALL` 且不修改任何状态；针对**其他不同** `OgmrRun` 的调用完全独立。")
  | "OGMR.engine_status_checks_exact" => some (
      "运行时参数校验与终态拒绝契约",
      "全部运行时入口在修改状态或触发任何适配器回调前执行严格状态码判别：\n\n- 传入非法步长（$\\Delta\\tau < 0$，或 C11 中的 `NaN` / $\\pm\\infty$）或空/非法句柄，返回 `OGMR_STATUS_INVALID_ARGUMENT`；\n- 对已进入 `FINISHED` 或 `CANCELLED` 的终态 Run 调用 `ogmrRunStep`、`ogmrRunCancel` 或 `ogmrChannelWake`，无副作用地返回 `OGMR_STATUS_INVALID_STATE`；\n- 在 `ACTIVE` Run 上调用 `ogmrChannelWake`，当且仅当目标句柄对应尚未关闭的 `IN` 或 `OUT(concept)` 信道时成功，否则返回 `OGMR_STATUS_INVALID_STATE`。")
  | "OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState" => some (
      "已关闭信道与终端耗散汇的内存池安全拒绝",
      "由于每个 `OgmrChannel` 均分配在其所属 `OgmrRun` 的内存池中，已关闭信道与终端 `OUT(NONE)` 耗散汇的句柄在 `ogmrRunRelease` 之前始终保持内存可读。对其调用 `ogmrChannelWake` 安全返回 `OGMR_STATUS_INVALID_STATE`，绝不产生释放后使用（UAF）未定义行为。")
  | "OGMR.engine_unhandled_unrefusable_firewall" => some (
      "不可拒绝终端耗散汇回调防火墙",
      "终端 `OUT(NONE)` 信道（`conceptId == OGMR_CONCEPT_ID_NONE`）构成**不可拒绝的耗散防火墙**：核心完全忽略适配器在 `openChannel` 或 `stepChannel` 中返回的任意原始数值，将全部耗散测度计入 `unhandled`；在 C11 API 层面，针对终端 `OUT(NONE)` 信道调用 `ogmrOpenContextSetLocus`、`ogmrOpenContextClose`、`ogmrStepContextSetLocus`、`ogmrStepContextAddMatch`、`ogmrStepContextClose` 或 `ogmrChannelWake` 均严格返回 `OGMR_STATUS_INVALID_STATE`。")
  | _ => none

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
  | "openSetLocus" => some ("允许", "允许", "INVALID_STATE", "INVALID_STATE")
  | "openClose"    => some ("允许（以 BY_WORLD 关闭）", "允许（跳过 step 直交 REST）", "INVALID_STATE", "INVALID_STATE")
  | "stepSetLocus" => some ("允许", "允许", "INVALID_STATE", "INVALID_STATE")
  | "stepAddMatch" => some ("INVALID_STATE", "允许（有限增益 ≥ 0）", "INVALID_STATE", "INVALID_STATE")
  | "stepClose"    => some ("允许（以 BY_WORLD 关闭）", "允许（解封 q_after）", "INVALID_STATE", "INVALID_STATE")
  | "locusWrite"   => some ("不适用（仅 mergeLoci）", "不适用（仅 mergeLoci）", "不适用（仅 mergeLoci）", "INVALID_STATE")
  | _ => none

def firewallRowZh : String → Option (String × String × String)
  | "bwClamped"   => some ("openChannel 返回值（`B_eff`）", "`NaN` 或 `< 0.0`", "钳制为 `0.0`（自动 `IN` 立即以 `BY_WORLD` 关闭）")
  | "supClamped"  => some ("IN stepChannel 返回值（`supplied`）", "`NaN`、`+-INFINITY`、`< 0.0` 或 `> budget`", "非有限或 `< 0.0` 钳为 `0.0`；`> budget` 钳为 `budget`")
  | "consClamped" => some ("OUT(concept) stepChannel 返回值", "`NaN`、`+-INFINITY`、`< 0.0` 或 `> budget`", "非有限或 `< 0.0` 钳为 `0.0`；`> budget` 钳为 `budget`")
  | "matchClamp"  => some ("单步累计 `AddMatch` 增益", "同拍增益之和 `> 1.0`", "按比例归一化使总和等于 `1.0`，保持两两比值不变")
  | "actLimit"    => some ("同步级联 / 波推进上限", "激活次数达到 `maxActivationsPerStep`", "剩余就绪令牌与 LIF 节点完好保留至下一拍 `ogmrRunStep`")
  | _ => none

/-! ## 3. Chinese Translations for All 7 Enums & Enumerators -/

def enumDocZh : String → Option String
  | "OgmrStatus"           => some "覆盖构建、符号查询、作用域回调及运行时的统一 C11 状态码。"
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
  | "OGMR_STATUS_NOT_FOUND"         => some "未知非零测度/概念/节点/实例 ID，或词典中不存在指定符号名称。"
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
  | "OGMR_STEP_MODE_EXACT_SUBSTEP" => some "步内 LIF 跨阈按精确时刻 tau0 切分并向下游传递 remDt = dTau - tau0。"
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

/-! ## 5. Chinese Translations for All 6 Function Groups & All 38 Exported Functions -/

def funcGroupLabelZh : CFuncGroup → String
  | .context          => "上下文管理（Context）"
  | .lexicon          => "词典构建与符号查询（Lexicon）"
  | .pattern          => "模式构建与直接编译（Pattern）"
  | .compositionGraph => "模块化组合与图生命周期（Composition & Graph）"
  | .scopedCallbacks  => "回调作用域上下文操作（Scoped Callbacks）"
  | .runtimeChannel   => "运行时步进与一等信道控制（Runtime & Channel）"

/-- Returns `(docZh, preconditionsZh, statusMatrixZh)` for each of the 38 exported C11 functions. -/
def funcSpecZh : String → Option (String × List String × List (String × String))
  -- Context (2)
  | "ogmrContextCreate" => some (
      "创建新的 `OgmrContext`，管理自定义分配器、数值/防 DoS 守卫配置及全局测度/概念 ID 分配。",
      ["`outContext` 必须非 `NULL`（入口处先清零为 `NULL`）。",
       "`desc` 可为 `NULL`（采用默认系统堆、`maxActivationsPerStep = 65536`、`quantumEpsilon = 1e-9`）。",
       "若 `desc->allocator` 非 `NULL`，三个分配器回调必须全部非 `NULL`。",
       "`desc->quantumEpsilon` 须为有限非负数（`0.0` 选用默认值 `1e-9`）。"],
      [("OGMR_STATUS_OK", "上下文创建成功并写入 `*outContext`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`outContext == NULL`、分配器回调不完整，或 `quantumEpsilon` 为负/NaN/无穷大。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "分配器分配失败。")])
  | "ogmrContextRelease" => some (
      "释放 `OgmrContext` 句柄。传入 `NULL` 为安全空操作；派生对象内部自行保活所需状态。",
      ["`context` 可为 `NULL`。"],
      [])

  -- Lexicon (10)
  | "ogmrLexiconBuilderCreate" => some (
      "创建关联至 `context` 的可变 `OgmrLexiconBuilder`。",
      ["`context` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "词典构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrLexiconBuilderImport" => some (
      "将 `sourceLexicon` 的全部测度、概念与转换边原子导入 `builder`，严格保留上下文唯一 ID。相同 ID 的菱形重复导入为幂等合并；同一命名空间内不同 ID 发生同名冲突时原子失败且不修改 `builder`。",
      ["`builder` 与 `sourceLexicon` 必须非 `NULL` 且同属一个 `OgmrContext`。"],
      [("OGMR_STATUS_OK", "符号与转换边合并完成。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、`sourceLexicon == NULL` 或跨上下文不匹配。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "测度或概念命名空间内存在不同 ID 同名冲突（`builder` 保持未修改）。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败（`builder` 保持未修改）。")])
  | "ogmrLexiconBuilderAddMeasure" => some (
      "在测度命名空间中注册非空唯一 UTF-8 测度名，并分配上下文唯一的 `OgmrMeasureId`。",
      ["`builder` 与 `outMeasureId` 必须非 `NULL`（入口处 `*outMeasureId` 清零为 `0`）。",
       "`name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。"],
      [("OGMR_STATUS_OK", "测度注册成功并写入 `*outMeasureId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空句柄/输出指针，或 `name` 为空/非法。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`builder` 中已存在精确同名的测度。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrLexiconBuilderAddConversion" => some (
      "添加有向转换边 `(fromMeasureId -> toMeasureId)`，指定转换率 `rate` 与损耗比例 `loss`。允许同对测度间存在多条平行边，编译期自动择优。",
      ["`builder != NULL`、`fromMeasureId != 0`、`toMeasureId != 0`。",
       "`rate` 有限且 `> 0.0`；`loss` 有限且 `0.0 <= loss < 1.0`。"],
      [("OGMR_STATUS_OK", "转换边添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL`、哨兵 `0` ID，或 `rate` / `loss` 超出合法值域。"),
       ("OGMR_STATUS_NOT_FOUND", "`fromMeasureId` 或 `toMeasureId` 未注册于 `builder`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrLexiconBuilderAddConcept" => some (
      "在概念命名空间中注册非空唯一 UTF-8 概念名、可选绑定测度（`0` = 未绑定无量纲算子）及已校验的参数区间数组（支持 `-INFINITY`/`+INFINITY` 无界端点）。",
      ["`builder`、`desc` 与 `outConceptId` 必须非 `NULL`（入口处 `*outConceptId` 清零为 `0`）。",
       "`desc->name` 必须非空；`desc->paramRangeCount == 0 || desc->paramRanges != NULL`。",
       "每个 `OgmrRange` 须满足 `!isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max`。"],
      [("OGMR_STATUS_OK", "概念注册成功并写入 `*outConceptId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、空名称、非零计数配空 `paramRanges`，或非法 `OgmrRange`。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `desc->measureId` 未注册于 `builder`。"),
       ("OGMR_STATUS_ALREADY_EXISTS", "`builder` 中已存在精确同名的概念。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrLexiconBuilderBuild" => some (
      "执行全局 Bellman-Ford 无套利校验（任意环满足 `prod(rate / (1 - loss)) <= 1`）并预计算规范四元全源最优转换路由，生成不可变 `OgmrLexicon`。构建器保持完整可继续编辑。",
      ["`builder` 与 `outLexicon` 必须非 `NULL`（入口处 `*outLexicon` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "不可变 `OgmrLexicon` 构建成功并写入 `*outLexicon`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outLexicon == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "转换图中存在套利环（`prod(rate / (1 - loss)) > 1`）。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrLexiconBuilderRelease" => some (
      "释放可变 `OgmrLexiconBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])
  | "ogmrLexiconFindMeasure" => some (
      "在已编译 `lexicon` 中按精确 UTF-8 名称解析已注册测度的上下文唯一 `OgmrMeasureId`。",
      ["`lexicon` 与 `outMeasureId` 必须非 `NULL`（入口处 `*outMeasureId` 清零为 `0`）。",
       "`name` 必须非空。"],
      [("OGMR_STATUS_OK", "找到对应测度并将 ID 写入 `*outMeasureId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空句柄/输出指针，或 `name` 为空/非法。"),
       ("OGMR_STATUS_NOT_FOUND", "`lexicon` 中不存在该精确 UTF-8 名称的测度。")])
  | "ogmrLexiconFindConcept" => some (
      "在已编译 `lexicon` 中按精确 UTF-8 名称解析已注册概念的上下文唯一 `OgmrConceptId`。",
      ["`lexicon` 与 `outConceptId` 必须非 `NULL`（入口处 `*outConceptId` 清零为 `0`）。",
       "`name` 必须非空。"],
      [("OGMR_STATUS_OK", "找到对应概念并将 ID 写入 `*outConceptId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空句柄/输出指针，或 `name` 为空/非法。"),
       ("OGMR_STATUS_NOT_FOUND", "`lexicon` 中不存在该精确 UTF-8 名称的概念。")])
  | "ogmrLexiconRelease" => some (
      "释放不可变 `OgmrLexicon`（`NULL` 安全空操作；由依赖的模式、图与构建器内部保活）。",
      ["`lexicon` 可为 `NULL`。"],
      [])

  -- Pattern (7)
  | "ogmrPatternBuilderCreate" => some (
      "创建绑定至已编译 `lexicon` 的纯 `G = (V, E)` 模式构建器 `OgmrPatternBuilder`。",
      ["`lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "模式构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrPatternBuilderAddNode" => some (
      "向 `builder` 添加表面节点，立即校验绑定概念测度一致性与严格参数个数，并写入 1-based 局部 `OgmrNodeId`。",
      ["`builder`、`desc` 与 `outNodeId` 必须非 `NULL`（入口处 `*outNodeId` 清零为 `0`）。",
       "`threshold` 与 `leak` 必须为有限非负数。",
       "若 `conceptId == 0`：`measureId != 0` 且 `paramCount == 0`；若 `conceptId != 0`：`paramCount == concept.paramRangeCount`、全部 `params[i]` 有限，且 `measureId` 要么继承（`0`，限已绑定概念）要么等于 `concept.measureId`。"],
      [("OGMR_STATUS_OK", "节点添加成功并将 1-based ID 写入 `*outNodeId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、内部/未绑定节点缺测度、绑定测度冲突、参数个数不符，或非法浮点数。"),
       ("OGMR_STATUS_NOT_FOUND", "非零 `measureId` 或 `conceptId` 不存在于构建器所属 `OgmrLexicon`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrPatternBuilderAddChannel" => some (
      "添加有向内部测度队列 `(fromNodeId -> toNodeId)`，带宽严格为正 `B ∈ (0, +INFINITY]`，权重满足有限次马尔可夫约束 `[0, 1]`。",
      ["`builder` 与 `desc` 必须非 `NULL`；`fromNodeId != 0` 且 `toNodeId != 0`。",
       "`exitKind == OGMR_EXIT_KIND_NONE` 当且仅当源节点 `conceptId == 0`，否则为 `FLOW`、`MATCH` 或 `REST`。",
       "`weight` 有限且位于 `[0.0, 1.0]`；`bandwidth > 0.0`（有限或 `+INFINITY`，不可为 `NaN`）。"],
      [("OGMR_STATUS_OK", "内部信道添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、哨兵 `0` 节点 ID、`exitKind` 不匹配、非法权重，或 `bandwidth <= 0` / `NaN`。"),
       ("OGMR_STATUS_NOT_FOUND", "`fromNodeId` 或 `toNodeId` 在 `builder` 中不存在。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrPatternBuilderBuild" => some (
      "校验并编译可复用不可变 `OgmrPattern`（允许 0 个自动 `IN` 入口以便作为子模块组合）。构建器保持完整。",
      ["`builder` 与 `outPattern` 必须非 `NULL`（入口处 `*outPattern` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "不可变 `OgmrPattern` 编译成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outPattern == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "空模式、出边权重和 `> 1.0`、测度转换不可达，或存在非压缩无穷带宽环。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrPatternBuilderBuildGraph" => some (
      "将独立模式直接编译为可执行 Core IR `OgmrGraph`：推导规范自动 `IN` 入口（要求 `>= 1`）与自动 `OUT` 节点，校验权重和、APSP 可达性与零延迟压缩环，并推导传递式 `topologyBandwidth`。",
      ["`builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "可执行 `OgmrGraph` 编译成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outGraph == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "缺少自动 `IN` 入口、出边权重和 `> 1.0`、转换不可达，或存在非压缩无穷带宽环。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrPatternBuilderRelease" => some (
      "释放 `OgmrPatternBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])
  | "ogmrPatternRelease" => some (
      "释放已编译 `OgmrPattern`（`NULL` 安全空操作；由依赖的组合内部保活）。",
      ["`pattern` 可为 `NULL`。"],
      [])

  -- Composition & Graph (6)
  | "ogmrCompositionBuilderCreate" => some (
      "创建面向统一已编译 `lexicon` 的模块化组合构建器 `OgmrCompositionBuilder`。",
      ["`lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "组合构建器创建成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`lexicon == NULL` 或 `outBuilder == NULL`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrCompositionBuilderAddInstance" => some (
      "在 `builder` 中实例化 `pattern` 并写入其 1-based 局部 `OgmrInstanceId`。`pattern` 所引用的全部测度与概念 ID 必须同属同一 `OgmrContext` 且均已存在于 `builder` 的目标词典中。",
      ["`builder`、`pattern` 与 `outInstanceId` 必须非 `NULL`（入口处 `*outInstanceId` 清零为 `0`）。"],
      [("OGMR_STATUS_OK", "模式实例化成功并写入 `*outInstanceId`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针或跨上下文 `pattern`。"),
       ("OGMR_STATUS_NOT_FOUND", "`pattern` 引用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrCompositionBuilderAddWire" => some (
      "添加跨实例内部直连边 `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)`，带宽严格为正 `B > 0`。",
      ["`builder` 与 `desc` 必须非 `NULL`；四个实例/节点 ID 均须非零。",
       "`exitKind`、`weight ∈ [0, 1]` 与 `bandwidth > 0` 遵循与 `ogmrPatternBuilderAddChannel` 相同的校验规则。"],
      [("OGMR_STATUS_OK", "跨实例连线添加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空指针、哨兵 `0` ID、`exitKind` 不匹配、非法权重，或 `bandwidth <= 0` / `NaN`。"),
       ("OGMR_STATUS_NOT_FOUND", "未知实例 ID 或目标模式中不存在对应节点 ID。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrCompositionBuilderBuildGraph" => some (
      "将全部实例与连线无损展平（零来源 ID 泄露）为纯 Core IR `OgmrGraph`，在目标词典下统一校验合并权重和、全局 APSP 可达性、自动 `IN` 入口（`>= 1`）与零延迟压缩环。构建器保持完整。",
      ["`builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。"],
      [("OGMR_STATUS_OK", "可执行 `OgmrGraph` 编译成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`builder == NULL` 或 `outGraph == NULL`。"),
       ("OGMR_STATUS_VALIDATION_FAILED", "无实例、缺少自动 `IN` 入口、合并权重和 `> 1.0`、跨实例转换不可达，或存在非压缩无穷带宽环。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrCompositionBuilderRelease" => some (
      "释放 `OgmrCompositionBuilder`（`NULL` 安全空操作）。",
      ["`builder` 可为 `NULL`。"],
      [])
  | "ogmrGraphRelease" => some (
      "释放已编译 `OgmrGraph`（`NULL` 安全空操作；由活跃 Run 内部保活）。",
      ["`graph` 可为 `NULL`。"],
      [])

  -- Scoped Callbacks (6)
  | "ogmrOpenContextSetLocus" => some (
      "在 `openChannel` 回调期间更新信道初始位置（核心立即拷贝字节；多次写入以最后一次为准）。",
      ["`context` 必须为当前活跃 `IN` 或 `OUT(concept)` `openChannel` 调用的有效令牌。",
       "`locus.size == 0 || locus.data != NULL`。"],
      [("OGMR_STATUS_OK", "初始位置更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `locus.size > 0 && locus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `openChannel` 作用域外调用，或在终端 `OUT(NONE)` 耗散汇上调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝位置缓冲区失败。")])
  | "ogmrOpenContextClose" => some (
      "在 `openChannel` 期间立即关闭 `IN` 或 `OUT(concept)` 信道：忽略返回带宽，跳过 `stepChannel`（零 `FLOW`、零吸收），将到达的 `Q` 直接转交 `REST`，并派发 `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`。",
      ["`context` 必须为当前活跃 `IN` 或 `OUT(concept)` `openChannel` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "已排期立即关闭。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `openChannel` 作用域外调用，或在不可拒绝的终端 `OUT(NONE)` 耗散汇上调用。")])
  | "ogmrStepContextSetLocus" => some (
      "在 `stepChannel` 回调期间更新信道实时位置 `x(tau)`（核心立即拷贝字节；多次写入以最后一次为准）。",
      ["`context` 必须为当前活跃 `IN` 或 `OUT(concept)` `stepChannel` 调用的有效令牌。",
       "`locus.size == 0 || locus.data != NULL`。"],
      [("OGMR_STATUS_OK", "实时位置更新成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL` 或 `locus.size > 0 && locus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `stepChannel` 作用域外调用，或在终端 `OUT(NONE)` 耗散汇上调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝位置缓冲区失败。")])
  | "ogmrStepContextAddMatch" => some (
      "在 `OUT(concept)` 的 `stepChannel` 中追加无量纲接触/命中耦合增益（`gain >= 0`，每拍可调用 `0..N` 次且保序）。信道开放时仅作用于 `r_slice`，关闭时作用于 `r_slice + q_after`。若单步累计增益和超过 `1.0`，核心按比例归一化并触发 `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`。",
      ["`context` 必须为当前活跃 `OUT(concept)` `stepChannel` 调用的有效令牌。",
       "`hitLocus.size == 0 || hitLocus.data != NULL`；`gain` 有限且 `>= 0.0`。"],
      [("OGMR_STATUS_OK", "命中条目追加成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`、非法 `hitLocus`，或 `gain` 为 `NaN`、`+-INFINITY` 或 `< 0.0`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `stepChannel` 作用域外调用，或在 `IN` / 终端 `OUT(NONE)` 信道上调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "追加命中条目失败。")])
  | "ogmrStepContextClose" => some (
      "请求于当前 `stepChannel` 结束时关闭信道，对 `OUT(concept)` 解封缓冲池 `P = r_slice + q_after` 并派发 `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`。",
      ["`context` 必须为当前活跃 `IN` 或 `OUT(concept)` `stepChannel` 调用的有效令牌。"],
      [("OGMR_STATUS_OK", "已排期于本步结束时关闭。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`context == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `stepChannel` 作用域外调用，或在不可拒绝的终端 `OUT(NONE)` 耗散汇上调用。")])
  | "ogmrLocusSinkWrite" => some (
      "在 `mergeLoci` 回调中写入合并后的重心位置（核心立即拷贝字节；以最后一次写入为准）。若 `mergeLoci` 返回 `OGMR_FALSE` 则忽略；若返回 `OGMR_TRUE` 但未写入则回退至最大权重分支。",
      ["`sink` 必须为当前活跃 `mergeLoci` 调用的有效令牌。",
       "`locus.size == 0 || locus.data != NULL`。"],
      [("OGMR_STATUS_OK", "合并位置写入成功。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`sink == NULL` 或 `locus.size > 0 && locus.data == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "在 `mergeLoci` 作用域外调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "拷贝位置缓冲区失败。")])

  -- Runtime & Channel (7)
  | "ogmrRunCreate" => some (
      "按值拷贝 `*adapter` 与 `*desc` 并创建 `ACTIVE` 态 `OgmrRun`。创建期间**绝不**调用任何适配器回调；全部自动 `IN` 信道于首次 `ogmrRunStep` 调用时按规范拓扑序开启。",
      ["`graph`、`adapter` 与 `outRun` 必须非 `NULL`（入口处 `*outRun` 清零为 `NULL`）。",
       "`adapter->openChannel`、`adapter->stepChannel` 与 `adapter->closeChannel` 必须非 `NULL`（`mergeLoci` 与 `onDiagnostic` 可选）。",
       "`desc` 可为 `NULL`（默认空 `initialLocus`、`sourceTag = 0`、`OGMR_STEP_MODE_FIXED`）；若非 `NULL`，其字段须合法。"],
      [("OGMR_STATUS_OK", "活跃 Run 创建成功并写入 `*outRun`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "空必填指针、缺少必填回调、非法 `initialLocus` 或未知 `stepMode`。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "内存分配失败。")])
  | "ogmrRunStep" => some (
      "以有限时间增量 `dTau >= 0.0`（`0.0` 执行纯事件与唤醒排空）将活跃 Run 推进确定性 Stage 0..3 流水线。",
      ["`run != NULL`、`run` 处于 `OGMR_RUN_STATE_ACTIVE` 且 `dTau` 有限非负。",
       "严禁在 `run` 正在执行的适配器回调内部重入调用。"],
      [("OGMR_STATUS_OK", "本步执行完成（Run 可能保持 `ACTIVE` 或转入 `FINISHED`）。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`run == NULL`，或 `dTau` 为 `NaN`、负数或无穷大。"),
       ("OGMR_STATUS_INVALID_STATE", "`run` 已进入 `FINISHED` 或 `CANCELLED` 终态。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在 `run` 当前回调栈内发生重入调用。"),
       ("OGMR_STATUS_OUT_OF_MEMORY", "步进过程中内存分配失败。")])
  | "ogmrRunCancel" => some (
      "显式取消活跃 Run：直接向所有尚未关闭的 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道派发 `closeChannel(OGMR_CLOSE_REASON_CANCELLED)`（零 `stepChannel`、零级联）并转入 `OGMR_RUN_STATE_CANCELLED`。",
      ["`run != NULL` 且 `run` 处于 `OGMR_RUN_STATE_ACTIVE`。",
       "严禁在 `run` 正在执行的适配器回调内部重入调用。"],
      [("OGMR_STATUS_OK", "全部开放信道已以 `CANCELLED` 关闭，Run 转入 `CANCELLED`。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`run == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "`run` 已进入 `FINISHED` 或 `CANCELLED` 终态。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在 `run` 当前回调栈内发生重入调用。")])
  | "ogmrRunRelease" => some (
      "销毁 `run` 及其完整 `OgmrChannel` 内存池（`NULL` 安全空操作）。绝不调用任何适配器回调；若开放信道需要关闭通知，须先调用 `ogmrRunCancel`。",
      ["`run` 可为 `NULL`；严禁在 `run` 当前回调栈内销毁其自身。"],
      [])
  | "ogmrRunGetState" => some (
      "查询 Run 状态：对 `NULL` 或已自然排空的 Run 返回 `OGMR_RUN_STATE_FINISHED`（`0`），否则返回 `ACTIVE`（`1`）或 `CANCELLED`（`2`）。",
      ["`run` 可为 `NULL`。"],
      [])
  | "ogmrChannelGetRun" => some (
      "以 $O(1)$ 解析一等 `OgmrChannel` 句柄所属的 `OgmrRun`。当且仅当 `channel == NULL` 时返回 `NULL`。",
      ["`channel` 可为 `NULL`；非空句柄在所属 `OgmrRun` 被 `ogmrRunRelease` 释放前始终有效。"],
      [])
  | "ogmrChannelWake" => some (
      "向 `channel` 所属的 `OgmrRun` 发送无载荷 1-bit Stage-0 唤醒信号。下次对该 Run 调用 `ogmrRunStep` 时，Stage 0 将以 `dTau = 0.0, budget = 0.0` 调用 `stepChannel`，使一切世界/位置/关闭变更均严格发生在回调内。",
      ["`channel != NULL`，其所属 `OgmrRun` 处于 `ACTIVE`，且 `channel` 为尚未关闭的 `IN` 或 `OUT(concept)` 信道。",
       "严禁在所属 `OgmrRun` 当前回调栈内重入调用。"],
      [("OGMR_STATUS_OK", "信道已标记为所属 Run 的 Stage-0 唤醒目标。"),
       ("OGMR_STATUS_INVALID_ARGUMENT", "`channel == NULL`。"),
       ("OGMR_STATUS_INVALID_STATE", "`channel` 已关闭、为终端 `OUT(NONE)` 耗散汇，或其所属 Run 非 `ACTIVE`（`ogmrRunRelease` 前内存池安全）。"),
       ("OGMR_STATUS_REENTRANT_CALL", "在所属 `OgmrRun` 当前回调栈内发生重入调用。")])
  | _ => none

/-! ## 6. Localized Document Chrome & Structural Headings (`SpecDocStrings`) -/

structure SpecDocStrings where
  -- Shared
  tocHeading            : String
  detailsSummaryPrefix  : String
  kindStructure         : String
  kindInductive         : String
  kindTheorem           : String
  kindDef               : String
  verifHeading          : String
  verifColMetric        : String
  verifColValue         : String
  verifSpecDecls        : String
  verifUserThms         : String
  verifAxioms           : String
  verifAxiomsNone       : String
  verifVectors          : String
  verifVectorsVal       : String
  verifAbiCheck         : String
  verifAbiCheckVal      : String
  autoGenFooter         : String
  -- ogmr.md
  ogmrTitle             : String
  ogmrSubtitle          : String
  ogmrIntro             : String
  ogmrArchHeading       : String
  ogmrArchIntro         : String
  ogmrArchMermaid       : String
  ogmrArchNote          : String
  part1Heading          : String
  part1Intro            : String
  sec11Heading          : String
  sec11Intro            : String
  sec12Heading          : String
  sec12Intro            : String
  sec13Heading          : String
  sec13Intro            : String
  part2Heading          : String
  part2Intro            : String
  sec21Heading          : String
  sec21Intro            : String
  sec22Heading          : String
  sec22Intro            : String
  sec23Heading          : String
  sec23Intro            : String
  part3Heading          : String
  part3Intro            : String
  sec31Heading          : String
  sec31Intro            : String
  part4Heading          : String
  part4Intro            : String
  sec41Heading          : String
  sec41Intro            : String
  sec42Heading          : String
  sec42Body             : String
  -- c-api.md
  capiTitle             : String
  capiSubtitle          : String
  capiIntro             : String
  capiVerifFunctions    : String
  capiVerifHandles      : String
  capiVerifEnums        : String
  capiVerifStructs      : String
  capiVerifFormal       : String
  capiSec1Heading       : String
  capiSec1HeaderBody    : String
  capiSec1GeneralHead   : String
  capiSec1AllocHead     : String
  capiSec2Heading       : String
  capiSec2HandlesHead   : String
  capiSec2ValueIdsHead  : String
  capiSec2FormalHead    : String
  capiSec3Heading       : String
  capiSec3Intro         : String
  capiSec3FormalHead    : String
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
  colFunction           : String
  colInCh               : String
  colOutConcept         : String
  colOutNone            : String
  colOutOfScope         : String
  colSource             : String
  colInvalidInput       : String
  colCoreAction         : String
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
  lblLayoutMeta         : String
  colonSep              : String
  fmtSpecDeclSummary    : Nat → Nat → String
  fmtStructSubtitle     : String → Nat → Nat → Nat → String

def zhStrings : SpecDocStrings :=
  { tocHeading           := "目录"
  , detailsSummaryPrefix := "形式化 Lean 4 声明"
  , kindStructure        := "结构"
  , kindInductive        := "归纳类型"
  , kindTheorem          := "定理"
  , kindDef              := "定义"
  , verifHeading         := "形式化验证摘要"
  , verifColMetric       := "验证维度"
  , verifColValue        := "内核反射实测结果"
  , verifSpecDecls       := "规范声明条目（`@[ogmr_spec]`）"
  , verifUserThms        := "已证明用户定理（公开 / 全部）"
  , verifAxioms          := "基础公理集合"
  , verifAxiomsNone      := "仅标准逻辑内核（无额外公理）"
  , verifVectors         := "JSON Schema 与一致性测试向量"
  , verifVectorsVal      := "4 份 Draft 2020-12 Schema，63 组一致性向量（词典 15 + 图 19 + 运行时 29）"
  , verifAbiCheck        := "C11 二进制 ABI 校验"
  , verifAbiCheckVal     := "38 个导出函数签名、7 个 32 位枚举与 16 个 64 位结构体布局经 `_Static_assert` 静态验证"
  , autoGenFooter        := "本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`）直接反射已编译的 Lean 4 内核环境与 `OGMR.AbiSpec` 自动生成。"
  -- ogmr.zh-CN.md
  , ogmrTitle            := "OGMR 核心协议与数学规范（v0.9.0）"
  , ogmrSubtitle         := "> 开放图测度运行时（Open Graph Measure Runtime）——协议代数、边界耦合与概念世界模型权威规范"
  , ogmrIntro            := "OGMR 是一种**开放系统连续与离散混合测度流运行时**，用于将与世界无关的守恒流图代数与任意外部物理、魔法、经济或仿真世界解耦。规范分为四个层次清晰的部分：**第一部分**仅刻画纯核心引擎内部代数与动力学；**第二部分**定义核心与外部世界之间的边界耦合、三出口方程与确定性步进运行时；**第三部分**给出纯概念层的世界—适配器数学模型；**第四部分**提供经机器验证的端到端参考场景及 JSON 交换约定。\n\n具体 C11 函数签名、内存管理、结构体 64 位二进制布局以及 **API 层面适配器回调约束**，请参阅配套规范 [c-api.zh-CN.md](c-api.zh-CN.md)。"
  , ogmrArchHeading      := "架构边界总览"
  , ogmrArchIntro        := "规范严格区分三类关注点：**纯核心内部动力学**（与任何外部世界无关）、**核心 ↔ 世界边界耦合**（单向测度通道、统一三出口方程与全局开放系统守恒账本），以及**纯概念世界—适配器模型**（凸位置空间、量纲一致性与连续世界半群演化）。"
  , ogmrArchMermaid      := "```mermaid\nflowchart LR\n  subgraph Core[\"第一部分：纯核心引擎内部\"]\n    Lex[\"词典代数与全源最优路由\"]\n    IR[\"表面流图 -> Core IR 降阶\"]\n    Dyn[\"Skorokhod 管道与 LIF 动力学\"]\n    Lex --> IR --> Dyn\n  end\n  subgraph Coupling[\"第二部分：核心 <-> 世界边界耦合\"]\n    Bnd[\"自动 IN 推导与拓扑带宽\"]\n    Exit[\"统一三出口方程与对抗防火墙\"]\n    Run[\"开放系统账本与 Stage 0..3 运行时\"]\n    Bnd --> Exit --> Run\n  end\n  subgraph World[\"第三部分：概念世界与适配器模型\"]\n    Adp[\"图正交概念适配器\"]\n    Loc[\"凸 Locus 空间与重心合并\"]\n    Cont[\"连续世界半群耦合\"]\n    Adp --- Loc --- Cont\n  end\n  Core <--> Coupling <--> World\n```"
  , ogmrArchNote         := "> **与 C11 API 规范的分界**：本文档聚焦协议不变量、数学动力学与概念世界模型，不绑定特定宿主编程语言；所有 C11 句柄生命周期、回调栈帧作用域拒绝码、非重入状态码与 IEEE-754 浮点消毒规则均规范于 [c-api.zh-CN.md](c-api.zh-CN.md)。"
  , part1Heading         := "第一部分：纯核心引擎代数与内部动力学"
  , part1Intro           := "本部分完整刻画 OGMR 内核不依赖任何外部世界或适配器语义的纯数学对象：封闭测度词典、纯有向流图到 Core IR 的降阶规则，以及有限带宽管道与漏积分发放（LIF）节点的连续半群动力学。"
  , sec11Heading         := "1.1 词典代数与规范全源转换路由"
  , sec11Intro           := "词典定义了运行时允许出现的所有标量测度、概念签名及其间的有向耗散转换网络，并在构建期静态排除一切套利增殖环。"
  , sec12Heading         := "1.2 纯表面流图、Core IR 降阶与结构不变式"
  , sec12Intro           := "作者层使用极简纯图 $G = (V, E)$ 描述流拓扑；编译器在运行前将其无损降阶为仅含三种正交节点的 Core IR，并通过谱校验消除所有非压缩零延迟环。"
  , sec13Heading         := "1.3 连续内部动力学与因果波推进序"
  , sec13Intro           := "内部有限带宽边与带阈值累积节点共享统一的连续时间数学基础，确保步长细化下的半群一致性与无振荡数值稳定性。"
  , part2Heading         := "第二部分：核心与世界边界耦合及运行时语义"
  , part2Intro           := "本部分定义纯核心图如何通过单向测度边界信道与外部世界交换测度，包括自动入口推导、流连续性、统一三出口方程、对抗输入防火墙、开放系统全局守恒账本以及确定性四阶段步进流水线。"
  , sec21Heading         := "2.1 边界推导、拓扑瓶颈带宽与流标识连续性"
  , sec21Intro           := "边界信道无需手工端口声明：自动 `IN` 入口与传递式拓扑带宽均由图结构确定性导出，而代数 `StreamKey` 保证连续流跨拍复用同一活跃信道。"
  , sec22Heading         := "2.2 统一三出口方程与对抗性安全防火墙"
  , sec22Intro           := "每个开放边界信道在单拍内通过同一套闭式代数方程完成 `FLOW`、`absorbed`、`MATCH`、`REST` 与密封余量 $q_{\\text{after}}$ 的守恒切分，并对任意越界外部输入提供无条件安全隔离。"
  , sec23Heading         := "2.3 开放系统守恒账本与确定性运行时生命周期"
  , sec23Intro           := "运行时以实时导出的物理持仓 `held` 锚定全系统开放账本，并通过 Stage 0..3 确定性推进全部流入、级联、因果波、持久耗散汇与终止闭合。"
  , part3Heading         := "第三部分：概念世界与适配器模型"
  , part3Intro           := "本部分从纯数学与概念视角定义目标世界 $W$、凸上下文空间 `Locus` 以及概念适配器的语义职责。本部分讨论的是**概念层适配器**；关于 C11 回调指针、栈帧作用域令牌与错误码约束，请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。"
  , sec31Heading         := "3.1 概念适配器契约、凸位置空间与耦合连续性"
  , sec31Intro           := "概念适配器仅凭边界信道携带的局部语义信息驱动世界变化，与图内部拓扑完全正交；良态适配器配合连续世界半群演化即可获得全系统步长切分不变性。"
  , part4Heading         := "第四部分：参考场景与 JSON 交换约定"
  , part4Intro           := "本部分汇总七组经 Lean 4 机器证明覆盖核心机制的端到端场景，以及与协议完全对齐的 JSON Schema 与一致性测试向量说明。"
  , sec41Heading         := "4.1 经形式化验证的端到端参考场景"
  , sec41Intro           := "以下七组场景在 Lean 4 内核中构造了完整词典、流图、概念适配器与多步调度，并通过无公理残余定理验证了全部数值输出、信道开关次数与零残差守恒闭合。"
  , sec42Heading         := "4.2 JSON 交换模式与一致性测试套件"
  , sec42Body            := "OGMR 提供四份 Draft 2020-12 JSON Schema（位于 `spec/schemas/`）及三组共 **63 条**规范一致性测试向量（位于 `spec/vectors/`），用于独立校验跨语言实现：\n\n| 工件路径 | Schema `$id` / 覆盖范围 | 规模与用途 |\n|---|---|---|\n| `spec/schemas/lexicon.schema.json` | `urn:ogmr:schema:lexicon:0.9.0` | 测度、概念（含参数区间）与有向转换边交换格式 |\n| `spec/schemas/pattern.schema.json` | `urn:ogmr:schema:pattern:0.9.0` | 可复用纯子图 $G = (V, E)$ 交换格式（允许 0 个自动 `IN` 入口） |\n| `spec/schemas/composition.schema.json` | `urn:ogmr:schema:composition:0.9.0` | 多实例模式组合与跨实例连线交换格式 |\n| `spec/schemas/vectors.schema.json` | `urn:ogmr:schema:vectors:0.9.0` | 一致性向量套件自身的结构校验 Schema |\n| `spec/vectors/lexicon.json` | 词典静态校验与全源最优路由 | 15 条向量（6 正例 + 9 反例） |\n| `spec/vectors/graph.json` | 模式、组合、降阶、拓扑带宽与谱校验 | 19 条向量（7 正例 + 12 反例） |\n| `spec/vectors/runtime.json` | 三出口方程、LIF 衰减、因果波、唤醒与取消 | 29 条向量 |\n\n**JSON 数值编码约定**：\n- `ParamRange` 中省略 `lo`/`hi` 或显式置为 `null` 分别表示 $-\\infty$ 与 $+\\infty$；\n- 内部信道或组合连线中 `bandwidth: null` 表示无穷带宽 $B = +\\infty$，有限值必须严格满足 $B > 0$；\n- 所有 JSON 数值字段均要求有限十进制数（不允许 `NaN` 或非标准字面量）。"
  -- c-api.zh-CN.md
  , capiTitle            := "OGMR C11 表面 API 与二进制 ABI 规范（v0.9.0）"
  , capiSubtitle         := "> `native/include/ogmr/ogmr.h` 权威接口契约、API 层适配器约束与 64 位标准布局 ABI"
  , capiIntro            := "本文档是 OGMR C11 头文件 [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h)（`v0.9.0`）的唯一权威接口与二进制 ABI 规范，涵盖全部 12 个不透明句柄、4 个值标识符、**API 层面适配器回调限制与安全防火墙**、7 个 32 位定宽枚举、16 个 64 位标准布局结构体以及全部 38 个导出函数。\n\n协议底层的数学守恒定理、Core IR 降阶与概念世界模型请参阅 [ogmr.zh-CN.md](ogmr.zh-CN.md)。"
  , capiVerifFunctions   := "导出 C11 函数数量"
  , capiVerifHandles     := "不透明句柄 / 值标识符"
  , capiVerifEnums       := "定宽 4 字节枚举（`*_FORCE32`）"
  , capiVerifStructs     := "标准布局结构体（64 位 `sizeof`/`offsetof` 已证）"
  , capiVerifFormal      := "反射的 C11 API 契约声明（`@[ogmr_spec]`）"
  , capiSec1Heading      := "1. 头文件约定、通用 ABI 契约与自定义分配器"
  , capiSec1HeaderBody   := "- **版本宏**：`OGMR_VERSION_MAJOR = 0`、`OGMR_VERSION_MINOR = 9`、`OGMR_VERSION_PATCH = 0`；\n- **调用与可见性宏**：导出函数统一声明为 `OGMR_API <ret> OGMR_CALL <name>(...)`；\n- **基础标量与哨兵**：`OgmrBool` 为 4 字节 `uint32_t`（`OGMR_FALSE = 0`、`OGMR_TRUE = 1`）；`OGMR_STRLEN = SIZE_MAX` 用于指示 `OgmrStringView` 按以 `\\0` 结尾的 C 字符串自动测长。"
  , capiSec1GeneralHead  := "1.1 通用 ABI 契约"
  , capiSec1AllocHead    := "1.2 自定义内存分配器契约（`OgmrAllocator`）"
  , capiSec2Heading      := "2. 不透明句柄模型、值标识符与多 Run 并发隔离"
  , capiSec2HandlesHead  := "2.1 不透明指针句柄（12 个）"
  , capiSec2ValueIdsHead := "2.2 值标识符类型（4 个）"
  , capiSec2FormalHead   := "2.3 形式化对象模型与多 Run 隔离契约"
  , capiSec3Heading      := "3. API 层适配器限制与运行时安全防火墙"
  , capiSec3Intro        := "概念适配器向核心暴露三个必填回调（`openChannel`、`stepChannel`、`closeChannel`）和两个可选回调（`mergeLoci`、`onDiagnostic`）。在 C11 API 层，核心通过按 Run 非重入锁、栈帧作用域令牌矩阵、终端 `OUT(NONE)` 不可拒绝防火墙及 IEEE-754 数值消毒，在宿主适配器存在误用或越界返回时依然强制维系核心守恒与内存安全。"
  , capiSec3FormalHead   := "3.1 形式化非重入、状态校验与耗散防火墙定理"
  , capiSec3MatrixHead   := "3.2 回调栈帧作用域操作权限矩阵"
  , capiSec3FirewallHead := "3.3 IEEE-754 数值消毒与诊断防火墙表"
  , capiSec4Heading      := "4. 权威枚举定义（7 个 `*_FORCE32` 4 字节枚举）"
  , capiSec4Intro        := "所有枚举均包含 `0x7FFFFFFF` 哨兵成员以确保在主流 C11/C++ ABI 下固定占用 4 字节（`sizeof == 4`）。"
  , capiSec5Heading      := "5. 标准布局结构体与已验证 64 位二进制 ABI（16 个结构体）"
  , capiSec5Intro        := "全部 16 个公开结构体均采用零隐式依赖的 C11 标准布局；以下 `sizeof`、`alignof`、填充字节与逐字段 `offsetof` 均由 Lean 4 内核计算并通过 C11 `_Static_assert` 与 `ogmr.h` 逐一交叉锁定（LP64 / LLP64 64 位目标平台）。"
  , capiSec5SummaryHead  := "5.1 64 位布局总览"
  , capiSec5DetailHead   := "5.2 逐结构体字段与偏移定义"
  , capiSec6Heading      := "6. 完整导出函数参考（共 38 个函数）"
  , capiSec6Intro        := "以下按功能分组列出 `ogmr.h` 全部 38 个导出 C11 函数的精确原型、前置条件、语义契约与 `OgmrStatus` 返回矩阵。"
  , capiSec7Heading      := "7. 最小完整 C11 调用示例"
  , capiSec7Intro        := "以下片段演示从创建 `OgmrContext`、注册词典、构建二节点图、运行单脉冲步进循环到按序释放资源的完整最小流程。"
  -- Table column headers & labels
  , colHandle            := "句柄类型"
  , colCategory          := "所属分组"
  , colRole              := "语义职责与生命周期"
  , colType              := "类型名"
  , colUnderlying        := "底层 C 类型"
  , colFunction          := "函数"
  , colInCh              := "`IN` 信道"
  , colOutConcept        := "`OUT(concept)` 信道"
  , colOutNone           := "终端 `OUT(NONE)`"
  , colOutOfScope        := "回调作用域外"
  , colSource            := "外部输入来源"
  , colInvalidInput      := "越界 / 非法值"
  , colCoreAction        := "核心强制动作"
  , colDiagCode          := "触发诊断码"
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
  , lblLayoutMeta        := "64 位二进制布局"
  , colonSep             := "："
  , fmtSpecDeclSummary   := fun total thms => s!"`{total}`（含 `{thms}` 条定理）"
  , fmtStructSubtitle    := fun doc sz al pad => s!"{doc} 64 位二进制布局：`sizeof = {sz}`、`alignof = {al}`、填充字节 = `{pad}`。"
  }

end OGMR.SpecI18nZh
