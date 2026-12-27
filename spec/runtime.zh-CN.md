# OGMR 运行时语义规范（v1.0）

> Tier 1 — 表面流图、边界信道、四阶段步进与参考场景

本文档规定 OGMR 如何编译有向流图、如何按离散步长 $\Delta\tau \ge 0$ 推进演化，以及如何通过边界信道与外部宿主世界交换守恒测度。

连续数学基础见 [theory.zh-CN.md](theory.zh-CN.md)，语言无关接口见 [interface.zh-CN.md](interface.zh-CN.md)，原生二进制 ABI 见 [c-api.zh-CN.md](c-api.zh-CN.md)，Lean 4 证明见 [verification.zh-CN.md](verification.zh-CN.md)。

## 目录

- [1. 基本概念](#1-基本概念)
- [2. 流图校验、Core IR 降阶与拓扑带宽](#2-流图校验core-ir-降阶与拓扑带宽)
- [3. 信道标识、世界—适配器边界与 Locus 几何](#3-信道标识世界适配器边界与-locus-几何)
- [4. 四阶段步进流水线与守恒生命周期](#4-四阶段步进流水线与守恒生命周期)
- [5. 世界建模参考场景（非规范示例）](#5-世界建模参考场景非规范示例)

---

## 1. 基本概念

一次 OGMR 执行将已编译的有向流图与宿主世界耦合，核心包含四个部分：

- **流图（Flow Graph）**：由类型化节点（无状态路由器、带阈值 LIF 累积器、世界动作节点）与带权有界内部边构成的有向多重图。
- **边界信道（`IN`、`OUT(concept)`、`OUT(NONE)`）**：运行时与宿主世界的交互边界——外部供给入口（`IN`）、控制体动作信道（`OUT(concept)`）以及不可拒收耗散汇（`OUT(NONE)`）。
- **位置隔离（`inLocus ⊥ outLocus`）**：每条边界信道将只读的上游到达位置上下文（`inLocus`）与世界自行维护的持久输出上下文（`outLocus`）分开保存。
- **四阶段步进（$\Delta\tau \ge 0$，Stage 0–3）**：**Stage 0** 于首步开启自动 `IN` 信道；**Stage 1** 收集 `IN` 供给并传播零延迟级联；**Stage 2** 按因果波次序推进有限带宽管道与 `OUT(concept)` 控制体，并在阶段末合并刷新 `OUT(NONE)` 耗散汇；**Stage 3** 检查保活条件并刷出不可达死态余量。

```text
                 ┌───────────────────────────── 宿主世界 W（inLocus ⊥ outLocus）──────────────────────────┐
                 │                                                                                        │
  Stage 1: IN    │ inChannelOpen(可选, B_eff) -> inChannelStep(supply ∈ [0, budget]) -> inChannelClose    │
                 ▼                                                                                        │
       ┌─── Core IR 图（.router / .lif / .worldOut；FlowKind: CONTINUOUS | PULSE）                        │
       │         │                                                                                        │
       │         ├── Stage 2: OUT(concept) 控制体                                                         │
       │         │     outChannelOpen(flowKind) -> outChannelPulse(PULSE, B_eff=+∞, 无 dTau)              │
       │         │                              或 outChannelStream(CONTINUOUS 或有限 B_eff)              │
       │         │     -> outChannelClose（排空/取消 1:1；关闭解封 q_after 至 M/R）                       │
       │         │                                                                                        │
       │         └── Stage 2 末: OUT(NONE) 耗散汇（无 outChannelOpen / outChannelClose）                  │
       │               只读 outChannelPulse（离散）/ outChannelStream（按步合并连续流）                   │
       │                                                                                                  │
       └───────────────────────── FLOW / MATCH / REST 回流与 outLocus 传播 ───────────────────────────────┘
```

### 1.1 边界信道角色

| 信道角色 | 生命周期与行为 | 适配器权限 |
|---|---|---|
| `IN` 供给信道（`conceptId = none`，恒为 `CONTINUOUS`） | 首步按规范拓扑序经可选 `inChannelOpen` 自动开启，接收只读 `topologyBandwidth` 与到达 `inLocus`，持续通过 `inChannelStep` 注入连续外部测度直至 `inChannelClose`。 | 在 `inChannelOpen` 设置可选 `bandwidth`（$B_{\text{eff}} \in [0, +\infty]$，默认 $+\infty$）、初始 `outLocus` 或即时关闭；在 `inChannelStep` 提交钳制至 `[0, budget]` 的供给（$\Delta\tau = 0$ 时为 $0$，否则为 $B_{\text{eff}}\Delta\tau$）、更新 `outLocus` 或关闭（`BY_WORLD`）。 |
| `OUT(concept)` 控制体信道（`conceptId = some c`） | 经 `outChannelOpen` 开启并接收图推导的 `FlowKind`（`CONTINUOUS` 或 `PULSE`）与隔离的 `inLocus`/`outLocus`；`CONTINUOUS` 按 `StreamKey` 复用信道，`PULSE` 每次开启独立信道；自然终止与取消使 `outChannelOpen` 与 `outChannelClose` 1:1 配对，释放活跃执行实例则直接丢弃剩余状态且不触发适配器回调。 | 在 `outChannelOpen` 设置可选 `bandwidth`（默认 $+\infty$；显式 $0$ 为密封持仓）、`outLocus` 或即时关闭（导向 `REST`）；在 `outChannelPulse`（瞬时无 $\Delta\tau$）或 `outChannelStream` 提交 `consumed`、`matchList`、`outLocus`，以及（仅 `outChannelStream` 生效的）关闭解封。 |
| 终端 `OUT(NONE)` 耗散汇（`conceptId = none`） | 收集次马尔可夫余量、转换损耗、LIF 漏出、未连边 `MATCH`/`REST` 溢出与死态刷出；不调用 `outChannelOpen`/`outChannelClose`：离散直达 `outChannelPulse`，连续每汇每步至多合并 1 次 `outChannelStream`。 | 只读观测且无写上下文，供宿主呈现或记录（放热、火花、溢出、退款）；不可消耗、添加命中、修改 `outLocus` 或关闭。 |

> **`supply`、`B_eff` 与 `consumed`**：所有 `IN` 入口均为 `CONTINUOUS` 连续源；可选 `inChannelOpen` 设置有效带宽 $B_{\text{eff}} \in [0, +\infty]$（默认 $+\infty$），`inChannelStep` 提交的供给量钳制至 `[0, budget]`（$\Delta\tau = 0$ 时为 $0$，否则为 $B_{\text{eff}}\Delta\tau$）。在 `OUT(concept)` 上，`outChannelOpen` 接收图推导的 `FlowKind`（`CONTINUOUS` 或 `PULSE`）并设置 $B_{\text{eff}}$（默认 $+\infty$；显式 $0$ 保持缓冲 $Q$ 密封）。核心按剩余单步有限容量 $\Delta q = \min(Q, \max(0, B_{\text{eff}}\Delta\tau - \text{dischargedThisTick}))$（$B_{\text{eff}} = +\infty$ 时为 $Q$）切片并预分流 `FLOW`，将 `budget = (1 - W_flow) * dq` 交付 `outChannelPulse`（瞬时 `PULSE` 且 $B_{\text{eff}} = +\infty$，不含 $\Delta\tau$）或 `outChannelStream`，再将 `budget - consumed`（关闭时另加解封余量 $q_{\text{after}}$）分配至 `MATCH` 与 `REST`。

### 1.2 连续理论与离散运行时对应关系

| Tier 0 连续原语 | Tier 1 离散实现 | 精确性与误差界 |
|---|---|---|
| 保守传输管（$B \in (0, +\infty]$） | 零延迟边（$B = +\infty$）在因果级联（Stage 1–2）中同步解算；有限带宽管道（$B < +\infty$）在 Stage 2 推进。 | 常定流入下精确（先注水后切片）；变速率流入误差界为 $(I_{\max} - I_{\min})\Delta\tau$；零延迟环须严格收缩（$< 1$）。 |
| 边界注入通量 $J_{\text{in}}(t)$ | 由无概念零入度节点自动推导 `IN` 信道，首步按规范拓扑序作为连续流开启，隔离 `inLocus` 与 `outLocus`。 | 可选 `inChannelOpen` 设置有效带宽 $B_{\text{eff}} \in [0, +\infty]$（默认 $+\infty$；$< 0$ 钳制为 $0$ 并报告 `BANDWIDTH_CLAMPED`）或即时关闭；`inChannelStep` 供给钳制至 `[0, budget]`（`SUPPLIED_CLAMPED`），并通过 `InScope.Close` 显式关闭（`BY_WORLD`）。 |
| 控制体三出口边界算子（$\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$） | `OUT(concept)` 信道在 `outChannelOpen` 接收图推导的 `FlowKind` 并隔离 `inLocus` 与 `outLocus`；核心按剩余单步有限容量 $\Delta q = \min(Q, \max(0, B_{\text{eff}}\Delta\tau - \text{dischargedThisTick}))$（$B_{\text{eff}} = +\infty$ 时为 $Q$）切片并预分流 `FLOW`，分别派发 `outChannelPulse`（`PULSE` 且 $B_{\text{eff}} = +\infty$）或 `outChannelStream`。 | 每步对任意合法消耗量守恒并满足单步总排放 $\le B_{\text{eff}}\Delta\tau$；$B_{\text{eff}} = 0$ 保持缓冲密封。在 `outChannelOpen` 即时关闭时保留传入的 `FlowKind` 并直接导向 `REST`；在 `outChannelStream` 请求关闭且存在未解封正余量时，将 $q_{\text{after}}$ 以 `PULSE` 源解封至 `MATCH` + `REST`（单步关闭误差 $O(\Delta\tau)$）。 |
| 开放系统耗散通量 $\Phi_{\text{diss}}(t)$ | 不可拒收的终端 `OUT(NONE)` 耗散汇不调用 `outChannelOpen`/`outChannelClose`：离散耗散直达 `outChannelPulse`，连续耗散在 Stage 2 末按流来源合并为至多 1 次 `outChannelStream`。 | 保证 `FINISHED` 时零持仓闭合；适配器只读观测 `(inLocus, outLocus)` 且无写上下文，不可消耗、拒收、添加命中、修改 `outLocus` 或关闭。 |
| 连续 LIF 累积器（$\text{decay}(\gamma t)$ 与首次跨阈 $\tau_0$） | `.lif` 节点按衰减模型演化（浮点实现采用 $e^{-\gamma\Delta\tau}$，参考模型采用有理 Padé `[0/3]`），支持 `FIXED` 与 `EXACT_SUBSTEP` 模式。 | Padé `[0/3]` 局部单步误差 $\le (\gamma\Delta\tau)^4 / 24$；`EXACT_SUBSTEP` 传播剩余步长 $\Delta\tau - \tau_0$；微尘刷出尺度不变。 |
| 多级连续系统同步耦合 | 按凝聚 DAG 因果秩推进 Stage 2：有限管道与持仓控制体每正步长至多推进一次；排空反馈环受 `maxActivationsPerStep` 守卫。 | 二级串联常定流入管道满足精确半群不变性；$\Delta\tau = 0$ 步进完整保留开放连续信道而不排空有限管道。 |

> **形式化证明索引**：[verification.zh-CN.md#backing-runtime](verification.zh-CN.md#backing-runtime)

---

## 2. 流图校验、Core IR 降阶与拓扑带宽

### 表面流图 $G = (V, E)$ 与静态校验

表面流图是由类型化节点与带权有界内部边构成的有向多重图 $G = (V, E)$；外部 `IN` 与 `OUT` 边界由节点定义与图拓扑自动推导：

- **节点**：`(measure, threshold Θ, leak γ, conceptId?, params[])`；
- **内部边**：`(fromNode, toNode, exit?, weight, B)` 连接 $V$ 内两个节点；
- **出口约束**：无概念内部节点的出边标记 `exit = none`；绑定概念的世界动作节点将出边分为三个互斥出口：`flow`（静态预分流）、`match_`（接触耦合）与 `rest`（余量补集）。

**核心性质**

- **拒绝非正内部带宽**：编译期拒绝包含非正有限带宽内部边（$b \le 0$）的流图，避免出现零容量停滞管道。作者层在进入 Tier 1 核心图校验前会将内部带宽 `0` 降阶为 $+\infty$，因此归一化核心图中保留的有限带宽均须严格大于 $0$。
- **参数个数与概念白名单校验**：通过静态校验的流图中，每个节点满足 $\Theta \ge 0$ 与 $\gamma \ge 0$；无概念节点参数为空；动作节点参数个数与词典声明一致，且节点测度落在概念的 `allowedMeasures` 白名单内。
- **零延迟子图收缩条件**：考虑由离开内部节点或动作节点 `FLOW` 出口且满足 $B = +\infty, w > 0$ 的边构成的零延迟子图 $G_0$：

  1. 通过静态校验后，$G_0$ 中每条非空有向闭合路径的累计权重与转换率乘积严格小于 $1$，编译期拒绝增益 $\ge 1$ 的无穷带宽环；
  2. 当 $G_0$ 为有向无环图时，该检查自动通过，且所有有向路径长度严格小于节点数 $|V|$。

> **形式化证明**：[`OGMR.FlowGraph` 及 3 条性质定理 → verification.zh-CN.md#proof-core_surface_graph](verification.zh-CN.md#proof-core_surface_graph)

### 三变体 Core IR 与降阶规则

编译阶段将合法表面流图确定性降阶为三种核心节点变体（Core IR）：

1. `.router (measure)`：无状态零阈值内部路由器（$\Theta = 0$，无概念）；
2. `.lif (measure, threshold, leak)`：有状态漏积分发放（LIF）标量累积器（$\Theta > 0, \gamma \ge 0$）；
3. `.worldOut (measure, conceptId, params, topoB)`：零阈值世界动作节点，携带钳制后的参数与推导出的拓扑瓶颈带宽。

同时配置阈值（$\Theta > 0$）与世界概念的节点降阶为相连的两个核心节点：`.lif →(weight = 1, B = +∞) .worldOut`。起终点与出口相同的无穷带宽并行边合并权重并保留首边 ID；有限带宽管道保留独立缓冲。

**核心性质**

- **Core IR 良类型与权重界**：通过静态校验后，降阶所得 Core IR 结构良类型：每条内部边具备严格正带宽 $B \in (0, +\infty]$、非负权重、唯一 ID 与可达转换路由；各节点按出口的出边权重和不超过 $1$；动作节点测度符合白名单且参数落在区间 `[lo, hi]` 内；至少存在一个自动 `IN` 入口。
- **零阈值无概念节点降阶为路由器**：任意满足 $\Theta = 0$ 的无概念节点（无论漏率 $\gamma$ 是否为正）均降阶为无状态 `.router` 节点。
- **自动 `IN` 入口的规范排序**：所有无概念且内部入度为 $0$ 的节点自动成为 `IN` 入口并按拓扑签名排序。入口签名互异时，图同构保持入口顺序及首步开启的 `IN` 测度序列不变。
- **无穷带宽边并行细分等价**：将一条无穷带宽边拆分为权重之和相同的相邻并行边后，降阶得到的内部边列表与 ID 不变；若自动 `IN` 顺序未变，整个 Core IR 与观察到的回调轨迹（含 `mergeLoci` 权重列表）保持不变。

> **形式化证明**：[`OGMR.CoreNode` 及 4 条性质定理 → verification.zh-CN.md#proof-core_ir_lowering](verification.zh-CN.md#proof-core_ir_lowering)

### 传递式拓扑瓶颈带宽

核心跨无状态路由器推导只读、单位一致的拓扑瓶颈带宽 `topologyBandwidth`，在 `inChannelOpen` / `outChannelOpen` 时作为结构性提示提供给适配器（适配器可在开启时自定有效带宽 $B_{\text{eff}} \in [0, +\infty]$，并在 `inChannelStep` / `outChannelPulse` / `outChannelStream` 中上报本步供给或消耗）：

- 自动 `IN` 入口：跨无状态路由器与最优转换率 $R^*$ 求取活跃出边 $B_e / w_e$ 的最大不动点下界；
- 世界动作 `OUT` 节点：取上游传递供给上限与下游 `FLOW` 传递排泄上限之最小值（无源死环路由器收敛至 $0$）。

**核心性质**

- **拓扑带宽正性与参数钳制**：合法流图降阶后，所有自动 `IN` 入口的拓扑带宽严格为正（$> 0$ 或 $+\infty$），所有动作节点的拓扑带宽非负，且动作参数个数匹配并落在概念参数区间内。
- **不动点收敛与路由器串联不变性**：拓扑带宽求解在一般流图上保持三项性质：

  1. 任意边权 $\le 1$ 且带宽为正的图上，排泄容量收敛至严格正的最大不动点；供给容量在满足无环快速路径前提时达到最大不动点；
  2. 串联单入单出无状态路由器不改变局部容量，组合节点（$\Theta > 0$ 且带概念）降阶为单边桥接；
  3. 已覆盖四类拓扑族：无环管道、组合阈值动作节点、有源收缩自环与无源死环。
- **平行边权重叠加等价**：将同一出边列表中两条非负平行边合并为权重 $w_1 + w_2$ 的单边，总分配量、余量、`FLOW` 总量与其余兄弟边份额不变，合并边份额等于两原边之和。

> **形式化证明**：[`OGMR.topoInBandwidth` 及 3 条性质定理 → verification.zh-CN.md#proof-core_topo_bw](verification.zh-CN.md#proof-core_topo_bw)

---

## 3. 信道标识、世界—适配器边界与 Locus 几何

### 值类型信道标识与连续流关联

在所属执行实例内唯一标识边界信道的纯值关联键（`0` 表示无信道；活跃信道按 `1, 2, 3, ...` 单调分配）。连续输出信道绑定稳定流键 `StreamKey`，使同一连续流跨步复用已有活跃 `ChannelId`，避免反复开关。

**核心性质**

- **信道 ID 单调且互异**：从任意合法计数器（`next ≥ 1`）分配的信道 ID 序列非零、两两互异，不与哨兵值 `0` 冲突，且在同一执行实例内不复用。
- **连续流 `StreamKey` 复用与命中槽位隔离**：命中已有开放 `OUT(concept)` 信道 `(nodeId, measureId, streamKey)` 的连续令牌直接续充原信道而不重新触发 `outChannelOpen`，保持世界自有 `outLocus` 不变；已关闭或流键不匹配的信道不会被占用；不同命中索引生成互异的下游流键与溢出键。

> **形式化证明**：[`OGMR.ChannelId` 及 2 条性质定理 → verification.zh-CN.md#proof-adapter_channel_handle](verification.zh-CN.md#proof-adapter_channel_handle)

### 世界—适配器边界与图正交性

适配器通过九个拆分的纯回调将 OGMR 内核耦合至外部宿主世界 $W$ 与位置上下文空间 `Locus`（`inChannelOpen` / `inChannelStep` / `inChannelClose`、`outChannelOpen` / `outChannelPulse` / `outChannelStream` / `outChannelClose`、`mergeLoci`、`onDiagnostic`）。所有世界交互仅依赖边界载荷与值类型 `ChannelId`，独立于内部图拓扑与节点编号：

- **位置隔离（`inLocus ⊥ outLocus`）**：`inLocus` 记录上游到达位置，`outLocus` 为世界自行维护的持久位置，可在 `inChannelOpen`/`outChannelOpen`/`inChannelStep`/`outChannelPulse`/`outChannelStream` 中写入（未写入前默认跟踪 `inLocus`，不覆盖 `inLocus`，在 `OUT(NONE)` 上只读）；
- **图推导流态（`FlowKind`）**：`IN` 入口恒为 `CONTINUOUS`；`.lif` 发放与 `OUT` 关闭解封产出 `PULSE`；有限带宽管道平滑为 `CONTINUOUS`；
- **按带宽切片的边界交换**：`inChannelOpen` / `outChannelOpen` 配置信道有效带宽 $B_{\text{eff}} \in [0, +\infty]$（默认 $+\infty$；显式 $0$ 为密封持仓）或即时关闭。对 `IN` 信道，`inChannelStep` 接收的供给上限 `budget` 在 $\Delta\tau = 0$ 时为 $0$，否则为 $B_{\text{eff}}\Delta\tau$（无界时为 $+\infty$）；对 `OUT(concept)` 信道，核心按剩余单步有限容量 $\Delta q = \min(Q, \max(0, B_{\text{eff}}\Delta\tau - \text{dischargedThisTick}))$（$B_{\text{eff}} = +\infty$ 时为 $Q$）切片并预分流 `FLOW`，将 `budget = (1 - W_{\text{flow}})\,\Delta q` 交付给 `outChannelPulse`（`PULSE` 且 $B_{\text{eff}} = +\infty$，不含 $\Delta\tau$）或 `outChannelStream`；
- **成对可逆调制**：自然终止与取消使每个已开启的 `IN` / `OUT(concept)` 信道与 `inChannelClose` / `outChannelClose` 1:1 配对，持续性效果在 `outChannelClose`（`DEPLETED`、`BY_WORLD` 或 `CANCELLED`）撤销；通过 `Release` 销毁活跃执行实例会直接丢弃剩余状态且不触发适配器回调；
- **不可拒收终端耗散**：`OUT(NONE)`（`conceptId = none`）不调用 `outChannelOpen`/`outChannelClose`，离散耗散直达 `outChannelPulse`，连续耗散在 Stage 2 末按流来源合并直达 `outChannelStream`（无写上下文）。

**核心性质**

- **耦合连续世界半群不变性**：当满足二元半群流的世界状态空间 $W$ 与恒定消耗比例的开放控制体信道耦合时，任意时间切分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 产生相同的终态世界、最终缓冲与累计 `FLOW`/`consumed`/`MATCH`/`REST`，并满足逐子步带宽上限与精确守恒。
- **核心与世界契约联合可满足性**：构造性见证表明词典与图静态校验、动态运行不变式与世界适配器契约（对称合并、尺度不变合并、未绑定量纲一致）同时可满足，不存在空真或矛盾。

> **形式化证明**：[`OGMR.Adapter` 及 2 条性质定理 → verification.zh-CN.md#proof-adapter_boundary](verification.zh-CN.md#proof-adapter_boundary)

### 凸 Locus 空间与 $N$ 元合并律

多路测度流汇聚至共享标量池（`.lif` 累积器、有限带宽内部管道或连续 `OUT` 信道的到达 `inLocus`）时，核心携原始正权重列表 $\{(x_i, w_i)\}_{i=1}^N$ 调用 `mergeLoci`。良态适配器满足置换对称性与正一次齐次性；未提供自定义回调时采用默认最大权重选择器。

**核心性质**

- **默认最大权重选择器极大性**：对任意非空加权 Locus 列表，默认选择器返回的元素属于输入列表且权重最大。
- **首现打破平局**：当多项条目共享最大权重时，默认选择器选取首次出现的条目。
- **$N$ 元 `mergeLoci` 调用次数**：向有限带宽内部管道暂存流入仅记录原始加权 Locus，不触发适配器回调。管道零排放时不合并；正排放时，0 或 1 项正权重不调用回调，2 项及以上携带完整正权重列表调用 1 次 `mergeLoci`。

> **形式化证明**：[`OGMR.SymmetricMergeLoci` 及 3 条性质定理 → verification.zh-CN.md#proof-adapter_locus](verification.zh-CN.md#proof-adapter_locus)

### 未绑定测度概念的量纲一致性

测度白名单为空的概念可用于任意测度与单位。在任意正单位缩放 $m \mapsto \lambda m$（$\lambda > 0$）下，适配器满足正一次齐次性：`outChannelOpen` 在 `topologyBandwidth` 按 $\lambda$ 缩放时将返回的有限 `bandwidth` 按 $\lambda$ 线性缩放（保持 `newOutLocus` 与 `shouldClose` 不变）；`outChannelPulse` / `outChannelStream` 在 `budget` 按 $\lambda$ 缩放时将 `consumed` 按 $\lambda$ 线性缩放，其余决策不变。

**核心性质**

- **尺度不变合并与未绑定概念见证**：构造性见证表明采用默认最大权重选择器的无量纲适配器对任意未绑定概念签名同时满足尺度不变合并与量纲一致性。
- **全引擎齐次性与尺度不变微尘终止**：在任意正单位缩放 $\lambda > 0$ 下，相对 `quantumEpsilon` 微尘判定不变，核心分配与控制体算子线性缩放；在 `FIXED` 与 `EXACT_SUBSTEP` 两种模式下，单步、多步与取消均产出一致的终态世界与按 $\lambda$ 缩放的内部状态。

> **形式化证明**：[`OGMR.DimensionallySoundUnbound` 及 2 条性质定理 → verification.zh-CN.md#proof-adapter_dimensional](verification.zh-CN.md#proof-adapter_dimensional)

---

## 4. 四阶段步进流水线与守恒生命周期

### 开放系统守恒记账与归纳不变式

运行时为词典中每种测度 $m$ 维护五个累计非负计数器（`inflow`、`convIn`、`convOut`、`absorbed`、`unhandled`）。瞬时持仓 `held` 由节点累积器、有限带宽内部管道、开放输出缓冲与在途令牌实时求和得出：

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

**核心性质**

- **跨步归纳保持运行不变式**：每一步执行均保持逐测度精确守恒（对照实时物理持仓 `held`）、全量非负、已关闭输出缓冲归零以及单调无碰撞信道 ID 不变式。
- **端到端全局李雅普诺夫界**：对任意词典、流图、世界、任意适配器与有限调度，词典的严格正估值 $V$ 满足全局李雅普诺夫界：$\sum_m V(m)(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m)) \le \sum_m V(m)\,\text{inflow}(m)$。
- **累计计数器单调非降**：注入、耗散、世界吸收与转换跳四类记账原语在非负增量下均保持五项累计计数器单调非降。
- **创建执行实例不触发回调**：创建执行实例不触发适配器回调，也不修改世界状态；实例初始化为 `ACTIVE`、未开启自动 `IN`、`nextChannelId = 1` 且计数器清零。
- **自动 `IN` 入口不重复开启**：首步自动 `IN` 入口开启完成后，后续步进不再重复开启，也不会再发出 `inChannelOpen` 或其他适配器回调。
- **自动 `IN` 开启轨迹与位置隔离**：每条自动 `IN` 入口发出 1 次携带只读 `topologyBandwidth` 与 `inLocus` 的 `inChannelOpen`，将 `outLocus` 初始化为响应提供的 `newOutLocus`（或默认 `inLocus`）而不改变 `inLocus`，钳制负带宽为 `0`（发出 `BANDWIDTH_CLAMPED`），若响应请求即时关闭则立刻发出 `inChannelClose(BY_WORLD)`，并递增 `nextChannelId`。
- **Stage 1 `IN` 步进与供给钳制**：在任意步长 $\Delta\tau \ge 0$ 下，每条开放 `IN` 信道步进一次：发出 1 次携带 `budget`（$\Delta\tau = 0$ 时为 $0$，否则为 $B_{\text{eff}}\Delta\tau$）的 `inChannelStep`，供给越界时发出 `SUPPLIED_CLAMPED`，请求关闭时发出 `inChannelClose(BY_WORLD)`，将 `inflow` 递增钳制后的供给量，向流图发射 `CONTINUOUS` 令牌，并保持 `inLocus` 不变。

> **形式化证明**：[`OGMR.MeasureLedger` 及 7 条性质定理 → verification.zh-CN.md#proof-lifecycle_ledger](verification.zh-CN.md#proof-lifecycle_ledger)

### 四阶段步进流水线

每次步进（$\Delta\tau \ge 0$）按四个阶段依次推进：

- **Stage 0（初始化与标志复位）**：首步按规范拓扑序开启全部自动 `IN` 信道（`inChannelOpen`）；复位本步内部步进标志与单步累计排放量，并将跨步残留令牌的剩余时长与活动窗口截断至本步时长。
- **Stage 1（`IN` 供给与零延迟波）**：在任意 $\Delta\tau \ge 0$ 下步进每条开放 `IN` 信道（`inChannelStep`，供给钳制至 `[0, budget]`），发射 `CONTINUOUS` 令牌并按确定性顺序传播零延迟级联（已达阈值的 LIF 优先发放 `PULSE` 脉冲）。
- **Stage 2（凝聚 DAG 因果波与控制体结算）**：按凝聚 DAG 因果秩推进有限带宽管道与开放 `OUT(concept)` 控制体信道。核心按剩余单步有限容量 $\Delta q = \min(Q, \max(0, B_{\text{eff}}\cdot\text{availDt} - \text{dischargedThisTick}))$（$B_{\text{eff}} = +\infty$ 时为 $Q$）切片并预分流 `FLOW`，对 `PULSE` 且 $B_{\text{eff}} = +\infty$ 派发 `outChannelPulse`（不含 $\Delta\tau$）并即刻 `outChannelClose(DEPLETED)`，其余派发 `outChannelStream`。持仓未关闭信道每步至多步进一次；已排空信道在同一时间步内仅当剩余单步有限带宽 $\max(0, B_{\text{eff}}\cdot\text{availDt} - \text{dischargedThisTick}) > 0$（或 $B_{\text{eff}} = +\infty$）时才可参与收缩环重访，容量耗尽后的续充余量留待后续时间步且不触发多余回调；`EXACT_SUBSTEP` 模式下按最早跨阈与窗口边界切分演化。阶段末按流来源合并刷新待刷出的持久 `OUT(NONE)` 耗散汇（单次 `outChannelStream`，不调用 `outChannelOpen`/`outChannelClose`）。
- **Stage 3（排空关闭、衰减与终止检查）**：关闭已排空的脉冲信道（$\Delta\tau > 0$ 时同步关闭未续充的连续信道，使 $\Delta\tau = 0$ 时连续流保持活跃）；执行带漏 LIF 衰减（上游活跃时保护次微尘慢流，上游枯竭时刷出微尘）；若无保活源，刷出不可达死态累积器并转入 `FINISHED`。

**核心性质**

- **多步调度保持运行不变式**：在任意有限多步调度与外部世界演化下，运行不变式始终保持。
- **全生命周期信道 ID 不变式**：步进与取消转移均保证所有已分配信道 ID 落在 `[1, nextChannelId)` 内且两两互异。
- **零时长步进（$\Delta\tau = 0$）保活连续信道**：当 $\Delta\tau = 0$ 时，运行时保留所有开放的连续 `OUT(concept)` 与持久 `OUT(NONE)` 信道，不误发 `DEPLETED` 关闭；仅关闭已排空的离散 `OUT(concept)` 信道。
- **单步总有限带宽合规性**：在活跃执行实例上执行完整一步 `stepRunCore`（含 Stage 2 任意次收缩环重访与续充）后，每条具备有限有效带宽 $B_{\text{eff}} = b$ 的 `OUT(concept)` 信道均满足 $0 \le \text{dischargedThisTick} \le b \cdot \max(0, \text{availDt}) \le b \cdot \max(0, \Delta\tau)$ 且 $\text{availDt} \le \max(0, \Delta\tau)$。一旦该信道本步累计排放量达到窗口容量上限（$\text{dischargedThisTick} \ge b \cdot \max(0, \text{availDt})$ 且 $\text{dischargedThisTick} > 0$），Stage 2 跳过该信道且后续 `sliceQtyRemaining` 为 `0`，超出容量的续充测度保留在缓冲中等待后续时间步。

> **形式化证明**：[`OGMR.stepRunCore` 及 4 条性质定理 → verification.zh-CN.md#proof-lifecycle_tick](verification.zh-CN.md#proof-lifecycle_tick)

### 因果波推进序、内部队列与子步精度

Stage 2 中，有限带宽内部管道与开放输出信道按凝聚 DAG 因果秩调度：

1. 跨任意正权重跨 SCC 边 $(u \to v)$，因果秩满足 $2\,r(u) < 2\,r(u) + 1 < 2\,r(v)$；
2. 每次选出的就绪候选在全局 `(rank, priority)` 序下最小。

**核心性质**

- **串联管道半群不变性**：两条有限带宽 Skorokhod 管道串联并在常定流入下运行时，任意时间细分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 产出相同的下游输出与两级最终缓冲。
- **Stage 2 内部队列切片律**：有限带宽管道在常速率区间上对跨步积压与本步到达执行先注水后切片分段积分；非零输出时至多合并一次 Locus 池，并仅向跨步积压授予完整时间窗。
- **步内 LIF 跨阈精度与 32 步夹逼**：跨阈求解结果落在 $[0, \max(0, \Delta\tau)]$ 内：无漏（$\gamma = 0$）时解析求解线性方程；有漏（$\gamma > 0$）时在所配置衰减求值器上产出宽度为 $\Delta\tau / 2^{32}$ 的夹逼区间。
- **子步队头令牌切分律**：切分队头令牌时，首段携带切分测度与跨阈时长 $\tau_0$，连续尾段仅保留剩余活动窗口；全量消耗时不产生零测度尾令牌，两段测度之和精确守恒。
- **平行边同节点令牌合并律**：合并同节点兼容令牌时，累加测度并取剩余时长与活动窗口的最大值；连续 LIF 输入仅在活动区间相同且访问记录类别一致时合并。
- **输出令牌合并的循环边界与参考尺度**：在世界动作节点上，仅同属无环前缀（`zeroHops < nCV`）或同属循环区的令牌可合并，使无环令牌不受循环微尘截断影响；合并后的参考尺度取最大值，使平行分流不改变微尘尺度。
- **激活截断后的零时长续步**：对任意活跃执行实例（含上一步触及激活上限的实例），零时长步进的 Stage 2 因果波不推进有限带宽内部管道，仅允许瞬时路由继续投递。

> **形式化证明**：[`OGMR.MetaTheorems.stage2_causal_rank_strict_order` 及 7 条性质定理 → verification.zh-CN.md#proof-lifecycle_pipeline](verification.zh-CN.md#proof-lifecycle_pipeline)

### 正常终止、保活、慢流保护与微尘截断

活跃执行实例自然转入 `FINISHED` 时，所有边界信道均已关闭，物理持仓归零（`held = 0`），每种测度的守恒方程零残差闭合：

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

为防止零时长反馈环在阈值桥上产生活锁，运行时区分**新鲜累积量（clean charge）**与经零时长拒绝后回流的**已拒绝测度（rejection history）**：新鲜累积量耗尽后，跨阈桥接继承拒绝记录，避免无进展的零时长无限循环。

**核心性质**

- **Stage 3 保活与死态刷出**：只要存在任意保活源（包括因 `ACTIVATION_LIMIT_HIT` 保留的待处理令牌或就绪 LIF），终止检查不关闭也不刷出；全部保活源耗尽后，将不可达死态累积器刷入 `OUT(NONE)` 并转入 `FINISHED`。
- **活跃上游下的 LIF 慢流保护**：只要漏出型 LIF 仍有活跃上游，即使当前余量低于相对微尘阈值，衰减也仅扣除模型计算量而保留慢流；仅当上游全部枯竭且余量低于微尘阈值时才刷空。
- **衰减时间用尽后的微尘刷出**：正时长精确子步结束时，若漏出型 LIF 的上游已全部枯竭且余量低于阈值与相对微尘界，即使节点已耗尽整步衰减时间，末次衰减遍历仍会将其清零。
- **收缩环微尘截断与无环切片保护**：无环前缀（`zeroHops < nCV`）上的令牌无论多小都不触发 `quantumEpsilon` 截断；仅当零延迟跳数进入循环区且测度低于相对微尘界时，才将微尘刷入 `OUT(NONE)`。
- **发放节点的局部新鲜量递减**：若发放节点的新鲜累积量为正，每次正量发放均严格减少该节点的新鲜累积量。
- **跨阈桥接继承拒绝记录**：节点新鲜累积量耗尽后，经单位权重无穷带宽桥发出的正脉冲继承节点的拒绝记录；节点排空时清空该记录。
- **拒绝记录合并取并集**：合并两份正量被拒测度时，合并后的拒绝记录为两条分支的并集。
- **被拒输入不恢复新鲜累积量**：若 LIF 节点的新鲜累积量为零，继续累积已携带拒绝记录的令牌不会恢复新鲜累积量。
- **LIF 发放时的全局新鲜量单调性**：按测度汇总所有节点的新鲜累积量与未拒新鲜令牌量，LIF 发放不增加该总量；混合发放使所属测度总量严格减少；新鲜量不足时新发令牌不再携带新鲜额度。
- **路由时的全局新鲜量单调性**：无论触发微尘截断、多边分流还是进入有限带宽管道，路由都不增加任何测度的全局新鲜量。
- **LIF 积分时的全局新鲜量单调性**：LIF 积分不增加任何测度的全局新鲜量；无新鲜额度的令牌不会增加任何节点的新鲜累积量。

> **形式化证明**：[`OGMR.engine_stepRunCore_finished_exact_conservation` 及 11 条性质定理 → verification.zh-CN.md#proof-lifecycle_termination](verification.zh-CN.md#proof-lifecycle_termination)

### 立即取消、控制体持仓与关闭解封

显式取消活跃执行实例会立即转入 `CANCELLED` 并关闭全部开放 `IN` 与 `OUT(concept)` 信道，按其实时 `(inLocus, outLocus)` 与钳制后的参数派发一次 `inChannelClose(CANCELLED)` 或 `outChannelClose(CANCELLED)`（终端 `OUT(NONE)` 不触发关闭回调），不触发开启、步进、`mergeLoci` 或诊断回调，并冻结全部计数器与缓冲状态。

**核心性质**

- **控制体持仓密封与关闭解封**：控制体 `OUT(concept)` 结算遵循两项缓冲规则：

  1. 以 $B_{\text{eff}} = 0$ 开启并保持开放时，本步切片量为 $0$，全部缓冲 `Q` 保持密封，不修改计数器或下游队列，本步不再重复步进该信道；
  2. 在 `outChannelStream` 中请求关闭后信道转闭且缓冲清零；零切片关闭时零吸收，全部密封缓冲 `Q` 以 `PULSE` 流态解封进入 `MATCH` 与 `REST`。
- **Stage 2 控制体 `OUT` 结算轨迹**：每次 `OUT(concept)` 结算按剩余单步有限容量切片 $\Delta q = \min(Q, \max(0, B_{\text{eff}}\Delta\tau - \text{dischargedThisTick}))$（$B_{\text{eff}} = +\infty$ 时为 $Q$），预分流 `FLOW` 后发出 1 次 `outChannelPulse`（`PULSE` 且 $B_{\text{eff}} = +\infty$）或 `outChannelStream`，按序跟以可选钳制诊断、可选终端 `OUT(NONE)` 溢出以及关闭时的 `outChannelClose`（`outChannelPulse` 恒以 `DEPLETED` 关闭，`outChannelStream` 请求关闭时以 `BY_WORLD` 关闭）；保持 `inLocus` 不变、更新 `outLocus`，将 `absorbed` 递增钳制后的 `consumed` 并将 `dischargedThisTick` 递增 $\Delta q$。

> **形式化证明**：[`OGMR.engine_cancelRun_exact_trace` 及 2 条性质定理 → verification.zh-CN.md#proof-lifecycle_cancel_wake](verification.zh-CN.md#proof-lifecycle_cancel_wake)

### 不可拒收终端耗散汇、状态守卫与越界钳制

连续未处理耗散按流来源合并并在 Stage 2 末每汇每步至多发出 1 次只读 `outChannelStream`；离散未处理脉冲直接发出 1 次只读 `outChannelPulse`。两者均不调用 `outChannelOpen` 或 `outChannelClose`，忽略任何响应并清空待刷出量。

**核心性质**

- **终端耗散汇返回值无关性**：无论适配器在 `OUT(NONE)` 的 `outChannelPulse` / `outChannelStream` 回调中返回何种响应，核心的信道 ID 分配与耗散汇状态均不受影响。
- **离散终端耗散单事件轨迹**：正量离散未处理耗散直接发出 1 次 `conceptId = none` 的 `outChannelPulse` 回调（不触发 `outChannelOpen` 或 `outChannelClose`），单调递增信道 ID 且不写入持久耗散表。
- **持久耗散汇合并刷新**：Stage 2 末的持久耗散汇刷新忽略适配器响应，为每条有正待刷出量的开放耗散汇发出 1 次 `conceptId = none` 的 `outChannelStream` 回调，不触发其他回调。
- **漏出与丢弃的 `unhandled` 记账**：LIF 正衰减漏出与未处理/微尘丢弃均累加至对应测度的 `unhandled` 计数列。
- **状态校验与终态拒绝**：负步长返回 `INVALID_ARGUMENT`；终态实例（`FINISHED` 或 `CANCELLED`）拒绝 `Step` 与 `Cancel` 并无副作用返回 `INVALID_STATE`；活跃实例正常执行。
- **转换损耗的有效时长**：每跳转换分别报告本跳损耗；对连续输入，持久耗散汇取有效时长与可用窗口的较小值，刷新时取同一汇累计待处理时长的最大值。
- **路由余量与微尘截断的有效时长**：路由器的未分配余量与微尘截断均送往对应流键的耗散汇；连续输入按裁剪后的有效时长参与刷新最大时长计算。
- **受阻 `OUT` 输入与终端信道复用**：受阻输入移除队首令牌而不触发概念回调，且 `OUT(NONE)` 从不调用 `outChannelOpen` 或 `outChannelClose`：正量连续回流直接分配或复用 `REST` 耗散汇并按有效时长裁剪；正量离散脉冲直接发出单次只读 `outChannelPulse`（`conceptId = none`），不触发开启或关闭回调。
- **受阻 `OUT` 优先于微尘截断**：令牌提升合并后，受阻 `OUT` 队首令牌的处理优先于微尘截断，直接移除队首令牌且不打开或步进概念信道。
- **位置隔离（`inLocus ⊥ outLocus`）**：上下游位置上下文保持分离：

  1. 开启或步进 `IN` 与 `OUT(concept)` 信道时，无论回调返回何种 `newOutLocus`，均不修改信道的上游 `inLocus`；
  2. 续充连续 `OUT(concept)` 信道仅更新 `inLocus`，不覆盖世界已设置的自定义 `outLocus`。
- **命中增益归一化与比值不变**：非负命中增益之和不超过 $1$ 时原样保留；超过 $1$ 时按比例归一化至总和为 $1$，保持任意两项增益比值不变（$g_i' g_j = g_j' g_i$）。
- **Stage 1 `IN` 供给钳制与流入记账**：任意步长下，`IN` 信道的供给量均钳制至 `[0, budget]`（$\Delta\tau = 0$ 时 `budget = 0`，否则为 $B_{\text{eff}}\Delta\tau$），`inflow` 递增钳制后的供给量且零供给不注入令牌；多入口步进不减少任何测度的累计流入。
- **`BANDWIDTH_CLAMPED` 触发条件**：在 `inChannelOpen` 或 `outChannelOpen` 中，发出 `BANDWIDTH_CLAMPED` 诊断当且仅当提交的有限带宽小于 $0$（此时钳制为 $0$，即密封持仓）。
- **`SUPPLIED_CLAMPED` 触发条件**：在 Stage 1 `IN` 步进中（含 $\Delta\tau = 0$），发出 `SUPPLIED_CLAMPED` 诊断当且仅当提交的供给量小于 $0$ 或超出本步 `budget`。
- **`ACTIVATION_LIMIT_HIT` 触发条件**：发出 `ACTIVATION_LIMIT_HIT` 诊断当且仅当单步激活额度耗尽且仍有未完成的就绪波任务。
- **`OUT` 步进两项钳制诊断条件**：对 `OUT(concept)` 单步结算（`outChannelPulse` / `outChannelStream`）中的 `CONSUMED_CLAMPED` 与 `MATCH_GAIN_CLAMPED` 按固定顺序给出各自的充要触发条件。

> **形式化证明**：[`OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick` 及 16 条性质定理 → verification.zh-CN.md#proof-lifecycle_firewall](verification.zh-CN.md#proof-lifecycle_firewall)

---

## 5. 世界建模参考场景（非规范示例）

> **非规范示例**：以下七组场景仅用于说明如何组合运用第 1–4 节的规则，不属于规范要求。

### 5.1 场景速查表

| 参考场景 | 图与信道机制 | 验证结果 |
|---|---|---|
| **转换菱形与限流传感** | 最优路由 `fire → mana → ice`、持久 `StreamKey`、有限内部管道 $B < I$ 与开窗带宽限流（$B_{\text{eff}} = 4$） | 无节流 `outChannelPulse` 与大 $B_{\text{eff}}$ `outChannelStream` 一致；$1\times 1, 2\times 0.5, 4\times 0.25$ 及 $\Delta\tau = 0$ 切步恒等。 |
| **弹道载体、穿透与脉冲/流对偶** | 同一 `ballistic` 概念在 `PULSE`（$B_{\text{eff}} = 10$ 火球）与 `CONTINUOUS`（$B_{\text{eff}} = +\infty$ 火焰喷射）间切换，含 `FLOW` 光环、`MATCH` 穿透与 `REST` 引爆 | 裸弹道、多目标穿透、最大射程、部分阈值引爆与同概念脉冲/连续流对偶均满足守恒（合计 100）。 |
| **密封控制体托管** | 共享 LIF 池（$\Theta = 100$）→ 零带宽持仓控制体（$B_{\text{eff}} = 0$，开放）直至结算或关闭 | 持仓期保持密封；成交（`100`）、比例退款 `(60, 40)` 与筹款不足死态刷出（`60`）均已验证。 |
| **蓄能激光与步内跨阈** | `.lif`（$\Theta = 30, \gamma = 0.1$）→ 有限管道（$B = 10$）→ `OUT`（`FIXED` vs `EXACT_SUBSTEP`） | 推导 `topologyBandwidth = 10`；`IN` 关闭后继续排空；跨空管保持单信道（`opens = 1`）。 |
| **收缩反馈回声环** | 分流路由器 `N_A`（$w = 1/2$ 至 `N_Pulse`；$w = 1/2, B = 20$ 至 LIF `N_B`，$\Theta = 10, \gamma = 0$，并回馈至 `N_A`） | 回声序列 `[50, 5, ..., 5]`（`absorbed = 95`），Stage 3 自动刷出死态余量（`unhandled = 5`）。 |
| **可逆护盾、破碎与回滚** | 开窗设定 $B_{\text{eff}} = 10$ 按 $\min(Q, 10\cdot\Delta\tau)$ 切片持续维持 + 零消耗击碎关闭 `REST` 反噬 vs `Cancel` 回滚 | 自然耗尽（`0` 反噬）、击碎关闭（`30` 反噬）与 `Cancel` 回滚（`upkeep = 20`、`0` 反噬）均已验证。 |
| **双源符合门与稳态漏出抑制** | 双源（`spirit` + `lifespan`）→ 共享漏积分门（$\Theta = 90, \gamma = 0.5$） | 单源连发受稳态上界阻断（`0`）；错峰 $\Delta t = 0.5$ 触发（`90`），$\Delta t = 5$ 漏出归零。 |

> **相关通用定理与示例证明索引**：[verification.zh-CN.md#backing-examples](verification.zh-CN.md#backing-examples)

### 场景 1：多测度转换菱形与限流连续传感

**拓扑与机制**：三测度词典（`mana`、`fire`、`ice`）经最优路径 `fire → mana → ice` 驱动世界传感节点，`MATCH` 连至 `shock`，`REST` 连至 `heat`，`heat` 的 `REST` 再连至 `nova`。

**验证结果**：
- 无节流 `outChannelPulse`（$B_{\text{eff}} = +\infty$）与大有限带宽 `outChannelStream`（$B_{\text{eff}} = 10^6/\text{s}$）结果一致（`shock = 56`、`heat = 14`、`nova = 3`、`unhandled = (21/2 mana, 3 fire, 1 ice)`，`held = 0`）；
- 连续供给（`10·dTau`）跨步复用单一持久信道，不会反复开关；
- 开窗限流（$B_{\text{eff}} = 4$）在 $1\times 1.0$、$2\times 0.5$、$4\times 0.25$ 及穿插 $\Delta\tau = 0$ 调度下产出一致的世界状态与 `held = 6`。

> **示例证明**：[`OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact` → verification.zh-CN.md#proof-ex1](verification.zh-CN.md#proof-ex1)

### 场景 2：弹道载体、多目标穿透与脉冲/连续流对偶

**拓扑与机制**：同一 `ballistic` 概念在 `outChannelOpen` 依据图推导的 `flowKind` 自动分化行为：经 `.lif` 触发的 `PULSE` 设为 $B_{\text{eff}} = 10$ 成为弹道火球，直接来自 `IN` 的 `CONTINUOUS` 保持 $B_{\text{eff}} = +\infty$ 成为连续火焰喷射。弹道火球以 `FLOW` 驱动治疗光环、`MATCH` 驱动穿透、`REST` 驱动引爆或自环，并在持久 `outLocus` 上更新轨迹。

**验证结果**：
- 多目标穿透与单节点自环：维持 `heal = 8`、`propel = 12`，通过 `outChannelPulse` 对两名目标分别造成 `36` 与 `44` 伤害（合计 `100`，关闭距离 `40`）；
- 裸弹道火球：推进消耗 `9`、尾迹火花 `4`（复用单一连续 `OUT(NONE)` 流）、撞墙通过 `outChannelPulse` 释放 `87`（合计 `100`，自然 `FINISHED`）；
- 最大射程与部分阈值引爆：飞行期间密封余量缓冲，关闭时释放剩余能量；
- 同概念对偶：无 `.lif` 直连触发 `CONTINUOUS` 火焰喷射（`flameJetDmg = 100`），加 `.lif` 触发 `PULSE` 弹道火球。

> **示例证明**：[`OGMR.Examples.Ex2.ex2b_piercing_verified` → verification.zh-CN.md#proof-ex2](verification.zh-CN.md#proof-ex2)

### 场景 3：控制体持仓托管（零带宽密封）与延迟结算

**拓扑与机制**：两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\Theta = 100$），进入控制体托管节点 `escrow`。`outChannelOpen` 显式设置 $B_{\text{eff}} = 0$ 将全部 `100` 密封在缓冲内；成交或取消时在 `outChannelStream` 中请求关闭，将缓冲解封进入 `MATCH` 或 `REST`。

**验证结果**：
- 两路出资经单次 `mergeLoci` 合并位置权重，持仓期间 `held = 100` 保持密封，不提前支付；
- 成交结算：携 `matchList` 关闭，将全部 `100` 支付给收款方 C；
- 取消退还：无命中关闭后按 `(60, 40)` 比例退还出资方 A 与 B；
- 筹款不足：入口关闭后未达阈值的死态余额 `60` 自动刷回出资方 A。

> **示例证明**：[`OGMR.Examples.Ex3.ex3_all_three_scenarios_verified` → verification.zh-CN.md#proof-ex3](verification.zh-CN.md#proof-ex3)

### 场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）

**拓扑与机制**：二节点图（`N_Charge` 具 $\Theta = 30, \gamma = 0.1$，经有限带宽管道 $B = 10$ 连至 `N_Laser`）演示自动边界推导、`topologyBandwidth`、流持久化与步内跨阈。

**验证结果**：
- 核心为 `IN` 与 `N_Laser` 推导出 `topologyBandwidth = 10`，适配器按 `15/s` 动态供给；
- 第 4 步关闭 `IN` 后实例保持 `ACTIVE` 直至管道排空全部 `30` 单位能量（`laserOpens = 1`，跨空管不会反复开关）；
- `EXACT_SUBSTEP` 模式下，步内跨阈时刻 $\tau_0 \in (0, 1)$ 将剩余时长 `1 - τ₀` 向下游传播（$0 < \text{emitted} < 10$），与 `FIXED` 模式（`emitted = 10`）对照并保持精确守恒。

> **示例证明**：[`OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified` → verification.zh-CN.md#proof-ex4](verification.zh-CN.md#proof-ex4)

### 场景 5：收缩反馈回声环与死态刷出

**拓扑与机制**：自动入口路由器 `N_In` 向反馈分流节点 `N_A` 注入初始 `100` 魔力脉冲；`N_A` 将一半送往 `N_Pulse`，另一半经有限带宽管道（$B = 20$）送入零漏率 LIF 累积器 `N_B`（$\Theta = 10, \gamma = 0$）并回馈至 `N_A`，形成衰减回声序列。

**验证结果**：
- 输出脉冲序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；
- 末次发放后剩余的次阈值存量（`5` 单位）在无活跃上游后由 Stage 3 刷出（`unhandled = 5`、`held = 0`）并转入 `FINISHED`。

> **示例证明**：[`OGMR.Examples.Ex5.ex5_echo_feedback_verified` → verification.zh-CN.md#proof-ex5](verification.zh-CN.md#proof-ex5)

### 场景 6：可逆维持护盾、破碎反噬与取消回滚

**拓扑与机制**：可逆魔法护盾（`arcane_shield`）在 `outChannelOpen` 设定有效带宽 $B_{\text{eff}} = 10$，使核心在激活期按 $\min(Q, 10\cdot\Delta\tau)$ 从 `50` 魔力池切片并持续消耗维持费，`REST` 出口连接反噬节点（`shatter_nova`）。

**验证结果**：
- 自然耗尽：支付全部 `50` 维持费，以 `DEPLETED` 关闭并撤销护盾，触发 `0` 反噬；
- 外部击碎：在 $t = 2$（无论 $\Delta\tau = 0$ 还是 $\Delta\tau = 1$）以零消耗请求关闭，支付 `20` 维持费并撤销护盾，将剩余 `30` 解封导向反噬伤害；
- 显式 `Cancel`：立即以 `CANCELLED` 关闭撤销护盾，不触发步进回调与反噬。

> **示例证明**：[`OGMR.Examples.Ex6.ex6_reversible_modulation_verified` → verification.zh-CN.md#proof-ex6](verification.zh-CN.md#proof-ex6)

### 场景 7：双源符合门、稳态漏出抑制与时间窗激活

**拓扑与机制**：两路独立测度来源（`spirit` 与 `lifespan`）转换汇聚至共享漏积分符合门（$\Theta = 90, \gamma = 0.5$）并驱动召唤节点。

**验证结果**：
- 双源符合时间窗：两路在窗内错峰到达（$\Delta t = 0.5\text{ s}$）跨阈触发召唤（`energy = 90`，合并溯源 `["spirit", "lifespan"]`）；间隔过宽（$\Delta t = 5\text{ s}$）则衰减至阈值以下（`0`）；
- 单源频率抑制：离散递推上界（始终 $\le 59 < 90$，对应连续稳态上界 $I / \gamma < \Theta$）保证仅反复灌注 `spirit` 不会触发召唤。

> **示例证明**：[`OGMR.Examples.Ex7.ex7_coincidence_summon_verified` → verification.zh-CN.md#proof-ex7](verification.zh-CN.md#proof-ex7)

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.0.0`；基础公理：`propext`, `Classical.choice`, `Quot.sound`）从 Lean 4 形式化源码自动生成。*
