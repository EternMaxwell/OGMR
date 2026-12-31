# OGMR 运行时语义规范（v1.0）

> Tier 1 — 表面流图、边界信道、四阶段步进与参考场景

本文档规定 OGMR 如何编译有向流图、如何按离散步长 $\Delta\tau \ge 0$ 推进演化，以及如何通过边界信道与外部宿主世界交换守恒测度。

连续数学基础见 [theory.zh-CN.md](theory.zh-CN.md)，语言无关接口见 [interface.zh-CN.md](interface.zh-CN.md)，原生二进制 ABI 见 [c-api.zh-CN.md](c-api.zh-CN.md)，Lean 4 证明见 [verification.zh-CN.md](verification.zh-CN.md)。

## 目录

- [1. 基本概念](#1-基本概念)
- [2. 流图校验、Core IR 降阶与拓扑带宽](#2-流图校验core-ir-降阶与拓扑带宽)
- [3. 信道标识、世界—适配器边界与 Locus 几何](#3-信道标识世界适配器边界与-locus-几何)
- [4. 四阶段步进流水线与守恒生命周期](#4-四阶段步进流水线与守恒生命周期)
- [5. 世界建模参考场景（非规范）](#5-世界建模参考场景非规范)

---

## 1. 基本概念

一次 OGMR 执行将已编译的有向流图与宿主世界耦合，核心包含四个部分：

- **流图（Flow Graph）**：由类型化节点（无状态路由器、带阈值 LIF 累积器、世界动作节点）与带权、容量受限的内部边构成的有向多重图。
- **边界信道（`IN`、`OUT(concept)`、`OUT(NONE)`）**：运行时与宿主世界的交互边界——外部供给入口（`IN`）、控制体动作信道（`OUT(concept)`）以及不可拒收耗散汇（`OUT(NONE)`）。
- **Locus 上下文隔离（`inLocus ⊥ outLocus`）**：每条边界信道将只读的上游到达 Locus 上下文（`inLocus`）与世界自行维护的持久输出上下文（`outLocus`）分开保存。
- **四阶段步进（$\Delta\tau \ge 0$，Stage 0–3）**：**Stage 0** 于首步开启自动 `IN` 信道、复位单步排放计数器（$D \leftarrow 0$）与可用窗口（$t_{\text{avail}}$），并解算残留工作与已达阈值的 LIF；**Stage 1** 收集 `IN` 供给（`CONTINUOUS`）、施加 `FIXED` 模式 LIF 衰减（$\Delta\tau > 0$）并解算零延迟输入级联；**Stage 2** 按因果波次序推进有限带宽管道（$\Delta\tau > 0$）与 `OUT(concept)` 控制体（离散 `OUT(NONE)` 溢出到达即耗散）、解算剩余级联与 `EXACT_SUBSTEP` 尾部 LIF 衰减（$\Delta\tau > 0$）、刷新按流来源合并的连续 `OUT(NONE)` 汇并检查激活上限（`diagnostic`）；**Stage 3** 关闭已排空信道、检查保活条件并在终止时刷出不可达死态余量。

```text
┌────────────────────────────── 宿主世界 W（inLocus ⊥ outLocus）──────────────────────────────┐
│                                                                                               │
│ Stage 0: 初始化与准备                                                                         │
│   首步开启自动 IN（inChannelOpen, B_eff）-> 步初复位（D <- 0, t_avail）                       │
│   -> 解算残留工作与已达阈值 LIF 的初始级联                                                    │
│                                                                                               │
│ Stage 1: 外部流入与输入级联                                                                   │
│   inChannelStep（CONTINUOUS 供给 ∈ [0, budget]）-> FIXED 模式 LIF 衰减（Δτ > 0）              │
│   -> 零延迟输入级联                                                                           │
│                                                                                               │
│ Stage 2: 因果波、控制体结算与耗散汇刷新                                                       │
│   凝聚 DAG 波：IntBuf（Δτ > 0）与 OUT(concept) 按 t_avail / D 切片                            │
│     -> outChannelPulse（PULSE, B_eff=+∞）或 outChannelStream（CONTINUOUS / 有限 B_eff）       │
│     -> 离散 OUT(NONE) 到达即经只读 outChannelPulse 耗散                                       │
│   -> 剩余级联 -> EXACT_SUBSTEP 尾部 LIF 衰减（Δτ > 0）                                        │
│   -> 连续 OUT(NONE) 逻辑合并刷新（outChannelStream）-> 激活上限检查（diagnostic）             │
│                                                                                               │
│ Stage 3: 排空关闭与终止                                                                       │
│   关闭已排空 OUT(concept)（DEPLETED；连续信道仅在 Δτ > 0 时关闭）                             │
│   -> 空 OUT(NONE) 汇退场 -> 保活检查与死态刷出 -> FINISHED                                    │
└───────────────────────────────────────────────────────────────────────────────────────────────┘
```

### 1.1 边界信道角色

| 信道角色 | 生命周期与行为 | 结算与关闭 |
|---|---|---|
| `IN` 供给信道（无概念，恒为 `CONTINUOUS`） | 由无概念零入度节点推导；首步按规范拓扑序经 `inChannelOpen` 开启（携带 `entryIndex`、`entryCount`、`topologyBandwidth` 与 `inLocus`），并通过 `inChannelStep` 接收连续外部供给。 | 有效带宽 $B_{\text{eff}} \in [0, +\infty]$（默认 $+\infty$；$< 0$ 钳制为 $0$ 并报告 `BANDWIDTH_CLAMPED`）将单步供给限制在 `[0, budget]`（$\Delta\tau = 0$ 时为 $0$，否则为 $B_{\text{eff}}\Delta\tau$；`SUPPLIED_CLAMPED`）；经 `inChannelClose` 关闭（`BY_WORLD` 或 `CANCELLED`）。 |
| `OUT(concept)` 控制体信道（携带概念） | 经 `outChannelOpen` 以图推导的 `FlowKind`（`CONTINUOUS` 或 `PULSE`）与隔离的 `inLocus`/`outLocus` 开启。`CONTINUOUS` 流按 `StreamKey` 复用信道；`PULSE` 交付每次开启独立信道。 | 在 $B_{\text{eff}} = +\infty$ 时切片 $\Delta q = Q$，在 $B_{\text{eff}} < +\infty$ 时切片 $\Delta q = \min(Q, \max(0, B_{\text{eff}} t_{\text{avail}} - D))$（$B_{\text{eff}} = 0$ 保持 $Q$ 密封；见第 3.2 节），预分流 `FLOW`，并以钳制后的 `consumed` 与归一化 `MATCH` 份额结算 `outChannelPulse`（`PULSE`，$B_{\text{eff}} = +\infty$）或 `outChannelStream`。排空（`DEPLETED`）、关闭（`BY_WORLD`：流关闭时解封 $q_{\text{after}}$，开启拒收时导向 `REST`）与取消（`CANCELLED`）均使 `outChannelOpen` 与 `outChannelClose` 1:1 配对。 |
| 终端 `OUT(NONE)` 耗散汇（无概念） | 收集次马尔可夫余量、转换损耗、LIF 漏出、未连边 `MATCH`/`REST` 溢出及 Stage 3 死态刷出；从不调用 `outChannelOpen` 或 `outChannelClose`。 | 离散汇直接发出 `outChannelPulse`；连续汇在 Stage 2 末按流来源每步执行 1 次逻辑合并 `outChannelStream` 刷新。只读且不可拒收：不可消耗、路由 `MATCH`/`REST`、修改 `outLocus` 或关闭。 |

### 1.2 连续理论与离散运行时对应关系

| Tier 0 连续原语 | Tier 1 离散实现 | 等价性与误差界 |
|---|---|---|
| 保守传输管（$B \in (0, +\infty]$） | 零延迟边（$B = +\infty$）在因果级联（Stage 0–2）中同步解算；有限带宽管道（`IntBuf`，$B < +\infty$）在 Stage 2 推进。 | 常定流入下采用先注水后切片（`Refill-Then-Slice`），变速率流入偏差界为 $(I_{\max} - I_{\min})\Delta\tau$；零延迟环须满足收缩条件（$< 1$）。 |
| 开放系统边界流入通量 $J_{\text{in}}(t)$ | 由无概念零入度节点自动推导 `IN` 信道，首步按规范拓扑序作为 `CONTINUOUS` 流开启，隔离 `inLocus` 与 `outLocus`（$x_{\text{in}} \perp x_{\text{out}}$）。 | 跨每一步（$\Delta\tau \ge 0$）守恒全部注入供给。`inChannelOpen` 设置 $B_{\text{eff}} \in [0, +\infty]$（默认 $+\infty$；$< 0$ 钳制为 $0$ 并报告 `BANDWIDTH_CLAMPED`）或即时关闭（`BY_WORLD`）；`inChannelStep` 将供给钳制至 `[0, budget]`（$\Delta\tau = 0$ 时为 $0$，否则为 $B_{\text{eff}}\Delta\tau$；`SUPPLIED_CLAMPED`）并可选择关闭（`BY_WORLD`）。 |
| 控制体三出口边界算子（$\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$） | `OUT(concept)` 信道经 `outChannelOpen` 以图推导的 `FlowKind`（`CONTINUOUS` 或 `PULSE`）开启，并隔离 `inLocus` 与 `outLocus`。核心在 $B_{\text{eff}} = +\infty$ 时切片 $\Delta q = Q$，在 $B_{\text{eff}} < +\infty$ 时按当前可用窗口 $t_{\text{avail}} \le \Delta\tau$ 与本步先前累计排放量 $D$ 切片 $\Delta q = \min(Q, \max(0, B_{\text{eff}} t_{\text{avail}} - D))$（同一步后续续充可将 $t_{\text{avail}}$ 扩展至多 $\Delta\tau$；见第 3.2 节），预分流 `FLOW`，并派发 `outChannelPulse`（`PULSE` 且 $B_{\text{eff}} = +\infty$，无 $\Delta\tau$）或 `outChannelStream`（`CONTINUOUS` 或有限 $B_{\text{eff}}$）。 | 每步对任意钳制后的 `consumed`（位于 `[0, budget]`）与归一化 `MATCH` 增益守恒，并在有限带宽（$B_{\text{eff}} < +\infty$）下保证单步总排放满足 $D \le B_{\text{eff}} t_{\text{avail}} \le B_{\text{eff}} \Delta\tau$（同一步后续续充扩展 $t_{\text{avail}}$ 时仅解锁增量余量 $B_{\text{eff}} t_{\text{avail}} - D$）；$B_{\text{eff}} = 0$ 在开放期间保持 $Q$ 密封。在 `outChannelOpen` 即时关闭时保留 `FlowKind` 并导向 `REST`；经 `outChannelStream` 关闭时将正余量 $q_{\text{after}}$ 以 `PULSE` 分布解封至 `MATCH` + `REST`，关闭误差为 $O(\Delta\tau)$。 |
| 开放系统守恒补集 / 耗散通量 $\Phi_{\text{diss}}(t)$ | 终端 `OUT(NONE)` 耗散汇（无概念）从不调用 `outChannelOpen` 或 `outChannelClose`：离散汇直接发出 `outChannelPulse`，连续汇在 Stage 2 末按流来源每步执行 1 次逻辑合并 `outChannelStream` 刷新。 | 保证 `FINISHED` 时以 `held = 0` 闭合全局守恒；适配器仅只读观测 `(inLocus, outLocus)`，不可消耗、拒收、添加命中、修改 `outLocus` 或关闭。 |
| 连续 LIF 累积器（$\text{decay}(\gamma t)$ 与首次跨阈 $\tau_0$） | 核心 LIF 节点按可插拔正单调 `DecayModel` 演化，支持 `FIXED` 与 `EXACT_SUBSTEP` 跨阈模式及尺度不变的 `quantumEpsilon` 微尘刷出。 | 保持非负守恒与单调阻尼（有理参考 `DecayModel` 的局部四阶截断界 $\le (\gamma\Delta\tau)^4 / 24$）。在 `EXACT_SUBSTEP` 下，当 $\Delta\tau > 0, I > 0, \gamma > 0$ 且跨阈在端点间被夹住时，32 步有理二分将步内跨阈夹逼在 $\Delta\tau / 2^{32}$ 内（当 $\gamma = 0, \Delta\tau > 0, I > 0$ 时解析求解跨阈），并传播剩余窗口 $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$。 |
| 多级连续系统同步耦合 | Stage 2 按凝聚 DAG 因果波次序调度（沿连接不同 SCC 的正权重边满足 `OutCh(u) < IntBuf(u→v) < OutCh(v)`）。有限带宽管道每正步至多步进一次，有限带宽控制体强制累计排放 $\le B_{\text{eff}} t_{\text{avail}}$，已排空收缩环同步迭代。 | 保持二级常定流入管道半群不变性及 `maxActivationsPerStep` 下的确定性循环上界。零时长步进（$\Delta\tau = 0$）提供零有限带宽传输容量（不执行内部管道转移），仍向开放 `IN` 信道交付零预算步进并响应瞬时工作与显式关闭，同时保护连续 `OUT(concept)` 信道免于常规 Stage 3 排空关闭。 |

> **形式化证明索引**：[verification.zh-CN.md#backing-runtime](verification.zh-CN.md#backing-runtime)

---

## 2. 流图校验、Core IR 降阶与拓扑带宽

### 表面流图与静态校验

表面流图是由类型化节点与带权、容量受限的内部边构成的有向多重图 $G = (V, E)$；外部 `IN` 与 `OUT` 边界直接由节点定义与图拓扑推导：

- 每个节点指定测度、激活阈值 $\Theta \ge 0$、漏率 $\gamma \ge 0$、可选世界概念及概念参数；
- 每条内部边连接 $V$ 内两个节点，携带权重、容量带宽 $B \in (0, +\infty]$ 及可选出口类别；
- 无概念内部节点省略出口类别；绑定概念的世界动作节点将出边划分为三个互斥出口：`FLOW`（静态预分流）、`MATCH`（目标耦合）与 `REST`（余量补集）。

**核心性质**

- **拒绝非正内部带宽**：结构图校验与可执行图校验均拒绝包含非正有限带宽内部边（$b \le 0$）的流图，确保每条内部边具备 $B \in (0, +\infty]$ 的容量，避免出现停滞的零容量内部管道。
- **参数个数与概念白名单校验**：通过静态校验的流图中，每个节点均满足 $\Theta \ge 0$ 与 $\gamma \ge 0$；无概念节点参数列表为空；世界动作节点的参数个数与词典概念一致，且测度落在概念允许白名单内。
- **零延迟子图收缩条件**：考虑由离开内部节点或世界动作节点 `FLOW` 出口、且满足正权重与无穷带宽的边构成的零延迟子图 $G_0$。静态校验检查 $G_0$ 中每条非空闭合通路的累计权重与转换率乘积均 $< 1$，在编译期拒绝非收缩（增益 $\ge 1$）无穷带宽环。当 $G_0$ 无环时，该检查自动通过，且 $G_0$ 中任意有向通路长度均小于 $|V|$。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-core_surface_graph](verification.zh-CN.md#proof-core_surface_graph)

### 三变体 Core IR 与降阶规则

编译阶段在执行前将合法表面流图降阶为三种 Core IR 节点变体：

1. **路由器（Router）**：无状态零阈值内部路由节点（$\Theta = 0$，无概念）；
2. **LIF 累积器（LIF Accumulator）**：有状态漏积分发放节点（$\Theta > 0, \gamma \ge 0$）；
3. **世界动作节点（`OUT`）**：零阈值外部动作节点，携带钳制后的概念参数与推导出的拓扑带宽。

同时具备阈值累积（$\Theta > 0$）与世界概念的表面节点降阶为相连的两个 Core IR 节点：一个 LIF 累积器经单位权重、无穷带宽边连接至一个世界动作节点。

起终点与出口相同的无穷带宽平行边在首条边位置合并为单条累加权重的边；有限带宽管道各自保留独立缓冲。

**核心性质**

- **良类型降阶与次马尔可夫权重界**：每张通过静态校验的流图均在执行前降阶为良类型 Core IR：每条内部边具备正带宽 $B \in (0, +\infty]$、非负权重、唯一边 ID 与合法转换路由；各节点（以及动作节点的各出口）出边权重和均 $\le 1$；动作节点测度符合概念白名单且参数个数匹配、落在词典合法区间内；可执行图至少包含一个自动 `IN` 入口。
- **零阈值无概念节点降阶为路由器**：任意无概念且阈值为零（$\Theta = 0$）的节点，无论漏率 $\gamma$ 为何，均降阶为同测度的无状态路由器。
- **图同构等变的自动 `IN` 入口顺序**：可执行图中每个无概念且内部入度为 $0$ 的内部节点均自动成为 `IN` 入口。编译期依据图结构、测度、概念、权重与带宽推导规范拓扑签名对其进行排序，签名相同时按原始节点插入顺序确定性决胜。在任意使各自动 `IN` 入口签名互异的图同构下，规范入口列表等变对应，降阶后的入口测度序列一致，Stage 0 开启的 `IN` 信道测度顺序相同。
- **无穷带宽平行边细分下的降阶等价**：将一条无穷带宽边拆分为总权重相同的相邻平行边后，降阶得到的内部边列表与边 ID 保持不变；只要表面自动 `IN` 顺序不变，降阶后的 Core IR 即相同，适配器观察到的执行与回调轨迹（含 `mergeLoci` 加权输入）也相同。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-core_ir_lowering](verification.zh-CN.md#proof-core_ir_lowering)

### 传递式拓扑瓶颈带宽

编译期跨无状态路由器推导只读、单位一致的拓扑带宽提示并在 `inChannelOpen` 与 `outChannelOpen` 时提供给适配器。适配器在开启时自定有效边界带宽 $B_{\text{eff}} \in [0, +\infty]$（默认 $+\infty$；显式 $0$ 创建密封持仓），并在 `inChannelStep`、`outChannelPulse` 与 `outChannelStream` 中上报供给或消耗：

- **自动 `IN` 入口**：$(0, +\infty]$ 内的下游传递排泄容量最大不动点。在各节点对活跃出边取 $\min(B_e, D_{\text{down}}) / w_e$ 之最小值，其中目标 $v$ 为无状态路由器时 $D_{\text{down}} = D(v) / R^*(m_u \to m_v)$，否则为 $+\infty$；
- **世界动作 `OUT` 节点**：$[0, +\infty]$ 内上游传递供给上限与下游 `FLOW` 传递排泄上限之最小值。每条来自 $u$ 的活跃入边至多贡献 $\min(B_e, w_e S(u)) \cdot R^*(m_u \to m_v)$，未限流时为 $+\infty$，无源纯路由器环收敛至 $0$。

**核心性质**

- **拓扑带宽界与参数钳制**：每张合法流图降阶后，自动 `IN` 入口均携带正拓扑带宽（$> 0$ 或 $+\infty$），世界动作节点携带非负拓扑带宽（$\ge 0$ 或 $+\infty$），且动作参数个数与概念一致并落在词典校验区间内。
- **不动点健全性与路由器串联不变性**：拓扑带宽编译满足不动点健全性与结构不变性。在任意合法图上，排泄容量求解器在每个槽位均达到正的最大不动点；供给容量求解器在无环路由器子图上达到最大不动点，并为无源路由器环赋予零供给。串入单位权重、同测度的无状态路由器不改变排泄与供给瓶颈容量；组合阈值概念节点经单位权重无穷带宽桥降阶后保持端到端拓扑带宽不变。
- **平行边线性叠加等价**：将两条权重为 $w_1, w_2 \ge 0$ 的相邻平行出边合并为权重 $w_1 + w_2$ 的单条边后，在次马尔可夫（$\sum w \le 1$）与归一化（$\sum w > 1$）两种情形下，总分配量、未分配余量、`FLOW` 总量与其余兄弟边份额均保持不变，合并边分得两原边份额之和。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-core_topo_bw](verification.zh-CN.md#proof-core_topo_bw)

---

## 3. 信道标识、世界—适配器边界与 Locus 几何

### 信道标识与连续流关联

`ChannelId` 是在所属执行实例内标识边界信道的纯值关联键。`0` 表示无信道；活跃信道按 `1, 2, 3, ...` 单调分配正整数 ID。连续输出信道同时绑定稳定流键 `StreamKey`，使同一连续流的后续交付跨步复用已开启的 `ChannelId`。

**核心性质**

- **非零且两两互异的信道 ID**：从任意满足 $\ge 1$ 的计数器出发，单调递增的逐执行实例分配产出所需数量的正整数、两两互异的 `ChannelId`，且均不与哨兵 `0` 冲突。
- **连续流 `StreamKey` 复用与命中槽位隔离**：匹配已有开放 `OUT(concept)` 信道节点、测度与流键的连续交付直接复用该信道而不再次发出 `outChannelOpen`，向其缓冲累加测度并保持世界自有的 `outLocus` 不变。已关闭信道或不同流键信道不会被另一条流复用。不同命中槽位索引（$i \ne j$）恒生成互异的下游流键与终端溢出键。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-adapter_channel_handle](verification.zh-CN.md#proof-adapter_channel_handle)

### 世界—适配器边界与图正交性

适配器定义了 OGMR 内核与任意目标世界 $W$ 及上下文空间 `Locus`（$x$）之间的边界。每个回调仅接收信道局部元数据（`channelId`、`inChannelOpen` 上的 `entryIndex`/`entryCount`、`flowKind`、`measureId`、`conceptId`、`params`、`topologyBandwidth`、`inLocus`、`outLocus` 与 `sourceTag`），使目标世界与内部图结构解耦。任何适配器回调均不暴露下游出口权重（`FLOW`、`MATCH` 或 `REST`）；`budget` 已预先扣除静态 `FLOW` 份额。边界钳制与激活上限通知通过 `diagnostic` 回调送达。

- **显式流态（`CONTINUOUS` 与 `PULSE`）**：`IN` 信道恒为连续流；LIF 累积器发放离散脉冲；有限带宽内部管道将流平滑为连续流；携未解封余量或脉冲来源关闭 `OUT(concept)` 信道时发出脉冲。
- **按带宽切片的边界信道**：`inChannelOpen` 与 `outChannelOpen` 设定有效信道带宽 $B_{\text{eff}} \in [0, +\infty]$（默认 $+\infty$；显式 $0$ 保持缓冲密封）、可选 `outLocus` 更新或即时关闭请求。在 `IN` 上，`inChannelOpen` 接收 0 基 `entryIndex` 与 `entryCount`，`inChannelStep` 接收的 `budget` 在 $\Delta\tau = 0$ 时为 $0$，否则为 $B_{\text{eff}} \cdot \Delta\tau$（无界时为 $+\infty$）。在 `OUT(concept)` 上，记 $t_{\text{avail}} \in [0, \Delta\tau]$ 为信道本步可用窗口（步初复位时对携带先前正缓冲的开放信道置为 $\Delta\tau$，否则置为 $0$，并在开启或续充时按到达令牌裁剪后的剩余步长扩展为 $\max(t_{\text{avail}}, \min(t_{\text{rem}}, \Delta\tau))$），记 $D \ge 0$ 为本步此前累计排放量。核心切片

  $$\Delta q = \begin{cases} Q & B_{\text{eff}} = +\infty, \\ \min(Q, \max(0, B_{\text{eff}} \cdot t_{\text{avail}} - D)) & B_{\text{eff}} < +\infty, \end{cases}$$

  在内部预分流 `FLOW`，并仅将扣除 `FLOW` 后的 `budget` $= (1 - W_{\text{flow}})\,\Delta q$ 交付给 `outChannelPulse`（瞬时 `PULSE` 且 $B_{\text{eff}} = +\infty$，无 $\Delta\tau$）或 `outChannelStream`（连续流及有限带宽载体）。当 $\Delta\tau = 0$ 时，有限带宽传输容量为 $0$，而无界瞬时工作与宿主显式关闭仍可执行。单次 `outChannelPulse` 或 `outChannelStream` 结算中返回的命中增益钳制至 $[0, +\infty)$，若单次回调内总和超过 $1$ 则按比例归一化（绝不跨多次回调累加归一化）。
- **排空与取消时的成对关闭**：自然终止与显式取消使每个已开启的 `IN` 与 `OUT(concept)` 信道与 `inChannelClose`、`outChannelClose` 1:1 配对。显式取消时，全部正持仓余量排空至 `cancelled` 账目列并通知可选的拓扑无关 `cancelResidual` 回调。
- **Locus 上下文隔离（$x_{\text{in}} \perp x_{\text{out}}$）**：`inLocus` 记录上游到达上下文，`outLocus` 为世界自有的输出上下文，可在开启与步进回复中经 `newOutLocus` 更新。未显式设置前 `outLocus` 默认跟随 `inLocus`；更新 `outLocus` 仅作用于输出分支，不修改 `inLocus`。终端 `OUT(NONE)` 交付只读观测两者而不修改信道状态。
- **不可拒收终端耗散**：`OUT(NONE)` 交付不经过 `outChannelOpen` 与 `outChannelClose`，直接抵达 `outChannelPulse`（离散溢出）或 `outChannelStream`（持久连续汇每流来源每步一次逻辑合并刷新），不携带概念 ID；适配器返回的任意回复字段均被忽略。

**核心性质**

- **耦合连续世界半群不变性**：考虑按二参数半群流演化的连续目标世界 $W$，与恒定消耗比例 $c_{\text{ratio}} \in [0, 1]$ 及归一化命中增益的开放带宽密封信道耦合。将任意区间切分为 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 保持终态世界、最终信道缓冲以及累计 `FLOW`、消耗量、各目标 `MATCH` 与 `REST` 总量不变，同时满足逐子步带宽合规性（$\le b \cdot \Delta\tau_i$）与开放系统守恒。
- **核心与世界契约联合可满足性**：静态图校验、降阶 Core IR 良类型性、初始执行与 `ChannelId` 不变式、对称且尺度不变的 Locus 合并以及未绑定概念的量纲一致性联合可满足。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-adapter_boundary](verification.zh-CN.md#proof-adapter_boundary)

### Locus 上下文空间与 $N$ 元合并律

多路测度流汇聚至共享标量池（LIF 累积器、有限带宽内部管道或连续 `OUT` 信道的到达上下文 `inLocus`）时，核心携正标量权重 $\{(x_i, w_i)\}_{i=1}^N$ 调用 `mergeLoci`。

三条性质共同约束 Locus 合并：

1. **权重尺度不变性（0 次齐次性）**：将全部权重同乘任意 $\lambda > 0$ 不改变合并结果：$M((x_1, \lambda w_1), \dots, (x_N, \lambda w_N)) = M((x_1, w_1), \dots, (x_N, w_N))$。全引擎单位缩放齐次性依赖此性质。
2. **可选置换对称性**：自定义 `mergeLoci` 实现可额外保持对加权输入顺序置换的不变性。
3. **默认最大权重首现选择器**：未提供自定义 `mergeLoci` 回调时，核心采用默认最大权重首现选择器，选取权重最大的条目并在权重相等时确定性取首次出现的条目（具备尺度不变性，平局时依赖输入顺序）。

**核心性质**

- **默认最大权重 Locus 选择**：对任意非空加权 Locus 列表，默认最大权重首现选择器返回属于输入列表且权重达到全局最大值的条目。
- **首现打破平局**：当首项条目在全部输入条目中达到最大权重时，默认最大权重首现选择器确定性地选择该首项。
- **$N$ 元 `mergeLoci` 调用次数**：向有限带宽内部管道缓存流入仅追加原始加权 Locus，不调用适配器回调。管道零排放时不调用合并回调；正排放（$\Delta q > 0$）以及任意池化 Locus 合并时，0 或 1 项正权重无需回调，2 项及以上正权重携完整正权重列表调用 1 次 `mergeLoci`。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-adapter_locus](verification.zh-CN.md#proof-adapter_locus)

### 未绑定概念的量纲一致性

测度白名单为空的概念可实例化在携带任意自定义测度与单位的节点上。为在单位缩放（$m \mapsto \lambda m, \lambda > 0$）下保持物理一致，实现未绑定概念的适配器对标量输出满足正一次齐次性：

- 在 `outChannelOpen` 中将 `topologyBandwidth` 按 $\lambda$ 缩放时，所选有效带宽按 $\lambda$ 缩放，而世界状态、`outLocus` 更新与关闭决策保持不变；
- 在 `outChannelPulse` 或 `outChannelStream` 中将 `budget` 按 $\lambda$ 缩放时，`consumed` 按 $\lambda$ 线性缩放，而世界状态、`outLocus` 更新、`matchList` 命中与增益及关闭决策保持不变。

**核心性质**

- **尺度不变适配器定律的可满足性**：采用默认最大权重首现选择器的线性直通适配器对任意未绑定概念与有理消耗比例 $k$ 同时满足尺度不变的 Locus 合并与正一次齐次性。
- **全引擎单位缩放齐次性**：将所有测度统一按任意 $\lambda > 0$ 缩放（$m \mapsto \lambda m$）在 `FIXED` 与 `EXACT_SUBSTEP` 两种模式下均与整套运行时引擎交换。相对微尘阈值（基于无量纲 `quantumEpsilon`）、边分配与控制体划分均按 $\lambda$ 线性缩放。任意满足尺度不变 Locus 合并的适配器均与其 $\lambda$ 缩放对应物规范配对，使单步、多步调度与取消产出相同的目标世界状态与按 $\lambda$ 缩放的执行状态。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-adapter_dimensional](verification.zh-CN.md#proof-adapter_dimensional)

---

## 4. 四阶段步进流水线与守恒生命周期

### 开放系统守恒账本与执行不变式

运行时为已编译词典中的每种测度 $m$ 维护六个累计非负边界与转换列（`inflow`、`convIn`、`convOut`、`absorbed`、`unhandled` 与 `cancelled`）。瞬时持仓（`held`）直接由节点累积器、有限带宽内部管道、开放输出信道缓冲与在途令牌实时求和计算：

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{cancelled}(m) + \text{convOut}(m)$$

每个执行实例由三项抽象运行时配置参数决定：

- `StepMode`（`FIXED` 或 `EXACT_SUBSTEP`）：选择对整步统一求值 LIF 累积与衰减（`FIXED`），或沿步内跨阈时刻与连续活动区间边界按时间顺序推进（`EXACT_SUBSTEP`）；
- `quantumEpsilon`（$\varepsilon \ge 0$）：无量纲相对微尘截断比，用于将至少经过 $|V|$ 次零延迟跳的次阈值环碎片及上游枯竭的次阈值 LIF 余量（低于参考尺度的 $\varepsilon$ 倍）刷出；
- `maxActivationsPerStep`：单步激活额度上限，限制同步级联与 Stage 2 派发次数；额度耗尽而仍有未完成任务时安全暂停本步并通过 `diagnostic` 发出 `ACTIVATION_LIMIT_HIT`，不破坏守恒。

**核心性质**

- **单步保持执行不变式**：每次步进均保持执行不变式：对照实时物理 `held` 的逐测度开放系统守恒、全部累积器/缓冲/待刷新耗散信道的非负性、已关闭输出信道缓冲归零，以及正整数无碰撞的 `ChannelId` 分配。
- **全局热力学李雅普诺夫界**：对任意已编译词典、降阶 Core IR 图、目标世界、任意适配器、配置与有限多步调度，词典的正 Bellman-Ford 估值 $V : M \to \mathbb{Q}_{>0}$ 对实时物理 `held` 强制成立全局热力学李雅普诺夫不等式：$\sum_{m \in M} V(m)(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{cancelled}(m)) \le \sum_{m \in M} V(m)\,\text{inflow}(m)$。系统内部与流出的估值加权测度总量永不超过估值加权流入总量。
- **累计账本计数器单调性**：五类原子记账转移（外部流入、终端未处理耗散、取消余量排空、世界动作结算与测度转换）在全部六个累计列（`inflow`、`absorbed`、`unhandled`、`cancelled`、`convIn`、`convOut`）上均单调不降。
- **首步前的初始执行状态**：首步开始前，已初始化的执行实例处于 `ACTIVE` 状态，不发出任何适配器回调且目标世界状态不变：自动 `IN` 入口尚未开启，无开放或缓冲信道，`ChannelId` 计数器自 `1` 起计，已记录 `runId` 与 `sourceTag`，且全部测度账本列初始化为零。
- **零残差取消守恒**：取消活跃执行实例会将全部物理持仓测度排空至零并原子转入 `cancelled` 账目列，同时保持其余账本列不变，使六列守恒方程以零物理残差闭合。
- **首步自动 `IN` 开启的幂等性**：首步完成初始化后，后续步的 Stage 0 自动入口开启为空操作（不再发出额外 `inChannelOpen` 回调，也不改变状态）；已开启的 `IN` 信道继续在每步通过 `inChannelStep` 参与演化。
- **自动 `IN` 开启轨迹与 Locus 隔离**：开启每条自动 `IN` 入口发出 1 次 `inChannelOpen` 回调，携带 0 基规范 `entryIndex`、入口总数 `entryCount`、推导出的只读 `topologyBandwidth` 与初始 `inLocus`。若回复给出负有限带宽，运行时通过 `diagnostic`（携 `sourceTag`）发出 `BANDWIDTH_CLAMPED` 并将有效带宽钳制为 $0$。若请求即时关闭，则携解析后的输出 Locus 发出 `inChannelClose(BY_WORLD)` 并标记信道关闭。新建信道将 `inLocus` 固定为初始 Locus、保存钳制后的有效带宽、将 `outLocus` 初始化为 `newOutLocus`（默认 `inLocus`），并将 `ChannelId` 计数器加 `1`。
- **Stage 1 `IN` 步进轨迹与钳制**：在任意步长 $\Delta\tau \ge 0$（含 `budget = 0` 的 $\Delta\tau = 0$）下步进开放 `IN` 信道时，发出 1 次携带 `inLocus`、`outLocus` 与带宽切片 `budget`（$\Delta\tau = 0$ 时为 $0$，否则为 $B_{\text{eff}} \cdot \Delta\tau$，无界时为 $+\infty$）的 `inChannelStep` 回调；当且仅当上报供给超出 $[0, \text{budget}]$（或无界时为负）时通过 `diagnostic` 发出 `SUPPLIED_CLAMPED`；当且仅当请求关闭时发出 `inChannelClose(BY_WORLD)`。该测度的累计流入增加钳制后的供给量，同时各信道的 `inLocus` 保持不变。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lifecycle_ledger](verification.zh-CN.md#proof-lifecycle_ledger)

### 四阶段步进流水线

每一步按非负时长 $\Delta\tau \ge 0$ 通过四阶段流水线推进活跃执行实例：

- **Stage 0（初始化与准备）**：若自动 `IN` 入口尚未开启，按规范拓扑序经 `inChannelOpen` 开启（接收可选有效带宽 $B_{\text{eff}} \in [0, +\infty]$、可选初始 `outLocus` 或即时关闭请求）；初始化完成后后续步跳过自动入口开启。复位单步信道步进标志、单步累计排放计数器（$D \leftarrow 0$）、节点衰减时钟及可用窗口 $t_{\text{avail}} \in [0, \Delta\tau]$（对携带先前正缓冲的开放 `OUT(concept)` 信道与正积压内部管道置 $t_{\text{avail}} = \Delta\tau$，其余置 $0$），清零待刷新 `OUT(NONE)` 累积量，并将跨步残留令牌的剩余时长截断至 $\Delta\tau$（其活动跨度同步截断至该剩余时长）。随后解算残留工作的初始零延迟级联，在待处理令牌消耗激活额度前优先发放已达阈值的 LIF 累积器。
- **Stage 1（外部流入与输入级联）**：在任意 $\Delta\tau \ge 0$（含 `budget = 0` 的 $\Delta\tau = 0$）下经 `inChannelStep` 步进每条开放 `IN` 信道，将上报的 `supply` 钳制至 $[0, \text{budget}]$（无界时 $[0, +\infty)$），以 `CONTINUOUS` 令牌将正量外部测度注入入口节点，并保持上游 `inLocus` 与世界自有 `outLocus` 隔离。在 `FIXED` 模式且 $\Delta\tau > 0$ 时施加整步 LIF 衰减，随后解算零延迟输入级联。
- **Stage 2（因果波、按带宽切片结算与耗散汇刷新）**：按凝聚 DAG 因果秩顺序推进就绪的有限带宽内部管道（仅 $\Delta\tau > 0$）与具正缓冲的开放 `OUT(concept)` 信道，每次派发后解算零延迟级联。内部管道在注水期累积加权 Locus，仅在正排放且至少存在两条正权重记录时调用 1 次 `mergeLoci`。每条 `OUT(concept)` 信道依据有效带宽 $B_{\text{eff}}$、可用窗口 $t_{\text{avail}} \in [0, \Delta\tau]$ 与本步先前累计排放量 $D$（依世界—适配器边界律）从缓冲 $Q$ 切片 $\Delta q$，内部预分流 `FLOW` 后将扣除 `FLOW` 后的 `budget` 交付给 `outChannelPulse`（瞬时 `PULSE` 且 $B_{\text{eff}} = +\infty$，无时长参数，以 `DEPLETED` 关闭）或 `outChannelStream`（连续流及有限带宽载体），并保持 `inLocus` 与 `outLocus` 隔离。持仓信道（结算后保持开放且仍有正缓冲）每步至多步进一次；已排空信道在同一时间步内只要无界（$B_{\text{eff}} = +\infty$）或当前可用窗口余量 $B_{\text{eff}} \cdot t_{\text{avail}} - D > 0$ 即可参与收缩环重访，并受激活额度与 `quantumEpsilon` 约束。当前可用窗口容量已耗尽（$D > 0$ 且 $D \ge B_{\text{eff}} \cdot t_{\text{avail}}$）的有限带宽信道在窗口仍处耗尽状态期间被跳过且不再扣减（超额保留于缓冲）；而后续具更大剩余时长的到达可在已排空信道上扩展 $t_{\text{avail}}$（同时保持结算后持仓信道的单步规则不变）。零时长拒收与零消耗 `MATCH` 交付记录已访问动作节点与 Locus 以防止零时长活锁。因果波结束后，解算剩余级联，在 `EXACT_SUBSTEP` 模式且 $\Delta\tau > 0$ 时施加尾部 LIF 衰减，对每条具正待刷出量的开放持久连续 `OUT(NONE)` 汇按流来源每步执行 1 次逻辑合并 `outChannelStream` 刷新，并在激活额度耗尽且仍有未完成工作时通过 `diagnostic` 报告 `ACTIVATION_LIMIT_HIT`。
- **Stage 3（排空关闭与终止）**：已排空的离散 `OUT(concept)` 信道立即以 `outChannelClose(DEPLETED)` 关闭。已排空的连续 `OUT(concept)` 信道当且仅当 $\Delta\tau > 0$ 且满足以下任一条件时以 `outChannelClose(DEPLETED)` 关闭：不再可能有后续馈入（无开放 `IN` 信道、无正积压内部管道、无正缓冲开放 `OUT(concept)` 信道、且无上游截断或待处理工作），或该信道本步未被馈入且无上游截断（无激活上限命中、无待处理令牌、无就绪 LIF 节点）；零时长步进（$\Delta\tau = 0$）因此使开放连续 `OUT(concept)` 信道免于常规排空关闭。空的持久 `OUT(NONE)` 汇在无活跃源（含带电荷的漏出型 LIF 累积器）时，或在 $\Delta\tau > 0$ 且本步未被馈入且无上游截断时内部静默退场。最后，在排空关闭与空汇退场之后评估保活活性；若无任何保活工作，将剩余无漏死态累积器余量经 `outChannelPulse` 刷入终端 `OUT(NONE)` 并转入 `FINISHED`。

在 `EXACT_SUBSTEP` 模式下，连续令牌携带步内活动子区间，而脉冲跨度为零；子步按次阈值脉冲、LIF 跨阈时刻与输入起止边界的时间顺序推进，平局优先选择无上游待处理令牌的节点，再优先直接事件而非被动边界。在正衰减区间上，漏出型次阈值 LIF 在上游活跃时按衰减模型正常衰减，上游枯竭且衰减后余量低于相对微尘界时则刷空。

**核心性质**

- **多步保持执行不变式**：在任意有限多步调度与介入的目标世界状态更新下，执行不变式跨所有步进始终保持。
- **步进与取消下的 `ChannelId` 不变式**：步进与取消均保持 `ChannelId` 不变式：所有已分配信道 ID 均为正整数、小于下一分配计数器且两两互异。
- **零时长步进的连续信道保活**：在零时长步进（$\Delta\tau = 0$）下，Stage 3 仅通过 `outChannelClose(DEPLETED)` 关闭已排空的离散 `OUT(concept)` 信道，使所有开放的连续 `OUT(concept)` 信道免于常规排空关闭并保持不变。空的持久 `OUT(NONE)` 汇在 Stage 3 不发出回调；只要存在任意活跃源（开放 `IN` 信道、离散排空关闭后仍开放的 `OUT(concept)` 信道、非空内部管道、激活额度截断、待处理令牌、就绪 LIF 节点或带电荷的漏出型 LIF 累积器），这些持久汇即保持存活，无活跃源时才在内部静默退场。若不存在已排空的开放离散 `OUT(concept)` 信道且存在活跃源，Stage 3 关闭为空操作且不发出回调。
- **单步总有限带宽合规性**：在活跃执行实例上执行完整一步（含 Stage 2 任意次收缩环重访与续充）后，每条具备有限有效带宽 $B_{\text{eff}} < +\infty$、可用窗口 $t_{\text{avail}} \in [0, \Delta\tau]$ 与本步累计排放量 $D$ 的 `OUT(concept)` 信道均满足 $0 \le D \le B_{\text{eff}} \cdot t_{\text{avail}} \le B_{\text{eff}} \cdot \Delta\tau$。当前可用窗口容量已耗尽（$D > 0$ 且 $D \ge B_{\text{eff}} \cdot t_{\text{avail}}$）的有限带宽信道，在该窗口仍处耗尽状态期间被 Stage 2 跳过且不再额外扣减（超额保留在缓冲中）；而同一步内携带更大剩余时长的后续到达可在未持仓的已排空信道上扩展 $t_{\text{avail}}$（同时保持结算后带正缓冲持仓信道的单步规则不变）。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lifecycle_tick](verification.zh-CN.md#proof-lifecycle_tick)

### 因果波推进序、队列与子步精度

Stage 2 中，就绪的有限带宽内部管道与开放输出信道按凝聚强连通分量（SCC）DAG 的确定性因果秩顺序推进：

1. 跨任意连接两个不同 SCC 的正权重边 $(u \to v)$，拓扑秩递增（$r(u) < r(v)$）。因此 $u$ 处的输出信道（秩 $2r(u)$）先于出边管道 $u \to v$（秩 $2r(u) + 1$），后者又先于 $v$ 处的任意输出信道或出边管道（秩 $\ge 2r(v)$）。
2. 有限带宽内部管道具备 Stage 2 派发资格，当且仅当 $\Delta\tau > 0$、本步尚未派发、其缓冲为正（$q > 0$）且其可用时长为正（$t_{\text{avail}} > 0$）。就绪候选列表按顺序汇总合格内部管道（依管道列表序，键 `(2r(u) + 1, 1)`）与就绪的开放 `OUT(concept)` 信道（依信道列表序，键 `(2r(u), 0)`）。每次 Stage 2 派发选择字典序键 `(rank, priority)` 最小的候选，键相同时确定性取就绪列表中首次出现的候选。
3. 在 `EXACT_SUBSTEP` 模式下，待处理 LIF 事件按最早事件时刻（最大剩余步长）推进；同时刻平局按以下顺序确定性决胜：（a）无上游待处理令牌的节点优先，（b）直接事件（脉冲或跨阈）优先于被动窗口结束边界，（c）队列顺序靠前者优先；同一 LIF 节点上同一起始时刻的离散脉冲优先于连续流。
4. 对 $\Delta\tau > 0$ 与正流入 $I > 0$ 的步内 LIF 跨阈：当 $\gamma = 0$ 且 $\Theta \in [a_0, a_0 + I\Delta\tau]$ 时线性跨阈时刻解析求得；当 $\gamma > 0$ 且衰减求值器在区间两端夹住 $\Theta$（起点低于 $\Theta$、终点不低于 $\Theta$）时，有理数参考求值器的 32 步有理二分将 $\tau_0 \in [0, \Delta\tau]$ 夹逼在宽度 $\Delta\tau / 2^{32}$ 内。

**核心性质**

- **串联管道半群不变性**：两条有限带宽管道 $Q_1(b_1) \to Q_2(b_2)$ 在常定流入 $I$ 下串联运行时，对任意时间切分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 满足两级半群不变性：依次执行两个子步所得累计下游输出与两级最终缓冲与整步执行 $\Delta\tau_1 + \Delta\tau_2$ 相同。
- **Stage 2 内部管道切片律**：每条有限带宽内部管道在相继常速率区间上对跨步积压与本步新到达执行 Skorokhod 先注水后切片积分，并在积压排空边界切分排放。正排放时解析一次池化 Locus、发射分段令牌、扣减管道缓冲并清空本步到达列表；步初复位时仅先前有正积压的管道获得整步排空窗口。
- **步内 LIF 跨阈与 32 步夹逼**：在 `EXACT_SUBSTEP` 模式下，对任意步长 $\Delta\tau \ge 0$，步内 LIF 跨阈计算返回 $\tau_0 \in [0, \Delta\tau]$。在 $\Delta\tau > 0$ 且传入连续供给 $A > 0$ 时：当无漏（$\gamma = 0$）且 $a_0 \le \Theta \le a_0 + A$ 时，$\tau_0$ 满足线性跨阈方程 $a_0 + A \cdot (\tau_0 / \Delta\tau) = \Theta$（除以 $\Delta\tau$ 要求 $\Delta\tau > 0$）；当 $\gamma > 0$ 且所配置衰减求值器在区间两端夹住跨阈点（起点低于 $\Theta$、终点不低于 $\Theta$）时，32 步有理二分将跨阈点夹逼在 $[0, \Delta\tau]$ 内宽度不超过 $\Delta\tau / 2^{32}$ 的区间中。
- **子步队头令牌切分**：将待处理令牌切出大小为 $a_1 \in [0, a]$ 的首段时，首段获得量 $a_1$ 与剩余时长 $\tau_0$（连续跨度为 $\tau_0$，脉冲为 $0$）。若 $a_1 = a$ 则不生成尾段；否则尾段携带余量 $a - a_1$ 与未消耗的连续活动时长，保持总测度守恒。
- **平行边令牌合并**：合并兼容的平行边待处理令牌时，保持目标节点、测度与连续/脉冲类别，累加合并量，并取剩余时长与活动跨度的最大值。连续 LIF 输入仅在两端活动窗口一致且拒绝记录是否为空一致时合并。
- **输出令牌合并的循环边界与参考尺度**：在世界动作节点上，平行令牌仅在同处于循环跳数阈值（$\ge |V|$）的同一侧时合并，使无环令牌免受循环微尘截断影响。合并后的令牌取所有合并项参考尺度的最大值，使同尺度平行分流保持参考尺度不变。
- **激活截断后的零时长续步**：从任意活跃执行实例（含因激活上限暂停的实例）执行零时长步进（$\Delta\tau = 0$）时，有限带宽传输容量为零，不执行有限带宽内部管道转移；瞬时零延迟工作与显式信道关闭仍可运行。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lifecycle_pipeline](verification.zh-CN.md#proof-lifecycle_pipeline)

### 终止、保活、次微尘保护与循环截断

活跃执行实例自然转入 `FINISHED` 时，全部边界信道（`IN`、`OUT(concept)` 与 `OUT(NONE)`）均已关闭，全部物理缓冲与累积器归零（`held = 0`），且词典中每种测度 $m$ 的开放系统账本零残差闭合（未取消运行中 $\text{cancelled}(m) = 0$）：

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{unhandled}(m) + \text{cancelled}(m) + \text{convOut}(m)$$

为在含零时长环路的图上既保证终止又不丢失跨阈发放，OGMR 区分新鲜累积量（clean charge）与在零时长结算中被拒的测度。路由器与 LIF 累积器同时追踪各节点的新鲜余额与零时长拒绝记录，使被拒测度无法无限空转，同时新流入仍可正常触发发放。

**核心性质**

- **Stage 3 保活与死态刷出**：在 Stage 3 末次活性检查（位于排空信道关闭与空 `OUT(NONE)` 汇退场之后）中，只要存在任意保活条件（已取消状态、任一开放信道、非空内部管道、带电荷的漏出型累积器，或 `ACTIVATION_LIMIT_HIT` 截断后残留的待处理令牌与就绪 LIF 节点），活性检查不做进一步变更（使活跃执行实例保持活跃）。所有保活条件清除后，末次检查将剩余无漏死态累积器刷入 `OUT(NONE)` 并转入 `FINISHED`，使全部信道关闭、全部累积器清零且 `held = 0`。
- **活跃上游下的次微尘 LIF 保护**：跨越正衰减区间时，只要存在活跃上游供给，次阈值漏出型 LIF 累积器即使当前电荷低于相对微尘界也仅扣除衰减模型损耗。当无活跃上游且配置了正相对微尘界时，低于截断界的衰减余量刷为零，两种情形均更新节点衰减时钟。
- **全积分后的死上游微尘清除**：在正时长 `EXACT_SUBSTEP` 步进中，即使先前子步已用尽节点的整步衰减额度，末次衰减遍历仍会将无活跃上游且低于相对微尘界的漏出型次阈值 LIF 累积器刷空。
- **循环微尘截断与 DAG 保护**：在无环路径（少于 $|V|$ 次零延迟跳）上，相对微尘截断永不触发，从而在 DAG 上保留任意微小切片。一旦令牌达到至少 $|V|$ 次零延迟跳、配置了正 `quantumEpsilon`（$\varepsilon > 0$）且测度量小于 $\varepsilon \cdot S_{\text{ref}}$（相对其参考尺度 $S_{\text{ref}}$），路由器即将其整体刷入 `OUT(NONE)` 并移出队列。
- **发放节点的局部新鲜量递减**：每次正量 LIF 发放均减小发放节点为正的新鲜累积量余额（脉冲超过该余额时钳制为零）。
- **跨阈桥接的拒绝记录继承**：LIF 累积器无剩余新鲜量后，经单位权重无穷带宽桥发出的任意脉冲均继承其零时长拒绝记录，且清空累积器会清除该记录。
- **拒绝记录合并取并集**：向 LIF 累积器合并两份正量流入时，合并后的拒绝记录为两路输入拒绝记录的并集（相比之下，连续 `OUT` 信道续充时，只要任一路贡献的拒绝记录为空，即清除拒绝记录以允许再次尝试）。
- **被拒流入保持零新鲜累积量**：将先前被拒的令牌积分入新鲜量为零的 LIF 累积器时，其新鲜余额保持为零。
- **LIF 发放时的全局新鲜量单调性**：LIF 发放永不增加任何测度的总新鲜量，脉冲超过节点新鲜余额时剥离所发射令牌的新鲜额度，并在新鲜与被拒混合脉冲上减小总新鲜量。
- **路由时的全局新鲜量单调性**：经无状态路由器转发令牌在边分流、有限带宽管道与循环微尘截断下永不增加任何测度的总新鲜量。
- **LIF 积分时的全局新鲜量单调性**：将令牌积分入 LIF 累积器永不增加任何测度的总新鲜量，无新鲜额度的令牌使全部新鲜余额保持不变。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lifecycle_termination](verification.zh-CN.md#proof-lifecycle_termination)

### 立即取消、控制体持仓与关闭解封

取消活跃执行实例会将其转入 `CANCELLED` 并关闭全部开放 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道。每条原开放 `IN` 信道收到 1 次 `inChannelClose(CANCELLED)` 回调，每条原开放 `OUT(concept)` 信道收到 1 次携其实时 `inLocus`、`outLocus` 与钳制参数的 `outChannelClose(CANCELLED)` 回调，而持久连续 `OUT(NONE)` 汇在内部静默退场且不调用 `outChannelClose`。紧接着，运行时按规范确定性四阶段顺序（输出信道缓冲、节点累积器、有限带宽内部管道与待处理令牌）排空全部正量持仓测度，为每个正余量槽位发出 1 次携 `(measureId, amount, locus, sourceTag)` 载荷的逻辑 `cancelResidual` 事件，将排空总量转入各测度的 `cancelled` 账目列，并将全部物理存储清零（`held = 0`）。取消期间不发出开启、步进、`mergeLoci` 或 `diagnostic` 回调，且对每种测度 $m$，排空余量之和等于取消前的 `held` 总量。

**核心性质**

- **控制体持仓密封与关闭解封**：结算按时间步进的活跃 `OUT(concept)` 信道（连续信道或有限带宽脉冲载体）遵循持仓密封与关闭解封律。当其按带宽切片的排放量为 $\Delta q = 0$（如零带宽持仓 $B_{\text{eff}} = 0$，或有限 $B_{\text{eff}}$ 下可用窗口 $t_{\text{avail}} = 0$）且 `outChannelStream` 保持信道开放并具正缓冲时，信道保持开放且全部缓冲密封，其余执行缓冲与账本保持不变，Stage 2 在本步余下阶段跳过该信道。当 `outChannelStream` 请求关闭时，信道关闭、余量缓冲归零且本步不再步进；若 $\Delta q = 0$，则吸收量为零，全部密封缓冲直接解封至 `MATCH` 与 `REST`。
- **Stage 2 控制体 `OUT` 结算轨迹**：在可用窗口 $t_{\text{avail}} \in [0, \Delta\tau]$ 与本步先前累计排放量 $D$ 上结算活跃 `OUT(concept)` 信道时，按有效带宽 $B_{\text{eff}}$ 切片 $\Delta q$（当前可用窗口容量已耗尽即 $D > 0$ 且 $D \ge B_{\text{eff}} \cdot t_{\text{avail}}$ 时不再扣减额外有限带宽，而后续具更大剩余时长的到达可在未持仓的已排空信道上扩展 $t_{\text{avail}}$），内部预分流 `FLOW` 后发出 1 次仅携带扣除 `FLOW` 后 `budget`、`inLocus` 与 `outLocus`（不暴露任何下游出口权重）的概念步进回调：对瞬时 `PULSE` 且 $B_{\text{eff}} = +\infty$ 派发 `outChannelPulse`（无时长参数），其余派发 `outChannelStream`（传入 $t_{\text{avail}}$）。随后依次发出经 `diagnostic` 送达的钳制通知（`CONSUMED_CLAMPED`、`MATCH_GAIN_CLAMPED`，携 `sourceTag`）、终端 `OUT(NONE)` 溢出回调（不嵌套概念步进）以及关闭时的 `outChannelClose`（`outChannelPulse` 恒为 `DEPLETED`，`outChannelStream` 当且仅当请求关闭时为 `BY_WORLD`）。信道的 `inLocus` 保持不变，`outLocus` 按回复中的 `newOutLocus` 更新，累计吸收量递增钳制后的 `consumed`，本步排放计数器 $D$ 递增 $\Delta q$。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lifecycle_cancel_wake](verification.zh-CN.md#proof-lifecycle_cancel_wake)

### 终端耗散汇、状态守卫与越界钳制

连续未处理耗散（LIF 衰减漏出、连续转换损耗或未连边的连续 `MATCH`/`REST` 溢出，包括立即被拒的连续 `OUT` 交付产生的未分配 `REST` 溢出）按流来源共享一条持久终端 `OUT(NONE)` 流，不调用 `outChannelOpen` 或 `outChannelClose`。每次注入复用活跃 `OUT(NONE)` 信道 ID，并贡献裁剪至剩余步长窗口的活动时长。

对立即被拒的离散脉冲，正量 `REST` 溢出改为直接发出 1 次携新逻辑 `ChannelId` 的逻辑离散耗散事件（`outChannelPulse`），不调用 `outChannelOpen` 或 `outChannelClose`。

在 Stage 2 末尾，运行时为每条具正待刷出量的开放持久 `OUT(NONE)` 流按流来源每步发出 1 次逻辑合并的 `outChannelStream` 刷新，跨步保持全部待刷出余额非负，并忽略适配器回复将每条已刷新流清零。

**核心性质**

- **`OUT(NONE)` 回复无关性**：终端 `OUT(NONE)` 交付构成不可拒收耗散汇。无论适配器在终端 `outChannelPulse` 或 `outChannelStream` 耗散回调中返回何种回复值（上报消耗量、`newOutLocus`、命中条目或关闭请求），所得 `ChannelId` 计数器与持久 `OUT(NONE)` 汇记账元数据均与适配器回复值无关（离散溢出分配 1 个新逻辑 `ChannelId`）。
- **离散终端耗散轨迹**：交付正量离散未处理溢出时，为该正溢出量发出 1 次携新逻辑 `ChannelId`（无概念 `OUT(NONE)`）的逻辑离散耗散事件（`outChannelPulse`），不调用 `outChannelOpen` 或 `outChannelClose`，将逻辑 `ChannelId` 计数器加 `1`，且不改动持久 `OUT(NONE)` 汇。
- **持久耗散汇刷新独立性与轨迹**：刷新持久连续 `OUT(NONE)` 汇时，无论适配器返回何种回复值（负值、Locus 修改、命中报告或关闭请求），所得执行状态均相同。每条具正待刷出量的开放持久 `OUT(NONE)` 汇按流来源每步执行 1 次逻辑合并的 `outChannelStream` 刷新，不触发 `outChannelOpen`、`outChannelClose`、`mergeLoci` 或 `diagnostic` 回调。
- **漏出与丢弃的 `unhandled` 记账**：LIF 衰减漏出与丢弃未处理或循环截断令牌均按耗散量累加对应测度的 `unhandled` 账目列。
- **状态校验与终态拒绝**：运行时步进与取消在修改状态或调用任何适配器回调前先校验步长与执行状态：负步长（$\Delta\tau < 0$）在任何状态变更或回调前被拒绝；对 `FINISHED` 或 `CANCELLED` 终态实例调用步进或取消被拒绝，且执行实例与目标世界状态保持不变。
- **转换损耗的有效活动时长**：每一跳测度转换分别将其转换损耗送往终端 `OUT(NONE)` 汇。对连续流，持久汇在不调用 `outChannelOpen` 的情况下记录令牌活动跨度与可用窗口的较小值，并在步末 `outChannelStream` 刷新时报告该流收到的最长待处理跨度。
- **路由余量与微尘的有效活动时长**：无状态路由器将未分配权重余量（或在触发循环微尘截断时将整枚令牌）送往对应流的终端 `OUT(NONE)` 汇；连续输入将其裁剪至可用窗口的活动跨度计入步末 `outChannelStream` 刷新所报告的时长。
- **受阻 `OUT` 输入与终端信道复用**：当令牌到达已记录在其零时长拒绝历史中的世界动作节点时，该令牌被消耗而不触发概念回调。正量连续测度在不调用 `outChannelOpen` 的情况下分配或复用该流的持久 `OUT(NONE)` `REST` 汇并携带裁剪后的活动跨度；正量脉冲则为该正溢出量直接发出 1 次携新逻辑 `ChannelId` 的逻辑离散耗散事件（`outChannelPulse`），不调用 `outChannelOpen` 或 `outChannelClose`。
- **受阻 `OUT` 派发优先于微尘截断**：就绪令牌提升与平行边合并后，受阻 `OUT` 令牌优先于循环微尘截断处理，产出与直接受阻投递相同的终端 `OUT(NONE)` 轨迹，并移除该令牌而不开启或步进任何概念信道。
- **Locus 上下文隔离（`inLocus` 与 `outLocus`）**：开启或步进 `IN` 信道以及结算 `OUT(concept)` 信道时，无论适配器返回何种 `newOutLocus`，信道的上游到达上下文（`inLocus`）均保持不变。反之，续充连续 `OUT(concept)` 信道仅更新 `inLocus`，并保留信道的世界自有输出上下文（`outLocus`）。
- **命中增益归一化与比值保持**：在单次 `outChannelPulse` 或 `outChannelStream` 结算中，将负命中增益钳制为 $0$ 并归一化保持条目数量不变，且在非负增益之和 $\le 1$ 时原样保留；当该单次结算上报的正增益之和 $> 1$ 时，按比例归一化在全部非负条目间保持两两比值不变（$g_i' \cdot g_j = g_j' \cdot g_i$）。
- **Stage 1 `IN` 供给钳制与记账**：在任意适配器与任意非负步长 $\Delta\tau \ge 0$ 下，步进开放 `IN` 信道先计算按带宽切片的 `budget`（$\Delta\tau = 0$ 时为 $0$，否则为 $B_{\text{eff}} \cdot \Delta\tau$，无界时为 $+\infty$），并将 `inChannelStep` 上报的 `supply` 钳制至 $[0, \text{budget}]$（无界时 $[0, +\infty)$）。该测度累计流入增加钳制后的供给量而不改动其他测度；正量供给在信道有效 `outLocus` 上注入 1 枚 `CONTINUOUS` 待处理令牌，零供给不注入令牌。跨执行实例全部 `IN` 信道，Stage 1 永不减少任何测度的累计流入。
- **`BANDWIDTH_CLAMPED` 诊断条件**：在有理数运行时参考模型中，在边界信道开启期间（新 `IN` 信道的 `inChannelOpen`，或开启新 `OUT(concept)` 信道而非复用已有连续流时的 `outChannelOpen`），当且仅当适配器返回负有限带宽 $b < 0$ 时，运行时在新分配的 `ChannelId` 上经 `diagnostic` 发出 `BANDWIDTH_CLAMPED`，报告 $b$ 并将信道存储的有效带宽 $B_{\text{eff}}$ 钳制为 $0$（浮点边界上的 IEEE-754 `NaN` 与 $-\infty$ 钳制见下方钳制表与 Tier 3）。
- **`SUPPLIED_CLAMPED` 诊断条件**：在有理数运行时参考模型中，在任意步长 $\Delta\tau \ge 0$（含有限 `budget = 0` 的 $\Delta\tau = 0$）的 Stage 1 开放 `IN` 信道步进中，当且仅当适配器在无界预算下上报负 `supply`（钳制为 $0$），或在有限预算下上报超出 $[0, \text{budget}]$ 的 `supply`（钳制至 $[0, \text{budget}]$）时，经 `diagnostic` 发出 `SUPPLIED_CLAMPED`（浮点边界上的非有限 IEEE-754 供给见下方钳制表与 Tier 3）。
- **`ACTIVATION_LIMIT_HIT` 诊断条件**：当且仅当单步激活额度耗尽且 Stage 2 末仍有未完成工作时，经 `diagnostic` 在哨兵信道 `0` 上发出 `ACTIVATION_LIMIT_HIT`（报告所配置的激活上限）。
- **`OUT` 步进钳制诊断条件**：在有理数运行时参考模型中，在每次 `OUT(concept)` 信道结算（`outChannelPulse` 或 `outChannelStream`）中，运行时按固定顺序经 `diagnostic` 发出越界钳制通知：当上报消耗量落在 $[0, \text{budget}]$（相对扣除 `FLOW` 后的 `budget`）之外时发出 `CONSUMED_CLAMPED`；当原始适配器回复包含任意负命中增益（钳制为 `0`），或该单次输出结算内正命中增益之和 $> 1$（按比例归一化至总和为 `1` 并保持两两比值）时发出 `MATCH_GAIN_CLAMPED`。浮点边界上的非有限 IEEE-754 值见下方钳制表与 Tier 3。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-lifecycle_clamping](verification.zh-CN.md#proof-lifecycle_clamping)

### 输入钳制与诊断

| 输入来源 | 越界 / 非法输入 | 核心强制动作 | 诊断事件 |
|---|---|---|---|
| `IN` `inChannelOpen` 或 `OUT(concept)` `outChannelOpen` 带宽 $B_{\text{eff}}$ | `NaN`、$-\infty$ 或 $< 0$ | 钳制为 $0$（密封持仓）；$+\infty$ 与默认值保持无界 | `BANDWIDTH_CLAMPED` |
| `IN` `inChannelStep` 供给量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$（$\Delta\tau = 0$ 时为 $0$） | `SUPPLIED_CLAMPED` |
| `OUT(concept)` `outChannelPulse` / `outChannelStream` 消耗量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$ | `CONSUMED_CLAMPED` |
| 单次输出回调（`outChannelPulse` / `outChannelStream`）内追加的增益 | 单次输出结算内出现负原始增益或 $\sum g_k > 1$ | 将负原始增益钳制为 `0`；将该次结算内总和 $> 1$ 的正增益按比例归一化，保持两两比值不变 | `MATCH_GAIN_CLAMPED` |
| 同步级联与因果波激活次数 | 达到 `maxActivationsPerStep` 且仍有波任务未完成 | 剩余就绪令牌与 LIF 节点保留至下一步 | `ACTIVATION_LIMIT_HIT` |
| 边界信道开启与 `OUT(NONE)` 分发（分类后的 `LocusTag`） | 分类后的运行时标签在当前覆盖限制标记下无匹配处理器 | 发出 `UNHANDLED_LOCUS`（`reported = locusTag`、`clamped = 0`），跳过 `open`/`close`，按 `UnhandledLocusPolicy` 路由 `OUT(concept)`（走 `REST` 或直走 `OUT(NONE)`），以零供给关闭 `IN`，并将未匹配 `OUT(NONE)` 直接记入 `dissipated` 账目 | `UNHANDLED_LOCUS` |

---

## 5. 世界建模参考场景（非规范）

### 5.1 场景速查表

| 参考场景 | 图与信道机制 | 验证结果 |
|---|---|---|
| **转换菱形与限流传感** | 三测度词典（`mana`、`fire`、`ice`，APSP `fire → mana → ice`）与四条无界内部边（$B = +\infty$）：`mana` 入口直连 `sensor_wet`，将 `MATCH` 路由至 `shock`、`REST` 路由至 `heat` 再将 `REST` 路由至 `nova`，配合持久 `StreamKey` 与开启期信道带宽限流（$B_{\text{eff}} = 4$）驱动连续 `outChannelStream`。 | 无界 $B_{\text{eff}} = +\infty$ 与大有限 $B_{\text{eff}} = 10^6$ 在连续 `outChannelStream` 上一致；$1\times 1, 2\times 0.5, 4\times 0.25$ 与 $\Delta\tau = 0$ 切步保持不变（`held = 6`）。 |
| **弹道载体、穿透与脉冲/流对偶** | 同一 `ballistic` 概念作为有限速率 `PULSE` 火球（`IN → LIF → ballistic`，$B_{\text{eff}} = 10$）或 `CONTINUOUS` 火焰喷射（`IN → ballistic`，$B_{\text{eff}} = +\infty$）运行，含 `FLOW` 光环、`MATCH` 穿透、`REST` 引爆/自环与隔离的 `outLocus`。 | 裸弹道飞行、多目标穿透、最大射程过期、部分阈值引爆与同概念脉冲/连续流对偶均守恒全部 `100` 单位。 |
| **密封控制体托管** | 共享 LIF 池（$\Theta = 100$）馈入以零带宽（$B_{\text{eff}} = 0$）开启的托管控制体，将持仓测度密封直至宿主请求关闭信道。 | 持仓期保持零被动通量密封；宿主主动关闭将 `100` 解封至 `MATCH` 结算（`100`）或未连边 `REST` 比例退款 `(60, 40)`（非执行 `Cancel`），筹款不足池在 Stage 3 刷出 `60`。 |
| **蓄能 LIF 激光** | 串联 LIF 节点（$\Theta = 30, \gamma = 0.1$）→ `IntBuf(B = 10)` → `OUT`，覆盖 `FIXED` 与 `EXACT_SUBSTEP` 两种跨阈模式。 | 推导 `topologyBandwidth = 10`，`IN` 关闭后保持光束存活，并复用单一持久激光信道（`opens = 1`）。 |
| **收缩反馈回声环** | 路由器 `N_A` 分流（$w = 1/2$ 至 `N_Pulse`；$w = 1/2, B = 20$ 至零漏 LIF `N_B`，$\Theta = 10, \gamma = 0$）并回馈至 `N_A`。 | 发出首次 `50` 单位连续交付（`outChannelStream`）与九次 `5` 单位离散脉冲回声（`outChannelPulse`，`absorbed = 95`），随后 Stage 3 刷出剩余 `5` 单位（`held = 0`）。 |
| **可逆维持护盾与回滚** | 开启期设定 $B_{\text{eff}} = 10$ 按 $\min(Q, 10 \cdot \Delta\tau)$（$t_{\text{avail}} = \Delta\tau, D = 0$）切片持续维持；零消耗击碎关闭触发 `REST` 反噬，对照 `Cancel` 回滚与 `cancelResidual` 退还。 | 区分自然 `DEPLETED`（`recoil = 0`）、击碎关闭（`recoil = 30`）与 `Cancel` 回滚（`status = cancelled`、`upkeep = 20`、`recoil = 0`、`cancelled = 30`、`held = 0`）。 |
| **双源符合门** | 合并两路测度来源（`spirit` 与 `lifespan`）至共享漏出型 LIF 节点（$\Theta = 90, \gamma = 0.5$）。 | 在 `FIXED` 步进下，调度 `[0.5 s, 0.2 s]` 符合触发（`1` 次 `90` 单位召唤），而 `[5 s, 1 s]` 为 `0` 次召唤；任意步数下间隔 5 s 的单源 50 单位重复脉冲均受阻于阈值以下（`summonCount = 0`）。 |

> **相关通用定理与示例证明索引**：[verification.zh-CN.md#backing-examples](verification.zh-CN.md#backing-examples)

### 场景 1：转换菱形与限流连续传感

三测度词典（`mana`、`fire`、`ice`）经间接转换 `fire → mana → ice` 驱动五节点图。该图含四条无界内部边（$B = +\infty$）：`mana` 入口直连世界传感节点，传感器将 `MATCH` 路由至 `shock`、`REST` 路由至 `heat`，`heat` 再将 `REST` 路由至 `nova`。限流仅通过在 `outChannelOpen` 中选定的传感器有效带宽 $B_{\text{eff}}$ 施加。因自动 `IN` 为连续流且无阈值节点介入，无界与有限带宽运行均通过 `outChannelStream` 连续交付，传感器上报零消耗与 `7/10` 命中增益，核心按 $B_{\text{eff}}$ 切片。

**验证结果**：
- 首步注入 `100` 单位并关闭时，无界带宽（$B_{\text{eff}} = +\infty$）与大有限带宽（$B_{\text{eff}} = 10^6/\text{s}$）均通过 `outChannelStream` 交付并产出一致的世界效果（`shock = 56`、`heat = 14`、`nova = 3`，未处理损耗 `21/2 mana`、`3 fire`、`1 ice`，`held = 0`）；
- 持续连续供给（$10 \cdot \Delta\tau$）下，持久流键保持 `sensor_wet`、`shock` 与 `heat` 跨步开放，各信道仅开启一次；
- 在 $10/\text{s}$ 供给下将传感器限流至 $B_{\text{eff}} = 4/\text{s}$，在 $1 \times 1.0$、$2 \times 0.5$、$4 \times 0.25$ 及穿插 $\Delta\tau = 0$ 调度下产出一致的世界状态（`shock = 56/25`、`heat = 24/25`、未处理 `2/5 mana`）、传感器缓冲 `held = 6` 以及两个复用的持久 `OUT(NONE)` 流 ID。

> **验证示例**：[形式化轨迹证明 → verification.zh-CN.md#proof-ex1](verification.zh-CN.md#proof-ex1)

### 场景 2：弹道载体、多目标穿透与引爆

弹道火球载体从带阈值入口节点接收 `PULSE(100)` 量子：`outChannelOpen` 观测到 `PULSE` 流态并设定有限有效带宽 $B_{\text{eff}} = 10/\text{s}$。每步核心从缓冲切片至多 $10 \cdot \Delta\tau$，预分流 `FLOW` 至连续治疗光环，并将其余预算交付 `outChannelStream`，同时在持久 `outLocus` 上追踪实时轨迹（$x_{\text{in}} \perp x_{\text{out}}$）。撞墙、命中敌人或达到最大射程时请求关闭信道，将剩余缓冲以 `PULSE` 解封至 `boom`（`outChannelPulse`）、`OUT(NONE)`（`outChannelPulse`）或新的自环 `ballistic` 信道。

**验证结果**：
- 级联与单节点自环穿透拓扑均维持 `8` 治疗与 `12` 推进，通过 `outChannelPulse` 对两名敌人分别造成 `36` 与 `44` 伤害（$8 + 12 + 36 + 44 = 100$），在距离 `40` 处关闭；
- 裸弹道载体消耗 `9` 推进、经单一复用持久 `OUT(NONE)` 流释放 `4` 火花、撞墙经 `outChannelPulse` 释放 `87`（$9 + 4 + 87 = 100$）并自然终止；
- 最大射程与部分引爆运行在飞行期间保持缓冲密封，并在信道关闭时解封未消耗余量；
- 不经 LIF 阈值直连 `ballistic` 概念触发 `CONTINUOUS` 连续火焰喷射（伤害 `100`），经 LIF 阈值则触发 `PULSE` 离散弹道火球。

> **验证示例**：[形式化轨迹证明 → verification.zh-CN.md#proof-ex2](verification.zh-CN.md#proof-ex2)

### 场景 3：持仓托管与延迟结算

两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\Theta = 100$），向 `escrow` 发放 `PULSE(100)`。`escrow` 在 `outChannelOpen` 中设定有效带宽 $B_{\text{eff}} = 0$ 以密封 `100` 余额（核心在每次 `outChannelStream` 切片 `budget = 0`）。当世界随后在 $\Delta\tau = 0$ 步决定成交或中止托管时，`outChannelStream` 请求宿主主动关闭信道（`BY_WORLD`），将全部 `100` 以 `PULSE` 原子解封：带命中时经 `MATCH` 导向 `pay`（`outChannelPulse`），无命中时经未连边的 `REST` 出口导向 `OUT(NONE)`（`outChannelPulse`）实现比例退款（无需调用执行取消）。

**验证结果**：
- 两名出资方的权重在单次 `mergeLoci` 调用中合并，等待期间 `held = 100` 保持密封且无支付；
- 带命中的宿主主动关闭（`BY_WORLD`）经 `outChannelPulse` 将全部 `100` 转给收款方 C 并结束执行；
- 无命中的宿主主动关闭（`BY_WORLD`）将解封余额经 `REST` 送往 `OUT(NONE)`（`outChannelPulse`），按 `(60, 40)` 比例退还出资方 A 与 B 并结束执行；
- 在未达 $\Theta$ 时关闭两条入口，Stage 3 将不可达的 `60` 死态余额经 `outChannelPulse` 作为 `OUT(NONE)` 刷回出资方 A。

> **验证示例**：[形式化轨迹证明 → verification.zh-CN.md#proof-ex3](verification.zh-CN.md#proof-ex3)

### 场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）

二节点图（`N_Charge` 具 $\Theta = 30, \gamma = 0.1$，经有限带宽内部管道 $B = 10$ 连至 `N_Laser`）演示自动边界推导、传递式拓扑带宽、流持久化与步内跨阈时机。

**验证结果**：
- 编译期为 `inChannelOpen` 与 `outChannelOpen` 均推导出 `topologyBandwidth = 10`，同时 `inChannelStep` 按 `15/s` 动态供给、`outChannelStream` 全额消耗切片预算；
- 第 4 步关闭 `IN` 后执行实例保持 `ACTIVE`，直至内部管道经单一持久激光信道（仅开启一次）排空全部 `30` 单位，且无损排空—续充循环不重新开启信道；
- `EXACT_SUBSTEP` 模式下，步内跨阈时刻 $\tau_0 \in (0, 1)$ 将剩余步长 $1 - \tau_0$ 向下游传播（$0 < \text{emitted} < 10$），与 `FIXED` 模式（$\text{emitted} = 10$）形成对照并保持账本守恒。

> **验证示例**：[形式化轨迹证明 → verification.zh-CN.md#proof-ex4](verification.zh-CN.md#proof-ex4)

### 场景 5：收缩反馈回声环与死态刷出

自动 `IN` 路由器（`N_In`）向收缩反馈分流节点（`N_A`）供流。`N_A` 将一半测度（$w = 1/2, B = +\infty$）送往动作节点 `N_Pulse`，另一半（$w = 1/2, B = 20$）经有限带宽内部管道送入零漏率 LIF 累积器 `N_B`（$\Theta = 10, \gamma = 0$）并回馈（$w = 1, B = +\infty$）至 `N_A`。首步（$\Delta\tau = 1/2$）供给 `100` 并以 `BY_WORLD` 关闭后，连续步进十次 $\Delta\tau = 1/2$ 产出首次 `50` 单位的 `outChannelStream` 连续交付，随后由 `N_B` 经 `outChannelPulse` 发出九次 `5` 单位离散回声。

**验证结果**：
- 环路输出序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；
- 剩余 `5` 单位低于 $\Theta = 10$ 且无活跃上游后，Stage 3 经 `outChannelPulse` 将 `5` 单位余量刷入 `OUT(NONE)`（`unhandled = 5`、`held = 0`）并终止执行。

> **验证示例**：[形式化轨迹证明 → verification.zh-CN.md#proof-ex5](verification.zh-CN.md#proof-ex5)

### 场景 6：可逆护盾、破碎反噬与显式取消

可逆护盾（`arcane_shield`）在 `outChannelOpen` 设定有限有效带宽 $B_{\text{eff}} = 10/\text{s}$，因每个单步维持步均满足 $t_{\text{avail}} = \Delta\tau$ 与本步先前累计排放量 $D = 0$，核心在活跃期从 `50` 魔力池切片 $\min(Q, 10 \cdot \Delta\tau)$ 维持费，其 `REST` 出口连接反噬节点 `shatter_nova`。

**验证结果**：
- 自然耗尽经 `outChannelStream` 支付全部 `50` 维持费，以 `outChannelClose(DEPLETED)` 关闭并恢复护盾为未激活态，触发 `0` 反噬；
- 在 $t = 2$（$\Delta\tau = 0$ 与 $\Delta\tau = 1$ 下均如此）上报零消耗并请求关闭，支付 `20` 维持费，以 `outChannelClose(BY_WORLD)` 关闭并撤销护盾，将剩余 `30` 以 `PULSE` 解封至 `shatter_nova`（`outChannelPulse` 造成 `30` 反噬伤害）；
- 显式取消以 `outChannelClose(CANCELLED)` 关闭并撤销护盾，经 `cancelResidual` 交付 `30` 持仓余量（账本 `cancelled = 30`、`held = 0`），不触发 `outChannelStream`/`outChannelPulse` 回调或下游反噬。

> **验证示例**：[形式化轨迹证明 → verification.zh-CN.md#proof-ex6](verification.zh-CN.md#proof-ex6)

### 场景 7：双源符合门与单源频率限制

两路独立测度来源（`spirit`，$\Theta = 50$，转换率 $1$；`lifespan`，$\Theta = 1$，转换率 $50$）汇聚至共享漏出型符合门（`ritual`，$\Theta = 90, \gamma = 0.5$），驱动 `summon` 动作节点。跨阈时发放 `PULSE(90)` 进入 `summon` 并经 `outChannelPulse` 原子结算。

**验证结果**：
- 在 `FIXED` 步进模式下，第 1 步供给 `spirit`、第 2 步供给 `lifespan` 时，调度 `[0.5 s, 0.2 s]` 经 `outChannelPulse` 触发 `1` 次 `90` 单位召唤（合并溯源 `["spirit", "lifespan"]`），而调度 `[5 s, 1 s]` 触发 `0` 次召唤；
- 间隔 `5` 秒反复注入单源 `50` 单位 `spirit` 脉冲时，累积量始终保持在阈值以下（任意多次脉冲均 $\le 59 < 90$），阻止单源激活召唤。

> **验证示例**：[形式化轨迹证明 → verification.zh-CN.md#proof-ex7](verification.zh-CN.md#proof-ex7)

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.0.0`）从 Lean 4 形式化源码自动生成。*
