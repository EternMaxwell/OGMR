# OGMR — 开放信息流网络形式化规范与检验（v0.9.0）

> [!NOTE]
> 本文档为 **OGMR 形式化规范 v0.9.0**（遵循 SemVer 2.0.0 统一全套规范、头文件与形式化验证套件为 **`0.9.0`**），与独立 **Lean 4.36.0 机器证明内核 v0.9.0**（**`231` 条公开定理 / `383` 条总定理**，零 Mathlib、零 `sorry`、零 `ofReduceBool`、零自定义公理）及规范化 **35 函数 C11 ABI v0.9.0** 严格 1:1 同构：
> - **Lean 4.36.0 形式化验证套件（`formal/`）**：[OGMR.lean](../formal/OGMR.lean) · [Field.lean](../formal/OGMR/Field.lean) · [Channel.lean](../formal/OGMR/Channel.lean) · [Continuity.lean](../formal/OGMR/Continuity.lean) · [Ledger.lean](../formal/OGMR/Ledger.lean) · [Lexicon.lean](../formal/OGMR/Lexicon.lean) · [Adapter.lean](../formal/OGMR/Adapter.lean) · [Graph.lean](../formal/OGMR/Graph.lean) · [Engine.lean](../formal/OGMR/Engine.lean) · [Examples.lean](../formal/OGMR/Examples.lean) · [Main.lean](../formal/Main.lean)
> - **英文规范主版（Normative English）**：[ogmr.md](ogmr.md)
> - **配套 C11 API 规范（v0.9.0）**：[c-api.zh-CN.md](c-api.zh-CN.md)（[English](c-api.md)）
> - **配套标准 C11 头文件（v0.9.0，35 函数）**：[ogmr.h](../native/include/ogmr/ogmr.h)

---

## 1. 整体架构：底层单一开放网络 × 表层纯 $G=(V,E)$ 双层模块化（U05）

```mermaid
flowchart LR
    subgraph Surface["表层 API (U05: 模块化 · 缓存 · 生成器友好; 零 Port · 零 WORLD 边)"]
        Pat["OgmrPattern (nodes[], channels[B > 0])"]
        Comp["OgmrComposition (instances[], wires[])"]
        Pat -- "AddInstance + AddWire" --> Comp
    end

    subgraph Core["OGMR CoreIR Open FlowGraph"]
        InCh["自动入口 IN (conceptId == 0 && inDeg == 0)<br/>首次 ogmrRunStep 开启 · 携带 (instanceId, nodeId)"]
        Node["核心算子 CoreNode<br/>Router | Lif(Θ>0, γ) | WorldOut(conceptId, params, topoB)"]
        IntCh["纯内部测度信道 CoreEdge (B > 0)<br/>Skorokhod 流队 · 自动 APSP 测度转换"]
        OutCh["边界输出 OUT (conceptId != 0 作用信道 | conceptId == 0 终极汇)<br/>Option P1 带宽密封: FLOW / MATCH / REST"]
        InCh --> Node --> IntCh --> Node --> OutCh
    end

    subgraph Dict["统一词典 OgmrLexicon (零 Bridge)"]
        Lex["多源 Import · 双独立唯一名空间 (Measures / Concepts)<br/>O(|M|·|E|) Bellman-Ford 检环 + 字典序 APSP"]
    end

    subgraph World["任意目标世界 W (纯回调范式 A)"]
        Adapter["OgmrAdapter (纯值 OgmrChannelId · 受限 Open/StepContext)<br/>openChannel 权威返回 B_eff · Stage-0 无载荷 WakeChannel"]
    end

    Pat -- "直接 BuildGraph" --> Core
    Comp -- "扁平化 BuildGraph" --> Core
    Lex -. "密封 CompiledLexicon" .-> Core
    Core <-- "openChannel / stepChannel / closeChannel / mergeLoci" --> Adapter
```

- **表层 API（纯 $G=(V,E)$ 构图面）**：对外保留 `Pattern / Composition` 双层模块化以支持缓存与程序化生成（允许表层节点填 $\Theta=0,\;\gamma>0$），但彻底去除 `Port`、`Bridge` 与显式 `WORLD` 边：`conceptId != 0` 的节点自动作为世界作用 `OUT` 节点；`conceptId == 0 && 总入度 == 0` 的节点在 `BuildGraph` 时自动生成入口 `IN` 信道。
- **底层代数内核（`CoreGraph` IR）**：编译期经 `lowerGraph` 无损展开并拆分为 **3 种正交核心算子**：`.router(m)`（纯线性路由器）、`.lif(m, Θ>0, γ)`（纯标量漏积分蓄积器）与 `.worldOut(m, conceptId, clampedParams, topoB, origin)`（纯 Option P1 三出口世界边界算子，同时具备 $\Theta>0$ 与 `conceptId != 0` 的表层节点自动拆为 `.lif →(B=∞)→ .worldOut` 串联），配合自动推导的 `InEntryDef` 与按唯一 `edgeId` 索引的纯内部 `CoreEdge`。

---

## 2. 数学对象、形式化定理与静态/动态限制

### 2.1 世界 $W$、语境态 `Locus` $x$ 与密封无套利词典 `CompiledLexicon`

1. **目标世界 $W$**：
   - 底层多空间直和 $\mathcal{E}_W = \bigsqcup_\alpha \mathcal{E}_\alpha$（连续流形、离散实体、关系积空间 $V \times V$、合约/符号空间等）；
   - 世界演化态 $w = (\{\rho_s\}, g_W, \mathcal{L}_W) \in \mathcal{S}_W$。世界交互既可产生不可逆状态增量 $\Delta\rho_s$，也可建立随信道 `OPEN / CLOSE` 严格配对撤销的可逆生成元扰动 $\Delta\mathcal{L}_m$。
2. **语境态 `Locus` $x \in \mathcal{X}_W$ 的数学本质与 Core 运作法则**：
   - **数学定义**：$x \in \mathcal{X}_W \subseteq \mathcal{S}(\mathcal{A}_W)$ 是世界可观测量代数上的归一化正泛函（经典为概率测度 $\mathcal{P}(\mathcal{E}_W)$，极点 $\delta_e$ 携带实体 ID、空间坐标、碰撞法线、多方出资清单等全部领域结构）；
   - **Core 四条不透明字节流法则**：
     1. **三元组绑定同传**：沿任意信道流动的原子数据单元始终是 **`(x, m, μ)`**；
     2. **扇出无损复制**：节点向多条出边分流时，$x$ 原样复制至各分支；
     3. **统一标量池加权重心（`mergeLoci`）**：凡多路流汇入同一有状态标量池且原存量 $> 0$ 的合并点——**`.lif`（$\Theta > 0$）蓄积器**、**有限宽内部管道 `IntBuf`（$B_e < \infty$）** 及 **存量 $q > 0$ 的持久 `OutCh` 续杯**——统一调用 `mergeLoci` 计算加权重心 $x_{\text{merged}} = \operatorname{Bar}(\{(x_i, \mu_i)\})$（缺省或未写入 `OgmrLocusSink` 时回退至最大权重项）；而 **`.router`（$\Theta = 0$）与独立 $B=\infty$ 流** 按 **2A-1** 严格保持各自流身份（通过代数键 `StreamKey := inCh | intEdge | outFlow | lifPulse` 唯一标识，即使上游 `IntBuf` 短暂排空至 $0$ 再续流也绝不抖动重开信道，亦绝不把两颗独立火球合成假中点）；
     4. **回调内多态演化**：Adapter 仅在 `openChannel / stepChannel` 回调内通过 `ogmrOpenContextSetLocus / ogmrStepContextSetLocus` 演化 $x(\tau)$（或经 `ogmrStepContextAddMatch` 为命中分支赋新语境 `hitLocus`）。
3. **测度基 $\mathcal{M}$、双独立唯一名空间（N1 + 2A）与定理 2（无套利充要定理）**：
   - **Context 全局 ID 与多源 `Import`**：同一 `OgmrContext` 内 `MeasureId / ConceptId` 全局唯一；单 `OgmrLexicon` 内 `Measure` 名称与 `Concept` 名称分属**两个独立的非空唯一命名空间**（2A）；`Import` 对菱形重复的同一 ID 幂等去重，对同命名空间内异 ID 重名报错 `ALREADY_EXISTS`；跨词典桥接即合并 `Import` + `AddConversion`。
   - **定理 2（无永动机套利充要条件）**：设兑换边 $(u \to v,\; r_e > 0,\; \ell_e \in [0, 1))$ 将输入 $\mu$ 转为 $r_e\mu$ 目标测度并向世界逸出 $\ell_e\mu$ 原测度副产物。将副产物与产出同计入世界总价值时，不存在任何套利环路，**当且仅当**存在正价值函数 $v: \mathcal{M} \to \mathbb{R}_{>0}$ 使每条边满足 $\ell_e v(u) + r_e v(v) \le v(u)$，**当且仅当**兑换图 $G_M$ 中任意有向环 $C$ 满足：
     $$\prod_{e \in C} \frac{r_e}{1 - \ell_e} \le 1 \quad \Longleftrightarrow \quad \sum_{e \in C} \ln\frac{1 - \ell_e}{r_e} \ge 0$$
   - **多项式编译与密封 `CompiledLexicon`**：编译期以动态规划记忆化 Bellman–Ford（`bfMemoVec`，时间复杂度 $O(|\mathcal{M}|\cdot|E_M|)$，已由 `bfFast_eq_bf` 与 `validateConversions_sound` 证明等价与完备性）检环并构造全局 Lyapunov 估值 $v(m) > 0$，随后用 Floyd–Warshall 预计算唯一字典序最优路径 $p^*$（**1. 总转化率 $R^* = \prod r_e$ 最大 → 2. 总耗损率 $1-\prod(1-\ell_e)$ 最小 → 3. 跳数最少 → 4. 途径 `MeasureId` 顶点序列字典序最小**，确保多源 `Import` 顺序无关，由 `compileApsp_complete_and_optimal` 与 `compileApsp_self_identity` 完整证明完备性与全局唯一最优性），封装为携带静态合法性证明的密封 `CompiledLexicon`。运行期沿 $p^*$ 逐跳结算：每跳若 $\ell > 0$，将 $\ell\mu_j$ 以原测度 $m_j$ 送入 **`OUT(conceptId = NONE)`** 终极汇，账本记 $\text{convOut}[m_j] \mathrel{+}= (1-\ell)\mu_j$、$\text{unhandled}[m_j] \mathrel{+}= \ell\mu_j$、$\text{convIn}[m_{j+1}] \mathrel{+}= r\mu_j$。

---

### 2.2 开放信息流图 $G = (V:\text{Node},\; E:\text{Channel})$ 与静态验证

#### A. 顶点 `Node`（单测度 LIF 蓄积器 + 可选世界概念）

$$v = \big(m_v?,\; c_v?,\; \Theta_v \ge 0,\; \gamma_v \ge 0,\; \mathbf{p}_v\big)$$

- **严格参数个数契约（3A）与范围钳制**：若 $c_v = \text{NONE}$，必须满足 $|\mathbf{p}_v| = 0$；若 $c_v \neq \text{NONE}$，必须满足 $|\mathbf{p}_v| = |\text{paramRanges}(c_v)|$（若概念绑定了测度则 $m_v$ 自动继承或须与之相等），Core 对有限实参仅做词典 `[min, max]` 钳制。
- **漏积分-激发（LIF）动力学**：
  $$dA_v(\tau) = -\underbrace{\gamma_v A_v(\tau)\,d\tau}_{\text{持久 OUT(NONE) STEP}} + d\mu_{\text{in}, v}(\tau) + \sum_{e \to v} R^*(m_e \to m_v)\,d\mu_e(\tau) - \Theta_v\,dN_v(\tau)$$
  - **规范精确律与实现解耦**：规范本身严格定义为上述连续指数微分方程——常数连续流入 $I$ 在步长 $\Delta$ 上的精确解析解为 $A(\Delta) = A(0)e^{-\gamma_v\Delta} + \frac{I}{\gamma_v}(1-e^{-\gamma_v\Delta})$，精确泄漏 $\mu_{\text{leak}} = A(0) + I\Delta - A(\Delta)$ 送入持久 `OUT(NONE)`，跨阈时刻 $\tau_0 = -\frac{1}{\gamma_v}\ln\frac{I - \gamma_v\Theta_v}{I - \gamma_v A(0)}$。具体工程实现按目标数值表示实现该规范（例如 C/C++ 浮点运行时采用 `exp / expm1 / log`，而 Lean 4 纯有理数可执行内核将抽象 `DecayModel` 实例化为严格单调、保正、L-稳定的 Padé `[0/3]` 有理函数以在不引入超越函数公理的前提下做精确平账证明）。

#### B. 内部边 `Channel` 与量纲一致的自动拓扑瓶颈 `topologyBandwidth`（T2）

$$e = \big(u \in V,\; v \in V,\; \text{exitKind},\; w_e \in [0, 1],\; B_e \in (0, \infty]\big)$$

- **Skorokhod 队列切片**：任意内部边在步长 $d\tau$ 上输出 $\Delta q = \min(Q, B_e\,d\tau)$（$B_e = \infty$ 时 $\Delta q = Q$），其中 $B_e$ 以**源节点测度 $m_u$** 计价。
- **自动边界推导与量纲一致 `topologyBandwidth`**（`BuildGraph` 阶段装配完全部内部边后计算）：
  - **自动 `OUT(concept)`**（$c_v \neq \text{NONE}$）：将所有正权入边带宽经词典最优转换率 $R^*(m_u \to m_v) > 0$ 统一折算为 $m_v$ 单位后，与正权 `FLOW` 出边瓶颈取极小（空集和或空集极小均约定为 $+\infty$；当节点含 $\Theta_v > 0$ 拆为 `.lif → .worldOut` 时，该值反映上游进入蓄积器的稳态吞吐提示）：
    $$B_{\text{topo}}^{\text{out}}(v) = \min\!\Big(\sum_{e=(u\to v) \in E^-(v),\, w_e > 0} R^*(m_u \to m_v)\,B_e,\;\; \min_{e \in E^+_{\text{flow}}(v),\, w_e > 0} \frac{B_e}{w_e}\Big) \in (0, \infty]$$
  - **自动 `IN`**（$c_v = \text{NONE} \land \deg^-(v) = 0$）：
    $$B_{\text{topo}}^{\text{in}}(v) = \min_{e \in E^+(v),\, w_e > 0} \frac{B_e}{w_e} \in (0, \infty]$$
  - **权威边界带宽**：建图期零边界 $B$；所有边界信道（`IN` 与 `OUT(concept)`）的真实容量 $B_{\text{eff}} \in [0, \infty]$ 均由 Adapter 在 `openChannel` 中结合 `(direction, instanceId, nodeId, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)` 权威返回。

#### C. 三条静态图合法性准则（`validateGraph` 机器校验）

| 准则 | 静态校验内容 |
|---|---|
| **1. 入口存在性、测度可达与 3A 参数个数** | 可执行 `Graph` 至少含 1 个自动 `IN` 节点（`Pattern` 允许 0 个；无入边 `conceptId != NONE` 或入度 $>0$ 的断连节点静态合法但运行期无流入自保持静止）；所有节点满足 **3A 严格参数个数**与概念测度一致；内部边满足 $B_e > 0$ 且 $R^*(m_u \to m_v)$ 可达 |
| **2. 子马尔可夫权重与出口类型匹配** | $c_u = \text{NONE}$ 的出边必为 `exitKind = NONE` 且 $\sum w_e \le 1$；$c_u \neq \text{NONE}$ 的出边必为 `exitKind ∈ {FLOW, MATCH, REST}` 且三类出口各自独立满足 $\sum w \le 1$ |
| **3. 严格压缩零延迟反馈环（涵盖 `.lif` $B=\infty$ 环）** | 在所有 $B_e = \infty$ 内部边（涵盖 `.router`、**`.lif(Θ>0)` 跨阈瞬发通路**及 `.worldOut` 无条件事前 `FLOW` 边；仅排除由世界步进隔离的 `MATCH/REST`）构成的零耗时子图 $G_0$ 上，用定理 2 的 Lyapunov 估值 $v(m) > 0$ 校验每个含环 SCC 内所有顶点留在本 SCC 的有效缩放权重和 $\le 1$ 且至少一顶点严格 $< 1$ |

#### D. 边界信道对称表与 S1 / `StreamKey` 实例化法则

| 方向 | `conceptId` | `(instanceId, nodeId)` 原点溯源 | 产生条件与带宽/结算规则 |
|---|---|---|---|
| **`IN`** | 恒为 `NONE` | 单 Pattern 为 `(0, nodeId)`；Composition 为 `(instId, nodeId)` | 对每个 `conceptId == 0 && inDeg == 0` 节点于**首次 `ogmrRunStep`** 开启；`openChannel` 返回 $B_{\text{eff}} \in [0, \infty]$，`stepChannel` 返回有限供给 $s \in [0, \text{budget}]$ |
| **`OUT`** | $c_v \neq \text{NONE}$ | 单 Pattern 为 `(0, nodeId)`；Composition 为 `(instId, nodeId)` | 世界作用/载体/调制信道；`openChannel` 返回 $B_{\text{eff}} \in [0, \infty]$，`stepChannel` 返回有限消费 $\text{consumed} \in [0, \text{budget}]$ |
| **`OUT`** | `NONE` | 恒为 `(0, 0)` | **不可拒绝的终极未处理耗散汇**（持续 `leak` / 连续未连边余量 / 连续转换 `loss` 按槽位隔离键池化复用持久信道；离散脉冲走单次 `OPEN→STEP→CLOSE`）；全额计入 `unhandled`，禁止对其调用 `SetLocus / Close / AddMatch / WakeChannel` |

---

### 2.3 定理 1（Option P1）：统一带宽密封 3 出口方程与概念正交 `AddMatch`

对**任意**世界作用节点 $v$ 与**任意** $B_{\text{eff}} \in [0, \infty]$，设当拍续杯后总池 $Q = q(\tau^-) + I_{\text{step}} \ge 0$、$W_{\text{flow}} = \sum_{e \in \text{FLOW}(v)} w_e \in [0, 1]$：

1. **有容切片与密封存量**：
   $$\Delta q = \begin{cases} Q, & B_{\text{eff}} = \infty \\ \min(Q,\; B_{\text{eff}}\,d\tau), & B_{\text{eff}} < \infty \end{cases}, \qquad q_{\text{after}} = Q - \Delta q \ge 0$$
2. **事前静态 `FLOW`**：$\mu_{\text{flow}} = W_{\text{flow}}\,\Delta q$，$\text{budget} = (1 - W_{\text{flow}})\,\Delta q$。
3. **世界消费**：Adapter 返回 $\text{consumed} \in [0, \text{budget}]$，切片余量 $r_{\text{slice}} = \text{budget} - \text{consumed} \ge 0$。
4. **概念正交的无量纲耦合比例 `AddMatch`（Scheme G + N1）与 P1 密封分配池 $P$**：
   - **概念正交性原理**：上游概念（如 `ballistic`）绝不假设 `MATCH` 下游连接何种概念（伤害、治疗、冰冻或未连边 `OUT(NONE)`），亦不可窥探被密封的 $q_{\text{after}}$；Adapter 仅报告 0 至多项无量纲非负客观耦合度 $(x'_i, g_i \ge 0)$（若 $G = \sum_i g_i > 1$，Core 按 **N1** 等比归一化 $\tilde{g}_i = g_i / G$ 并报 `MATCH_GAIN_CLAMPED`；若 $G \le 1$ 则 $\tilde{g}_i = g_i, \tilde{G} = G$）：
   $$P = \begin{cases} r_{\text{slice}}, & \text{开启期 STEP（}q_{\text{after}}\text{ 100\% 密封！）} \\ r_{\text{slice}} + q_{\text{after}}, & \text{关闭期 CLOSE（调 ogmrOpenContextClose 或 ogmrStepContextClose）} \end{cases}$$
   $$\mu_{\text{match}, i} = \tilde{g}_i\,P, \qquad \mu_{\text{rest}} = (1 - \tilde{G})\,P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}}, & \text{开启期 STEP} \\ 0, & \text{关闭期 CLOSE} \end{cases}$$
   - **未连边兜底**：仅当 `MATCH` 或 `REST` 未连边（或出边权重和 $< 1$）时，未分配余量保连续性地流入 `OUT(NONE)`（$1 - W_{\text{flow}}$ 已划为 `budget`，绝不重复计入 `OUT(NONE)`）。
   - **机器证明保障**（[Channel.lean](../formal/OGMR/Channel.lean) & [Continuity.lean](../formal/OGMR/Continuity.lean)）：精确守恒（1A）、全分量非负（1B）、有限大带宽与 $B=\infty$ 精确退化全等（1C）、带宽 Lipschitz 连续（1D）、无条件带宽上限 $\mu_{\text{flow}} + \text{consumed} + \sum \mu_{\text{match},i} + \mu_{\text{rest}} \equiv \Delta q \le B_{\text{eff}}\,d\tau$（1G），以及与任意二维连续流半群 `ContinuousWorldAdapter` 耦合后的**严格时间步长切分不变性**（零步长漂移）。

---

### 2.4 强化运行不变量 `RunInv`、`dTau` 四阶段流水线与活性/停机保证

1. **四大机器证明运行期不变量 `RunInv`**（[Engine.lean](../formal/OGMR/Engine.lean)，由 `createRun` 建立并经任意序列 `stepRun / cancelRun` 及任意恶意返回值 Adapter 严格保持）：
   - **`LedgerBalanced`（开放系统精确平账）**：对每一测度 $m \in \mathcal{M}$，
     $$\mu_{\text{inflow}}(m) + \mu_{\text{conv,in}}(m) \;=\; \mu_{\text{absorbed}}(m) + \mu_{\text{held}}(m) + \mu_{\text{unhandled}}(m) + \mu_{\text{conv,out}}(m)$$
   - **`PhysicalHeldEq`（物理在途一致）**：账本 $\mu_{\text{held}}(m)$ 恒精确等于所有 `.lif` 蓄积器、内部管道 `IntBuf`、活跃 `OutCh` 缓冲及 `pendingTokens` 中测度 $m$ 的物理总和；
   - **`RunNonneg`（全状态与全账本非负）**：所有内部缓冲与全部 6 列账本累计量恒 $\ge 0$；
   - **`ClosedOutZeroQ`（关闭信道零滞留）**：凡非 `CANCELLED` 状态下已关闭的 `OutCh`，其缓冲必已 100% 结算清零（$q = 0$）。
2. **`ogmrRunStep(run, dTau)` 确定性流水线与精确 `remDt` 传播**：
   - **首次步进开启入口**：首次调用 `ogmrRunStep` 时开启全部自动 `IN` 信道（若在 `openChannel` 内调 `ogmrOpenContextClose` 则当场关闭）；
   - **Stage 0（无载荷唤醒零时排空）**：处理 `ogmrRunWakeChannel` 标记的活跃信道，调用 `stepChannel(dTau = 0, budget = 0)`——对 `IN` 强制 `budget = 0, supplied = 0`（严防无限宽 `IN` 被唤醒时二次注入或触发双重 $\alpha\cdot\beta$ 衰减）；对 `OUT(concept)` 允许在切片前执行 `SetLocus / AddMatch / Close`；
   - **Stage 1（`IN` 供给 + `.lif` 泄漏衰减 + 零延迟级联与鸽巢环尘排空）**：推进活跃 `IN`（即使 `budget = +∞` 亦拦截非有限返回）、对未跨阈 `.lif`（$A_v < \Theta_v$）结算 $\alpha/\beta$ 衰减与泄漏（保护因上拍配额截断而暂留的就绪节点 $A_v \ge \Theta_v$ 免受错误衰减；且仅当上游无任何活跃源 `!upstreamLive` 时才将 $< \text{quantumEpsilon}$ 的衰减残余守恒收尾，确保 60-FPS 极小连续涓流绝不被误抹零），并在当拍统一线程化的 `maxActivationsPerStep` 配额内排空零延迟级联。对零延迟子图 $G_0$（含 `.router` 环与 `.worldOut` 事前 `FLOW` 环），跟踪连续零延迟跳数 `zeroHops`：由鸽巢原理，仅当 `zeroHops >= |V_core|`（确已成环）且令牌测度 `< quantumEpsilon` 时才守恒排入 `OUT(NONE)`，既保证任意压缩零延迟环（含连续流）有限步收敛，又保证无环 DAG 上的极小步长切片零丢失；
   - **Stage 2（统一因果波推进：FIFO `IntBuf` → `OutCh(B_eff = ∞)` 菱形汇合 → 有限宽 `OutCh` + `EXACT_SUBSTEP` 尾段衰减闭合）**：按因果创建顺序（FIFO）单拍至多一次切片每条 `IntBuf`、结算 `B_eff = ∞`（或 `closedOnOpen`）的 `OutCh`（确保菱形分流汇入同一连续 `OutCh(B_eff = ∞)` 时先完成双支路 `mergeLoci` 再单次步进，严格保持定理 1C）及有限宽 `OutCh`，每步产出即时触发零延迟级联（彻底消除多级 `IntBuf₁ → IntBuf₂ → OutCh` 管线延迟，严格满足 `1×1s == 2×0.5s == 4×0.25s`）；持久 `OUT(NONE)` 池化键对同拍多命中槽位 `matchIdx` 与转换跳 `(targetNode, u, v)` 精细隔离，杜绝同拍同信道二次 `stepChannel`；空缓冲（$q = 0$）的已开持久 `OutCh` 每拍初置 `availDt = 0` 以精确承接步内延迟到达的 `remDt`；无论离散或停止续喂的连续有限宽 `OutCh`，若 $Q < B_{\text{eff}}\cdot\text{availDt}$ 提前耗尽，均传入精确活跃时长 `dtActual = Q / B_eff`，下游获得精确剩余步长 `availDt - dtActual`；`EXACT_SUBSTEP` 模式下，每个 `.lif` 节点按 `nodeDecayedDt[v]` 精确跟踪本拍已演进时长（使 Stage-2 `IntBuf → .lif` 与直接 `IN → .lif` 跨阈时刻完全等价），并在 Stage 2 因果波结束后对每个未跨阈 `.lif` 补齐精确剩余衰减 `dTau - nodeDecayedDt[v]`；
   - **Stage 3（活性保底、静止排空、干净取消与终态拒绝）**：若因触达 `maxActivationsPerStep` 导致仍有就绪 `.lif`（$A_v \ge \Theta_v$）或 `pendingTokens` 未处理，`Run` **绝不误判静止排空或提前关闭下游耗尽信道**，原地保留蓄积保持 `ACTIVE` 待下拍无缝续跑；仅当全部边界信道已关、全部缓冲与衰减节点归零且无就绪节点时，将无泄漏节点中 $0 < A_v < \Theta_v$ 的死锁残余经瞬时 `OUT(NONE)` 吐出并置为 `FINISHED`；对 `ACTIVE` 态调用 `ogmrRunCancel` 则零 `stepChannel`、零级联地对所有未关边界信道发送 `CLOSE(CANCELLED)` 并冻结在途 `held` 置为 `CANCELLED`；一旦 `Run` 处于终态（`FINISHED` 或 `CANCELLED`），再次调用 `ogmrRunStep / ogmrRunCancel / ogmrRunWakeChannel` 均零回调拒绝并返回 `OGMR_STATUS_INVALID_STATE`（Lean `engine_terminal_state_rejects_invalid_state` 机检对齐）。

---

## 3. 极简形式化文法（v0.9.0：纯 $G=(V,E)$ × 规范化 `ogmr.h` v0.9.0）

```text
/* ---- 1. Lexicon（Context 级全局 ID + 2A 双独立唯一名空间 + 多源 Import；零 Bridge） ---- */
Lexicon {
  imports[]     : Lexicon[]     // 同一 Context；菱形同 ID 幂等去重，同空间异 ID 重名报 ALREADY_EXISTS
  measures[]    : { measureId, name }
                                // 非空且在 measures 空间内唯一
  conversions[] : { fromMeasureId, toMeasureId, rate: f64, loss: f64 }
                                // rate > 0, 0 <= loss < 1; 全局检环 ∏ rate/(1-loss) <= 1; APSP: (max rate, min loss, min hops, min MeasureId[])
  concepts[]    : { conceptId, name, measureId?, paramRanges: Range[] }
                                // 非空且在 concepts 空间内唯一；min <= max
}

/* ---- 2. Surface Modularity（纯 G=(V,E)，零 Port、零 WORLD 边） ---- */
Pattern     { lexicon, nodes[], channels[] }   // Build 为可复用子图（允许 0 自动 IN），或直接 BuildGraph（需 >=1 自动 IN）
Composition { lexicon, instances[], wires[] }  // Wire = (fromInstanceId, fromNodeId, exitKind, toInstanceId, toNodeId, weight, bandwidth>0)

/* ---- 3. Surface Nodes & Internal Channels（3A 严格参数个数 + 自动推导边界） ---- */
Node {
  measureId? : MeasureId        // conceptId 绑定测度时可填 0 自动继承；入边异测度按 APSP 自动转换
  conceptId  : ConceptId        // 0 = 纯内部节点（总入度为 0 自动开 IN）；!= 0 = 自动世界 OUT 节点
  threshold  : f64              // Θ >= 0（>0 降阶为 .lif；=0 降阶为 .router 或 .worldOut）
  leak       : f64              // γ >= 0（Θ=0 时允许 >0 利好生成器，降阶时静默忽略）
  params[]   : f64              // 3A: conceptId==0 必为空；conceptId!=0 长度必等于 paramRangeCount，按 [min,max] 钳制
}

Channel {                       // 100% 纯内部有向测度流队 fromNodeId -> toNodeId（均 != 0）
  fromNodeId : NodeId
  toNodeId   : NodeId
  exitKind   : NONE | FLOW | MATCH | REST // from.conceptId==0 必为 NONE；!=0 必为 FLOW/MATCH/REST
  weight     : f64              // [0, 1]；同节点（或同 exitKind）出边权重和 <= 1
  bandwidth  : f64              // (0, +∞]（严格 > 0）
}

/* ---- 4. Algebraic Core IR（lowerGraph 生成，携带原点溯源与量纲一致 topoB） ---- */
CoreNode := Router(measureId)
          | Lif(measureId, Θ>0, γ>=0)
          | WorldOut(measureId, conceptId, clampedParams[], topoB, origin=(instanceId, nodeId))
InEntry  := { targetCoreNode, measureId, topoB, origin=(instanceId, nodeId) }
CoreEdge := { edgeId, fromCoreNode, exitKind, toCoreNode, weight, bandwidth }
```

### 3.1 JSON 交换格式 Schema（`spec/schemas/`）与跨语言一致性测试向量（`spec/vectors/`）

`ogmr.h` 核心保持零内置 JSON 解析依赖的纯 C11 Builder API；规范层在语言无关的自包含目录 `spec/` 下同时提供标准 **JSON Schema Draft 2020-12** 资产交换定义（`spec/schemas/`）与跨语言标准参考测试向量（`spec/vectors/`）：

- **资产交换格式 Schemas（`spec/schemas/`）**：
  - [lexicon.schema.json](schemas/lexicon.schema.json)（`format: "ogmr-lexicon/0.9.0"`）
  - [pattern.schema.json](schemas/pattern.schema.json)（`format: "ogmr-pattern/0.9.0"`）
  - [composition.schema.json](schemas/composition.schema.json)（`format: "ogmr-composition/0.9.0"`）
- **跨语言一致性测试向量（`spec/vectors/`，由 [vectors.schema.json](schemas/vectors.schema.json) 严格校验）**：
  - [lexicon.json](vectors/lexicon.json)（`format: "ogmr-vectors-lexicon/0.9.0"`）：词典合法/非法校验、菱形 `Import`、定理 2 无套利检环与 4 元字典序最优 APSP；
  - [graph.json](vectors/graph.json)（`format: "ogmr-vectors-graph/0.9.0"`）：Pattern 与 Composition 静态校验、自动 `IN/OUT` 推导、`(instanceId, nodeId)` 溯源、量纲折算 `topologyBandwidth` 与零延迟压缩环检定；
  - [runtime.json](vectors/runtime.json)（`format: "ogmr-vectors-runtime/0.9.0"`）：4 阶段执行流水线、Option P1 子步切分不变性、精确连续指数 LIF（`exp / expm1 / log`）`FIXED` 与 `EXACT_SUBSTEP` 模式、Stage-0 唤醒、取消、终态 `INVALID_STATE` 拒绝、`OUT(NONE)` 槽位隔离及全部 5 类诊断码防火墙。
- **RFC-8259 JSON 编码约定**（原生适配 C11 `yyjson`、`Ajv2020` `strict: true`、C++23 `std::optional<double>` 与 Rust `Option<f64>`）：
  1. **无限带宽（`+INFINITY`）**：缺省 `"bandwidth"` 字段或填 `null`；有限带宽填正浮点数 `> 0`。
  2. **无界参数区间端点（`-INFINITY` / `+INFINITY`）**：缺省 `"min"` / `"max"` 或填 `null`。
  3. **1-based 顺序数组索引**：`nodes[0..N-1]` 直接对应 1-based `OgmrNodeId` `1..N`，`instances[0..K-1]` 直接对应 1-based `OgmrInstanceId` `1..K`。

---

## 4. 七大跨领域端到端数学检验示例（纯 $G=(V,E)$ 表述 · 全部经 Lean 4 机检）

> [!TIP]
> 以下全部 7 个领域示例均已在 [Examples.lean](../formal/OGMR/Examples.lean) 中用纯 $G=(V,E)$ 图与 `decide +kernel` 完成精确有理数机器证明。涉及连续指数衰减 $\gamma > 0$ 的场景（检验 2B 欠额阈值、检验 4、检验 7），正文列出连续时间解析指数解以便直观对照，Lean 内核则对有理 Padé `[0/3]` 离散形式验证严格零误差平账。

### 检验 1：无 Carrier 两栖条件分流（$B=\infty$ / $B=10^6$ / 瓶颈连续 $B=4$）+ 间接路径多跳 `loss`
> - **词典**：`mana→ice(0.8, 0.1)`、`mana→fire(0.8, 0.1)`、`fire→mana(0.5, 0.3)`。定理 2 检环：$\frac{0.8}{0.9}\times\frac{0.5}{0.7} = \frac{4}{6.3} \le 1$ ✅；APSP 自动寻路 `fire→mana→ice`（总转化率 `0.4`）。
> - **纯 $G=(V,E)$ 图**：`N1_In(mana, concept=NONE)`（入度 0 自动 `IN`）→ `N2_Sensor(mana, concept=wet_sensor)`（自动 `OUT`）；`N2_Sensor` 出边：`MATCH → N3_Shock(ice, chill_shock)`，`REST → N4_Heat(fire, heat_wave)`；`N4_Heat` 出边：`REST → N5_Nova(ice, frost_nova)`。
- **离散脉冲 `100 mana`（$B_{\text{eff}} = \infty$ 与大有限带宽 $B_{\text{eff}} = 10^6$ 产出逐位全等结果）**：`N2_Sensor` 测得湿润耦合度调用 `AddMatch(0.7)`、`consumed = 0` → `MATCH = 70`、`REST = 30`；`N3_Shock` 吸收 `56 ice`（转换逸出 `7 mana` 归 `OUT(NONE)`）；`N4_Heat` 吸收 `14 fire`（逸出 `3 mana`），切片余量 `10 fire` 经 `REST` 走两跳 `fire→mana→ice`（逸出 `3 fire + 0.5 mana`，产出 `4 ice`）；`N5_Nova` 吸收 `3 ice`，余 `1 ice` 走未连边 `REST → OUT(NONE)`。三测度精确平账：`mana(105 == 105)`、`fire(24 == 24)`、`ice(60 == 60)` ✅。
- **P1 带宽瓶颈连续传感器子步不变性（流入 `10 mana/s > B_eff = 4 mana/s`）**：Adapter 每拍仅朴素调用 `AddMatch(0.7)`（零指数修正），Core 凭借 P1 带宽密封与 Stage-2 同拍级联，在 `1×1.0s`、`2×0.5s`、`4×0.25s` 三种切分下产出**逐位全等**有理数：`shock = 56/25`、`heat = 24/25`、`unhandledMana = 2/5`、`held = 6`，且全程仅打开 **2** 条按转换支路隔离的持久 `OUT(NONE)` 副产物信道（`mana→ice` 与 `mana→fire` 各 1 条，4 拍 `0.25s` 零抖动复用，`ex1_throttled_sensor_p1_substep_invariant`）✅。

### 检验 2：有 Carrier 持续过程（耗散尾迹 / 静态 `FLOW` / 无下游 `MATCH` 爆炸 / 单节点自环穿透 / 欠额起爆阈值）
> - **语境与参数**：`x(τ) = {pos: 20τ, dist: 20τ, tag}`；`ballistic` 词典带 2 个参数区间（`params = [speed=20, maxRange=60]`，满足 3A 严格参数个数，`openChannel` 返回 $B_{\text{eff}} = 10/\text{s}$）。
- **子验 2A（极简无出边火球：`N1_In(fire, NONE) → N2_Ball(fire, ballistic)`，零下游出边）**：
  - 飞行期每步切片 `Δq = 10·dτ`，推进消耗 `6·dτ`，未消费的 `r_slice = 4·dτ` 经未连边 `REST` 汇入**唯一 1 条持久 `OUT(NONE)`** 表现为沿途火星尾迹；`1.5s`（`30m`）撞墙时回调内调 `AddMatch(x_wall, 1.0)` + `Close`：
  - **固定步长 `dτ = 0.5s`（`ex2a_bare_fireball_verified` 机检值）**：前两拍（`0..1.0s`）散出火星尾迹 `2 + 2 = 4`；第 3 拍（`1.0..1.5s`）撞墙关闭时 $P = r_{\text{slice}}(2) + q_{\text{after}}(85) = 87$ 全额作为未连边 `MATCH` 瞬时 `OUT(NONE)` 交世界触发剧烈爆炸，总账 `9(推进) + 4(尾迹) + 87(爆炸) = 100` ✅；
  - **连续极限 `dτ → 0`（或在 `t_hit = 1.5s` 精确切步，`theorem_collision_step_discretization_bound`）**：关闭瞬时 $r_{\text{slice}} \to 0$，收敛至 `9(推进) + 6(尾迹) + 85(爆炸) = 100` ✅。
- **子验 2B / 2C（静态 `FLOW(w=0.4) → N3_Heal(heal_aura)` + `MATCH → N4_Boom(boom)`）**：每步切片 `10·dτ` 中 Core 事前直切 **`4·dτ` 给 `FLOW`** 持续供能治疗光环，余 `6·dτ` 作 `ballistic` 预算：
  - **满额推进穿透（2 段 DAG `Ex2B` 与单节点 `REST → N2_Ball` 自环 `Ex2C` 逐位全等）**：`1.0s`（`20m`, $q_{\text{after}}=90$）擦碰敌人 1 调 `AddMatch(x_e1, 0.4) + Close` → `MATCH` 炸敌人 1 `36`，`REST` 将残余 `54` 送入续飞节点或自环回 `N2_Ball`（当拍剩余时间 `remDt = 0`，下拍无缝开启新信道续飞、零双倍步进）；`2.0s`（`40m`, $q_{\text{after}}=44$）正中敌人 2 调 `AddMatch(x_e2, 1.0) + Close` → 炸 `44`。总账 `8(治疗) + 12(推进) + 36(敌1) + 44(敌2) = 100` ✅；
  - **射程到距自爆（`REST → N4_Boom`）**：`3.0s` 达 `60m` 调 `SetLocus(x_maxRange) + Close`（零 `AddMatch`）→ 残余 `70` 走 `REST` 自爆，总账 `12 + 18 + 70 = 100` ✅；
  - **欠额推进 + 下游 LIF 起爆阈值（`N4_Boom(Θ=50, γ=0.5)`，`consumed = 2·dτ`）**：飞行期 `r_slice = 4·dτ` 持续流入 `N4_Boom`，稳态上限 $4 / 0.5 = 8 < 50$ 绝不误爆（仅经 `leak` 散出火星，解析值 `5.785`）；`3.0s` 到距 `Close` 倾倒 `70` 使蓄积跃过 `50`（解析值 `76.215`）轰然起爆 `50`，余热经 `leak` 散尽，总账精确 `100`（`ex2b_partial_threshold_verified`）✅。

### 检验 3：经济托管契约（`(instanceId, nodeId)` 多入口溯源 + 休眠 $B_{\text{eff}}=0$ + `mergeLoci` + 零 `returned` 退款）
> - **纯 $G=(V,E)$ 图**：两个独立自动 `IN` 入口 `N1_InA(gold, NONE)`、`N2_InB(gold, NONE)` 汇入 `N3_Pool(gold, Θ=100, γ=0, NONE)` → `N4_Escrow(gold, escrow)`（`openChannel` 返回休眠带宽 $B_{\text{eff}} = 0$），`N4_Escrow` 仅连 `MATCH → N5_Pay(gold, pay)`（`REST` 悬空不连边）。Adapter 在 `openChannel` 中直接通过 `info.nodeId`（`1` vs `2`）精确绑定买家 A / B 初始出资语境，无需猜测 `channelId`。
- **履约成交**：A 投 `60`、B 投 `40` 在 `N3_Pool(Θ=100)` 经 `mergeLoci` 合成为 `{A:60, B:40}` 注入休眠 `N4_Escrow`（期间推进任意步 0 损耗空转）；卖家 C 履约时宿主调 `ogmrRunWakeChannel(run, escrowChId)`，下拍 Stage 0 回调内调 `AddMatch(x_C, 1.0) + Close` → `N5_Pay` 向 C 支付 `100 gold` ✅；
- **违约撤单**：唤醒后仅调 `Close` → 未连边 `REST` 将 `100 gold` 连同 `{A:60, B:40}` 语境经瞬时 `OUT(NONE)` 交 Adapter 按出资比例原路退还 ✅；
- **众筹未满额排空**：仅 A 投 `60` 后双方关闭入口 → Stage 3 静止不动点自动将 `N3_Pool` 内卡住的 `60 gold` 连同 `x_A` 经瞬时 `OUT(NONE)` 退回买家 A，`Run` 正常 `FINISHED` ✅。

### 检验 4：开放连续流（`openChannel` 放大 $B_{\text{eff}}$ + S1 内部平滑管 + `FIXED` vs `EXACT_SUBSTEP` + 关 `IN` 保活）
> - **纯 $G=(V,E)$ 图**：`N1_In(mana, NONE)` → `N2_Charge(fire, Θ=30, γ=0.1, NONE)` → **有限宽内部边 `(B = 10/s)`** → `N3_Laser(fire, fire_beam)`（$B_{\text{eff}} = \infty$）。`N1_In` 的 `topologyBandwidth = +∞`，施法者 Adapter 在 `openChannel` 中返回真实供给速率 $B_{\text{eff}} = 15/\text{s}$（设 `mana→fire` 转化率 `1.0`）。
- 连续解析首跨时刻 $\tau_0 = 2.2314\text{s}$：在 `dτ = 1.0s` 下，`FIXED` 模式于第 3 拍整拍切片喷出激光，`EXACT_SUBSTEP` 模式于 $[2, 3)\text{s}$ 步内精确切出余步 $\Delta = 0.7686\text{s}$ 立即喷射 `7.686`（解析平账 `45.000 == leak(3.903) + emit(7.686) + held_pipe(22.314) + held_lif(11.097)`；Lean `ex4_n2_substep_fires_early_and_conserves` 对有理内核精确机检通过）✅；
- **S1 与开放保活**：有限宽内部边 `IntBuf(B=10/s)` 将周期跨阈脉冲平滑续杯为**唯一 1 条连续激光 `OutCh`**（`laserOpens = 1`）；`t = 4s` 关闭 `IN` 后 `Run` 继续保活排空管内缓冲与 `.lif` 余热（低于 `quantumEpsilon` 时守恒收尾清零）后 `FINISHED` ✅。

### 检验 5：2B-1 严格压缩反馈环（谐振回声脉冲环 + 静止不动点排空）
> - **纯 $G=(V,E)$ 图**：`N1_In(mana, NONE)` 经路由节点 `N2_Split(mana, NONE)` 分两路：`w = 0.5, B = ∞` 去往 `N3_Pulse(mana, echo_pulse)`；`w = 0.5, B = 20/s` 去往 `N4_Delay(mana, Θ=10, γ=0, NONE)` 后回连 `N2_Split`。
- `100 mana` 注入后以 `dτ = 0.5s` 推进：首拍直出 `50`，随后回授管每拍切 `10` 触发 `N4_Delay` 回馈 `N2_Split` 再分半（连响 9 拍各出 `5`），最终 `N4_Delay` 内不足阈值的 `5 mana` 经静止不动点 `OUT(NONE)` 排空，精确平账 `50 + 9×5 + 5 = 100` ✅。

### 检验 6：可逆调制场 $\Delta\mathcal{L}_m$（奥术护盾：`closeChannel` 保底撤销 + Stage-0 击碎唤醒 `REST` 反伤）
> - **纯 $G=(V,E)$ 图**：`N1_In(mana, NONE)` 一次性注入 `50 mana` → `N2_Shield(mana, arcane_shield)`（`openChannel` 建立世界减伤场 $\Delta\mathcal{L}_{\text{shield}}$ 并返回维持消耗率 $B_{\text{eff}} = 10/\text{s}$），出边 `REST → N3_Recoil(mana, shatter_nova)`。
- **自然维持到期（5.0s）**：每拍 `stepChannel` 全额消费维持预算 `10·dτ`（$r_{\text{slice}} = 0$），`5.0s` 耗尽时 Core 保底触发 `closeChannel(DEPLETED)`，Adapter 撤销 $\Delta\mathcal{L}_{\text{shield}}$，总账 `50 absorbed` ✅；
- **中途被重击击碎（2.0s）**：前 `2.0s` 维持消耗 `20`，缓冲余 `30`；Boss 破盾时宿主调 `ogmrRunWakeChannel(run, shieldChId)`，下拍 Stage 0 回调内调 `SetLocus(x_shatter) + Close` → Core 触发 `closeChannel(BY_WORLD)` 撤销护盾并将密封余量 `30 mana` 带 `x_shatter` 沿 `REST` 送入 `N3_Recoil` 瞬间反伤 Boss，总账 `20 + 30 = 50` ✅。

### 检验 7：多源异种测度 LIF 同步符合汇合（`50 spirit + 1 lifespan → summon`，零 `minArrivals`）
> - **词典**：`spirit → ritual (rate = 1.0)`，`lifespan → ritual (rate = 50.0)`（单向汇入 `ritual`，不可互换）。
> - **纯 $G=(V,E)$ 图**：双自动 `IN` 入口 `N1_InSpirit(spirit, NONE)`（`openChannel` 按 `nodeId` 返回 $B_{\text{eff}} = 10/\text{s}$）→ `N3_SpiritGate(spirit, Θ=50, γ=0, NONE)` → `N5_Summon(ritual, Θ=90, γ=0.5, NONE)` → `N6_Ritual(ritual, summon)`；以及 `N2_InLife(lifespan, NONE)`（$B_{\text{eff}} = 0.2/\text{s}$）→ `N4_LifeGate(lifespan, Θ=1, γ=0, NONE)` → `N5_Summon`。
- **防单源作弊上界**：单灌任意一路最快每 $5.0\text{s}$ 才产出 1 发 `50 ritual` 脉冲，在 $\gamma = 0.5/\text{s}$ 泄漏下 `N5_Summon` 峰值上界 $A_{\max} = \frac{50}{1 - e^{-2.5}} \approx 54.47 < 90$（有理 Padé `[0/3]` 下亦严格 $< 90$，`ex7_single_source_cheat_impossible` 机检通过），**永不可能单源误触发**！
- **双源同步激发**：两路脉冲在同步时间窗 $\Delta t \le \frac{1}{0.5}\ln\frac{50}{40} \approx 0.446\text{s}$ 内先后到达时，`mergeLoci` 合成双献祭语境且水位越过 `90` 激发召唤，前序等待损耗与激后余热全额经持久 `OUT(NONE)` 散尽，三测度账本 100% 精确守恒（`ex7_coincidence_summon_verified`）✅。

---

## 5. 验证看板（v0.9.0 数学规范 × Lean 4.36.0 `383` 定理 × `ogmr.h` v0.9.0 `35` 函数）

| 板块 | 锁定结论 | 验证状态 |
|---|---|---|
| **统一词典与测度代数** | Context 全局 ID + **2A 双独立非空唯一名空间** + 多源菱形幂等 `Import`（零 `Bridge`）+ $O(|\mathcal{M}|\cdot|E|)$ 记忆化 Bellman–Ford 定理 2 检环 + 完备全局最优字典序 APSP + 密封 `CompiledLexicon` | ✅ Lean 4 机检 |
| **纯 $G=(V,E)$ 与静态规则** | 零 `Port`、零 `WORLD` 边；`Pattern / Composition` 扁平化健全性 + 自动 `IN/OUT` 推导 + **1A `(instanceId, nodeId)` 溯源** + **3A 严格参数个数** + 量纲一致 T2 `topologyBandwidth` + Perron–Frobenius 零延迟压缩环完备证明 | ✅ Lean 4 机检 |
| **Option P1 与概念正交耦合** | 任意 $B_{\text{eff}} \in [0,\infty]$ 统一三出口方程 + **无量纲 `AddMatch` `gain`（Scheme G + N1 等比归一化）** + 连续 Adapter 半群子步不变性 + 统一因果波多级 `IntBuf` 零管线延迟 | ✅ Lean 4 机检 |
| **强化运行不变量与 C11 ABI** | `RunInv` + `ChannelIdInv` + 终态精确总守恒 + 鸽巢 `zeroHops` 环收敛 + `EXACT_SUBSTEP` + 规范化 35 函数 `ogmr.h` v0.9.0（Clang C11 `-Wshadow -Werror`） | ✅ 双重验证通过 |
