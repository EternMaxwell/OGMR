# OGMR C11 API 规范与手册 v0.9.0（纯回调范式 A × 纯 $G=(V,E)$ × 规范化 35 函数）

> [!NOTE]
> 本文档为 **OGMR C11 API 规范 v0.9.0**（全套规范、头文件与形式化验证套件遵循 SemVer 2.0.0 统一为 **`0.9.0`**），英文规范主版见 [c-api.md](c-api.md)；与形式化规范 [ogmr.zh-CN.md](ogmr.zh-CN.md)（[English](ogmr.md)）**v0.9.0**（Lean 4.36.0 `231` 公开 / `383` 总定理零 `sorry`，见 [formal/](../formal/OGMR.lean)）及标准头文件 [ogmr.h](../native/include/ogmr/ogmr.h) **v0.9.0**（**35 个正交 C11 函数**）严格 1:1 同构。

---

## 1. 对象与所有权模型（11 个统一不透明指针句柄 + 5 个纯值 ID）

### 1.1 三类不透明指针句柄（统一 `typedef struct Ogmr*Impl* Ogmr*`）

| 类别 | 句柄类型 | 生命周期与所有权规则 |
|---|---|---|
| **引擎与不可变资产** | `OgmrContext`、`OgmrLexicon`、`OgmrPattern`、`OgmrGraph` | 内部自动维持依赖引用（如 `Graph` 持有 `Lexicon`，`Run` 持有 `Graph` 与 `Context`）；宿主可以**按任意顺序**调用 `ogmr*Release`，`Release(NULL)` 恒为空操作 |
| **建图与词典构造器** | `OgmrLexiconBuilder`、`OgmrPatternBuilder`、`OgmrCompositionBuilder` | 单一所有者可变构造器；调用 `Build / BuildGraph` **不销毁**构造器（支持增量派生多个快照），用毕显式调用 `ogmr*BuilderRelease` |
| **运行实例与受限上下文** | `OgmrRun`（运行期实例）；`OgmrOpenContext`、`OgmrStepContext`、`OgmrLocusSink`（回调受限令牌） | `OgmrRun` 为单一所有者（零 `AddRef`，`Create/Release` **零回调**）；3 个受限上下文令牌**仅在对应回调栈帧内有效**，回调返回后立即失效（复调报 `OGMR_STATUS_INVALID_STATE`） |

### 1.2 五个纯值 ID（统一 `0 = OGMR_*_ID_NONE` 哨兵）

- **Context 全局唯一 ID**：`OgmrMeasureId`、`OgmrConceptId`（`uint32_t`）由 `OgmrContext` 统一分配，跨同一 `Context` 下的多个 `OgmrLexicon` **永不撞号**；单 `OgmrLexicon` 内 `Measure` 名与 `Concept` 名分属**两个独立的非空唯一命名空间**（**2A**），通过 `ogmrLexiconBuilderImport` 多源合并词典时，菱形同 ID 幂等去重、异 ID 同名返回 `OGMR_STATUS_ALREADY_EXISTS`。
- **局部构图 ID**：`OgmrNodeId`（Pattern 内 1-based）、`OgmrInstanceId`（Composition 内 1-based）。
- **运行期纯值信道 ID**：`OgmrChannelId`（`uint64_t`，单 `OgmrRun` 内 1-based 单调递增永不复用）——**零 `OgmrChannel` 句柄对象、零引用计数、零 `channelUserdata`**。

---

## 2. 控制流范式选型结论：为何锁定纯回调范式 A

| 对比维度 | **纯回调范式 A（v0.9.0）** | 句柄式异步通道（已淘汰） | Sans-IO 批拉取 / 指令流（已淘汰） |
|---|---|---|---|
| **API 体积与心智负担** | **最薄（全库 35 函数，运行期仅 6+6 函数）** | 膨胀（需 `OgmrChannel` 引用计数、`UserData`、外部写接口） | 膨胀（需 `Advance/Pump` 状态机、`Consume`、`SubmitMerge`、`union`） |
| **状态可见性与内存安全** | **100% 状态变更收口在回调内**；`Create/Release` 零回调根治析构 UAF | 回调外随时 `SetLocus/Close/Supply` 易引发跨帧悬垂与竞态 | 无回调，但异步漏报 `Consume` 只能靠运行时兜底 |
| **`OPEN` 权威带宽协商** | `openChannel` 读取只读 `topologyBandwidth` 直接 **`return double B_eff`**（零 `SetBandwidth`） | 需额外 `InitBandwidth` 状态守卫 | 需跨批次 `OPEN → STEP` 往返 |
| **防 `OUT` 消费漏报** | **编译期强制**（`stepChannel` 签名返回 `double`） | 需额外 `Consume` 调用 | 运行时告警兜底 |
| **步内 `EXACT_SUBSTEP` 与级联** | **单次 `ogmrRunStep(run, dTau)` 内部闭环跑完** | 同左，但外部异步写破坏步内不变量 | 需宿主多轮 `while (pump)` 乒乓循环 |
| **休眠唤醒（$B_{\text{eff}} = 0$）** | 单一无载荷 1-bit **`ogmrRunWakeChannel(run, channelId)`** → 下拍 Stage 0 触发 `stepChannel(0, 0)` | 需在回调外传 `locus/supplied/gain` 载荷 | 需外部事件注入队列 |

---

## 3. 纯 $G=(V,E)$ 构图面与运行期核心契约

### 3.1 纯 $G=(V,E)$ 自动边界推导与 `(instanceId, nodeId)` 溯源（1A + 3A + T2）

1. **零 `Port`、零 `Bridge`、零 `WORLD` 边**：
   - `OgmrPatternBuilder` 只有 `AddNode` 与 `AddChannel`（纯内部有向边 `fromNodeId -> toNodeId`，严格 `bandwidth > 0`）；
   - `OgmrCompositionBuilder` 只有 `AddInstance` 与 `AddWire`（直接按 `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)` 跨实例连边）；
   - **`conceptId != 0`** 的节点自动成为向世界作用的 `OUT(concept)` 节点；**`conceptId == 0 && 总入度 == 0`** 的节点在 `BuildGraph` 时自动成为无概念入口 `IN` 节点（可执行 `OgmrGraph` 要求至少 1 个自动 `IN` 节点；可复用子模块 `OgmrPattern` 允许 0 个）。
2. **3A 严格参数个数校验**：
   - `conceptId == OGMR_CONCEPT_ID_NONE` 时必须满足 `paramCount == 0`；
   - `conceptId != OGMR_CONCEPT_ID_NONE` 时必须满足 `paramCount == concept.paramRangeCount`（否则立即返回 `OGMR_STATUS_INVALID_ARGUMENT`），合法有限参数由 Core 自动钳制到词典 `[min, max]` 区间。
3. **1A 边界原点溯源 `(instanceId, nodeId)` 与量纲一致 `topologyBandwidth`（T2）**：
   - `OgmrChannelOpen` 直接携带发起该边界信道的 `(instanceId, nodeId)`：单 Pattern 直编 `BuildGraph` 时为 `(0, patternNodeId)`；Composition `BuildGraph` 时为 `(instanceId, patternNodeId)`；终极未处理汇 `OUT(NONE)` 为 `(0, 0)`——多入口图（如双买家托管、双祭品召唤）可直接按 `(instanceId, nodeId)` 精确区分，彻底无需硬编码猜测 `channelId`；
   - Core 在编译期将入边带宽按词典最优转换率 $R^*(m_u \to m_v)$ 统一折算为节点自身测度单位后，推导只读拓扑瓶颈 `topologyBandwidth` 传入 `OgmrChannelOpen`，由 `openChannel` 权威返回真实 $B_{\text{eff}} \in [0, +\infty]$。

### 3.2 概念正交性与 `ogmrStepContextAddMatch` 无量纲耦合比例契约（Scheme G + N1）

为什么 `ogmrStepContextAddMatch(context, hitLocus, gain)` 传递的是**无量纲耦合比例 `gain`** 而非固定目标测度定额？

- **第一性原理（概念正交性）**：在纯 $G=(V,E)$ 模块化图中，上游载体概念（如 `ballistic` 弹道）**绝不能假设**其 `MATCH` 出口后面接的是伤害（`boom`）、治疗（`heal`）、冰冻还是悬空未连边（`OUT(NONE)`），更不能在开启期窥探被 Option P1 严格密封的存量缓冲 $q_{\text{after}}$ 以防“定额击穿”。
- **客观物理语义**：Adapter 只负责报告本步客观接触/命中/聚焦耦合度 `gain >= 0`（例如擦碰 `0.4`、正面全命中 `1.0`、多目标按接触面积报告权重）：
  - 开启期（未调用 `Close`）：Core 严格从当拍切片余量 $P = r_{\text{slice}}$ 中切出 $g_i P$（$q_{\text{after}}$ 100% 密封，从根源杜绝 Zeno 带宽击穿）；
  - 关闭期（同拍调用 `ogmrStepContextClose`）：Core 释放密封缓冲 $P = r_{\text{slice}} + q_{\text{after}}$，按 $g_i P$ 送往 `MATCH`、$(1 - \sum g_i) P$ 送往 `REST`（如穿透残余续飞或碎盾反伤）；
  - **严格错误与归一化防火墙**：在 `IN` 或终极汇 `OUT(NONE)` 上调用返回 `OGMR_STATUS_INVALID_STATE`；单次传入 `NaN / ±INFINITY / < 0.0` 立即拒绝并返回 `OGMR_STATUS_INVALID_ARGUMENT`；同拍多次合法调用若总和 $G = \sum g_i > 1.0$，Core 按 **N1** 等比归一化 $g'_i = g_i / G$ 并触发 `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`（`reported = G, clamped = 1.0`）。

### 3.3 Stage-0 无载荷唤醒与单步执行流水线

外部世界事件（如托管契约履约、护盾被击碎、休眠入口触发）在 `ogmrRunStep` 之外发生时，宿主仅调用**无载荷 1-bit 信号** `ogmrRunWakeChannel(run, channelId)`。在下一次 `ogmrRunStep(run, dTau)`（含 `dTau = 0.0` 纯事件排空）中，Core 按固定确定性阶段推进：

1. **首次步进入口开启**：若为首次 `ogmrRunStep`，按确定性顺序对所有自动 `IN` 入口调用 `openChannel`；
2. **Stage 0（零步长唤醒排空）**：对已唤醒的活跃 `IN` 与 `OUT(concept)` 信道调用 `stepChannel(dTau = 0.0, budget = 0.0)`——此时 `IN` 预算恒为 `0.0`（仅允许 `SetLocus / Close`，严禁零时测度注入或引发无限宽 `IN` 二次步进），`OUT(concept)` 可安全执行 `SetLocus / AddMatch / Close`（提前关闭的 `OutCh` 直接按 $P = Q$ 结算并跳过当拍常规切片）；
3. **Stage 1（`IN` 供给 + 未跨阈 `.lif` 泄漏衰减 + 零延迟路由预级联）**：推进活跃 `IN` 信道、对 $A_v < \Theta_v$ 的 `.lif` 节点结算连续/脉冲流入与指数 LIF 泄漏衰减（`FIXED` 模式在 Stage 1 统一衰减，`EXACT_SUBSTEP` 模式按 `nodeDecayedDt` 在步内跨阈及 Stage 2 尾段精确补齐剩余衰减，同时保护活跃 `IN` 涓流与延迟就绪节点），并在 `maxActivationsPerStep` 护栏内排空零延迟级联（基于鸽巢原理 `zeroHops >= |V_core|` 将所有零延迟压缩环的亚量子残余守恒排入 `OUT(NONE)`，无环 DAG 极小切片零丢失）；
4. **Stage 2（统一因果波推进：FIFO `IntBuf` → `OutCh(B_eff = ∞)` → 有限宽 `OutCh` + `EXACT_SUBSTEP` 尾段衰减闭合）**：按因果创建顺序（FIFO）单拍单次切片每条 `IntBuf` 与每条活跃 `OutCh` 并即时级联，彻底消除多级 `IntBuf₁ → IntBuf₂ → OutCh` 无环管线延迟且保证菱形汇合至 `OutCh(B_eff = ∞)` 单次合并步进（确保 `1×1s == 2×0.5s == 4×0.25s` 精确半群不变、持久 `OUT(NONE)` 槽位隔离以及早耗尽剩余步长精确传播）；
5. **Stage 3（存活判定、静止不动点排空与终态错误防火墙）**：若触达 `maxActivationsPerStep`，未激发的就绪 `.lif`（$A_v \ge \Theta_v$）或 `pendingTokens` 原地保留且禁止误关下游信道、`Run` 保持 `ACTIVE` 待下拍续跑；仅当全部边界信道已关、全部内部缓冲清零、无衰减节点活跃且无就绪节点时，将 $\gamma_v = 0$ 节点内卡住的 $0 < A_v < \Theta_v$ 残余经瞬时 `OUT(NONE)` 排空后置为 `OGMR_RUN_STATE_FINISHED`。一旦 `Run` 进入终态（`FINISHED` 或 `CANCELLED`），对其调用 `ogmrRunStep`、`ogmrRunCancel` 或 `ogmrRunWakeChannel` 一律拒绝并返回 `OGMR_STATUS_INVALID_STATE`。

---

## 4. C11 安全防火墙与完整 35 函数速查表

### 4.1 五条硬性安全不变量

1. **`Create / Release` 零回调与终态拒绝铁律**：`ogmrRunCreate` 与 `ogmrRunRelease` **绝不**触碰 `adapter->userdata` 或调用任何回调；需提前终止并通知世界撤销调制场时，在 `ACTIVE` 态显式调用 `ogmrRunCancel(run)`；对已 `FINISHED / CANCELLED` 的终态 `OgmrRun` 调用 `Step / Cancel / WakeChannel` 一律零回调返回 `OGMR_STATUS_INVALID_STATE`。
2. **按 `OgmrRun` 作用域的严格非重入护栏**：在某个 `OgmrRun` 的 `openChannel / stepChannel / closeChannel / mergeLoci / onDiagnostic` 执行栈内再次对该 `OgmrRun` 调用 `ogmrRun*`（`WakeChannel / Step / Cancel`）一律立即返回 `OGMR_STATUS_REENTRANT_CALL`（不同 `OgmrRun` 实例互不干扰）。
3. **IEEE-754 全边界消毒**：
   - 建图/词典期：拒绝一切 `NaN`、负数阈值/泄漏、`rate <= 0`、`loss < 0 || loss >= 1`、`weight < 0 || weight > 1`、`bandwidth <= 0`、`range.min > range.max`；归一化 `-0.0 → +0.0`；
   - 运行期回调返回值：`openChannel` 返回 `< 0 / NaN` 钳制至 `0.0`（`BANDWIDTH_CLAMPED`）；**`IN` `stepChannel` 返回 `NaN / ±INFINITY / < 0` 一律钳制至 `0.0`（即便 `budget == +INFINITY` 亦绝不放行 `+INFINITY`！），有限超额钳制至 `budget`（`SUPPLIED_CLAMPED`）**；`OUT(concept)` `stepChannel` 返回 `NaN / < 0` 钳制至 `0.0`、`> budget` 钳制至 `budget`（`CONSUMED_CLAMPED`）。
4. **终极汇 `OUT(NONE)` 不可拒绝铁律**：`conceptId == OGMR_CONCEPT_ID_NONE` 的 `OUT` 信道代表必须归还世界的物理副产物/泄漏/未连边耗散，忽略 `openChannel / stepChannel` 返回值（全额计入账本 `unhandled`），且对其调用 `SetLocus / Close / AddMatch` 或 `WakeChannel` 均严格拒绝。
5. **紧凑 ABI、回调无状态直传参数与 16 字节对齐契约**：`OgmrBool` 与全部 7 个 `*_FORCE32` 枚举均为精确 4 字节；所有数组对（结构体字段与回调参数）统一遵循 Vulkan / WebGPU 风格的 **`(count, ptr)`**，切片视图 `OgmrBytesView / OgmrStringView` 保持 `span` 风格的 **`(data, size/length)`** 且 Core 传入回调的非空 `locus.data` 保证至少 `alignof(max_align_t)`（16 字节）对齐；`OgmrChannelOpen / Step / Close` 全程携带只读 `(paramCount, params)` 与 `sourceTag`（64 位下 `OgmrConceptDesc` `32 B` 零填充、`OgmrNodeDesc` `40 B`、`OgmrChannelOpen` `72 B` 零填充、`OgmrChannelStep` `72 B` 零填充、`OgmrChannelClose` `64 B`）；必填 ID 传 `0` 统一报 `INVALID_ARGUMENT`，非零未知 ID 统一报 `NOT_FOUND`。

### 4.2 全库 35 个导出函数签名一览

| 模块 | 导出函数（共 35 个） |
|---|---|
| **Context (2)** | `ogmrContextCreate`, `ogmrContextRelease` |
| **Lexicon (8)** | `ogmrLexiconBuilderCreate`, `ogmrLexiconBuilderImport`, `ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConversion`, `ogmrLexiconBuilderAddConcept`, `ogmrLexiconBuilderBuild`, `ogmrLexiconBuilderRelease`, `ogmrLexiconRelease` |
| **Pattern (7)** | `ogmrPatternBuilderCreate`, `ogmrPatternBuilderAddNode`, `ogmrPatternBuilderAddChannel`, `ogmrPatternBuilderBuild`, `ogmrPatternBuilderBuildGraph`, `ogmrPatternBuilderRelease`, `ogmrPatternRelease` |
| **Composition & Graph (6)** | `ogmrCompositionBuilderCreate`, `ogmrCompositionBuilderAddInstance`, `ogmrCompositionBuilderAddWire`, `ogmrCompositionBuilderBuildGraph`, `ogmrCompositionBuilderRelease`, `ogmrGraphRelease` |
| **Scoped Callbacks (6)** | `ogmrOpenContextSetLocus`, `ogmrOpenContextClose`, `ogmrStepContextSetLocus`, `ogmrStepContextAddMatch`, `ogmrStepContextClose`, `ogmrLocusSinkWrite` |
| **Runtime (6)** | `ogmrRunCreate`, `ogmrRunWakeChannel`, `ogmrRunStep`, `ogmrRunCancel`, `ogmrRunRelease`, `ogmrRunGetState` |
