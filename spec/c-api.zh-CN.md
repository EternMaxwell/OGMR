# OGMR C11 API 与二进制 ABI 参考（v1.0）

> Tier 3 — `native/include/ogmr/ogmr.h` 接口参考与 64 位标准布局 ABI

本文档说明 [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h)（规范基线 `v1.0`）：14 个不透明句柄、5 个值标识符、8 个 4 字节枚举、29 个 64 位标准布局结构体与 84 个导出函数。

连续理论见 [theory.zh-CN.md](theory.zh-CN.md)，运行时语义见 [runtime.zh-CN.md](runtime.zh-CN.md)，抽象接口见 [interface.zh-CN.md](interface.zh-CN.md)，形式化证明与 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。

## 目录

- [1. 头文件约定、通用契约与自定义分配器](#1-头文件约定通用契约与自定义分配器)
- [2. 不透明句柄与值标识符](#2-不透明句柄与值标识符)
- [3. C11 回调权限与输入钳制](#3-c11-回调权限与输入钳制)
- [4. 枚举定义（8 个 `*_FORCE32` 4 字节枚举）](#4-枚举定义8-个-_force32-4-字节枚举)
- [5. 标准布局结构体与 64 位 ABI（29 个结构体）](#5-标准布局结构体与-64-位-abi29-个结构体)
- [6. 导出 C11 函数（84 个函数）](#6-导出-c11-函数84-个函数)
- [7. 最小 C11 调用示例](#7-最小-c11-调用示例)
- [8. 形式化验证与 ABI TCB](#8-形式化验证与-abi-tcb)

---

## 1. 头文件约定、通用契约与自定义分配器

- **版本宏**：`OGMR_VERSION_MAJOR = 1` 与 `OGMR_VERSION_MINOR = 0` 锁定至规范基线 `v1.0`；`OGMR_VERSION_PATCH` 为独立的 12 位（`0..4095`）原生实现修订号，仅随缺陷修复与性能优化递增，不影响规范与 ABI 兼容性。
- **调用与可见性宏**：导出函数统一声明为 `OGMR_API <ret> OGMR_CALL <name>(...)`。
- **基础标量与哨兵**：`OgmrBool` 为 4 字节 `uint32_t`（`OGMR_FALSE = 0`、`OGMR_TRUE = 1`）；`OGMR_STRLEN = SIZE_MAX` 表示按 NUL 结尾的 C 字符串自动测长；五类值标识符均以 `0`（`OGMR_*_ID_NONE`）作为缺失哨兵（其中 `OgmrChannelId` 为 64 位 `uint64_t`）。

### 1.1 通用 ABI 契约

- **输出指针入口清零**：凡接收非 NULL 输出指针（指向句柄、值标识符或输出结构体 `out*`，含 `*Info`、`OgmrConversionRoute` 与 `OgmrJsonError`）的函数，均在参数校验前先将其清零或全零初始化。
- **NULL 安全引用计数与任意释放顺序**：全部 `ogmr*AddRef` 与 `ogmr*Release` 函数对 `NULL` 均为空操作。共享不可变句柄采用原子引用计数并由依赖对象内部保活，可按任意顺序释放。
- **Locus 16 字节对齐保证**：核心传入适配器回调的每个非空 `OgmrBytesView.data` 至少按 `max(16, alignof(max_align_t))` 字节对齐（64 位平台为 16 字节；`size == 0` 时 `data == NULL`）。
- **数组视图（计数在前、指针在后）约定**：所有数组视图统一采用 `(count, ptr)` 顺序，并要求 `count == 0 || ptr != NULL`。
- **并发与线程安全**：共享不可变句柄（`OgmrContext`、`OgmrLexicon`、`OgmrPattern`、`OgmrGraph`、`OgmrAdapter`）支持跨线程无锁并发读取（`OgmrAdapter` 无状态，世界 `userdata` 在每次 `Step`/`Cancel` 调用时传入并只需在单次调用期间有效）。独占所有权的可变构建器与 `OgmrExecution` 跨线程访问须外部加锁。
- **借用视图与回调载荷生命周期**：只读查询返回的 `*Info` 借用视图执行零堆分配，在所属 `OgmrLexicon` 或 `OgmrPattern` 存活期间持续有效。`DumpJson` 传给 `OgmrStringSinkFn` 的 UTF-8 切片仅在同步回调期间有效。回调载荷指针及其内嵌视图（`inLocus`、`outLocus`、`params`、`entries`）仅在当前回调执行期间借用有效。
- **编译期精确有理数校验**：构建期校验与图编译（权重和、无套利环、规范最优路由、平行无限边合并、零延迟收缩环与拓扑带宽求解）均对传入的 IEEE-754 输入执行精确有理数运算；有限正 `topologyBandwidth` 以单次就近偶舍入物化并钳制至 `[DBL_TRUE_MIN, DBL_MAX]`。
- **运行期 IEEE-754 Binary64 边界与不造量**：`ogmrExecutionStep` 保证单步有界终止、不造量与回调后零分配提交。回调边界上的 `budget` 对 `OUT(concept)` 公布向下安全的非 `FLOW` 预算（上限 `DBL_MAX`），对 `OUT(NONE)` 公布离散或合并耗散量，对 `IN` 公布本步供给上限（`dTau == 0.0` 时为 `0.0`，否则为 `B_eff * dTau`）。极端溢出按 `DBL_MAX` 分片排空（每汇每步至多 20 次回调，超过 `16 * DBL_MAX` 时有界饱和）。回调量化向下舍入 `< 1 ULP`，小于 `DBL_TRUE_MIN` 的边界量不改变内部路由。
- **运行期定宽精度与解析指数衰减**：运行期数值算术采用无堆分配的定宽扩展精度表示；核心在回调结算前预先保留可失败的暂存存储，并以零堆分配提交结果状态（与 `OUT_OF_MEMORY` 契约一致）。在可表达域内保留余量且不造量，不将正缓冲余额当作微尘丢弃。对正漏率 LIF 节点（`leak > 0`），原生运行时使用解析指数衰减 `exp(-leak * dTau)`，Lean 4 参考模型使用有理 Padé `[0/3]`；两者在临界阈值处的微小差异及超出定宽可表达域的极端大数抵消均受向下不造量保护。定宽运行期算术在有界相对指数窗口内工作；超出该动态范围的超稀疏子窗口余量将保守暂存至后续步长排空，严格守住不造量与因果容量约束（对子窗口补数与余量采用有界向下安全舍入，而非无界精确有理数守恒）。

### 1.2 通用状态码约定

除第 6 节具体函数另有说明外，所有返回 `OgmrStatus` 的函数遵循以下四条通用规则：

- **`OGMR_STATUS_OK`**：操作成功，所请求的输出槽均已写入。
- **`OGMR_STATUS_INVALID_ARGUMENT`**：必填指针为 `NULL`、数组视图违反 `count == 0 || ptr != NULL`、标量为 `NaN` 或越界、标识符为哨兵 `0`，或跨 `OgmrContext` 混用资产。
- **`OGMR_STATUS_REENTRANT_CALL`**：在分配器回调内重入同一可变构建器，或对当前正处于适配器回调中的 `OgmrExecution` 调用 `Step` / `Cancel`。
- **`OGMR_STATUS_OUT_OF_MEMORY`**：当前 `OgmrAllocator` 分配返回 `NULL`。

### 1.3 自定义内存分配器（`OgmrAllocator`）

- 当 `OgmrContextDesc.allocator` 非 `NULL` 时，`allocate`、`reallocate` 与 `deallocate` 必须全部非 `NULL`，否则 `ogmrContextCreate` 返回 `OGMR_STATUS_INVALID_ARGUMENT`。
- 核心保证 `alignment` 恒为非零 2 的幂次；`size` 不必是 `alignment` 的整数倍。
- 核心绝不以 `0` 尺寸调用 `allocate` / `reallocate`，也不以 `NULL` 调用 `deallocate`；`reallocate` 必接收非 `NULL` 指针与原 `(oldSize, alignment)`，且分配失败返回 `NULL` 时必须保持原内存内容完好。
- `allocator.userdata` 的生命周期必须长于 `OgmrContext` 及由其派生的一切句柄与临时 JSON 缓冲区。

---

## 2. 不透明句柄与值标识符

### 2.1 不透明指针句柄（14 个）

| 句柄类型 | 所属分组 | 职责 |
|---|---|---|
| `OgmrContext` | 共享不可变与根句柄 | 根共享句柄，管理内存分配策略、数值精度与单步激活上限配置，以及上下文全局测度/概念 ID 分配。 |
| `OgmrLexicon` | 共享不可变与根句柄 | 已编译的不可变无套利词典，预计算全测度对规范最优转换路由，支持只读查询与规范 JSON 导出。 |
| `OgmrPattern` | 共享不可变与根句柄 | 已编译的不可变可复用子图 G = (V, E)，用于 OgmrGraphBuilder 组合，支持只读查询与规范 JSON 导出。 |
| `OgmrGraph` | 共享不可变与根句柄 | 已编译的不可变可执行图（要求至少 1 个自动 IN 入口），支持自动入口只读预览。 |
| `OgmrAdapter` | 共享不可变与根句柄 | 无状态不可变回调分发表，可跨执行实例与世界并发复用；世界 userdata 在每次 Step/Cancel 调用时传入。 |
| `OgmrLexiconBuilder` | 独占所有权可变句柄 | 可变词典构建器，支持原子菱形导入、原子 LoadJson 与 Clear 复用；Build 后保持暂存状态不变。 |
| `OgmrPatternBuilder` | 独占所有权可变句柄 | 可变 Pattern 构建器，支持原子 LoadJson 与 Clear 复用，可编译为 OgmrPattern 或直接编译为 OgmrGraph。 |
| `OgmrGraphBuilder` | 独占所有权可变句柄 | 可变图组合构建器，支持多实例连线、原子 LoadJson 与 Clear 复用，展平编译为可执行 OgmrGraph。 |
| `OgmrAdapterBuilder` | 独占所有权可变句柄 | 可变适配器构建器，支持回调配置与 Clear 复用；Build 后保持配置不变。 |
| `OgmrExecution` | 独占所有权可变句柄 | 可变执行实例；每次调用 Step/Cancel 时传入世界 userdata，Create/Release 不触发回调，禁止对同一实例重入。 |
| `OgmrChannelOpenContext` | 回调作用域令牌 | 仅在当前活跃 inChannelOpen 或 outChannelOpen 回调内有效的非拥有作用域令牌。 |
| `OgmrInChannelContext` | 回调作用域令牌 | 仅在当前活跃 inChannelStep 回调内有效的非拥有作用域令牌。 |
| `OgmrOutChannelContext` | 回调作用域令牌 | 仅在当前活跃 OUT(concept) 的 outChannelPulse 或 outChannelStream 回调内有效的非拥有作用域令牌（只读 OUT(NONE) 上为 NULL）。 |
| `OgmrLocusSink` | 回调作用域令牌 | 仅在当前活跃 mergeLoci 回调内有效的非拥有 Locus 写入槽。 |

### 2.2 值标识符类型（5 个）

| 类型名 | 底层 C 类型 | 职责 |
|---|---|---|
| `OgmrMeasureId` | `uint32_t` | 上下文全局单调递增的测度标识符（0 = OGMR_MEASURE_ID_NONE）。 |
| `OgmrConceptId` | `uint32_t` | 上下文全局单调递增的概念标识符（0 = OGMR_CONCEPT_ID_NONE）。 |
| `OgmrNodeId` | `uint32_t` | 单个 OgmrPattern 内从 1 开始的局部节点标识符（0 = OGMR_NODE_ID_NONE）。 |
| `OgmrInstanceId` | `uint32_t` | 单个 OgmrGraphBuilder 内从 1 开始的局部实例标识符（0 = OGMR_INSTANCE_ID_NONE）。 |
| `OgmrChannelId` | `uint64_t` | 单个执行实例内从 1 开始单调递增的 64 位信道关联键（0 = OGMR_CHANNEL_ID_NONE）。 |

---

## 3. C11 回调权限与输入钳制

下表将 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节投影为 C11 函数与 `OgmrDiagnosticCode` 枚举值。

### 3.1 回调作用域权限矩阵

| 函数 | `IN` | `OUT(concept)` | `OUT(NONE)` | 作用域外 |
|---|---|---|---|---|
| `ogmrChannelOpenContextSetBandwidth` | 允许（`inChannelOpen`，默认 $+\infty$，$0$ = 持仓） | 允许（`outChannelOpen`，默认 $+\infty$，$0$ = 持仓） | 不调用（无 `outChannelOpen`） | `INVALID_STATE` |
| `ogmrChannelOpenContextSetOutLocus` | 允许（`inChannelOpen`） | 允许（`outChannelOpen`） | 不调用（无 `outChannelOpen`） | `INVALID_STATE` |
| `ogmrChannelOpenContextClose` | 允许（`inChannelOpen`，以 `BY_WORLD` 关闭） | 允许（`outChannelOpen`，导向 `REST` 并关闭） | 不调用（无 `outChannelOpen`） | `INVALID_STATE` |
| `ogmrInChannelContextSupply` | 允许（`inChannelStep`，钳制至 `[0, budget]`） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `INVALID_STATE` |
| `ogmrInChannelContextSetOutLocus` | 允许（`inChannelStep`） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `INVALID_STATE` |
| `ogmrInChannelContextClose` | 允许（`inChannelStep`，以 `BY_WORLD` 关闭） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `INVALID_STATE` |
| `ogmrOutChannelContextConsume` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（钳制至 `[0, budget]`） | 传入 `NULL`（传 `NULL` 返回 `INVALID_ARGUMENT`，过期句柄返回 `INVALID_STATE`） | `INVALID_STATE` |
| `ogmrOutChannelContextAddMatch` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（有限增益 $\ge 0$） | 传入 `NULL`（传 `NULL` 返回 `INVALID_ARGUMENT`，过期句柄返回 `INVALID_STATE`） | `INVALID_STATE` |
| `ogmrOutChannelContextSetOutLocus` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许 | 传入 `NULL`（传 `NULL` 返回 `INVALID_ARGUMENT`，过期句柄返回 `INVALID_STATE`） | `INVALID_STATE` |
| `ogmrOutChannelContextClose` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（`outChannelStream` 解封 $q_{\text{after}}$ 并以 `BY_WORLD` 关闭；`outChannelPulse` 为返回 `OK` 的空操作） | 传入 `NULL`（传 `NULL` 返回 `INVALID_ARGUMENT`，过期句柄返回 `INVALID_STATE`） | `INVALID_STATE` |
| `ogmrLocusSinkWrite` | 允许（仅 `mergeLoci`） | 允许（仅 `mergeLoci`） | 允许（仅 `mergeLoci`） | `INVALID_STATE` |

### 3.2 IEEE-754 输入钳制与诊断

| 输入来源 | 越界 / 非法输入 | 核心强制动作 | C11 诊断码 |
|---|---|---|---|
| `IN` `inChannelOpen` 或 `OUT(concept)` `outChannelOpen` 带宽 $B_{\text{eff}}$ | `NaN`、$-\infty$ 或 $< 0$ | 钳制为 $0$（密封持仓）；$+\infty$ 与默认值保持无界 | `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` |
| `IN` `inChannelStep` 供给量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$（$\Delta\tau = 0$ 时为 $0$） | `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` |
| `OUT(concept)` `outChannelPulse` / `outChannelStream` 消耗量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$ | `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` |
| 单步累计 `ogmrOutChannelContextAddMatch` 增益 | 单步累计增益和 $\sum g_k > 1$ | 按比例归一化至总和为 $1$，保持两两比值不变 | `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` |
| 同步级联 / 因果波激活次数 | 达到 `maxActivationsPerStep` 且仍有未完成任务 | 剩余就绪令牌与 LIF 节点保留至下一步 | `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` |

---

## 4. 枚举定义（8 个 `*_FORCE32` 4 字节枚举）

每个枚举均包含 `0x7FFFFFFF` 哨兵成员，在 64 位 LP64/LLP64 C11/C++ 平台上固定占用 4 字节（`sizeof == 4`）。

### `OgmrStatus`

覆盖构建、JSON 互换、只读查询、作用域回调及执行的统一 C11 状态码。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_STATUS_OK` | `0` | 操作成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `1` | 空必填指针、空名称、NaN/非法浮点数、非法区间/白名单/参数个数、索引越界、bandwidth < 0.0、负/非有限 dTau、跨上下文资产或活跃外部回调令牌，或哨兵 0 ID。 |
| `OGMR_STATUS_INVALID_STATE` | `2` | 回调令牌已过期（无论原属哪个上下文），或终态执行实例（FINISHED/CANCELLED）。 |
| `OGMR_STATUS_VALIDATION_FAILED` | `3` | 词典存在套利环、次马尔可夫权重和 > 1、测度转换不可达、非收缩零延迟环、缺少自动 IN 入口、缺少必填适配器回调，或非法 JSON 载荷。 |
| `OGMR_STATUS_ALREADY_EXISTS` | `4` | 同一词典命名空间内测度/概念重名，或原子导入时不同 ID 发生同名冲突。 |
| `OGMR_STATUS_REENTRANT_CALL` | `5` | 在执行实例的适配器回调期间重入该实例，或在同线程的分配器回调期间重入可变构建器。 |
| `OGMR_STATUS_NOT_FOUND` | `6` | 未知非零测度/概念/节点/实例 ID，或只读查询中未找到符号名。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | `7` | 内存分配失败（分配器返回 NULL）。 |
| `OGMR_STATUS_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrExitKind`

Pattern 与图组合中内部信道的出边出口类别。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_EXIT_KIND_NONE` | `0` | 无概念内部节点（conceptId == 0）的出边。 |
| `OGMR_EXIT_KIND_FLOW` | `1` | 世界动作节点（conceptId != 0）的静态预分流 FLOW 出边（按 dq 切分，受 Q 与单步剩余有限容量 B_eff * dTau 约束）。 |
| `OGMR_EXIT_KIND_MATCH` | `2` | 世界动作节点的接触/命中耦合 MATCH 出边。 |
| `OGMR_EXIT_KIND_REST` | `3` | 世界动作节点的余量补集 REST 出边。 |
| `OGMR_EXIT_KIND_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrStepMode`

步内 LIF 跨阈时机处理模式。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_STEP_MODE_FIXED` | `0` | 单步先注水后切片（Refill-Then-Slice）执行，并在步初统一计算 LIF 衰减。 |
| `OGMR_STEP_MODE_EXACT_SUBSTEP` | `1` | 在步内 LIF 跨阈时刻 tau0 处切分演化，并将剩余步长（dTau - tau0）向下游传播（leak == 0.0 时精确求解线性跨阈时刻；leak > 0.0 时求解解析指数跨阈时刻）。 |
| `OGMR_STEP_MODE_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrExecutionState`

`OgmrExecution` 生命周期状态（`0 = FINISHED` 保证零初始化安全）。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_EXECUTION_STATE_FINISHED` | `0` | 自然排空终态，无剩余缓冲或在途测度（对 NULL 句柄亦返回此值）。 |
| `OGMR_EXECUTION_STATE_ACTIVE` | `1` | 活跃执行态，接受 ogmrExecutionStep 与 ogmrExecutionCancel。 |
| `OGMR_EXECUTION_STATE_CANCELLED` | `2` | 经 ogmrExecutionCancel 显式取消的终态。 |
| `OGMR_EXECUTION_STATE_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrFlowKind`

由图拓扑推导并在 `outChannelOpen` 报告给 `OUT(concept)` 信道的流态类别。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_FLOW_KIND_CONTINUOUS` | `0` | 来自 IN 入口、有限带宽内部管道或持续 FLOW 出口的连续流。 |
| `OGMR_FLOW_KIND_PULSE` | `1` | 来自 .lif 跨阈发放或 OUT 信道关闭解封的离散脉冲量子。 |
| `OGMR_FLOW_KIND_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrCloseReason`

边界信道关闭时在 `inChannelClose` / `outChannelClose` 中报告的终止原因。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_CLOSE_REASON_DEPLETED` | `0` | 测度自然排空、瞬时脉冲结算完成或执行实例静默耗尽。 |
| `OGMR_CLOSE_REASON_BY_WORLD` | `1` | 由适配器通过 ogmrChannelOpenContextClose、ogmrInChannelContextClose 或 ogmrOutChannelContextClose（在 outChannelStream 中）主动关闭。 |
| `OGMR_CLOSE_REASON_CANCELLED` | `2` | 宿主显式调用 ogmrExecutionCancel。 |
| `OGMR_CLOSE_REASON_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrDiagnosticCode`

运行时钳制与激活上限诊断码。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_DIAGNOSTIC_CODE_NONE` | `0` | 哨兵值 / 无诊断。 |
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | `1` | inChannelOpen 或 outChannelOpen 带宽为 NaN、-INFINITY 或 < 0.0，已钳制为 0.0（密封持仓）。 |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | `2` | inChannelStep 供给量为 NaN、+-INFINITY、< 0.0 或 > budget，已钳制至 [0.0, budget]。 |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | `3` | outChannelPulse 或 outChannelStream 消耗量为 NaN、+-INFINITY、< 0.0 或 > budget，已钳制至 [0.0, budget]。 |
| `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` | `4` | 单步累计 ogmrOutChannelContextAddMatch 增益之和超过 1.0，已按比例归一化并保持两两比值不变。 |
| `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `5` | 触及 maxActivationsPerStep 上限且仍有未完成就绪任务，剩余任务顺延至下一步。 |
| `OGMR_DIAGNOSTIC_CODE_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrJsonErrorCode`

构建器 `LoadJson` 操作在 `OgmrJsonError` 中报告的结构化错误码。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_JSON_ERROR_NONE` | `0` | 无错误（零初始化哨兵）。 |
| `OGMR_JSON_ERROR_SYNTAX` | `1` | RFC-8259 词法或语法 JSON 解析错误。 |
| `OGMR_JSON_ERROR_SCHEMA_TYPE` | `2` | JSON 值的结构类型或基本类型不符。 |
| `OGMR_JSON_ERROR_MISSING_FIELD` | `3` | 缺少必填 JSON 对象字段或不可自动继承的测度/参数。 |
| `OGMR_JSON_ERROR_UNKNOWN_FIELD` | `4` | 未识别的 JSON 对象字段或未知命名概念参数。 |
| `OGMR_JSON_ERROR_UNRESOLVED_REF` | `5` | 未知测度、概念、Pattern、实例或节点引用。 |
| `OGMR_JSON_ERROR_DUPLICATE_NAME` | `6` | 重复的测度名、概念名、白名单项、参数名、局部节点名或实例名。 |
| `OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE` | `7` | 空名称、非法区间、非有限标量、权重超出 [0, 1]、带宽 < 0，或负阈值/漏率。 |
| `OGMR_JSON_ERROR_VALIDATION_FAILED` | `8` | 图/词典语义不变式违反（如参数个数不符、exitKind 不兼容或静态校验失败）。 |
| `OGMR_JSON_ERROR_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

---

## 5. 标准布局结构体与 64 位 ABI（29 个结构体）

全部 29 个公开结构体均为 C11 标准布局类型，要求自然平台对齐（禁止在 `#pragma pack(1)` 下包含 `ogmr.h`）。所有 64 位 `sizeof`、`alignof`、填充字节数及字段 `offsetof` 均经 Lean 4 与 C11 `_Static_assert` 校验。

### 5.1 64 位布局总览

| 结构体 | `sizeof` | `alignof` | 填充 | 用途 |
|---|---|---|---|---|
| `OgmrBytesView` | `16` | `8` | `0` | 非拥有不透明字节切片，表示位置上下文（Locus）；核心传入非空切片时保证 16 字节对齐。 |
| `OgmrStringView` | `16` | `8` | `0` | 非拥有 UTF-8 字节切片（以 NUL 结尾的 C 字符串可传 OGMR_STRLEN）。 |
| `OgmrRange` | `16` | `8` | `0` | 闭非空实数区间 [min, max]，支持 -INFINITY 与 +INFINITY 无界端点。 |
| `OgmrAllocator` | `32` | `8` | `0` | 可选自定义对齐内存分配器，在 ogmrContextCreate 时按值拷贝。 |
| `OgmrContextDesc` | `24` | `8` | `4` | 引擎级数值精度与单步激活上限配置（全零初始化即采用安全默认值）。 |
| `OgmrParamDesc` | `32` | `8` | `0` | 概念参数描述符，含可选 UTF-8 名称与闭钳制区间。 |
| `OgmrConceptDesc` | `40` | `8` | `0` | 词典概念描述符，含静态测度白名单与参数描述。 |
| `OgmrNodeDesc` | `40` | `8` | `4` | Pattern 节点描述符。 |
| `OgmrChannelDesc` | `32` | `8` | `4` | Pattern 内连接两个节点的有向内部信道描述符。 |
| `OgmrGraphChannelDesc` | `40` | `8` | `4` | OgmrGraphBuilder 中的跨实例内部信道描述符。 |
| `OgmrNamedPattern` | `24` | `8` | `0` | 传给 ogmrGraphBuilderLoadJson 的命名已编译 Pattern 条目。 |
| `OgmrJsonError` | `24` | `8` | `4` | 纯值 JSON 解析/校验诊断输出结构体。 |
| `OgmrExecutionDesc` | `32` | `8` | `4` | 单个执行实例的可选配置（ogmrExecutionCreate 会拷贝 *desc 及 initialLocus 字节内容）。 |
| `OgmrMeasureInfo` | `24` | `8` | `4` | 借自 OgmrLexicon 的只读测度元数据。 |
| `OgmrConceptInfo` | `48` | `8` | `4` | 借自 OgmrLexicon 的只读概念元数据。 |
| `OgmrConversionInfo` | `24` | `8` | `0` | 来自 OgmrLexicon 的只读原始有向转换边元数据。 |
| `OgmrConversionRoute` | `24` | `8` | `0` | 已编译的规范最优转换路由摘要。 |
| `OgmrNodeInfo` | `40` | `8` | `0` | 借自 OgmrPattern 的只读节点元数据。 |
| `OgmrChannelInfo` | `32` | `8` | `4` | 来自 OgmrPattern 的只读内部信道元数据。 |
| `OgmrGraphEntryInfo` | `16` | `8` | `4` | 来自已编译 OgmrGraph 的只读自动 IN 入口预览。 |
| `OgmrInChannelOpenInfo` | `48` | `8` | `4` | 传给可选 inChannelOpen 回调的自动 IN 边界信道开启载荷。 |
| `OgmrInChannelStepInfo` | `72` | `8` | `4` | 传给 inChannelStep 回调的连续 IN 供给步进载荷。 |
| `OgmrInChannelCloseInfo` | `56` | `8` | `0` | 传给可选 inChannelClose 回调的 IN 边界信道关闭载荷。 |
| `OgmrOutChannelOpenInfo` | `64` | `8` | `0` | 传给 outChannelOpen 回调的 OUT(concept) 边界信道开启载荷（OUT(NONE) 不调用）。 |
| `OgmrOutChannelPulseInfo` | `88` | `8` | `4` | 传给 outChannelPulse 回调的瞬时脉冲结算载荷（不含 dTau；conceptId == 0 表示离散只读 OUT(NONE) 耗散）。 |
| `OgmrOutChannelStreamInfo` | `96` | `8` | `4` | 传给 outChannelStream 回调的时间步进输出载荷（CONTINUOUS、有限带宽 PULSE 或合并的连续 OUT(NONE)）。 |
| `OgmrOutChannelCloseInfo` | `72` | `8` | `0` | 传给 outChannelClose 回调的 OUT(concept) 关闭载荷（自然终止与取消时与 outChannelOpen 1:1 配对；Release 跳过回调；OUT(NONE) 不调用）。 |
| `OgmrLocusMergeEntry` | `24` | `8` | `0` | 传入 N 元 mergeLoci 的加权 Locus 条目。 |
| `OgmrDiagnostic` | `32` | `8` | `4` | 运行时钳制与激活上限诊断载荷。 |

### 5.2 逐结构体字段布局

#### `OgmrBytesView`

非拥有不透明字节切片，表示位置上下文（Locus）；核心传入非空切片时保证 16 字节对齐。

*64 位 ABI 布局*：`sizeof = 16`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `data` | `const void*` | `8` | 字节指针（仅当 size == 0 时允许为 NULL）。 |
| `+8` | `size` | `size_t` | `8` | 字节长度。 |

#### `OgmrStringView`

非拥有 UTF-8 字节切片（以 NUL 结尾的 C 字符串可传 OGMR_STRLEN）。

*64 位 ABI 布局*：`sizeof = 16`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `data` | `const char*` | `8` | UTF-8 字节指针（仅当 length == 0 时允许为 NULL）。 |
| `+8` | `length` | `size_t` | `8` | UTF-8 字节数（非码点数），或 OGMR_STRLEN。 |

#### `OgmrRange`

闭非空实数区间 [min, max]，支持 -INFINITY 与 +INFINITY 无界端点。

*64 位 ABI 布局*：`sizeof = 16`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `min` | `double` | `8` | 下界（非 NaN、非 +INFINITY，且 min <= max）。 |
| `+8` | `max` | `double` | `8` | 上界（非 NaN、非 -INFINITY，且 min <= max）。 |

#### `OgmrAllocator`

可选自定义对齐内存分配器，在 ogmrContextCreate 时按值拷贝。

*64 位 ABI 布局*：`sizeof = 32`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `userdata` | `void*` | `8` | 不透明分配器上下文（须长于 OgmrContext 及全部派生对象存活）。 |
| `+8` | `allocate` | `OgmrAllocateFn` | `8` | 必填对齐内存分配回调。 |
| `+16` | `reallocate` | `OgmrReallocateFn` | `8` | 必填对齐内存重分配回调。 |
| `+24` | `deallocate` | `OgmrDeallocateFn` | `8` | 必填对齐内存释放回调。 |

#### `OgmrContextDesc`

引擎级数值精度与单步激活上限配置（全零初始化即采用安全默认值）。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `allocator` | `const OgmrAllocator*` | `8` | 自定义分配器，传 NULL 使用标准系统堆。 |
| `+8` | `maxActivationsPerStep` | `uint32_t` | `4` | 单步同步级联与 LIF 激活上限（0 = 默认 65536）。 |
| `+16` | `quantumEpsilon` | `double` | `8` | 无量纲相对微尘比率（<0/NaN/Inf 非法；0.0 = 默认 1e-9）。 |

#### `OgmrParamDesc`

概念参数描述符，含可选 UTF-8 名称与闭钳制区间。

*64 位 ABI 布局*：`sizeof = 32`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | 可选 UTF-8 参数名（空字符串表示仅按位置传参；非空名在同一概念内须唯一）。 |
| `+16` | `range` | `OgmrRange` | `16` | 已校验的闭参数钳制区间 [min, max]。 |

#### `OgmrConceptDesc`

词典概念描述符，含静态测度白名单与参数描述。

*64 位 ABI 布局*：`sizeof = 40`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | 必填非空 UTF-8 概念名，在概念命名空间内唯一。 |
| `+16` | `allowedMeasureCount` | `uint32_t` | `4` | 测度白名单数量（0 = 任意测度；1 = 唯一绑定测度支持自动继承；>= 2 = 显式白名单）。 |
| `+20` | `paramCount` | `uint32_t` | `4` | 概念参数个数。 |
| `+24` | `allowedMeasures` | `const OgmrMeasureId*` | `8` | 互异的已注册非零测度 ID 数组（仅 allowedMeasureCount == 0 时可为 NULL）。 |
| `+32` | `params` | `const OgmrParamDesc*` | `8` | 参数描述符数组（仅 paramCount == 0 时可为 NULL）。 |

#### `OgmrNodeDesc`

Pattern 节点描述符。

*64 位 ABI 布局*：`sizeof = 40`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | 0 = 当概念恰有 1 个允许测度时自动继承；否则为满足概念白名单的已注册测度 ID。 |
| `+4` | `conceptId` | `OgmrConceptId` | `4` | 0 = 内部节点（在编译后的 OgmrGraph 中总入度为 0 时自动成为 IN 入口）；非 0 = OUT(concept) 动作节点。 |
| `+8` | `threshold` | `double` | `8` | 有限 LIF 阈值（>= 0.0）。 |
| `+16` | `leak` | `double` | `8` | 有限 LIF 漏率（>= 0.0；threshold == 0.0 时允许 > 0，降阶时忽略）。 |
| `+24` | `paramCount` | `uint32_t` | `4` | conceptId == 0 时须为 0，否则须等于 concept.paramCount。 |
| `+32` | `params` | `const double*` | `8` | 有限参数值数组，编译期钳制至 concept.params[i].range。 |

#### `OgmrChannelDesc`

Pattern 内连接两个节点的有向内部信道描述符。

*64 位 ABI 布局*：`sizeof = 32`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | 从 1 开始的起点节点 ID（须 != 0）。 |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | 从 1 开始的终点节点 ID（须 != 0）。 |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | 内部源节点须为 NONE；概念源节点须为 FLOW、MATCH 或 REST。 |
| `+16` | `weight` | `double` | `8` | 有限次马尔可夫权重，取值 [0.0, 1.0]。 |
| `+24` | `bandwidth` | `double` | `8` | 非负信道容量，取值 [0.0, +INFINITY]（0.0 与 +INFINITY 均表示无限带宽）。 |

#### `OgmrGraphChannelDesc`

OgmrGraphBuilder 中的跨实例内部信道描述符。

*64 位 ABI 布局*：`sizeof = 40`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `fromInstanceId` | `OgmrInstanceId` | `4` | 从 1 开始的源实例 ID（须 != 0）。 |
| `+4` | `fromNodeId` | `OgmrNodeId` | `4` | 源 Pattern 内从 1 开始的节点 ID（须 != 0）。 |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | 按源节点 conceptId 校验出口类别。 |
| `+12` | `toInstanceId` | `OgmrInstanceId` | `4` | 从 1 开始的目标实例 ID（须 != 0）。 |
| `+16` | `toNodeId` | `OgmrNodeId` | `4` | 目标 Pattern 内从 1 开始的节点 ID（须 != 0）。 |
| `+24` | `weight` | `double` | `8` | 有限次马尔可夫权重，取值 [0.0, 1.0]。 |
| `+32` | `bandwidth` | `double` | `8` | 非负信道容量，取值 [0.0, +INFINITY]（0.0 与 +INFINITY 均表示无限带宽）。 |

#### `OgmrNamedPattern`

传给 ogmrGraphBuilderLoadJson 的命名已编译 Pattern 条目。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | 必填非空唯一 UTF-8 Pattern 标识符，供图 JSON 实例引用。 |
| `+16` | `pattern` | `OgmrPattern` | `8` | 必填非 NULL 的同上下文已编译 OgmrPattern 句柄。 |

#### `OgmrJsonError`

纯值 JSON 解析/校验诊断输出结构体。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `byteOffset` | `size_t` | `8` | 失败位置在 JSON 输入中的 UTF-8 字节偏移（从 0 开始，不可用时为 0）。 |
| `+8` | `line` | `uint32_t` | `4` | 源码行号（从 1 开始，不可用时为 0）。 |
| `+12` | `column` | `uint32_t` | `4` | 源码列号（从 1 开始，不可用时为 0）。 |
| `+16` | `code` | `OgmrJsonErrorCode` | `4` | 结构化错误分类（成功时为 OGMR_JSON_ERROR_NONE）。 |

#### `OgmrExecutionDesc`

单个执行实例的可选配置（ogmrExecutionCreate 会拷贝 *desc 及 initialLocus 字节内容）。

*64 位 ABI 布局*：`sizeof = 32`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `initialLocus` | `OgmrBytesView` | `16` | 初始 Locus 字节视图；核心会拷贝其内容并在自动 IN 信道开启时作为 inLocus 传入。 |
| `+16` | `sourceTag` | `uint64_t` | `8` | 宿主不透明归属标签（0 合法，核心不解释）。 |
| `+24` | `stepMode` | `OgmrStepMode` | `4` | OGMR_STEP_MODE_FIXED（0）或 OGMR_STEP_MODE_EXACT_SUBSTEP（1）。 |

#### `OgmrMeasureInfo`

借自 OgmrLexicon 的只读测度元数据。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `id` | `OgmrMeasureId` | `4` | 上下文唯一的测度标识符。 |
| `+8` | `name` | `OgmrStringView` | `16` | 借用 UTF-8 测度名，在所属 OgmrLexicon 存活期间有效。 |

#### `OgmrConceptInfo`

借自 OgmrLexicon 的只读概念元数据。

*64 位 ABI 布局*：`sizeof = 48`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `id` | `OgmrConceptId` | `4` | 上下文唯一的概念标识符。 |
| `+4` | `allowedMeasureCount` | `uint32_t` | `4` | 测度白名单数量（0 = 任意测度）。 |
| `+8` | `name` | `OgmrStringView` | `16` | 借用 UTF-8 概念名，在所属 OgmrLexicon 存活期间有效。 |
| `+24` | `allowedMeasures` | `const OgmrMeasureId*` | `8` | 借用白名单数组（allowedMeasureCount == 0 时为 NULL）。 |
| `+32` | `paramCount` | `uint32_t` | `4` | 概念参数个数。 |
| `+40` | `params` | `const OgmrParamDesc*` | `8` | 借用参数描述符数组（paramCount == 0 时为 NULL）。 |

#### `OgmrConversionInfo`

来自 OgmrLexicon 的只读原始有向转换边元数据。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `fromMeasureId` | `OgmrMeasureId` | `4` | 源测度标识符。 |
| `+4` | `toMeasureId` | `OgmrMeasureId` | `4` | 目标测度标识符。 |
| `+8` | `rate` | `double` | `8` | 直接转换率（> 0.0）。 |
| `+16` | `loss` | `double` | `8` | 直接转换损耗比例，取值 [0.0, 1.0)。 |

#### `OgmrConversionRoute`

已编译的规范最优转换路由摘要。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `reachable` | `OgmrBool` | `4` | 若 fromId 至 toId 存在有向路径则为 OGMR_TRUE，否则为 OGMR_FALSE。 |
| `+4` | `hops` | `uint32_t` | `4` | 规范最优路由的最小跳数（自路由或不可达时为 0）。 |
| `+8` | `rate` | `double` | `8` | 累计最优转换率乘积（自路由为 1.0；不可达为 0.0）。 |
| `+16` | `retention` | `double` | `8` | 累计保留率乘积 prod(1 - loss) ∈ (0.0, 1.0]（自路由为 1.0；不可达为 0.0）。 |

#### `OgmrNodeInfo`

借自 OgmrPattern 的只读节点元数据。

*64 位 ABI 布局*：`sizeof = 40`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `id` | `OgmrNodeId` | `4` | Pattern 内从 1 开始的局部节点标识符。 |
| `+4` | `measureId` | `OgmrMeasureId` | `4` | 已解析的上下文唯一测度标识符。 |
| `+8` | `conceptId` | `OgmrConceptId` | `4` | 内部节点为 0，否则为上下文唯一概念标识符。 |
| `+12` | `paramCount` | `uint32_t` | `4` | 参数个数（内部节点为 0）。 |
| `+16` | `threshold` | `double` | `8` | LIF 阈值（>= 0.0）。 |
| `+24` | `leak` | `double` | `8` | LIF 漏率（>= 0.0）。 |
| `+32` | `params` | `const double*` | `8` | 借用参数数组，在所属 OgmrPattern 存活期间有效（paramCount == 0 时为 NULL）。 |

#### `OgmrChannelInfo`

来自 OgmrPattern 的只读内部信道元数据。

*64 位 ABI 布局*：`sizeof = 32`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | 从 1 开始的起点节点标识符。 |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | 从 1 开始的终点节点标识符。 |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | 出口类别（NONE、FLOW、MATCH 或 REST）。 |
| `+16` | `weight` | `double` | `8` | 次马尔可夫边权重，取值 [0.0, 1.0]。 |
| `+24` | `bandwidth` | `double` | `8` | 正内部信道容量，取值 (0.0, +INFINITY]。 |

#### `OgmrGraphEntryInfo`

来自已编译 OgmrGraph 的只读自动 IN 入口预览。

*64 位 ABI 布局*：`sizeof = 16`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | 自动 IN 入口的上下文唯一测度标识符。 |
| `+8` | `topologyBandwidth` | `double` | `8` | 核心推导的正传递式瓶颈带宽，取值 (0.0, +INFINITY]。 |

#### `OgmrInChannelOpenInfo`

传给可选 inChannelOpen 回调的自动 IN 边界信道开启载荷。

*64 位 ABI 布局*：`sizeof = 48`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+16` | `topologyBandwidth` | `double` | `8` | 核心推导的下游传递排泄瓶颈容量，取值 (0.0, +INFINITY]。 |
| `+24` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的执行实例初始到达 Locus（与 outLocus 隔离）。 |
| `+40` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrInChannelStepInfo`

传给 inChannelStep 回调的连续 IN 供给步进载荷。

*64 位 ABI 布局*：`sizeof = 72`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+16` | `dTau` | `double` | `8` | 以 binary64 表示的步长（>= 0.0）。 |
| `+24` | `budget` | `double` | `8` | 本步供给上限：dTau == 0.0 时为 0.0，否则为 B_eff * dTau（B_eff == +INFINITY 且 dTau > 0.0 时为 +INFINITY）。 |
| `+32` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的固定初始到达 Locus（不被 outLocus 覆盖）。 |
| `+48` | `outLocus` | `OgmrBytesView` | `16` | 16 字节对齐的持久世界自有 outLocus（写入前跟踪 inLocus）。 |
| `+64` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrInChannelCloseInfo`

传给可选 inChannelClose 回调的 IN 边界信道关闭载荷。

*64 位 ABI 布局*：`sizeof = 56`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+12` | `reason` | `OgmrCloseReason` | `4` | BY_WORLD 或 CANCELLED。 |
| `+16` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的固定到达 Locus。 |
| `+32` | `outLocus` | `OgmrBytesView` | `16` | 16 字节对齐的终态持久世界自有 outLocus。 |
| `+48` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrOutChannelOpenInfo`

传给 outChannelOpen 回调的 OUT(concept) 边界信道开启载荷（OUT(NONE) 不调用）。

*64 位 ABI 布局*：`sizeof = 64`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `flowKind` | `OgmrFlowKind` | `4` | 由图拓扑推导的流态：OGMR_FLOW_KIND_CONTINUOUS 或 OGMR_FLOW_KIND_PULSE。 |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | 非零上下文唯一概念 ID。 |
| `+20` | `paramCount` | `uint32_t` | `4` | 已钳制参数个数。 |
| `+24` | `params` | `const double*` | `8` | 不可变已钳制参数数组（paramCount == 0 时为 NULL）。 |
| `+32` | `topologyBandwidth` | `double` | `8` | 核心推导的单位一致传递式瓶颈带宽，取值 [0.0, +INFINITY]。 |
| `+40` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的上游到达 Locus（与 outLocus 隔离）。 |
| `+56` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrOutChannelPulseInfo`

传给 outChannelPulse 回调的瞬时脉冲结算载荷（不含 dTau；conceptId == 0 表示离散只读 OUT(NONE) 耗散）。

*64 位 ABI 布局*：`sizeof = 88`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | OUT(concept) 为非零概念 ID；离散只读 OUT(NONE) 耗散为 OGMR_CONCEPT_ID_NONE（0）。 |
| `+16` | `paramCount` | `uint32_t` | `4` | 已钳制参数个数（OUT(NONE) 为 0）。 |
| `+24` | `params` | `const double*` | `8` | 不可变已钳制参数数组（paramCount == 0 时为 NULL）。 |
| `+32` | `budget` | `double` | `8` | OUT(concept) 为向下安全的非 FLOW 预算 (1 - flowWeight) * Q；离散 OUT(NONE) 为 Q。 |
| `+40` | `flowWeight` | `double` | `8` | 静态预分流 FLOW 比例，取值 [0.0, 1.0]（OUT(NONE) 上为 0.0）。 |
| `+48` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的上游到达 Locus（不被 outLocus 覆盖）。 |
| `+64` | `outLocus` | `OgmrBytesView` | `16` | 16 字节对齐的持久世界自有 outLocus（OUT(NONE) 上等于 inLocus）。 |
| `+80` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrOutChannelStreamInfo`

传给 outChannelStream 回调的时间步进输出载荷（CONTINUOUS、有限带宽 PULSE 或合并的连续 OUT(NONE)）。

*64 位 ABI 布局*：`sizeof = 96`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | OUT(concept) 为非零概念 ID；连续只读 OUT(NONE) 耗散为 OGMR_CONCEPT_ID_NONE（0）。 |
| `+16` | `paramCount` | `uint32_t` | `4` | 已钳制参数个数（OUT(NONE) 为 0）。 |
| `+24` | `params` | `const double*` | `8` | 不可变已钳制参数数组（paramCount == 0 时为 NULL）。 |
| `+32` | `dTau` | `double` | `8` | 以 binary64 表示的有效步进时长（>= 0.0；EXACT_SUBSTEP 下为剩余子步时长）。 |
| `+40` | `budget` | `double` | `8` | OUT(concept) 为向下安全的非 FLOW 切片预算 (1 - flowWeight) * dq（受 Q 与单步剩余有限容量 B_eff * dTau 约束）；OUT(NONE) 为合并耗散量。 |
| `+48` | `flowWeight` | `double` | `8` | 静态预分流 FLOW 比例，取值 [0.0, 1.0]（OUT(NONE) 上为 0.0）。 |
| `+56` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的上游到达 Locus（不被 outLocus 覆盖）。 |
| `+72` | `outLocus` | `OgmrBytesView` | `16` | 16 字节对齐的持久世界自有 outLocus（写入前跟踪 inLocus；OUT(NONE) 上等于 inLocus）。 |
| `+88` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrOutChannelCloseInfo`

传给 outChannelClose 回调的 OUT(concept) 关闭载荷（自然终止与取消时与 outChannelOpen 1:1 配对；Release 跳过回调；OUT(NONE) 不调用）。

*64 位 ABI 布局*：`sizeof = 72`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | 非零上下文唯一概念 ID。 |
| `+16` | `reason` | `OgmrCloseReason` | `4` | DEPLETED、BY_WORLD 或 CANCELLED。 |
| `+20` | `paramCount` | `uint32_t` | `4` | 已钳制参数个数。 |
| `+24` | `params` | `const double*` | `8` | 不可变已钳制参数数组（paramCount == 0 时为 NULL）。 |
| `+32` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的终态上游到达 Locus。 |
| `+48` | `outLocus` | `OgmrBytesView` | `16` | 16 字节对齐的终态持久世界自有 outLocus。 |
| `+64` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrLocusMergeEntry`

传入 N 元 mergeLoci 的加权 Locus 条目。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `locus` | `OgmrBytesView` | `16` | 16 字节对齐的输入分支 Locus。 |
| `+16` | `weight` | `double` | `8` | 未归一化的正标量测度权重（无需和为 1）。 |

#### `OgmrDiagnostic`

运行时钳制与激活上限诊断载荷。

*64 位 ABI 布局*：`sizeof = 32`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `code` | `OgmrDiagnosticCode` | `4` | 诊断码（1..5）。 |
| `+8` | `channelId` | `OgmrChannelId` | `8` | 触发诊断的信道关联 ID（ACTIVATION_LIMIT_HIT 时为 OGMR_CHANNEL_ID_NONE）。 |
| `+16` | `reported` | `double` | `8` | 适配器提交的原始值、增益和或激活上限。 |
| `+24` | `clamped` | `double` | `8` | 核心实际生效的钳制后数值。 |

---

## 6. 导出 C11 函数（84 个函数）

以下按功能分组列出 `ogmr.h` 全部 84 个导出函数的原型、前置条件、行为与 `OgmrStatus` 返回值。逐函数的 Lean 4 定理与 TCB 追溯见 [verification.zh-CN.md#backing-capi](verification.zh-CN.md#backing-capi)。

**功能分组**：[上下文管理（Context） (3)](#上下文管理context-3) · [词典构建、查询与生命周期（Lexicon） (23)](#词典构建查询与生命周期lexicon-23) · [Pattern 构建、查询与生命周期（Pattern） (16)](#pattern-构建查询与生命周期pattern-16) · [图组合、入口查询与生命周期（Graph） (11)](#图组合入口查询与生命周期graph-11) · [无状态适配器构建与生命周期（Adapter） (15)](#无状态适配器构建与生命周期adapter-15) · [回调作用域操作（Scoped Callbacks） (11)](#回调作用域操作scoped-callbacks-11) · [执行实例生命周期（Execution） (5)](#执行实例生命周期execution-5)

### 上下文管理（Context） (3)

#### `ogmrContextCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrContextCreate(const OgmrContextDesc* desc, OgmrContext* outContext);
```

创建引用计数的 `OgmrContext`，管理自定义分配器、数值精度与单步激活上限配置及全局测度/概念 ID 分配。

**前置条件**

- `outContext` 必须非 `NULL`（入口处先清零为 `NULL`）。
- `desc` 可为 `NULL`（默认系统堆、`maxActivationsPerStep = 65536`、`quantumEpsilon = 1e-9`）。
- 若 `desc->allocator` 非 `NULL`，三个分配器回调必须全部非 `NULL`。
- `desc->quantumEpsilon` 须为有限非负数（`0.0` 选用默认值 `1e-9`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 上下文创建成功（引用计数为 1）并写入 `*outContext`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `outContext == NULL`、分配器回调不完整，或 `quantumEpsilon` 为负/NaN/无穷大。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 分配器分配失败。 |

#### `ogmrContextAddRef`

```c
OGMR_API void OGMR_CALL ogmrContextAddRef(OgmrContext context);
```

原子递增 `context` 的引用计数（`NULL` 安全空操作）。

**前置条件**

- `context` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrContextRelease`

```c
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);
```

原子递减 `context` 的引用计数，归零时销毁（`NULL` 安全空操作；派生对象内部自行保活）。

**前置条件**

- `context` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

### 词典构建、查询与生命周期（Lexicon） (23)

#### `ogmrLexiconBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(OgmrContext context, OgmrLexiconBuilder* outBuilder);
```

创建关联至 `context` 的可变 `OgmrLexiconBuilder`。

**前置条件**

- `context` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 词典构建器创建成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` 或 `outBuilder == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrLexiconBuilderImport`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(OgmrLexiconBuilder builder, OgmrLexicon sourceLexicon);
```

将 `sourceLexicon` 的全部测度、概念与转换边原子导入 `builder` 并保留上下文唯一 ID。相同 ID 的菱形重复导入幂等合并；不同 ID 同名冲突时原子失败且保持 `builder` 不变。

**前置条件**

- `builder` 与 `sourceLexicon` 必须非 `NULL` 且同属一个 `OgmrContext`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 符号与转换边合并完成。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、`sourceLexicon == NULL` 或跨上下文不匹配。 |
| `OGMR_STATUS_ALREADY_EXISTS` | 测度或概念命名空间内存在不同 ID 同名冲突（`builder` 保持未修改）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败（`builder` 保持未修改）。 |

#### `ogmrLexiconBuilderAddMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);
```

在测度命名空间中注册非空唯一 UTF-8 测度名，并写入上下文唯一的 `OgmrMeasureId`。

**前置条件**

- `builder` 与 `outMeasureId` 必须非 `NULL`（入口处 `*outMeasureId` 清零为 `0`）。
- `name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 测度注册成功并写入 `*outMeasureId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空句柄/输出指针，或 `name` 为空/非法。 |
| `OGMR_STATUS_ALREADY_EXISTS` | `builder` 中已存在同名的测度。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败，或上下文测度 ID 空间（`UINT32_MAX`）耗尽。 |

#### `ogmrLexiconBuilderAddConversion`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(OgmrLexiconBuilder builder, OgmrMeasureId fromId, OgmrMeasureId toId, double rate, double loss);
```

添加有向转换边 `(fromId -> toId)`，指定转换率 `rate` 与损耗比例 `loss`（允许同对测度间多条平行边，编译期自动择优）。

**前置条件**

- `builder != NULL`、`fromId != 0`、`toId != 0`。
- `rate` 有限且 `> 0.0`；`loss` 有限且 `0.0 <= loss < 1.0`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 转换边添加成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、哨兵 `0` ID，或 `rate` / `loss` 超出合法值域。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_NOT_FOUND` | `fromId` 或 `toId` 未注册于 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrLexiconBuilderAddConcept`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(OgmrLexiconBuilder builder, const OgmrConceptDesc* desc, OgmrConceptId* outConceptId);
```

在 `builder` 中注册具备非空唯一名称、可选测度白名单与参数描述的概念（详见 `OgmrConceptDesc`），并写入上下文唯一的 `OgmrConceptId`。

**前置条件**

- `builder`、`desc` 与 `outConceptId` 必须非 `NULL`（入口处 `*outConceptId` 清零为 `0`）。
- `desc->name` 必须非空；`desc->allowedMeasureCount == 0 || desc->allowedMeasures != NULL`；`desc->paramCount == 0 || desc->params != NULL`。
- `desc->allowedMeasures` 中的每项均须非零、互异且已注册于 `builder`。
- 每个 `desc->params[i].range` 须合法（非 `NaN`、无非法无穷端点且 `min <= max`），且概念内非空参数名须唯一。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 概念注册成功并写入 `*outConceptId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针、空/非法 `name`、非零计数配空指针、`allowedMeasures` 含 0 或重复项、非法 `OgmrRange`，或非空参数名重复。 |
| `OGMR_STATUS_NOT_FOUND` | `desc->allowedMeasures` 中的某非零测度 ID 未注册于 `builder`。 |
| `OGMR_STATUS_ALREADY_EXISTS` | `builder` 中已存在同名的概念。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败，或上下文概念 ID 空间（`UINT32_MAX`）耗尽。 |

#### `ogmrLexiconBuilderLoadJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderLoadJson(OgmrLexiconBuilder builder, uint32_t importCount, const OgmrLexicon* imports, OgmrStringView json, OgmrJsonError* outError);
```

解析 UTF-8 词典 JSON（可选先导入 `imports[0..importCount-1]`）并原子替换 `builder` 的暂存内容；失败时 `builder` 保持不变，若 `outError` 非 `NULL` 则写入结构化错误。

**前置条件**

- `builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。
- `importCount == 0 || imports != NULL`；每个 `imports[i]` 必须非 `NULL` 且与 `builder` 同属一个 `OgmrContext`。
- `json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | JSON 解析、校验并原子加载至 `builder`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、非法 `imports` 视图或空/跨上下文导入句柄，或非法 `json` 视图（`length > 0 && data == NULL`）。 |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON 语法、Schema、引用、重名、值域或语义校验错误（`outError` 非 `NULL` 时填充；`builder` 保持未修改）。 |
| `OGMR_STATUS_ALREADY_EXISTS` | `imports` 之间存在不同 ID 同名冲突（`builder` 保持未修改）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败（`builder` 保持未修改）。 |

#### `ogmrLexiconBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderClear(OgmrLexiconBuilder builder);
```

清空全部暂存测度、概念与转换边以供复用，保留 `OgmrContext` 绑定；全局测度/概念 ID 永不回收，已构建的 `OgmrLexicon` 不受影响。

**前置条件**

- `builder` 必须非 `NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 构建器已清空待复用。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrLexiconBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(OgmrLexiconBuilder builder, OgmrLexicon* outLexicon);
```

校验全局无套利条件（任意环满足 `prod(rate / (1 - loss)) <= 1`）并预计算规范最优转换路由，生成不可变 `OgmrLexicon`。构建器保持暂存状态不变。

**前置条件**

- `builder` 与 `outLexicon` 必须非 `NULL`（入口处 `*outLexicon` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 不可变 `OgmrLexicon` 构建成功并写入 `*outLexicon`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outLexicon == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 转换图中存在套利环（`prod(rate / (1 - loss)) > 1`）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrLexiconBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);
```

释放 `OgmrLexiconBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrLexiconAddRef`

```c
OGMR_API void OGMR_CALL ogmrLexiconAddRef(OgmrLexicon lexicon);
```

原子递增不可变 `OgmrLexicon` 的引用计数（`NULL` 安全空操作）。

**前置条件**

- `lexicon` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrLexiconRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);
```

原子递减不可变 `OgmrLexicon` 的引用计数（`NULL` 安全空操作；由依赖的 Pattern、图与构建器内部保活）。

**前置条件**

- `lexicon` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrLexiconFindMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindMeasure(OgmrLexicon lexicon, OgmrStringView name, OgmrMeasureId* outId);
```

按 UTF-8 名称 `name` 在 `lexicon` 中查找测度，并将其上下文唯一 `OgmrMeasureId` 写入 `*outId`。

**前置条件**

- `lexicon` 与 `outId` 必须非 `NULL`（入口处 `*outId` 清零为 `0`）。
- `name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 找到测度并将 ID 写入 `*outId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`、`outId == NULL`，或 `name` 为空/非法。 |
| `OGMR_STATUS_NOT_FOUND` | `lexicon` 中不存在同名的测度。 |

#### `ogmrLexiconFindConcept`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindConcept(OgmrLexicon lexicon, OgmrStringView name, OgmrConceptId* outId);
```

按 UTF-8 名称 `name` 在 `lexicon` 中查找概念，并将其上下文唯一 `OgmrConceptId` 写入 `*outId`。

**前置条件**

- `lexicon` 与 `outId` 必须非 `NULL`（入口处 `*outId` 清零为 `0`）。
- `name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 找到概念并将 ID 写入 `*outId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`、`outId == NULL`，或 `name` 为空/非法。 |
| `OGMR_STATUS_NOT_FOUND` | `lexicon` 中不存在同名的概念。 |

#### `ogmrLexiconGetMeasureCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrLexiconGetMeasureCount(OgmrLexicon lexicon);
```

返回 `lexicon` 中的测度总数；若 `lexicon == NULL` 则返回 `0`。

**前置条件**

- `lexicon` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrLexiconGetMeasureAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetMeasureAt(OgmrLexicon lexicon, uint32_t index, OgmrMeasureInfo* outInfo);
```

按索引（从 0 开始，依 `OgmrMeasureId` 升序）读取测度元数据并写入 `*outInfo`；借用的 `name` 在 `lexicon` 存活期间有效。

**前置条件**

- `lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `index < ogmrLexiconGetMeasureCount(lexicon)`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 测度元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`、`outInfo == NULL`，或 `index` 越界。 |

#### `ogmrLexiconGetMeasureInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetMeasureInfo(OgmrLexicon lexicon, OgmrMeasureId id, OgmrMeasureInfo* outInfo);
```

读取测度 `id` 的只读元数据并写入 `*outInfo`；借用的 `name` 在 `lexicon` 存活期间有效。

**前置条件**

- `lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `id != OGMR_MEASURE_ID_NONE`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 测度元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`、`outInfo == NULL`，或 `id == OGMR_MEASURE_ID_NONE`。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `id` 不存在于 `lexicon`。 |

#### `ogmrLexiconGetConceptCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrLexiconGetConceptCount(OgmrLexicon lexicon);
```

返回 `lexicon` 中的概念总数；若 `lexicon == NULL` 则返回 `0`。

**前置条件**

- `lexicon` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrLexiconGetConceptAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConceptAt(OgmrLexicon lexicon, uint32_t index, OgmrConceptInfo* outInfo);
```

按索引（从 0 开始，依 `OgmrConceptId` 升序）读取概念元数据并写入 `*outInfo`；借用视图在 `lexicon` 存活期间有效。

**前置条件**

- `lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `index < ogmrLexiconGetConceptCount(lexicon)`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 概念元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`、`outInfo == NULL`，或 `index` 越界。 |

#### `ogmrLexiconGetConceptInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConceptInfo(OgmrLexicon lexicon, OgmrConceptId id, OgmrConceptInfo* outInfo);
```

读取概念 `id` 的只读元数据并写入 `*outInfo`；借用视图在 `lexicon` 存活期间有效。

**前置条件**

- `lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `id != OGMR_CONCEPT_ID_NONE`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 概念元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`、`outInfo == NULL`，或 `id == OGMR_CONCEPT_ID_NONE`。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `id` 不存在于 `lexicon`。 |

#### `ogmrLexiconGetConversionCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrLexiconGetConversionCount(OgmrLexicon lexicon);
```

返回 `lexicon` 中原始有向转换边总数；若 `lexicon == NULL` 则返回 `0`。

**前置条件**

- `lexicon` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrLexiconGetConversionAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConversionAt(OgmrLexicon lexicon, uint32_t index, OgmrConversionInfo* outInfo);
```

按索引（从 0 开始）读取原始转换边元数据并写入 `*outInfo`。

**前置条件**

- `lexicon` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `index < ogmrLexiconGetConversionCount(lexicon)`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 转换边元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`、`outInfo == NULL`，或 `index` 越界。 |

#### `ogmrLexiconGetConversionRoute`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconGetConversionRoute(OgmrLexicon lexicon, OgmrMeasureId fromId, OgmrMeasureId toId, OgmrConversionRoute* outRoute);
```

查询 `fromId` 至 `toId` 的已编译规范最优转换路由并写入 `*outRoute`（不可达时返回 `reachable == OGMR_FALSE`；自路由返回 `hops == 0, rate == 1.0, retention == 1.0`）。

**前置条件**

- `lexicon` 与 `outRoute` 必须非 `NULL`（入口处 `*outRoute` 全零初始化）。
- `fromId != OGMR_MEASURE_ID_NONE` 且 `toId != OGMR_MEASURE_ID_NONE`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 路由摘要已写入 `*outRoute`（`reachable` 为 `OGMR_TRUE` 或 `OGMR_FALSE`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL`、`outRoute == NULL`，或哨兵 `0` 测度 ID。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `fromId` 或 `toId` 不存在于 `lexicon`。 |

#### `ogmrLexiconDumpJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconDumpJson(OgmrLexicon lexicon, OgmrStringSinkFn sink, void* userdata);
```

将 `lexicon` 序列化为规范 UTF-8 JSON，同步传入字符串输出回调 `sink(userdata, text)`（仅在回调期间有效，返回前释放临时缓冲区）。

**前置条件**

- `lexicon` 与 `sink` 必须非 `NULL`（`userdata` 原样透传给 `sink`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 规范 JSON 已同步交付至 `sink`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` 或 `sink == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 序列化 JSON 期间内存分配失败（不调用 `sink`）。 |

### Pattern 构建、查询与生命周期（Pattern） (16)

#### `ogmrPatternBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderCreate(OgmrLexicon lexicon, OgmrPatternBuilder* outBuilder);
```

创建绑定至已编译 `lexicon` 的 `OgmrPatternBuilder`。

**前置条件**

- `lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | Pattern 构建器创建成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` 或 `outBuilder == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderAddNode`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(OgmrPatternBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);
```

向 `builder` 添加节点（校验概念测度白名单与参数个数，详见 `OgmrNodeDesc`），并写入从 1 开始的局部 `OgmrNodeId`。

**前置条件**

- `builder`、`desc` 与 `outNodeId` 必须非 `NULL`（入口处 `*outNodeId` 清零为 `0`）。
- `threshold` 与 `leak` 必须为有限非负数。
- 若 `conceptId == 0`：`measureId != 0` 且 `paramCount == 0`；若 `conceptId != 0`：`paramCount == concept.paramCount`、全部 `params[i]` 必须有限（构建期钳制至 `concept.params[i].range`），且 `measureId` 必须满足概念白名单（仅当 `allowedMeasureCount == 1` 时允许 `0` 自动继承）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 节点添加成功并将局部 ID 写入 `*outNodeId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针、非唯一自动继承时缺测度、测度不在概念白名单内、`paramCount` 不符、负/非有限 `threshold` 或 `leak`，或非有限概念参数 `params[i]`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `measureId` 或 `conceptId` 不存在于构建器绑定的 `OgmrLexicon`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderAddChannel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddChannel(OgmrPatternBuilder builder, const OgmrChannelDesc* desc);
```

在 `builder` 中添加有向内部信道 `(fromNodeId -> toNodeId)`，要求 `bandwidth >= 0.0`（`0.0` 与 `+INFINITY` 均表示无限带宽）且次马尔可夫权重位于 `[0.0, 1.0]`。

**前置条件**

- `builder` 与 `desc` 必须非 `NULL`；`fromNodeId != 0` 且 `toNodeId != 0`。
- `exitKind == OGMR_EXIT_KIND_NONE` 当且仅当源节点 `conceptId == 0`，否则为 `FLOW`、`MATCH` 或 `REST`。
- `weight` 有限且位于 `[0.0, 1.0]`；`bandwidth >= 0.0`（`0.0` 与 `+INFINITY` 降阶为无限带宽，`< 0.0` 或 `NaN` 拒绝）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 内部信道添加成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针、哨兵 `0` 节点 ID、`exitKind` 不匹配、非法权重，或 `bandwidth < 0.0` / `NaN`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_NOT_FOUND` | `fromNodeId` 或 `toNodeId` 在 `builder` 中不存在。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderLoadJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderLoadJson(OgmrPatternBuilder builder, OgmrStringView json, OgmrJsonError* outError);
```

对照绑定的 `OgmrLexicon` 解析 UTF-8 Pattern JSON 并原子替换 `builder` 的暂存内容；失败时 `builder` 保持不变，若 `outError` 非 `NULL` 则写入结构化错误。

**前置条件**

- `builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。
- `json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | JSON 解析、校验并原子加载至 `builder`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或非法 `json` 视图（`length > 0 && data == NULL`）。 |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON 语法、Schema、引用、重名、值域或语义校验错误（`outError` 非 `NULL` 时填充；`builder` 保持未修改）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败（`builder` 保持未修改）。 |

#### `ogmrPatternBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderClear(OgmrPatternBuilder builder);
```

清空全部暂存节点与内部信道以供复用，保留 `OgmrLexicon` 绑定；局部 `OgmrNodeId` 重新从 `1` 开始编号，已构建的句柄不受影响。

**前置条件**

- `builder` 必须非 `NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | Pattern 构建器已清空待复用。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrPatternBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuild(OgmrPatternBuilder builder, OgmrPattern* outPattern);
```

校验并将暂存节点与内部信道编译为可复用的不可变 `OgmrPattern` 以供图组合（不要求包含自动 `IN` 入口）。构建器保持暂存状态不变。

**前置条件**

- `builder` 与 `outPattern` 必须非 `NULL`（入口处 `*outPattern` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 不可变 `OgmrPattern` 编译成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outPattern == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 空 Pattern、出边权重和 `> 1.0`、测度转换不可达，或存在非收缩无穷带宽环。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderBuildGraph`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuildGraph(OgmrPatternBuilder builder, OgmrGraph* outGraph);
```

将暂存内容直接编译为可执行 `OgmrGraph`：推导自动 `IN` 入口（要求 `>= 1`）与世界动作节点，校验权重和、转换可达性与零延迟收缩环，并计算传递式 `topologyBandwidth`。构建器保持暂存状态不变。

**前置条件**

- `builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 可执行 `OgmrGraph` 编译成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outGraph == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 缺少自动 `IN` 入口、出边权重和 `> 1.0`、转换不可达，或存在非收缩无穷带宽环。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder);
```

释放 `OgmrPatternBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrPatternAddRef`

```c
OGMR_API void OGMR_CALL ogmrPatternAddRef(OgmrPattern pattern);
```

原子递增不可变 `OgmrPattern` 的引用计数（`NULL` 安全空操作）。

**前置条件**

- `pattern` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrPatternRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternRelease(OgmrPattern pattern);
```

原子递减不可变 `OgmrPattern` 的引用计数（`NULL` 安全空操作；由依赖的 `OgmrGraphBuilder` 内部保活）。

**前置条件**

- `pattern` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrPatternGetNodeCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrPatternGetNodeCount(OgmrPattern pattern);
```

返回 `pattern` 中的节点总数；若 `pattern == NULL` 则返回 `0`。

**前置条件**

- `pattern` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrPatternGetNodeAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternGetNodeAt(OgmrPattern pattern, uint32_t index, OgmrNodeInfo* outInfo);
```

按索引（从 0 开始，`id = index + 1`）读取节点元数据并写入 `*outInfo`；借用的 `params` 在 `pattern` 存活期间有效。

**前置条件**

- `pattern` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `index < ogmrPatternGetNodeCount(pattern)`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 节点元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `pattern == NULL`、`outInfo == NULL`，或 `index` 越界。 |

#### `ogmrPatternGetNodeInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternGetNodeInfo(OgmrPattern pattern, OgmrNodeId nodeId, OgmrNodeInfo* outInfo);
```

读取 `nodeId`（从 1 开始）对应节点的只读元数据并写入 `*outInfo`；借用的 `params` 在 `pattern` 存活期间有效。

**前置条件**

- `pattern` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `nodeId != OGMR_NODE_ID_NONE`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 节点元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `pattern == NULL`、`outInfo == NULL`，或 `nodeId == OGMR_NODE_ID_NONE`。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `nodeId` 超出 `ogmrPatternGetNodeCount(pattern)`。 |

#### `ogmrPatternGetChannelCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrPatternGetChannelCount(OgmrPattern pattern);
```

返回 `pattern` 中的内部信道总数；若 `pattern == NULL` 则返回 `0`。

**前置条件**

- `pattern` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrPatternGetChannelAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternGetChannelAt(OgmrPattern pattern, uint32_t index, OgmrChannelInfo* outInfo);
```

按索引（从 0 开始）读取内部信道元数据并写入 `*outInfo`。

**前置条件**

- `pattern` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `index < ogmrPatternGetChannelCount(pattern)`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 信道元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `pattern == NULL`、`outInfo == NULL`，或 `index` 越界。 |

#### `ogmrPatternDumpJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternDumpJson(OgmrPattern pattern, OgmrStringSinkFn sink, void* userdata);
```

将 `pattern` 序列化为规范 UTF-8 JSON（保留节点顺序与内部信道），同步传入字符串输出回调 `sink(userdata, text)`（仅在回调期间有效，返回前释放临时缓冲区）。

**前置条件**

- `pattern` 与 `sink` 必须非 `NULL`（`userdata` 原样透传给 `sink`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 规范 JSON 已同步交付至 `sink`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `pattern == NULL` 或 `sink == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 序列化 JSON 期间内存分配失败（不调用 `sink`）。 |

### 图组合、入口查询与生命周期（Graph） (11)

#### `ogmrGraphBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderCreate(OgmrLexicon lexicon, OgmrGraphBuilder* outBuilder);
```

创建绑定至目标已编译 `lexicon` 的 `OgmrGraphBuilder`。

**前置条件**

- `lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 图构建器创建成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` 或 `outBuilder == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrGraphBuilderAddInstance`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddInstance(OgmrGraphBuilder builder, OgmrPattern pattern, OgmrInstanceId* outInstanceId);
```

在 `builder` 中实例化 `pattern` 并写入从 1 开始的局部 `OgmrInstanceId`；`pattern` 使用的全部测度与概念须同上下文且存在于目标 `OgmrLexicon` 中。

**前置条件**

- `builder`、`pattern` 与 `outInstanceId` 必须非 `NULL`（入口处 `*outInstanceId` 清零为 `0`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | Pattern 实例化成功并写入 `*outInstanceId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针或跨上下文 `pattern`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_NOT_FOUND` | `pattern` 引用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrGraphBuilderAddChannel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddChannel(OgmrGraphBuilder builder, const OgmrGraphChannelDesc* desc);
```

添加跨实例内部信道 `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)`，要求 `bandwidth >= 0.0`（`0.0` 与 `+INFINITY` 均表示无限带宽）。

**前置条件**

- `builder` 与 `desc` 必须非 `NULL`；四个实例/节点 ID 均须非零。
- `exitKind`、`weight ∈ [0.0, 1.0]` 与 `bandwidth >= 0.0`（`0.0` 等同 `+INFINITY`）遵循与 `ogmrPatternBuilderAddChannel` 相同的校验规则。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 跨实例信道添加成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针、哨兵 `0` ID、`exitKind` 不匹配、非法权重，或 `bandwidth < 0.0` / `NaN`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_NOT_FOUND` | 未知实例 ID 或对应 Pattern 中不存在该节点 ID。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrGraphBuilderLoadJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderLoadJson(OgmrGraphBuilder builder, uint32_t patternCount, const OgmrNamedPattern* patterns, OgmrStringView json, OgmrJsonError* outError);
```

解析引用 `patterns[0..patternCount-1]` 的 UTF-8 图组合 JSON 并原子替换 `builder` 的暂存内容；失败时 `builder` 保持不变，若 `outError` 非 `NULL` 则写入结构化错误。

**前置条件**

- `builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。
- `patternCount == 0 || patterns != NULL`；每项 `patterns[i]` 须具备非空唯一 UTF-8 `name` 及同上下文非 `NULL` 的 `pattern` 句柄。
- `json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | JSON 解析、校验并原子加载至 `builder`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、非法 `patterns` 视图、空/重复 Pattern 名、空/跨上下文句柄，或非法 `json` 视图。 |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON 语法、Schema、引用、重名、值域或语义校验错误（`outError` 非 `NULL` 时填充；`builder` 保持未修改）。 |
| `OGMR_STATUS_NOT_FOUND` | 所引用 Pattern 使用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中（`builder` 保持未修改）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败（`builder` 保持未修改）。 |

#### `ogmrGraphBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderClear(OgmrGraphBuilder builder);
```

清空全部暂存实例与跨实例信道以供复用，保留 `OgmrLexicon` 绑定；局部 `OgmrInstanceId` 重新从 `1` 开始编号，已构建的 `OgmrGraph` 不受影响。

**前置条件**

- `builder` 必须非 `NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 图构建器已清空待复用。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrGraphBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderBuild(OgmrGraphBuilder builder, OgmrGraph* outGraph);
```

将全部暂存实例与跨实例信道展平为屏蔽作者拓扑细节的可执行 `OgmrGraph`，在目标词典下统一校验合并权重和、转换可达性、自动 `IN` 入口（`>= 1`）与零延迟收缩环。构建器保持暂存状态不变。

**前置条件**

- `builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 可执行 `OgmrGraph` 编译成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outGraph == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 无实例、缺少自动 `IN` 入口、合并权重和 `> 1.0`、跨实例转换不可达，或存在非收缩无穷带宽环。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrGraphBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphBuilderRelease(OgmrGraphBuilder builder);
```

释放 `OgmrGraphBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrGraphAddRef`

```c
OGMR_API void OGMR_CALL ogmrGraphAddRef(OgmrGraph graph);
```

原子递增不可变 `OgmrGraph` 的引用计数（`NULL` 安全空操作）。

**前置条件**

- `graph` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrGraphRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);
```

原子递减不可变 `OgmrGraph` 的引用计数（`NULL` 安全空操作；由活跃执行实例内部保活）。

**前置条件**

- `graph` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrGraphGetEntryCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetEntryCount(OgmrGraph graph);
```

返回 `graph` 中规范自动 `IN` 入口总数；若 `graph == NULL` 则返回 `0`。

**前置条件**

- `graph` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrGraphGetEntryAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetEntryAt(OgmrGraph graph, uint32_t index, OgmrGraphEntryInfo* outInfo);
```

按规范开启序（索引从 0 开始）读取自动 `IN` 入口元数据（`measureId` 与 `topologyBandwidth`）并写入 `*outInfo`。

**前置条件**

- `graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `index < ogmrGraphGetEntryCount(graph)`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 自动 `IN` 入口元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`、`outInfo == NULL`，或 `index` 越界。 |

### 无状态适配器构建与生命周期（Adapter） (15)

#### `ogmrAdapterBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderCreate(OgmrContext context, OgmrAdapterBuilder* outBuilder);
```

创建关联至 `context` 的 `OgmrAdapterBuilder`（所有回调初始为 `NULL`）。

**前置条件**

- `context` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 适配器构建器创建成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` 或 `outBuilder == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrAdapterBuilderSetInChannelOpen`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelOpen(OgmrAdapterBuilder builder, OgmrInChannelOpenFn fn);
```

在 `builder` 上设置或清除（`NULL` 表示默认 `+INFINITY` 带宽、`outLocus = inLocus`、保持开放）可选 `inChannelOpen` 回调。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以使用默认开启行为）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetInChannelStep`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelStep(OgmrAdapterBuilder builder, OgmrInChannelStepFn fn);
```

在 `builder` 上设置或清除（`NULL`）必填 `inChannelStep` 回调。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetInChannelClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInChannelClose(OgmrAdapterBuilder builder, OgmrInChannelCloseFn fn);
```

在 `builder` 上设置或清除（`NULL` 表示空操作）可选 `inChannelClose` 回调。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以忽略 `IN` 关闭事件）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetOutChannelOpen`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelOpen(OgmrAdapterBuilder builder, OgmrOutChannelOpenFn fn);
```

在 `builder` 上设置或清除（`NULL`）必填 `outChannelOpen` 回调（仅在 `conceptId != 0` 的 `OUT(concept)` 上调用）。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetOutChannelPulse`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelPulse(OgmrAdapterBuilder builder, OgmrOutChannelPulseFn fn);
```

在 `builder` 上设置或清除（`NULL`）必填 `outChannelPulse` 回调（处理 `PULSE` 且 `B_eff == +INFINITY` 的瞬时脉冲以及离散 `OUT(NONE)`）。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetOutChannelStream`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelStream(OgmrAdapterBuilder builder, OgmrOutChannelStreamFn fn);
```

在 `builder` 上设置或清除（`NULL`）必填 `outChannelStream` 回调（处理 `CONTINUOUS`、有限带宽 `PULSE` 以及合并的连续 `OUT(NONE)`）。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetOutChannelClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutChannelClose(OgmrAdapterBuilder builder, OgmrOutChannelCloseFn fn);
```

在 `builder` 上设置或清除（`NULL`）必填 `outChannelClose` 回调（自然终止与取消时与 `outChannelOpen` 1:1 配对；`ogmrExecutionRelease` 跳过回调；`OUT(NONE)` 不调用）。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以清除）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetMergeLoci`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetMergeLoci(OgmrAdapterBuilder builder, OgmrMergeLociFn fn);
```

在 `builder` 上设置或清除（`NULL` 表示默认最大权重回退）可选 N 元 `mergeLoci` 回调。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 使用默认最大权重回退）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetDiagnostic`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetDiagnostic(OgmrAdapterBuilder builder, OgmrDiagnosticFn fn);
```

在 `builder` 上设置或清除（`NULL`）可选运行时诊断回调。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以关闭诊断）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderClear(OgmrAdapterBuilder builder);
```

将 `builder` 上所有已配置回调清零为 `NULL` 并保留 `OgmrContext` 绑定；已构建的 `OgmrAdapter` 不受影响。

**前置条件**

- `builder` 必须非 `NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 适配器构建器已清空待复用。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderBuild(OgmrAdapterBuilder builder, OgmrAdapter* outAdapter);
```

校验 `inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream` 与 `outChannelClose` 均已配置，并编译无状态不可变 `OgmrAdapter`。构建器保持配置不变。

**前置条件**

- `builder` 与 `outAdapter` 必须非 `NULL`（入口处 `*outAdapter` 清零为 `NULL`）。
- `inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream` 与 `outChannelClose` 均须非 `NULL`（`inChannelOpen`、`inChannelClose`、`mergeLoci` 与 `diagnostic` 可选）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 无状态不可变 `OgmrAdapter` 编译成功并写入 `*outAdapter`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outAdapter == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 至少一个必填回调（`inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream`、`outChannelClose`）为 `NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrAdapterBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrAdapterBuilderRelease(OgmrAdapterBuilder builder);
```

释放 `OgmrAdapterBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrAdapterAddRef`

```c
OGMR_API void OGMR_CALL ogmrAdapterAddRef(OgmrAdapter adapter);
```

原子递增无状态不可变 `OgmrAdapter` 的引用计数（`NULL` 安全空操作）。

**前置条件**

- `adapter` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrAdapterRelease`

```c
OGMR_API void OGMR_CALL ogmrAdapterRelease(OgmrAdapter adapter);
```

原子递减无状态不可变 `OgmrAdapter` 的引用计数（`NULL` 安全空操作；由活跃执行实例内部保活）。

**前置条件**

- `adapter` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

### 回调作用域操作（Scoped Callbacks） (11)

#### `ogmrChannelOpenContextSetBandwidth`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextSetBandwidth(OgmrChannelOpenContext context, double bandwidth);
```

在 `inChannelOpen` 或 `outChannelOpen` 回调中设置边界信道有效带宽 `B_eff`（最后一次写入生效；默认 `+INFINITY`；显式 `0.0` 为密封持仓）。负值、`-INFINITY` 或 `NaN` 钳制为 `0.0` 并报告 `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED`。

**前置条件**

- `context` 必须为当前活跃 `inChannelOpen` 或 `outChannelOpen` 调用的有效令牌。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 有效带宽已记录（`< 0.0`、`-INFINITY` 或 `NaN` 已钳制为 `0.0`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。 |

#### `ogmrChannelOpenContextSetOutLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextSetOutLocus(OgmrChannelOpenContext context, OgmrBytesView outLocus);
```

在 `inChannelOpen` 或 `outChannelOpen` 回调中初始化持久世界自有 `outLocus`（核心立即拷贝字节；最后一次写入生效），与上游 `inLocus` 隔离。

**前置条件**

- `context` 必须为当前活跃 `inChannelOpen` 或 `outChannelOpen` 调用的有效令牌。
- `outLocus.size == 0 || outLocus.data != NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 初始持久 `outLocus` 已记录。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` 或 `outLocus.size > 0 && outLocus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝 Locus 缓冲区失败。 |

#### `ogmrChannelOpenContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrChannelOpenContextClose(OgmrChannelOpenContext context);
```

请求在开启阶段立即以 `OGMR_CLOSE_REASON_BY_WORLD` 关闭信道：`inChannelOpen` 跳过步进并派发 `inChannelClose`；`outChannelOpen` 跳过步进、将到达测度保持原 `flowKind` 导向 `REST` 并派发 `outChannelClose`。

**前置条件**

- `context` 必须为当前活跃 `inChannelOpen` 或 `outChannelOpen` 调用的有效令牌。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 已排期立即关闭。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。 |

#### `ogmrInChannelContextSupply`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextSupply(OgmrInChannelContext context, double amount);
```

在 `IN` 信道的 `inChannelStep` 回调中提交连续外部供给量（最后一次写入生效；默认 `0.0`）。负值、非有限值或超出 `budget` 时钳制至 `[0.0, budget]` 并报告 `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED`。

**前置条件**

- `context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 供给量已记录（越界或非有限值已钳制至 `[0.0, budget]`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `inChannelStep` 作用域外调用。 |

#### `ogmrInChannelContextSetOutLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextSetOutLocus(OgmrInChannelContext context, OgmrBytesView outLocus);
```

在 `inChannelStep` 回调中更新持久世界自有 `outLocus`（核心立即拷贝字节；最后一次写入生效），与上游 `inLocus` 隔离并随发射令牌向下游传递。

**前置条件**

- `context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。
- `outLocus.size == 0 || outLocus.data != NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 持久 `outLocus` 更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` 或 `outLocus.size > 0 && outLocus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `inChannelStep` 作用域外调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝 Locus 缓冲区失败。 |

#### `ogmrInChannelContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextClose(OgmrInChannelContext context);
```

请求在当前 `inChannelStep` 结束时关闭 `IN` 信道，并派发可选 `inChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`。

**前置条件**

- `context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 已排期于本步结束时关闭。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `inChannelStep` 作用域外调用。 |

#### `ogmrOutChannelContextConsume`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextConsume(OgmrOutChannelContext context, double amount);
```

在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 回调中提交从 `budget` 消耗的测度（最后一次写入生效；默认 `0.0`）。负值、非有限值或超出 `budget` 时钳制至 `[0.0, budget]` 并报告 `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED`。

**前置条件**

- `context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌（只读 `OUT(NONE)` 上为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 消耗量已记录（越界或非有限值已钳制至 `[0.0, budget]`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`（含只读 `OUT(NONE)` 调用）。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。 |

#### `ogmrOutChannelContextAddMatch`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextAddMatch(OgmrOutChannelContext context, OgmrBytesView hitLocus, double gain);
```

在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 中追加无量纲接触/命中增益（`gain >= 0.0`，保序），作用于本步未消耗余量池（关闭时含解封的缓冲余量）。累计增益和超过 `1.0` 时按比例归一化并报告 `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`。

**前置条件**

- `context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。
- `hitLocus.size == 0 || hitLocus.data != NULL`；`gain` 有限且 `>= 0.0`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 命中条目追加成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`、非法 `hitLocus`，或 `gain` 为 `NaN`、`+-INFINITY` 或 `< 0.0`。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 追加命中条目失败。 |

#### `ogmrOutChannelContextSetOutLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextSetOutLocus(OgmrOutChannelContext context, OgmrBytesView outLocus);
```

在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 回调中更新持久世界自有 `outLocus`（核心立即拷贝字节；最后一次写入生效），与上游 `inLocus` 隔离并随后续回调及下游出口传递。

**前置条件**

- `context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。
- `outLocus.size == 0 || outLocus.data != NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 持久 `outLocus` 更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` 或 `outLocus.size > 0 && outLocus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝 Locus 缓冲区失败。 |

#### `ogmrOutChannelContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextClose(OgmrOutChannelContext context);
```

在 `outChannelStream` 中请求于本步结束时关闭信道，将未消耗缓冲余量 `q_after` 以 `PULSE` 流态解封至 `MATCH`/`REST` 分配池并派发 `outChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`。在 `outChannelPulse` 中为纯空操作并返回 `OGMR_STATUS_OK`（脉冲信道恒以 `OGMR_CLOSE_REASON_DEPLETED` 关闭）。

**前置条件**

- `context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 已排期关闭（`outChannelStream`）或接受空操作（`outChannelPulse`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`（含只读 `OUT(NONE)` 调用）。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。 |

#### `ogmrLocusSinkWrite`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);
```

在 `mergeLoci` 回调中向活跃 `OgmrLocusSink` 写入合并后的 Locus 字节（核心立即拷贝；最后一次写入生效；若 `mergeLoci` 返回 `OGMR_FALSE` 则忽略）。

**前置条件**

- `sink` 必须为当前活跃 `mergeLoci` 调用的有效非 `NULL` 令牌。
- `locus.size == 0 || locus.data != NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | Locus 已写入 Locus 写入槽。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `sink == NULL` 或 `locus.size > 0 && locus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在活跃 `mergeLoci` 作用域外调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝 Locus 缓冲区失败。 |

### 执行实例生命周期（Execution） (5)

#### `ogmrExecutionCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCreate(OgmrGraph graph, OgmrAdapter adapter, const OgmrExecutionDesc* desc, OgmrExecution* outExecution);
```

绑定同上下文的 `graph` 与 `adapter` 并拷贝 `*desc`（含 `initialLocus` 字节），创建 `ACTIVE` 态 `OgmrExecution`。不触发任何回调；自动 `IN` 信道于首次 `ogmrExecutionStep` 开启。

**前置条件**

- `graph`、`adapter` 与 `outExecution` 必须非 `NULL`（入口处 `*outExecution` 清零为 `NULL`），且 `graph` 与 `adapter` 须同属一个 `OgmrContext`。
- `desc` 可为 `NULL`（默认空 `initialLocus`、`sourceTag = 0`、`OGMR_STEP_MODE_FIXED`）；若非 `NULL`，其 `initialLocus` 与 `stepMode` 须合法。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 活跃执行实例创建成功并写入 `*outExecution`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空必填指针、跨上下文 `graph`/`adapter`、非法 `initialLocus` 或未知 `stepMode`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrExecutionStep`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionStep(OgmrExecution execution, double dTau, void* userdata);
```

以有限时间步长 `dTau >= 0.0` 推进活跃 `OgmrExecution`（Stage 0–3），将 `userdata` 传入本步全部适配器回调；`dTau == 0.0` 执行瞬时步进并保持有限带宽管道与连续信道完好。

**前置条件**

- `execution != NULL`、`execution` 处于 `OGMR_EXECUTION_STATE_ACTIVE` 且 `dTau` 有限非负。
- `userdata` 原样透传给适配器回调，只需在本次调用期间保持有效。
- 不得在 `execution` 正在执行的适配器回调内部重入调用。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 本步执行完成（执行实例保持 `ACTIVE` 或转入 `FINISHED`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `execution == NULL`，或 `dTau` 为 `NaN`、负数或无穷大。 |
| `OGMR_STATUS_INVALID_STATE` | `execution` 已进入 `FINISHED` 或 `CANCELLED` 终态。 |
| `OGMR_STATUS_REENTRANT_CALL` | 在 `execution` 当前回调栈内发生重入调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 步进过程中内存分配失败。核心在派发 `IN` 回调前预先保留 `IN` 步进令牌暂存空间；若在一次或多次适配器回调执行后发生 OOM，已提交的世界副作用不回滚，实例仍保持合法 `ACTIVE` 状态可供检查、重试或调用 `ogmrExecutionCancel`。 |

#### `ogmrExecutionCancel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCancel(OgmrExecution execution, void* userdata);
```

显式取消活跃执行实例：携带 `userdata` 直接向所有未关闭 `IN` 与 `OUT(concept)` 信道派发 `inChannelClose` / `outChannelClose`（`OGMR_CLOSE_REASON_CANCELLED`，不触发步进或级联）并转入 `OGMR_EXECUTION_STATE_CANCELLED`。

**前置条件**

- `execution != NULL` 且 `execution` 处于 `OGMR_EXECUTION_STATE_ACTIVE`。
- `userdata` 在本次调用期间原样透传给 `inChannelClose` / `outChannelClose` 回调。
- 不得在 `execution` 正在执行的适配器回调内部重入调用。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 全部开放信道已以 `CANCELLED` 关闭，执行实例转入 `CANCELLED`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `execution == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | `execution` 已进入 `FINISHED` 或 `CANCELLED` 终态。 |
| `OGMR_STATUS_REENTRANT_CALL` | 在 `execution` 当前回调栈内发生重入调用。 |

#### `ogmrExecutionGetState`

```c
OGMR_API OgmrExecutionState OGMR_CALL ogmrExecutionGetState(OgmrExecution execution);
```

查询执行实例状态：对 `NULL` 或自然排空终态返回 `OGMR_EXECUTION_STATE_FINISHED`（`0`），否则返回 `ACTIVE`（`1`）或 `CANCELLED`（`2`）。

**前置条件**

- `execution` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

#### `ogmrExecutionRelease`

```c
OGMR_API void OGMR_CALL ogmrExecutionRelease(OgmrExecution execution);
```

销毁 `execution`（`NULL` 安全空操作），不调用任何适配器回调；如需关闭通知，须先调用 `ogmrExecutionCancel`。

**前置条件**

- `execution` 可为 `NULL`；不得在 `execution` 当前回调栈内调用（若违反，核心执行空操作并保持 `execution` 不变）。

**返回值**：非 `OgmrStatus` 函数（见原型与上述说明）。

---

## 7. 最小 C11 调用示例

最小自包含 C11 示例：上下文创建、词典注册、二节点图编译、无状态适配器构建、单步执行循环与清理。

```c
#include <ogmr/ogmr.h>

static void on_in_channel_step(void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ctx) {
    (void)ud; (void)info;
    ogmrInChannelContextSupply(ctx, 100.0); /* supply 100 units into the continuous IN stream */
    ogmrInChannelContextClose(ctx);         /* and close IN */
}

static void on_out_channel_open(void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
    (void)ud; (void)info; (void)ctx;
    /* Optional: inspect info->flowKind (CONTINUOUS vs PULSE) and configure B_eff or outLocus */
}

static void on_out_channel_pulse(void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* discrete read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void on_out_channel_stream(void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* continuous read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void on_out_channel_close(void* ud, const OgmrOutChannelCloseInfo* info) {
    (void)ud; (void)info; /* revert reversible modulations using info->channelId / info->outLocus */
}

void run_example(void) {
    OgmrContext ctx = NULL;
    OgmrLexiconBuilder lb = NULL;
    OgmrLexicon lex = NULL;
    OgmrPatternBuilder pb = NULL;
    OgmrGraph graph = NULL;
    OgmrAdapterBuilder ab = NULL;
    OgmrAdapter adapter = NULL;
    OgmrExecution exec = NULL;

    if (ogmrContextCreate(NULL, &ctx) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrLexiconBuilderCreate(ctx, &lb) != OGMR_STATUS_OK) goto cleanup;
    OgmrMeasureId mMana = 0;
    if (ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ "mana", OGMR_STRLEN }, &mMana) != OGMR_STATUS_OK) goto cleanup;

    OgmrConceptDesc cDesc = { { "burn", OGMR_STRLEN }, 1, 0, &mMana, NULL };
    OgmrConceptId cBurn = 0;
    if (ogmrLexiconBuilderAddConcept(lb, &cDesc, &cBurn) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrLexiconBuilderBuild(lb, &lex) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrPatternBuilderCreate(lex, &pb) != OGMR_STATUS_OK) goto cleanup;
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    if (ogmrPatternBuilderAddNode(pb, &inDesc, &nIn) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrPatternBuilderAddNode(pb, &burnDesc, &nBurn) != OGMR_STATUS_OK) goto cleanup;

    /* bandwidth = 0.0 lowers to infinite (+INFINITY) capacity */
    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, 0.0 };
    if (ogmrPatternBuilderAddChannel(pb, &edge) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrPatternBuilderBuildGraph(pb, &graph) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrAdapterBuilderCreate(ctx, &ab) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetInChannelStep(ab, on_in_channel_step) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelOpen(ab, on_out_channel_open) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelPulse(ab, on_out_channel_pulse) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelStream(ab, on_out_channel_stream) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderSetOutChannelClose(ab, on_out_channel_close) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrAdapterBuilderBuild(ab, &adapter) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrExecutionCreate(graph, adapter, NULL, &exec) != OGMR_STATUS_OK) goto cleanup;
    while (ogmrExecutionGetState(exec) == OGMR_EXECUTION_STATE_ACTIVE) {
        if (ogmrExecutionStep(exec, 1.0 / 60.0, NULL) != OGMR_STATUS_OK) {
            break; /* stop cleanly on OOM or error instead of spinning */
        }
    }

cleanup:
    ogmrExecutionRelease(exec);
    ogmrAdapterRelease(adapter);
    ogmrAdapterBuilderRelease(ab);
    ogmrGraphRelease(graph);
    ogmrPatternBuilderRelease(pb);
    ogmrLexiconRelease(lex);
    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
}
```

---

## 8. 形式化验证与 ABI TCB

全部 `84` 个导出 C11 函数、13 个回调签名、8 个枚举宽度与 29 个结构体布局均经 Lean 4 与 C11 `_Static_assert` 校验，并登记 `20` 项 ABI 与宿主边界义务。

- [Tier 3 C11 ABI TCB 清单 → verification.zh-CN.md#tcb-tier3](verification.zh-CN.md#tcb-tier3)
- [逐函数证明与 TCB 追溯表 → verification.zh-CN.md#backing-capi](verification.zh-CN.md#backing-capi)

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.0.0`）从 Lean 4 形式化源码自动生成。*
