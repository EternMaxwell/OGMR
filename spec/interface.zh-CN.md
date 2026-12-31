# OGMR 抽象接口规范（v1.0）

> Tier 2 — 语言无关对象模型、抽象 API、模块化构建、JSON 互换与回调权限

本文档定义 OGMR 的语言无关抽象接口：对象所有权、适配器特化与生命周期（第 2 节）、完整的抽象 API 与回调契约（第 3 节）、模块化图组合与规范 JSON 互换（第 4 节）、状态码、标量输入值域与回调作用域权限（第 5 节），以及绑定投影要求（第 6 节）。

运行时步进语义见 [runtime.zh-CN.md](runtime.zh-CN.md)，具体原生二进制 ABI 投影见 [c-api.zh-CN.md](c-api.zh-CN.md)，Lean 4 定理签名与宿主 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。

## 目录

- [1. 概览与执行流程](#1-概览与执行流程)
- [2. 对象模型、所有权与生命周期](#2-对象模型所有权与生命周期)
- [3. 抽象 API 参考](#3-抽象-api-参考)
- [4. 构建、嵌套组合与 JSON 互换](#4-构建嵌套组合与-json-互换)
- [5. 状态码、标量值域与回调权限](#5-状态码标量值域与回调权限)
- [6. 抽象接口投影要求](#6-抽象接口投影要求)
- [7. 形式化验证与宿主 TCB](#7-形式化验证与宿主-tcb)

---

## 1. 概览与执行流程

OGMR 将已编译规则、无状态回调表、单次运行状态与宿主世界数据划分为四层：

- **不可变编译资产**（`Lexicon`、`Graph`）：一次编译校验，支持多线程与多实例无锁共享。
- **无状态回调表**（`Adapter`）：可复用的回调分发表，组合可选全局回退与按 `(LocusTag, MeasureId, ConceptId)` 特化的处理器、可配置 `AdapterStrictFlags`、可选 `classifyLocus` 及 `UnhandledLocusPolicy`，不持有世界状态。
- **独占可变运行实例**（`Execution`）：维护单次执行的缓冲、累积器与单调 `ChannelId`。
- **按次传入的宿主状态**（`world`）：每次调用 `Step(dTau, world)` 或 `Cancel(world)` 时现场传入，不存入 `Adapter` 或 `Execution`。

```text
Context（分配策略、保护上限、全局 Measure/Concept ID 命名空间）
  ├── LexiconBuilder  ──Build()──▶  Lexicon  （共享不可变，无锁并发读）
  ├── GraphBuilder    ──Build()──▶  Graph    （共享不可变；可复用资产，可执行时含 Core IR）
  ├── AdapterBuilder  ──Build()──▶  Adapter  （共享不可变，无状态分发与特化处理器）
  │                                   └── ValidateGraph(Graph)  [只读前置覆盖校验]
  │
  └── Execution.Create(Graph, Adapter)  [0 回调；静态覆盖校验 + entryCount >= 1]
        │
        ├── Step(dTau, world)  ──▶  触发 Adapter 回调并签发栈帧作用域令牌：
        │                             • classifyLocus（可选）            ──▶ LocusTag（开启期固定）
        │                             • inChannelOpen / outChannelOpen ──▶ OpenScope
        │                             • inChannelStep                  ──▶ InScope
        │                             • outChannelPulse / Stream       ──▶ OutScope（OUT(NONE) 不签发）
        │                             • mergeLoci                      ──▶ LocusSink
        │
        ├── Cancel(world)      ──▶  1:1 关闭回调（CANCELLED）+ cancelResidual 排空
        └── Release()          ──▶  0 回调（若需关闭通知，须先调用 Cancel）
```

**5 步最小流程**

一次完整执行从创建 `Context`、编译不可变资产推进到按步传入宿主世界并释放：

```text
// 1. 创建 Context（管理内存策略、步进保护上限与全局符号 ID）
ctx = Context.Create(config)                                     // 检查 status == OK

// 2. 构建不可变 Lexicon（测度、转换边、概念）
lexB = LexiconBuilder.Create(ctx)
mana = lexB.AddMeasure("mana")
bolt = lexB.AddConcept("bolt", allowedMeasures = [mana])
lex  = lexB.Build()                                              // 检查 status == OK

// 3. 构建不可变 Graph（直接节点与信道，或嵌套子图）
gB  = GraphBuilder.Create(lex)
src = gB.AddNode(measure = mana)                                 // 无概念且无入边 -> 自动 IN 入口
dst = gB.AddNode(concept = bolt)                                 // 自动继承唯一绑定测度 "mana"
gB.AddChannel(from = src, to = dst, exit = NONE, weight = 1.0)   // 0/省略内部带宽 -> 无界
graph = gB.Build()                                               // 检查 status == OK

// 4. 构建无状态 Adapter（配置全局 IN/OUT 回退回调；特化处理器与可选钩子省略）
adpB = AdapterBuilder.Create(ctx)
adpB.SetInChannelStep(|world, info, inScope| { inScope.Supply(min(10.0, info.budget)); inScope.Close() })
adpB.SetOutChannelOpen(|world, info, openScope| { /* 可选配置 B_eff / outLocus / Close */ })
adpB.SetOutChannelPulse(|world, info, outScope| { if outScope != none: outScope.Consume(info.budget) })
adpB.SetOutChannelStream(|world, info, outScope| { if outScope != none: outScope.Consume(info.budget) })
adpB.SetOutChannelClose(|world, info| { /* 撤销可逆宿主效果 */ })
adapter = adpB.Build()                                           // 检查 status == OK

// 5. 创建 Execution（0 回调），传入实时 world 步进并释放
exec = Execution.Create(graph, adapter, desc = { initialLocus }) // 检查 status == OK
while exec.GetState() == ACTIVE:
    status = exec.Step(dTau = 0.016, world = myWorld)            // 首次 Step 时开启自动 IN 信道
    if status != OK: break                                       // 遇错（如 OUT_OF_MEMORY）停止循环
// 如需提前中止并触发关闭/余量回调，先调用 exec.Cancel(world = myWorld) 再 Release
exec.Release()                                                   // 0 回调；释放顺序任意
```

### 1.1 接口分层

| 接口层级 | 覆盖能力 | 稳定性与验证要求 |
|---|---|---|
| **核心最小接口** | `Context`、`Lexicon`、`Graph`、无状态 `Adapter`（10 项传统全局回退回调加可选 `classifyLocus`，共 11 类回调，并支持增量 `(LocusTag, MeasureId, ConceptId)` 处理器特化、`AdapterStrictFlags`、`UnhandledLocusPolicy`、按 Locus `mergeLoci` 与 `ValidateGraph`）、`Execution` 生命周期（`Create`/`Step`/`Cancel`/`Release`/`GetState`）、值类型 `ChannelId`、4 类回调作用域令牌与只读查询。 | Core 1.x 一致性必选（相对 v1.0 纯增量并保持源码/二进制兼容）；1.x 内保持稳定。 |
| **模块化作者层** | 多源 `Lexicon` 导入（菱形幂等）、统一 `GraphBuilder`（`AddNode`/`AddInstance`/`GetInstanceNode`/`AddChannel`）、无环子图实例 DAG、冷路径溯源查询、1-ULP 向下权重投影、`GetLastError` 与 `Clear`。 | Core v1.0 一致性必选；降阶至 Core IR 同时保持运行期回调正交性。 |
| **JSON 互换层** | 规范 `ogmr-lexicon/1.0.0` 与递归 `ogmr-graph/1.0.0`（内联 `subgraphs` 深至 64 层、对称 `from`/`to` 端点、可选 `id`/`lexicon` 元数据）、原子 `LoadJson` 与规范 `DumpJson`。 | Core v1.0 一致性必选；词法解析与 JSON Schema 校验位于宿主互换边界。 |
| **未来扩展与语法糖** | 高层构建器、批量辅助接口、强类型包装与领域专用加载器。 | Core 一致性之外的可选扩展；须经由已校验的核心流图降阶，且不破坏运行时不变式或回调正交性。 |

---

## 2. 对象模型、所有权与生命周期

### 2.1 三类所有权模型

OGMR 的所有对象归属三类可观测所有权模型：

- **共享不可变资产**（`Context`、`Lexicon`、`Graph`、`Adapter`）：支持无锁并发读取，只要仍有依赖对象引用即保持存活。**释放顺序任意**——在 `Execution` 或父 `Graph` 存活期间提前释放 `Lexicon`、子 `Graph` 或 `Adapter` 均合法。嵌套子图实例构成无环 DAG，不会产生所有权环。
- **独占可变对象**（`LexiconBuilder`、`GraphBuilder`、`AdapterBuilder`、`Execution`）：跨线程访问须外部同步。构建器在 `Build` 后保留暂存状态，经 `Clear` 重置且不回收上下文全局测度/概念 ID。`Execution.Create` 与 `Execution.Release` 触发**零次适配器回调**——需要关闭通知或余量排空时须在 `Release` 前调用 `Cancel(world)`——具体绑定须使已释放句柄失效，不得解引用已销毁对象。
- **非拥有借用视图与栈帧令牌**：回调令牌（`OpenScope`、`InScope`、`OutScope`、`LocusSink`）与回调载荷视图（`inLocus`、`outLocus`、`locus`、`params`、`entries`）在回调返回时立即失效，需跨回调保存的数据须在回调内拷贝。缺失令牌返回 `INVALID_ARGUMENT`，过期令牌返回 `INVALID_STATE`。同样，`InstanceInfo.graph` 返回借用的子图视图，仅在父 `Graph` 存活期间有效，超出父生命周期存储前须保留独立所有权。

### 2.2 对象分类

| 对象 | 所属层 | 职责、所有权与并发性 |
|---|---|---|
| `Context` | 核心 | 根共享句柄，管理分配策略、步进保护阈值与全局测度/概念 ID 命名空间。支持并发共享使用；只要仍有依赖对象引用即保持存活，释放顺序任意。 |
| `Lexicon` | 核心 | 不可变无套利词典，预计算最优转换路由。支持无锁并发读取；只要仍有依赖的构建器、`Graph` 或 `Execution` 引用即保持存活，释放顺序任意。 |
| `Graph` | 核心 / 作者层 | 不可变已编译 `Graph` 资产，保留作者拓扑、无环子图实例 DAG、双向溯源与（`entryCount >= 1` 时的）可执行 Core IR。任意 `entryCount >= 0` 均可经 `AddInstance` 复用，`entryCount >= 1` 时可执行；支持无锁并发读取，释放顺序任意。`InstanceInfo.graph` 返回的借用子图仅在父图存活期间有效，超出父生命周期存储前须保留独立所有权。 |
| `Adapter` | 核心 | 无状态不可变回调分发表，组合可选全局回退与按 `(LocusTag, MeasureId, ConceptId)` 特化的 `IN`/`OUT`/`mergeLoci` 处理器、`AdapterStrictFlags`、可选 `classifyLocus` 与 `UnhandledLocusPolicy`（见第 2.3 节与第 3.3 节）。支持只读 `ValidateGraph` 前置覆盖检查；部分全局回调集或缺少任何 `IN` 处理器时构建返回 `VALIDATION_FAILED`。可跨世界与并发执行实例安全共享，释放顺序任意。 |
| `Execution` | 核心 | 独占所有权的可变运行实例，由可执行 `Graph`（`entryCount >= 1` 且通过 `Adapter.ValidateGraph` 覆盖检查，否则返回 `VALIDATION_FAILED`）创建。每次 `Step`/`Cancel` 接收实时世界状态，`Create`/`Release` 零回调，按实例非重入。抽象 `GetState` 对哨兵 `0` 及不存在或已释放 ID 返回 `FINISHED`；具体绑定须使已释放句柄失效，不得解引用已销毁对象。 |
| `OpenScope / InScope / OutScope / LocusSink` | 核心 | 非拥有栈帧令牌，仅在签发它的 `Context` 的当前开启、输入步进、输出步进（`OUT(NONE)` 不签发写令牌）或 `mergeLoci` 回调期间有效。缺失令牌返回 `INVALID_ARGUMENT`，过期令牌返回 `INVALID_STATE`。 |
| `LexiconBuilder / GraphBuilder / AdapterBuilder` | 核心 / 作者层 | 与 `Lexicon`、`Graph`、`Adapter` 1:1 配对的独占可变构建器。跨线程访问须外部同步，`Build` 后保留暂存状态，经 `Clear` 重置。作者层构建器（`LexiconBuilder`、`GraphBuilder`）还支持原子 `LoadJson` 替换与结构化 `GetLastError` 诊断（见第 4 节）。 |

### 2.3 执行生命周期与多实例隔离

```text
Execution.Create（0 回调）
          │
          ▼
    ┌──────────┐   自然排空（Stage 3：无保活源）                    ┌──────────┐
    │  ACTIVE  │ ─────────────────────────────────────────────────▶ │ FINISHED │
    └────┬─────┘                                                    └──────────┘
         │  Step(dTau, world) [ACTIVE 期间循环步进；首次 Step 开启自动 IN]
         │
         │  Cancel(world) [1:1 关闭回调 + cancelResidual 余量排空]
         ▼
    ┌───────────┐
    │ CANCELLED │   （对 FINISHED 或 CANCELLED 调用 Step/Cancel 返回 INVALID_STATE）
    └───────────┘
```

每次调用 `Step` 和 `Cancel` 时现场传入 `world`，使 `Adapter` 保持无状态：同一个 `Adapter` 可同时服务多个世界与并发执行实例，宿主对象无需在步间固定内存地址。

#### 多执行实例上下文与并发隔离

单个 `Context` 可同时运行多个并发 `Execution` 实例，每个实例各自绑定 `Lexicon`、`Graph`、无状态不可变 `Adapter` 与步进配置。调用方在每次 `Step` 与 `Cancel` 时传入实时宿主世界状态，而非将其保存在 `Adapter` 或 `Execution` 内部。每个 `Execution` 拥有独立的运行状态与从 `1` 递增的单调 `ChannelId` 序列（`0` 表示无信道），`Context` 则维护活跃回调栈以及跨嵌套调用单调递增的作用域 ID。

**核心性质**

- **零回调创建与销毁**：`Execution.Create` 与 `Execution.Release` 不触发任何 `Adapter` 回调（无论全局或特化；见第 3.3 节），也不修改宿主世界状态。创建时将已校验的无状态 `Adapter`（不完整全局回调集或缺少 `IN` 处理器时 `AdapterBuilder.Build` 返回 `VALIDATION_FAILED`）绑定至新执行 ID；销毁（含哨兵 `0` 空操作）不影响其他并发执行实例。自动 `IN` 信道在首次 `Step` 时开启；需要 `CANCELLED` 关闭通知或余量排空的宿主须在 `Release` 前调用 `Cancel`。
- **跨执行实例状态隔离与终态守卫**：步进或取消活跃 `Execution` 保持整个 `Context` 的运行时守恒与结构不变式，且不影响其他并发 `Execution`；`Cancel` 使 `Execution.GetState` 转为 `CANCELLED`。对终态 `Execution`（`FINISHED` 或 `CANCELLED`）调用 `Step` 或 `Cancel` 返回 `INVALID_STATE`（在重入与步长守卫之后检查；见下方控制调用守卫优先级）。
- **`Execution.GetState` 语义**：在抽象多执行实例模型中，`Execution.GetState` 对哨兵 `0` 以及不存在或已释放的执行 ID 返回 `FINISHED`，对存活 `Execution` 返回当前生命周期状态（`ACTIVE`、`FINISHED` 或 `CANCELLED`）。具体绑定须使已释放句柄失效，不得解引用已销毁对象。
- **零入口图执行守卫**：`Execution.Create` 要求传入至少包含一个自动 `IN` 入口的可执行 `Graph`（`entryCount >= 1`）。传入可复用的 0 入口 `Graph` 直接返回 `VALIDATION_FAILED`，不触发任何 `Adapter` 回调，也不修改 `Context` 状态。对 `GraphBuilder.Build` 产出的任意 `Graph`，被零入口守卫拒绝当且仅当 `entryCount == 0`。
- **控制调用守卫优先级**：哨兵 `0` 返回 `INVALID_ARGUMENT`。对非零执行 ID，`Step` 与 `Cancel` 按序求值守卫：先对活跃回调重入返回 `REENTRANT_CALL`，再对负 `Step` 步长返回 `INVALID_ARGUMENT`，最后对不存在、已释放或终态 `Execution` 返回 `INVALID_STATE`。相比之下，构建器与自省查找对未知非零领域 ID 返回 `NOT_FOUND`，对 0 基位置索引越界返回 `INVALID_ARGUMENT`。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_multirun](verification.zh-CN.md#proof-iface_multirun)

#### 适配器特化、覆盖标记与 Locus 分发

`SpecializedAdapter` 在无状态 `Adapter` 分发表基础上扩展了可选的 `(LocusTag, MeasureId, ConceptId)` 特化处理器、可选无状态分类器 `classifyLocus`、可配置的 5 位 `AdapterStrictFlags`、`UnhandledLocusPolicy` 以及按 Locus 覆盖的 `mergeLociForLocus`：

- **全序优先级（无菱形歧义）**：
  - `OUT(concept)` `(L, m, c)`：`(L, m, c)`（`L != 0` 时）> `(L, 0, c)`（`L != 0` 且未设 `OUT_CONCEPT_EXACT` 时）> `(0, m, c)` > `(0, 0, c)`（未设 `OUT_CONCEPT_EXACT` 时）> 全局 `(0, 0, 0)`（未设 `OUT_CONCEPT` 且未设 `OUT_CONCEPT_EXACT` 时）。
  - `IN` `(L, m)`：`(L, m)`（`L != 0` 时）> `(0, m)` > 全局 `(0, 0)`（未设 `IN` 标记时）。
  - `OUT(NONE)` `(L, m)`：`(L, m, 0)`（`L != 0` 时）> `(0, m, 0)` > 默认 `OUT(NONE)` `(0, 0, 0)` > 全局 `outChannelPulse`/`outChannelStream`（未设 `OUT_NONE` 标记时）。禁止为 `OUT(NONE)` 注册 `(L != 0, 0, 0)`，从结构上消除菱形歧义。
  - `mergeLoci`：`entryCount < 2` 时直接返回确定性 `maxWeightLocus` 且不调用任何合并回调；当 `entryCount >= 2`、`classifyLocus` 已配置且全部输入分类为同一非零标签 `L` 并注册了 `mergeLociForLocus(L)` 时，调用该回调（若返回 `false` 或未写入 `LocusSink`，直接回退至首现最大权重而不调用全局 `mergeLoci`）；否则检查全局 `mergeLoci` 再回退至首现最大权重。
- **基于投影 Core IR 的静态前置覆盖校验**：`Adapter.ValidateGraph` 与 `Execution.Create` 在经 1-ULP 向下投影后的图（`snapFlowGraphExitWeights`）上校验 `entryCount >= 1`、全部自动 `IN` 入口与 `OUT(concept)` 节点，以及全部五类静态 `OUT(NONE)` 发射源：（1）投影后不完整的路由分流（无概念 `NONE` 或概念 `MATCH`/`REST` 权重和 $< 1$，含 `0.1 + 0.9` 等投影后低于 `1` 的 binary64 组合），（2）LIF 阈值存储或正漏出率（`threshold > 0` 或 `leak > 0`），（3）正权重边规范转换路由上的有损转换跳（含归属于边源节点的中间跳源测度），（4a）沿非 LIF 零延迟正权重边从任意有向非 LIF 零延迟环可达的非 LIF 节点（量子截断）及（4b）位于任意正权重无穷带宽有向环（含经 LIF 节点介导的环路）上的概念节点（重入阻断），（5）`unhandledLocusPolicy = OUT_NONE` 且通配 `(0, m, c)` 未覆盖的概念节点。当 `classifyLocus` 缺失或启用 `LOCUS_TOTAL` 时，非零标签处理器（`L != 0`）不计入静态覆盖。
- **信道开启期处理器固定**：每条信道在开启时仅对其初始 `inLocus` 分类一次（未配置 `classifyLocus` 时视为标签 `0`），并将解析出的处理器固定用于整条信道的 `open -> step -> close` 生命周期；后续连续再注水（可能更新 `inLocus`）或 `SetOutLocus` 更新均不会重新分类或切换已固定的处理器。若开启时无匹配处理器，核心发出 `UNHANDLED_LOCUS` 并按 `UnhandledLocusPolicy` 路由，且不调用 `open` 或 `close`。

**核心性质**

- **覆盖标记位掩码往返与优先级单调性**：5 位 `AdapterStrictFlags` 编码在 `[0, 31]` 上构成双射（`NONE = 0`、`DEFAULT = 3`、`ALL = 31`），并拒绝超出 `[0, 31]` 的未知位。增强标记位集合单调收缩 `IN`、`OUT(concept)` 与 `OUT(NONE)` 允许回退的处理器范围；启用 `OUT_CONCEPT_EXACT` 会同时禁用 `(L, 0, c)` 概念通配匹配与全局 `(0, 0, 0)` 回退，不受 `OUT_CONCEPT` 位影响。
- **`LOCUS_TOTAL` 下的静态覆盖全解保证**：当启用 `LOCUS_TOTAL`（或未设置 `classifyLocus`）时，在经 `snapFlowGraphExitWeights` 向下投影后的图上通过静态前置校验（`Adapter.ValidateGraph`）即可保证：对任意运行时标签 `L`，每条自动 `IN` 入口、每个 `OUT(concept)` 节点以及全部五类静态 `OUT(NONE)` 发射源（`graphRequiresOutNone`：投影后不完整路由、LIF 阈值/漏率、含中间跳源测度的有损转换跳、非 LIF 零延迟环可达节点与正权重无穷带宽环上的概念节点（含经 LIF 介导环路），以及 `OUT_NONE` 策略旁路）均能解析到具体处理器，运行期绝不触发 `UNHANDLED_LOCUS`。
- **Binary64 1-ULP 向下投影与 `OUT(NONE)` 覆盖一致性**：精确 IEEE-754 binary64 值 `0.1 + 0.9`（$36028797018963969 / 36028797018963968 > 1$）被 `snapFlowGraphExitWeights` 接受并向下投影为 $36028797018963965 / 36028797018963968 < 1$，从而在 `NONE`、`MATCH` 与 `REST` 三类出边上均触发 `nodeHasIncompleteProjectedRouting` 及对应的 `OUT(NONE)` 覆盖要求。
- **三类未匹配 Locus 角色下的运行时测度守恒**：覆盖全部三类未匹配 Locus 角色：

  1. 在 `UnhandledLocusPolicy.REST` 与 `UnhandledLocusPolicy.OUT_NONE` 两种策略下，未匹配 `OUT(concept)` 到达均发出 `UNHANDLED_LOCUS`、不调用 `open`/`close`、消耗为 `0`、持仓为 `0`、在每条 `REST` 路由份额上保持原 `flowKind` 与非负性、保持 `dissipated >= 0`，并守恒到达总测度 $Q$（$\sum \text{restRoutes} + \text{dissipated} + \text{consumed} + \text{held} = Q$）；在 `.outNone` 下 `restRoutes = []` 且 `dissipated = Q`。
  2. 未匹配 `IN` 入口发出 `UNHANDLED_LOCUS`，零次调用 `open`/`step`/`close`，注入供给为 `0` 并关闭该入口。
  3. 未匹配 `OUT(NONE)` 交付以 `channelId = 0` 发出 `UNHANDLED_LOCUS`，零次调用输出回调，并将全额 $Q$ 直接记入 `dissipated` 账目。
- **有状态信道处理器固定与 1:1 开启关闭配对**：基于显式有状态信道状态机验证开启期处理器固定与生命周期配对：

  1. 当开启分类解析到处理器 `h` 时，经任意有限序列的连续 `inLocus` 再注水（`refillInLocus`）与 `outLocus` 步进更新（`stepUpdateOutLocus`）后，无论分类器对更新后 Locus 返回何值，已固定的处理器 `h` 保持不变，`openCount = 1`、`closeCount = 0`，且每条轨迹事件均归属 `h`。
  2. 经 `closeNormal` 或 `cancel` 终止均产生精确 1:1 配对（`openCount = 1`、`closeCount = 1`），且 `closed h` 仍派发至同一固定处理器 `h`。
  3. 经 `releaseNoCallback` 销毁触发零次关闭回调（`closeCount = 0`，轨迹不变）。
  4. 开启时未匹配处理器则经任意后续操作均停留在 `unhandledOpen`，保持 `openCount = 0`、`closeCount = 0` 且轨迹为 `[unhandledDiag tag0]`。
- **未配置分类器时的不变性与 v1.0 回调恒等**：未设置 `classifyLocus` 时（即使零概念词典 `nC = 0` 或 `nM = 0` 亦非空成立）：

  1. 对任意 `strictFlags`，修改 `inHandlers`、`outExactHandlers`、`outWildcardHandlers`、`outNoneHandlers` 与 `mergeLociForLocus` 中任意非零（`L != 0`）条目均不改变任何运行期解析结果（`effectiveLocusTag`、`resolveIn`、`resolveOutConcept`、`resolveOutNone`、`resolveMergeLoci`）或任何静态覆盖谓词（`staticCoversIn`、`staticCoversOutConcept`、`staticCoversOutNone`）。
  2. 经 `ofGlobalAdapter` 包装的未特化 v1.0 全局 `Adapter` 在每条信道上解析为完全一致的底层 v1.0 回调包；当 `entries.length < 2` 时零回调直接返回 `(w, maxWeightLocus fallback entries)`，当 `entries.length >= 2` 时与 `adp.mergeLoci w entries` 完全一致。
- **按 Locus 特化合并的完备分发与拒绝回退**：与 Tier 1 及原生核心一致的 `mergeLoci` 确定性分发覆盖全部情况：

  1. 当 `entries.length < 2` 时，直接返回 `(w, maxWeightLocus fallback entries)`，不调用 `mergeLociForLocus` 或全局 `mergeLoci`。
  2. 当 `entries.length >= 2`、`classifyLocus = some f`、全部输入分类为同一非零标签 `L` 且已注册 `mergeLociForLocus(L) = some fn` 时，调用 `fn`：返回 `.accepted loc` 采纳 `loc`，返回 `.rejected` 时直接回退至 `maxWeightLocus` 而不调用全局 `mergeLoci`。
  3. 当 `entries.length >= 2` 且标签混杂或含 `0`、`mergeLociForLocus(L)` 未注册或 `classifyLocus = none` 时，忽略 `mergeLociForLocus`，交由全局 `mergeLoci`（拒绝或未注册时回退至 `maxWeightLocus`）。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_adapter_spec](verification.zh-CN.md#proof-iface_adapter_spec)

---

## 3. 抽象 API 参考

本节定义从具体语言绑定抽象出的完整语言无关操作表面。各绑定的引用计数、RAII 或垃圾回收机制、指针/长度视图以及输出参数约定属于 Tier 3（[c-api.zh-CN.md](c-api.zh-CN.md)）。

### 3.1 值类型、标识符与枚举

#### 标识符与核心值类型

| 类型 | 表示与语义 |
|---|---|
| `MeasureId` | 上下文全局 1 基单调标识符（`0` 表示无；在 `GraphBuilder.AddNode` 中，概念仅有一个允许测度时 `0` 自动继承该测度）。 |
| `ConceptId` | 上下文全局 1 基单调标识符（`0` 表示无概念内部节点，或在输出回调中表示只读 `OUT(NONE)`）。 |
| `NodeId` | 单个 `GraphBuilder` 或 `Graph` 内从 `1` 开始的统一节点标识符（`0` 表示无）。 |
| `InstanceId` | 单个 `GraphBuilder` 或 `Graph` 内从 `1` 开始的直接子图实例标识符（`0` 表示直接本地节点或信道）。 |
| `ChannelId` | 单个 `Execution` 内从 `1` 开始单调递增的边界信道关联键（`0` 表示无，亦用于 `ACTIVATION_LIMIT_HIT` 与 `OUT(NONE)` 的 `UNHANDLED_LOCUS`）。 |
| `LocusTag` | 可选 `classifyLocus` 返回的 32 位无符号宿主分类标签（`0` 表示通配/未分类；非零值用于选择按 Locus 特化的处理器及 `mergeLociForLocus` 覆盖）。 |
| `Locus` | 宿主世界自有的不透明字节序列（允许空序列）。在入口处（`Execution.Create`、`SetOutLocus`、`AddMatch`、`LocusSink.Write`）立即拷贝，在回调内只读借用。 |
| `Range` | 概念参数的闭实数区间 `[min, max]`：`min` 允许 $-\infty$（不允许 $+\infty$），`max` 允许 $+\infty$（不允许 $-\infty$），两端均不可为 `NaN`，且 `min <= max`。 |
| `ParamDesc` | 概念参数规格 `(name?, range)`：可选 UTF-8 参数名（空字符串表示纯位置参数；概念内非空名称须唯一）配对经校验的 `Range`。 |
| `InHandler` | 经 `AdapterBuilder.SetInHandler` 注册的特化 `IN` 信道处理器包 `(open?, step, close?)`（`step` 必填，`open` 与 `close` 可选）。 |
| `OutHandler` | 经 `AdapterBuilder.SetOutHandler` 注册的统一特化 `OUT` 处理器包 `(open?, pulse, stream, close?)`（`pulse` 与 `stream` 始终必填；`conceptId != 0` 时 `open` 与 `close` 必填，`conceptId = 0` 时禁止提供）。 |

#### 枚举类型

| 枚举 | 取值与语义摘要 |
|---|---|
| `Status` | `OK`、`INVALID_ARGUMENT`、`INVALID_STATE`、`VALIDATION_FAILED`、`ALREADY_EXISTS`、`REENTRANT_CALL`、`NOT_FOUND`、`OUT_OF_MEMORY`（详见第 5.1 节）。 |
| `ExitKind` | `NONE`（无概念内部节点）、`FLOW`（静态预分流出口）、`MATCH`（目标耦合出口）、`REST`（未消耗/未匹配余量补集出口）。 |
| `StepMode` | `FIXED`（步初统一 LIF 衰减）、`EXACT_SUBSTEP`（在步内 LIF 跨阈时刻 $\tau_0$ 切分并向下游传播 $\Delta\tau - \tau_0$）。 |
| `ExecutionState` | `FINISHED`（自然排空终态）、`ACTIVE`（可接受 `Step`/`Cancel`）、`CANCELLED`（显式取消终态）。 |
| `FlowKind` | `CONTINUOUS`（来自 `IN`、有限带宽管道或流式 `FLOW` 出口的连续流）、`PULSE`（来自 LIF 发放或关闭解封的离散脉冲）。 |
| `CloseReason` | `DEPLETED`（自然排空或脉冲完成）、`BY_WORLD`（宿主经作用域令牌主动关闭）、`CANCELLED`（显式 `Execution.Cancel`）。 |
| `DiagnosticCode` | `NONE`、`BANDWIDTH_CLAMPED`、`SUPPLIED_CLAMPED`、`CONSUMED_CLAMPED`、`MATCH_GAIN_CLAMPED`、`ACTIVATION_LIMIT_HIT`、`UNHANDLED_LOCUS`。 |
| `JsonErrorCode` | `NONE`、`SYNTAX`、`SCHEMA_TYPE`、`MISSING_FIELD`、`UNKNOWN_FIELD`、`UNRESOLVED_REF`、`DUPLICATE_NAME`、`VALUE_OUT_OF_RANGE`、`VALIDATION_FAILED`。 |
| `ValidationErrorCode` | `NONE`、`ARBITRAGE_CYCLE`、`EMPTY_GRAPH`、`EXIT_WEIGHT_OVERFLOW`、`ZERO_LATENCY_CYCLE`、`UNREACHABLE_CONVERSION`、`UNALLOWED_MEASURE`、`UNRESOLVED_MEASURE`、`INVALID_PARAM_COUNT`、`INVALID_EXIT_KIND`、`UNRESOLVED_CONCEPT`、`UNHANDLED_IN_MEASURE`、`UNHANDLED_OUT_CONCEPT`、`UNHANDLED_OUT_NONE`。 |
| `AdapterStrictFlags` | 5 位掩码：`NONE`（`0`）、`IN`（`1`）、`OUT_CONCEPT`（`2`）、`OUT_CONCEPT_EXACT`（`4`）、`OUT_NONE`（`8`）、`LOCUS_TOTAL`（`16`）；预设 `DEFAULT`（`3` = `IN \| OUT_CONCEPT`）与 `ALL`（`31`）。 |
| `UnhandledLocusPolicy` | `REST`（`0`，发出 `UNHANDLED_LOCUS` 并保持原 `flowKind` 路由至 `REST`）、`OUT_NONE`（`1`，发出 `UNHANDLED_LOCUS` 并直接耗散至 `OUT(NONE)`，跳过 `REST`）。 |

### 3.2 对象操作参考

> **共享句柄生命周期**：具体绑定为四类共享不可变句柄（`Context`、`Lexicon`、`Graph`、`Adapter`）提供引用保留/释放（或语言原生的引用计数、RAII、垃圾回收）。所有可失败操作均在输出值之外返回 `Status`。

#### `Context`

| 操作 | 签名与行为 |
|---|---|
| `Context.Create` | `(config?) -> Context` — 创建根 `Context`。可选 `config`：`maxActivationsPerStep`（默认 `65536`；`0` 选用默认值）、`quantumEpsilon`（有限非负；`0` 选用默认 `1e-9`）以及可选自定义内存分配器策略。 |

#### `LexiconBuilder` 与 `Lexicon`

| 对象 | 操作 | 签名与行为 |
|---|---|---|
| `LexiconBuilder` | `Create` | `(ctx) -> LexiconBuilder` — 创建绑定至 `ctx` 的空构建器。 |
| `LexiconBuilder` | `Import` | `(sourceLexicon) -> Status` — 原子合并同 `Context` `Lexicon` 的符号与转换边并保留 ID；菱形重导入幂等；不同 ID 同名冲突返回 `ALREADY_EXISTS`。 |
| `LexiconBuilder` | `AddMeasure` | `(name) -> MeasureId` — 注册非空唯一 UTF-8 测度名并分配上下文全局 `MeasureId`。 |
| `LexiconBuilder` | `AddConversion` | `(fromId, toId, rate, loss) -> Status` — 添加有向转换边（`rate > 0`，`loss` $\in [0, 1)$）；允许平行边。 |
| `LexiconBuilder` | `AddConcept` | `(name, allowedMeasures, params) -> ConceptId` — 注册唯一概念，指定无重复测度白名单（`[]` = 任意，`[m]` = 自动继承，$\ge 2$ = 显式白名单）与 `ParamDesc` 列表。 |
| `LexiconBuilder` | `LoadJson` | `(imports, json) -> (Status, JsonError)` — 解析 `ogmr-lexicon/1.0.0`，可选先合并 `imports`，成功时原子替换暂存内容（出错回滚暂存内容与 ID 分配器）。 |
| `LexiconBuilder` | `Clear` | `() -> Status` — 清空暂存测度、概念与转换边，不回收上下文全局 ID。 |
| `LexiconBuilder` | `Build` | `() -> Lexicon` — 在有理数算术下校验全局无套利并编译最优路由为不可变 `Lexicon`（构建器保持原状）。 |
| `LexiconBuilder` | `GetLastError` | `() -> ValidationError` — 拷贝最近一次结构化校验错误，不修改构建器状态。 |
| `LexiconBuilder` | `Release` | `()` — 销毁独占构建器，不影响已构建的词典。 |
| `Lexicon` | `FindMeasure` / `FindConcept` | `(name) -> MeasureId` / `ConceptId` — 按 UTF-8 名称查找符号（不存在时返回 `NOT_FOUND`）。 |
| `Lexicon` | `GetMeasureCount` / `GetMeasureAt` / `GetMeasureInfo` | `() -> count`；`(index) -> MeasureInfo`；`(id) -> MeasureInfo` — 只读测度查询（0 基 `index` 按 `MeasureId` 升序排列）。 |
| `Lexicon` | `GetConceptCount` / `GetConceptAt` / `GetConceptInfo` | `() -> count`；`(index) -> ConceptInfo`；`(id) -> ConceptInfo` — 只读概念查询（0 基 `index` 按 `ConceptId` 升序排列）。 |
| `Lexicon` | `GetConversionCount` / `GetConversionAt` | `() -> count`；`(index) -> ConversionInfo` — 只读查询原始有向转换边。 |
| `Lexicon` | `GetConversionRoute` | `(fromId, toId) -> ConversionRoute` — 查询已编译的规范最优转换路由（`reachable`、`hops`、`rate`、`retention`）。 |
| `Lexicon` | `DumpJson` | `() -> string` — 导出规范无损的 `ogmr-lexicon/1.0.0` UTF-8 JSON。 |

*查询与诊断记录*：`MeasureInfo(id, name)`、`ConceptInfo(id, name, allowedMeasures, params)`、`ConversionInfo(fromMeasureId, toMeasureId, rate, loss)`、`ConversionRoute(reachable, hops, rate, retention)`、`ValidationError(code, instanceId, nodeId, exitKind, measureId, toMeasureId, conceptId, value)`、`JsonError(byteOffset, line, column, code)`。

#### `GraphBuilder` 与 `Graph`

| 对象 | 操作 | 签名与行为 |
|---|---|---|
| `GraphBuilder` | `Create` | `(lexicon) -> GraphBuilder` — 创建绑定至 `lexicon` 的空图构建器。 |
| `GraphBuilder` | `AddNode` | `(measureId?, conceptId?, threshold, leak, params) -> NodeId` — 添加直接本地节点（`instanceId = 0`），校验概念白名单、参数个数与有限非负的 `threshold`/`leak`。 |
| `GraphBuilder` | `AddInstance` | `(graph) -> InstanceId` — 将同 `Context` 已编译子图（`entryCount >= 0`）实例化为连续节点切片，校验全部符号均存在于目标 `Lexicon`。 |
| `GraphBuilder` | `GetInstanceNode` | `(instanceId, childNodeId) -> NodeId` — 将 `instanceId` 内的 1 基子节点 ID 映射为父图中的统一 `NodeId`（`firstNodeId + childNodeId - 1`）。 |
| `GraphBuilder` | `AddChannel` | `(fromNodeId, toNodeId, exitKind, weight, bandwidth) -> Status` — 在任意两个统一节点间添加直接信道（`instanceId = 0`；`weight` $\in [0, 1]$，`bandwidth` $\in [0, +\infty]$ 且 `0` 降阶为 $+\infty$）。 |
| `GraphBuilder` | `LoadJson` | `(namedGraphs, json) -> (Status, JsonError)` — 解析递归 `ogmr-graph/1.0.0` 及外部 `(name, graph)` 资产，成功时原子替换暂存内容（出错回滚）。 |
| `GraphBuilder` | `Clear` | `() -> Status` — 清空暂存节点、实例与信道，局部 `NodeId` 与 `InstanceId` 重新从 `1` 编号。 |
| `GraphBuilder` | `Build` | `() -> Graph` — 校验并编译暂存拓扑、子图实例 DAG、溯源与（`entryCount >= 1` 时的）可执行 Core IR（构建器保持原状；0 节点空图报 `EMPTY_GRAPH`）。 |
| `GraphBuilder` | `GetLastError` | `() -> ValidationError` — 拷贝最近一次结构化校验错误，不修改构建器状态。 |
| `GraphBuilder` | `Release` | `()` — 销毁独占构建器，不影响已构建的图。 |
| `Graph` | `GetNodeCount` / `GetNodeAt` / `GetNodeInfo` | `() -> count`；`(index) -> NodeInfo`；`(nodeId) -> NodeInfo` — 只读统一节点元数据与溯源（`id = index + 1`）。 |
| `Graph` | `GetChannelCount` / `GetChannelAt` | `() -> count`；`(index) -> ChannelInfo` — 只读内部信道元数据与溯源。 |
| `Graph` | `GetInstanceCount` / `GetInstanceAt` / `GetInstanceInfo` | `() -> count`；`(index) -> InstanceInfo`；`(instanceId) -> InstanceInfo` — 只读直接子图实例元数据（`id = index + 1`；`InstanceInfo.graph` 为借用视图）。 |
| `Graph` | `GetEntryCount` / `GetEntryAt` | `() -> count`；`(index) -> GraphEntryInfo` — 按规范开启序只读查询自动 `IN` 入口（0 入口可复用图返回 `0`）。 |
| `Graph` | `DumpJson` | `() -> string` — 导出规范扁平的 `ogmr-graph/1.0.0` UTF-8 JSON。 |

*查询记录*：`NodeInfo(id, instanceId, sourceNodeId, measureId, conceptId, threshold, leak, params)`、`ChannelInfo(fromNodeId, toNodeId, exitKind, instanceId, weight, bandwidth)`、`InstanceInfo(id, firstNodeId, nodeCount, graph)`、`GraphEntryInfo(measureId, topologyBandwidth)`。

#### `AdapterBuilder` 与 `Adapter`

| 对象 | 操作 | 签名与行为 |
|---|---|---|
| `AdapterBuilder` | `Create` | `(ctx) -> AdapterBuilder` — 创建绑定至 `ctx` 的构建器，全部回调与特化处理器均为空，`strictFlags = NONE`，`unhandledLocusPolicy = REST`。 |
| `AdapterBuilder` | 全局 `IN`/`OUT` 设置器（7 项） | `SetInChannelOpen`、`SetInChannelStep`、`SetInChannelClose`、`SetOutChannelOpen`、`SetOutChannelPulse`、`SetOutChannelStream`、`SetOutChannelClose` — 设置或清除全局回退回调（全局 `IN` 若设任一项须设 `inChannelStep`；构建时全局 4 项 `OUT` 回调须全设或全不设）。 |
| `AdapterBuilder` | 全局钩子设置器（4 项） | `SetMergeLoci`、`SetDiagnostic`、`SetCancelResidual`、`SetClassifyLocus` — 设置或清除可选全局钩子（缺失 `classifyLocus` 时所有 Locus 视为标签 `0`）。 |
| `AdapterBuilder` | `SetStrictFlags` | `(strictFlags) -> Status` — 设置 5 位 `AdapterStrictFlags` 掩码（默认 `NONE`；超出 `ALL` 的未知位返回 `INVALID_ARGUMENT`）。 |
| `AdapterBuilder` | `SetUnhandledLocusPolicy` | `(policy) -> Status` — 设置运行时 `UnhandledLocusPolicy`（`REST` 或 `OUT_NONE`；默认 `REST`；未知枚举值返回 `INVALID_ARGUMENT`）。 |
| `AdapterBuilder` | `SetInHandler` | `(locusTag, measureId, handler?) -> Status` — 注册、替换或移除（缺省）键为 `(locusTag, measureId)` 的特化 `InHandler`（`measureId` 须非零，`handler.step` 必填）。 |
| `AdapterBuilder` | `SetOutHandler` | `(locusTag, measureId, conceptId, handler?) -> Status` — 注册、替换或移除（缺省）特化 `OutHandler`。`conceptId != 0` 要求 4 个回调均非空；`conceptId = 0`（`OUT(NONE)`）禁止 `(locusTag != 0, 0, 0)`，要求 `open`/`close` 缺省且 `pulse`/`stream` 必填。 |
| `AdapterBuilder` | `SetMergeLociForLocus` | `(locusTag, fn?) -> Status` — 为非零 `locusTag` 注册、替换或移除（缺省）按 Locus 的 `mergeLoci` 覆盖（全部待合并条目分类为同一非零标签时优先调用）。 |
| `AdapterBuilder` | `Clear` | `() -> Status` — 清除全部全局回调、特化处理器、`classifyLocus` 与 `mergeLociForLocus` 覆盖，并将 `strictFlags` 重置为 `NONE`、`unhandledLocusPolicy` 重置为 `REST`，同时保留 `Context` 绑定。 |
| `AdapterBuilder` | `Build` | `() -> Adapter` — 校验全局 `IN` 合法（设 `inChannelStep`）或全空且至少注册一项 `SetInHandler`，且全局 `OUT` 4 项全设或全空（部分全局集或无 `IN` 覆盖返回 `VALIDATION_FAILED`），编译无状态不可变 `Adapter`（构建器保持原状）。 |
| `AdapterBuilder` | `Release` | `()` — 销毁独占构建器，不影响已构建的适配器。 |
| `Adapter` | `ValidateGraph` | `(graph) -> (Status, ValidationError)` — 纯只读、线程安全的前置校验，在投影图上执行与 `Execution.Create` 相同的静态覆盖检查（同 `Context`、`entryCount >= 1`、全部 `IN` 入口、`OUT(concept)` 节点以及全部 5 类静态 `OUT(NONE)` 发射源：投影后 `< 1` 路由分流、`threshold > 0` 或 `leak > 0`、含中间跳源测度的有损转换跳、（4a）非 LIF 零延迟环可达节点（量子截断）与（4b）正权重无穷带宽环上的概念节点（含经 LIF 介导环路，重入阻断），以及 `OUT_NONE` 策略旁路）。 |

#### `Execution`

| 操作 | 签名与行为 |
|---|---|
| `Execution.Create` | `(graph, adapter, desc?) -> Execution` — 绑定同 `Context` 的 `graph`（要求 `entryCount >= 1`）与 `adapter`，先执行与 `Adapter.ValidateGraph` 相同的静态覆盖校验（0 入口或覆盖不足返回 `VALIDATION_FAILED`），再创建 `ACTIVE` 运行实例。可选 `desc`：`initialLocus`（默认空）、`sourceTag`（默认 `0`）、`stepMode`（默认 `FIXED`）。拷贝 `initialLocus`；触发 **0 次回调**。 |
| `Execution.Step` | `(dTau, world) -> Status` — 按有限 `dTau >= 0` 推进 `ACTIVE` 实例，将 `world` 传入本次触发的全部回调；执行按实例非重入保护。 |
| `Execution.Cancel` | `(world) -> Status` — 以 `CANCELLED` 关闭所有开放的 `IN` 与 `OUT(concept)` 信道，按四阶段顺序经可选 `cancelResidual` 排空正量持仓余量、清零持仓并转入 `CANCELLED`。 |
| `Execution.GetState` | `() -> ExecutionState` — 返回 `ACTIVE`、`FINISHED` 或 `CANCELLED`（抽象模型中哨兵 `0` 或不存在 ID 返回 `FINISHED`；不得对已释放句柄调用）。 |
| `Execution.Release` | `()` — 销毁 `Execution` 并触发 **0 次回调**（如需关闭或余量通知，须先调用 `Cancel`）。 |

#### 回调作用域令牌（`OpenScope`、`InScope`、`OutScope`、`LocusSink`）

| 令牌 | 操作 | 签名与行为 |
|---|---|---|
| `OpenScope` | `SetBandwidth` | `(bandwidth) -> Status` — 设置边界有效带宽 $B_{\text{eff}}$（最后写入生效；默认 $+\infty$；`0` = 密封持仓；`< 0`/`NaN`/$-\infty$ 钳制为 `0` 并报告 `BANDWIDTH_CLAMPED`）。 |
| `OpenScope` | `SetOutLocus` | `(locus) -> Status` — 立即拷贝初始世界自有 `outLocus`（最后写入生效；与 `inLocus` 隔离）。 |
| `OpenScope` | `Close` | `() -> Status` — 请求立即以 `BY_WORLD` 关闭（在 `outChannelOpen` 上保持原 `flowKind` 将到达测度导向 `REST`）。 |
| `InScope` | `Supply` | `(amount) -> Status` — 提交连续外部供给（最后写入生效；默认 `0`；钳制至 `[0, budget]` 并报告 `SUPPLIED_CLAMPED`）。 |
| `InScope` | `SetOutLocus` | `(locus) -> Status` — 立即拷贝更新后的持久 `outLocus`（最后写入生效；与 `inLocus` 隔离并随发射令牌传播）。 |
| `InScope` | `Close` | `() -> Status` — 排期在当前 `inChannelStep` 结束时以 `BY_WORLD` 关闭（派发可选 `inChannelClose`）。 |
| `OutScope` | `Consume` | `(amount) -> Status` — 提交从 `budget` 消耗的测度（最后写入生效；默认 `0`；钳制至 `[0, budget]` 并报告 `CONSUMED_CLAMPED`）。 |
| `OutScope` | `AddMatch` | `(hitLocus, gain) -> Status` — 追加目标耦合份额并作用于未消耗余量池；`< 0` 或非有限 `gain` 返回 `INVALID_ARGUMENT`；单次回调内总和 `> 1` 按比例归一化并报告 `MATCH_GAIN_CLAMPED`。 |
| `OutScope` | `SetOutLocus` | `(locus) -> Status` — 立即拷贝更新后的持久 `outLocus`（最后写入生效；与 `inLocus` 隔离并随后续回调与出口传播）。 |
| `OutScope` | `Close` | `() -> Status` — 在 `outChannelStream` 中排期以 `BY_WORLD` 关闭并将 $q_{\text{after}}$ 以 `PULSE` 解封；在 `outChannelPulse` 中为返回 `OK` 的空操作（脉冲恒以 `DEPLETED` 关闭）。 |
| `LocusSink` | `Write` | `(locus) -> Status` — 在 `mergeLoci` 内拷贝合并后的 Locus 字节（最后一次成功写入生效）。 |

### 3.3 适配器回调与触发时序

每个回调均接收本次 `Execution.Step(dTau, world)` 或 `Execution.Cancel(world)` 传入的宿主 `world`。借用载荷视图（`inLocus`、`outLocus`、`locus`、`params`、`entries`）与作用域令牌在回调返回时立即失效。任何回调均不暴露图拓扑、节点 ID、实例 ID 或下游出口权重（`FLOW`、`MATCH`、`REST`）。注册特化处理器后，核心在信道开启时经可选 `classifyLocus` 对初始 `inLocus` 分类一次（未配置时为标签 `0`），按第 2.3 节优先级解析并将该处理器固定用于整条信道的 `open -> step -> close` 生命周期；后续连续再注水（可能更新 `inLocus`）或 `SetOutLocus` 更新均不会重新分类或切换已固定的处理器。若开启时无匹配处理器，核心发出 `UNHANDLED_LOCUS` 并按 `UnhandledLocusPolicy` 处理，不调用 `open` 或 `close`。

| 回调 | 必填 | 触发时机 | 载荷字段 | 作用域令牌 | 默认行为（可选时）/ 宿主契约 |
|---|---|---|---|---|---|
| `inChannelOpen` | 可选 | 首次 `Step`（Stage 0）按规范顺序对每条自动 `IN` 入口调用一次。 | `channelId`、`measureId`、`entryIndex`（0 基）、`entryCount`、`topologyBandwidth`、`inLocus`、`sourceTag` | `OpenScope` | 默认：$B_{\text{eff}} = +\infty$，`outLocus = inLocus`，保持开放。 |
| `inChannelStep` | **包内必填** | 每次 `Step`（Stage 1）对每条开放 `IN` 信道调用一次，含 $\Delta\tau = 0$（`budget = 0`）。 | `channelId`、`measureId`、`dTau`、`budget`、`inLocus`、`outLocus`、`sourceTag` | `InScope` | `InHandler` 与全局 `IN` 回退必填。通过 `InScope.Supply` 提交供给（默认 `0`，钳制至 `[0, budget]`），可选更新 `outLocus` 或 `Close`。 |
| `inChannelClose` | 可选 | 开放 `IN` 信道关闭时调用一次（`BY_WORLD` 或 `CANCELLED`；`Release` 跳过）。 | `channelId`、`measureId`、`reason`、`inLocus`、`outLocus`、`sourceTag` | 无（只读） | 默认：空操作。 |
| `outChannelOpen` | **包内必填** | 开启 `OUT(concept)` 信道时调用（Stage 0–2；`OUT(NONE)` 与连续 `StreamKey` 复用时不调用）。 | `channelId`、`flowKind`、`measureId`、`conceptId`、`params`、`topologyBandwidth`、`inLocus`、`sourceTag` | `OpenScope` | `OUT(concept)` `OutHandler` 与全局 `OUT` 回退必填（`OUT(NONE)` 禁止提供）。配置 $B_{\text{eff}}$（默认 $+\infty$；`0` = 密封持仓）、`outLocus` 或立即 `Close`（保持原 `flowKind` 导向 `REST`）。 |
| `outChannelPulse` | **包内必填** | 瞬时 `OUT(concept)`（`PULSE` 且 $B_{\text{eff}} = +\infty$）或离散只读 `OUT(NONE)` 溢出（`conceptId = 0`）。 | `channelId`、`measureId`、`conceptId`、`params`、`budget`、`inLocus`、`outLocus`、`sourceTag` | `OutScope`（`OUT(NONE)` 为 `none`） | `OutHandler` 与全局 `OUT` 回退必填。`OUT(concept)` 上：`Consume` / `AddMatch` / `SetOutLocus`（`Close` 为空操作；恒以 `DEPLETED` 关闭）。`OUT(NONE)` 上：只读、不可拒收。 |
| `outChannelStream` | **包内必填** | 按时间步进的 `OUT(concept)`（`CONTINUOUS` 或有限 $B_{\text{eff}}$ 的 `PULSE`）或合并连续 `OUT(NONE)` 刷新（`conceptId = 0`，Stage 2 末每活跃流来源每步一次）。 | `channelId`、`measureId`、`conceptId`、`params`、`dTau`、`budget`、`inLocus`、`outLocus`、`sourceTag` | `OutScope`（`OUT(NONE)` 为 `none`） | `OutHandler` 与全局 `OUT` 回退必填。`OUT(concept)` 上：`Consume` / `AddMatch` / `SetOutLocus` / `Close`（以 `PULSE` 解封 $q_{\text{after}}$ 并以 `BY_WORLD` 关闭）。`OUT(NONE)` 上：只读、不可拒收。 |
| `outChannelClose` | **包内必填** | 在 `DEPLETED`、`BY_WORLD` 或 `CANCELLED` 下与 `outChannelOpen` 1:1 配对（`Release` 跳过；`OUT(NONE)` 不调用）。 | `channelId`、`measureId`、`conceptId`、`reason`、`params`、`inLocus`、`outLocus`、`sourceTag` | 无（只读） | `OUT(concept)` `OutHandler` 与全局 `OUT` 回退必填（`OUT(NONE)` 禁止提供）。清理信道绑定或可逆的宿主效果。 |
| `classifyLocus` | 可选 | 信道开启、`OUT(NONE)` 分发与 `mergeLoci` 统一标签判断时调用（携带实时 `world`，受非重入保护）。 | `locus` | 无（只读） | 返回 `LocusTag`（`0` = 通配/未分类）。缺失时所有 Locus 映射为 `0`。 |
| `mergeLoci` | 可选 | $\ge 2$ 条正权重分支汇聚至共享池（LIF、正排放时的有限带宽管道，或连续 `OUT` 的 `inLocus`）时调用。 | `entries`：`(locus, weight)` 序列（`weight >= 0`；极小相对权重可能缩放为 `0`） | `LocusSink` | 若全部条目分类为同一非零标签 `L` 则优先检查 `SetMergeLociForLocus(L)`（若该覆盖返回 `false` 或未写入 `LocusSink`，直接回退至首现最大权重而不调用全局 `mergeLoci`）；否则调用全局 `mergeLoci` 及确定性首现最大权重回退。 |
| `diagnostic` | 可选 | 发生任一边界钳制（`BANDWIDTH_CLAMPED`、`SUPPLIED_CLAMPED`、`CONSUMED_CLAMPED`、`MATCH_GAIN_CLAMPED`）、`ACTIVATION_LIMIT_HIT` 或 `UNHANDLED_LOCUS` 时调用。 | `code`、`channelId`（`ACTIVATION_LIMIT_HIT` 与 `OUT(NONE)` `UNHANDLED_LOCUS` 为 `0`）、`reported`（`UNHANDLED_LOCUS` 时为 `locusTag`）、`clamped`（`UNHANDLED_LOCUS` 时为 `0`）、`sourceTag` | 无（只读） | 默认：忽略。 |
| `cancelResidual` | 可选 | `Execution.Cancel` 关闭全部开放信道后，按四阶段顺序（`outChannels`、`nodeAcc`、`intBufs`、`pendingTokens`）对每个正持仓余量槽位调用一次。 | `measureId`、`amount`、`locus`、`sourceTag` | 无（只读） | 默认：仅抑制余量通知（开放信道关闭回调仍执行）。 |

#### 回调触发时序

```text
Execution.Create(graph, adapter, desc?)
  └── 0 回调（执行 Adapter.ValidateGraph 静态覆盖校验）

Execution.Step(dTau, world)
  ├── Stage 0: 首步开启自动 IN -> 可选 classifyLocus -> inChannelOpen [可选, OpenScope]
  │              （若无匹配处理器 -> diagnostic(UNHANDLED_LOCUS) 并以零供给关闭）
  │              （可选 diagnostic(BANDWIDTH_CLAMPED)；若关闭 -> inChannelClose(BY_WORLD)）
  │            解算残留工作与已达阈值 LIF 的初始级联 (*)
  ├── Stage 1: 每条开放 IN -> 已固定的 inChannelStep [InScope]
  │              （可选 diagnostic(SUPPLIED_CLAMPED)；若关闭 -> inChannelClose(BY_WORLD)）
  │            FIXED 模式 LIF 衰减（dTau > 0）+ 零延迟输入级联 (*)
  ├── Stage 2: 凝聚 DAG 因果波（每次派发后解算级联 (*)）：
  │              • 有限带宽管道（dTau > 0；>= 2 条正权重时调用 mergeLoci）
  │              • OUT(concept) 信道：已固定的 outChannelPulse 或 outChannelStream
  │                -> diagnostic（发生钳制时）-> 离散 OUT(NONE) outChannelPulse
  │                -> 已固定的 outChannelClose（脉冲为 DEPLETED；流关闭为 BY_WORLD）
  │            EXACT_SUBSTEP 尾部 LIF 衰减（dTau > 0）+ 剩余级联 (*)
  │            连续 OUT(NONE) 合并刷新 -> 已解析的 outChannelStream（OutScope = none）
  │              （若无匹配处理器 -> diagnostic(UNHANDLED_LOCUS) 并直接记入 dissipated 账目）
  │            触及激活上限且仍有剩余任务 -> diagnostic(ACTIVATION_LIMIT_HIT)
  └── Stage 3: 关闭已排空 OUT(concept) -> 已固定的 outChannelClose(DEPLETED；连续信道仅在 dTau > 0 时关闭）
               空 OUT(NONE) 汇内部静默退场（无回调）
               无保活工作 -> 刷出死态无漏 LIF（outChannelPulse，OUT(NONE)）-> FINISHED

(*) 令牌到达 / LIF 发放级联回调：mergeLoci（>= 2 条正权重；统一非零标签时优先检查 mergeLociForLocus）、
    可选 classifyLocus -> outChannelOpen（新开启 OUT(concept)；若无匹配处理器则触发
    diagnostic(UNHANDLED_LOCUS) 并按 UnhandledLocusPolicy 路由，跳过 open/close）
    -> 可选 diagnostic(BANDWIDTH_CLAMPED) -> 若立即拒绝开启则 outChannelClose(BY_WORLD)，
    以及离散 OUT(NONE) 的 outChannelPulse 溢出。

Execution.Cancel(world)
  ├── 关闭所有开放 IN -> 已固定的 inChannelClose(CANCELLED) [可选]
  ├── 关闭所有开放 OUT(concept) -> 已固定的 outChannelClose(CANCELLED)（OUT(NONE) 静默退场）
  └── 四阶段余量排空（outChannels -> nodeAcc -> intBufs -> pendingTokens）
        -> cancelResidual [可选]（不触发步进、级联、mergeLoci 或 diagnostic）-> CANCELLED

Execution.Release()
  └── 0 回调（如需关闭或余量通知，须先调用 Cancel）
```

---

## 4. 构建、嵌套组合与 JSON 互换

OGMR 提供三类可组合的构建流程，编译产出经校验的不可变资产：

- **词典构建**：测度与概念使用独立 UTF-8 命名空间，经全局无套利校验编译最优转换路由，并支持原子且菱形幂等的 `Import`。
- **统一 `GraphBuilder` 与 `Graph`**：支持直接添加节点与信道，或通过 `AddInstance` + `GetInstanceNode` 任意深度嵌套子图。非空 0 入口图可作为可复用片段构建（`Execution.Create` 要求 `entryCount >= 1`），冷路径溯源查询与运行期回调隔离。
- **JSON 互换**：`ogmr-lexicon/1.0.0` 与递归 `ogmr-graph/1.0.0` 支持原子 `LoadJson` 替换与规范 `DumpJson` 导出（细则见第 4.2 节）。

### 4.1 示例：嵌套图 JSON（`ogmr-graph/1.0.0`）

假设目标 `Lexicon` 已定义测度 `mana` 与 `fire`、转换边 `mana -> fire` 以及唯一绑定于 `fire` 的零参数概念 `heat_wave`，下面的载荷组合了直接本地入口节点（`in_mana`）、内联 0 入口可复用子图（`sub.heat_sink`）、命名子图实例（`fire_branch`）、`channels` 中对称的本地/实例端点以及可选 `lexicon` 元数据：

```json
{
  "format": "ogmr-graph/1.0.0",
  "lexicon": "demo.frostfire",
  "subgraphs": {
    "sub.heat_sink": {
      "nodes": [
        { "name": "heat", "concept": "heat_wave" }
      ]
    }
  },
  "nodes": [
    { "name": "in_mana", "measure": "mana" }
  ],
  "instances": [
    { "graph": "sub.heat_sink", "name": "fire_branch" }
  ],
  "channels": [
    {
      "from": "in_mana",
      "to": { "instance": "fire_branch", "node": "heat" },
      "weight": 1.0,
      "bandwidth": 10.0
    }
  ]
}
```

`GraphBuilder.LoadJson` 原子校验并暂存该层级结构，同时保留供冷路径查询的实例溯源。`Graph.DumpJson` 导出规范扁平图（保留展平拓扑、作者权重、节点定义、`entryCount` 与可执行行为，省略 `subgraphs`、`instances` 与可选元数据）。

### 4.2 构建、组合与互换契约

#### 词典导入与构建健全性

`LexiconBuilder` 通过 `Import` 合并同一 `Context` 下的独立词典，并经 `Build` 编译为不可变 `Lexicon`：

1. 导入来自其他 `Context` 的 `Lexicon` 返回 `INVALID_ARGUMENT`。
2. 若同一命名空间中存在两个不同上下文 ID 共用同一 UTF-8 名称，`Import` 原子失败并返回 `ALREADY_EXISTS`，不修改暂存内容或 ID 分配器状态。
3. 重复导入同一 `Lexicon`（包括菱形依赖）幂等。
4. `Build` 将稀疏上下文测度 ID 按升序排序映射为紧凑内部索引以保持确定性决胜，保留各概念的 `allowedMeasures` 白名单与参数区间（含可选非空名称），校验转换边，并验证全局无套利条件（Tier 0 第 1 节）。
5. 对固定的上下文全局 ID，置换暂存的测度、概念与转换边记录产出相同的编译符号索引与规范路由表。

**核心性质**

- **构建器状态码优先级与校验**：`LexiconBuilder` 与 `GraphBuilder` 共享一致的错误优先级，并将静态检查委托给 Tier 0–1 校验器：

  1. 哨兵 `0` ID、重复白名单项、重复的非空参数名（允许匿名位置参数）以及越界构建器标量（完整标量值域见第 5.2 节）优先返回 `INVALID_ARGUMENT`，早于未知非零领域 ID 查找返回的 `NOT_FOUND`。自省查询中 0 基位置索引越界返回 `INVALID_ARGUMENT`。
  2. 概念测度解析遵循 `allowedMeasures`：空表要求显式传入测度；单元素 `[m]` 允许省略测度（继承 `m`）或显式传入 `m`；两个及以上元素要求显式传入表中成员。
  3. 节点阈值与漏率遵循 Tier 1 规则（$\Theta = 0$ 接受任意 $\gamma \ge 0$），信道出口遵循 Tier 1 规则；作者层内部信道带宽以 `INVALID_ARGUMENT` 拒绝 `< 0` 并将 `0` 降阶为 $+\infty$（区别于边界 `OpenScope.SetBandwidth`：`0` 密封信道保持持仓，`< 0` 钳制为 `0` 并报告 `BANDWIDTH_CLAMPED`）。
  4. `GraphBuilder.AddInstance` 以 `INVALID_ARGUMENT` 拒绝跨 `Context` 子图；`GraphBuilder.GetInstanceNode` 先以 `INVALID_ARGUMENT` 拒绝哨兵 `0` ID，再对未知非零实例或子节点 ID 返回 `NOT_FOUND`。
- **构建器 `Clear` 语义**：在任一作者层构建器上调用 `Clear` 幂等地清空暂存条目，同时保持其 `Context` 与 `Lexicon` 绑定不变：

  1. `LexiconBuilder.Clear` 清空暂存测度、概念与转换边，但不重置或回收上下文全局测度/概念 ID。
  2. `GraphBuilder.Clear` 清空暂存节点、信道与子图实例，保留所属 `Context` 与目标 `Lexicon`，并让局部 1 基节点 ID 与实例 ID 重新从 `1` 编号。
- **构建器结构化校验错误契约**：`LexiconBuilder` 与 `GraphBuilder` 各自持有一个独立于暂存作者内容的结构化 `ValidationError` 诊断槽，可通过 `GetLastError` 查询：

  1. 新建构建器的错误槽为空（错误码 `NONE`，全部 ID 与 `value` 为 `0`）。被接受的可变操作（含 `Clear`、`Build` 与 `LoadJson`）在入口处重置 `lastError`；校验失败时记录结构化 `ValidationError`，同时保留先前暂存内容（以及 `LexiconBuilder` 上的 ID 分配器状态）。
  2. 只读查询（`GetLastError`、`GetInstanceNode`）保留 `lastError` 与暂存内容：`GetLastError` 在缺少必填参数时返回 `INVALID_ARGUMENT`，否则返回 `lastError` 副本。（原生输出槽初始化与自定义分配器重入属于 Tier 3。）
  3. `LexiconBuilder.Build` 返回 `VALIDATION_FAILED` 时填充 `lastError`——当套利环的有理增益超过 $1$ 时报告 `ARBITRAGE_CYCLE`（附带涉事测度 ID）。由于 binary64 诊断字段 `value` 在次 ULP 增益下可能舍入为 `1.0`，请以错误码而非 `value > 1.0` 判定。
  4. `GraphBuilder.Build` 返回 `VALIDATION_FAILED` 时填充 `EMPTY_GRAPH`（0 节点空图）、`EXIT_WEIGHT_OVERFLOW`（`nodeId`、`instanceId`）、`ZERO_LATENCY_CYCLE`（`nodeId`、`instanceId` 与环增益 `value >= 1`）或 `UNREACHABLE_CONVERSION`（`nodeId`、`instanceId`、`measureId`、`toMeasureId`）。
  5. `AddNode`、`AddInstance` 与 `AddChannel` 按涉事符号或节点溯源填充 `UNRESOLVED_MEASURE`、`UNALLOWED_MEASURE`、`UNRESOLVED_CONCEPT`、`INVALID_PARAM_COUNT` 与 `INVALID_EXIT_KIND`。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_lexicon_builder](verification.zh-CN.md#proof-iface_lexicon_builder)

#### 统一图构建、嵌套组合与置换不变性

统一 `GraphBuilder` 构建与无环子图实例 DAG 组合将作者 `Graph` 资产（拓扑、子图实例 DAG 与溯源）与可执行 Core IR 分离，同时使组合结构对运行期回调不可见：

1. **统一构建规则**：`GraphBuilder.Build` 拒绝 0 节点空图（`EMPTY_GRAPH`），将非空 0 入口图构建为不含可执行 Core IR 的可复用子图，并在 `entryCount >= 1` 时编译可执行 Core IR。
2. **自动入口传播**：本地节点成为自动 `IN` 入口当且仅当无概念且无入边；实例化子节点成为自动 `IN` 入口当且仅当其在子图中原为入口且未收到来自父图的入边。
3. **展平透明性**：若组合 `Graph` 展平后的流拓扑与直接手写图一致，两者编译为相同的 Core IR（不向回调暴露溯源），并在任意世界、适配器、配置与调度下产出相同的运行轨迹。
4. **实例顺序不变性**：交换两个相邻子图实例并同步更新信道端点得到同构流图；当各自动 `IN` 入口的拓扑签名互异时，其规范开启顺序不变。

**核心性质**

- **统一图构建器健全性**：`GraphBuilder.Build` 将 0 入口可复用子图与可执行图统一编译为同一种不可变 `Graph` 资产：

  1. 0 节点空图失败，返回 `VALIDATION_FAILED`（`EMPTY_GRAPH`）。
  2. 任意成功 `Build` 产出非空 `Graph`，保留原始作者拓扑、无环子图实例 DAG 与溯源，并在编译期间经向下投影吸收 $(1, 1 + n \cdot 2^{-52}]$ 范围内的 binary64 出边权重超额。
  3. 当且仅当 `entryCount >= 1` 时编译可执行 Core IR：0 入口资产省略 Core IR（可经 `AddInstance` 复用，传入 `Execution.Create` 返回 `VALIDATION_FAILED`），而 `entryCount >= 1` 产出合法良类型的可执行 Core IR。
- **作者层 1-ULP 向下权重投影**：如 `0.1 + 0.9`（有理和 $1 + 2^{-55}$）等 binary64 权重可能因表示舍入略高于 `1`。编译 Core IR 时，`GraphBuilder.Build` 执行确定性向下权重投影，同时保持作者权重不变：

  1. 对同一 `(node, exit)` 出边组内 $n$ 条有理和为 $S = \sum w_i$ 的正权重：
     - 若 $S \le 1$，权重原样通过。
     - 若 $1 < S \le 1 + n \cdot 2^{-52}$，编译期将该组向下投影为满足 $0 < w'_i \le w_i$ 且 $\sum w'_i \le 1$ 的 $w'_i$：对 binary64 输入，反复将最大正权重向下递减 1 个 binary64 ULP（平局按最小边索引决胜）直至 $\sum w'_i \le 1$；对非 binary64 有理数回退至有理比例缩放 $w_i / S$。作者 `Graph` 与 `DumpJson` 原样保留原始权重。
     - 若 $S > 1 + n \cdot 2^{-52}$，编译失败并报 `EXIT_WEIGHT_OVERFLOW`。
  2. 投影保留全部端点、出口类别、带宽与正权符号，保证 Core IR 内的次马尔可夫守恒（$\sum w'_i \le 1$）。
- **节点、信道与实例双向溯源健全性**：冷路径自省在父 `Graph`（或 `GraphBuilder`）与其直接子图实例之间维护双向溯源映射：

  1. **前向查找**：`GraphBuilder.GetInstanceNode(instanceId, childNodeId)` 成功返回父 `nodeId`，当且仅当 `Graph.GetInstanceInfo(instanceId)` 报告连续切片 `[firstNodeId, firstNodeId + nodeCount)`、满足 `1 <= childNodeId <= nodeCount` 且 `nodeId = firstNodeId + (childNodeId - 1)`，此时 `Graph.GetNodeInfo(nodeId)` 报告 `(instanceId, sourceNodeId = childNodeId)`。
  2. **反向查找**：对每个 1 基 `nodeId`，`Graph.GetNodeInfo(nodeId)` 报告其为直接本地节点（`instanceId == 0`、`sourceNodeId == 0`，不落于任何实例切片内）或实例化子节点（`instanceId != 0`，与 `GetInstanceInfo` 和 `GetInstanceNode` 一致）。
  3. **信道溯源**：`Graph.GetChannelAt` 返回的每条信道携带 `instanceId == 0`（父图直接信道）或与两端点 `Graph.GetNodeInfo` 一致的直接子图 `instanceId`。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_composition](verification.zh-CN.md#proof-iface_composition)

#### 扩展降阶健全性

建立在 OGMR 之上的任意高层构建器、领域 DSL 或自定义加载器在降阶至核心流图校验器时满足三条健全性规则：

1. 编译成功当且仅当扩展降阶得到通过全部静态校验的流图；
2. 每次成功编译自动继承 Core IR 全部类型与合法性保证，以及任意调度下的测度守恒、唯一 `ChannelId` 分配与全局无套利估值界；
3. 降阶为同一流图的两种扩展编译出相同的 Core IR，并在任意执行调度下产出相同的运行轨迹。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_extension](verification.zh-CN.md#proof-iface_extension)

#### 类型化 JSON 互换编解码与无损往返

OGMR 定义两种规范 JSON 互换格式——词典格式 `ogmr-lexicon/1.0.0` 与递归图格式 `ogmr-graph/1.0.0`——提供确定性降阶、原子构建器加载与规范导出：

1. **解析、元数据与参数命名**：词法解析与 JSON Schema 检查先于语义降阶执行并报告结构化诊断。词典在核心中不保存名称：`id` 与 `lexicon` 元数据在输入时可选、导出时省略。匿名位置概念参数省略 `"name"`，显式提供的 `"name"` 须非空且在概念内唯一。
2. **递归图加载**：`ogmr-graph/1.0.0` 解析外部预编译 `Graph` 资产（允许多个别名引用同一句柄）、词法作用域内联 `subgraphs`（深度上限 64 的无环 DAG；省略 `format`/`lexicon`/`id` 时继承外层上下文）、本地 `nodes`（1 基 `1..L`）、命名或匿名 `instances`（1 基 `1..K`，展平后父节点 ID 从 `L+1..` 起编）以及连接任意本地或实例端点的对称 `channels`。省略 `measure` 时继承概念唯一绑定测度；参数支持位置数组或命名对象；省略、`null` 或 `0` 内部带宽降阶为 $+\infty$，负带宽拒绝。0 节点空图与循环子图引用校验失败（收缩或经缓冲的流反馈环合法）；0 入口图正常加载而不编译可执行 Core IR。
3. **原子替换**：被接受的 `LoadJson` 在入口处重置 `lastError`，仅在全部校验通过后提交；任何失败均回滚暂存内容（以及 `LexiconBuilder` 上的 ID 分配器状态），并将语义校验错误记录到 `lastError`。
4. **规范导出**：`DumpJson` 输出测度、转换边、概念白名单、参数区间（对匿名参数省略 `"name"`）、1 基节点顺序与扁平本地端点信道。已编译词典无损往返；合法图（含 $(1, 1 + n \cdot 2^{-52}]$ 权重超额与 0 入口片段）在展平拓扑、作者权重、节点定义与可执行行为上无损往返（省略可选元数据与实例 DAG 溯源）。

**核心性质**

- **词典 JSON 往返一致性**：将任意已编译 `Lexicon` 经 `DumpJson` 导出并由 `LoadJson` 重新加载始终无损往返，保留全部测度与概念名称、`allowedMeasures` 白名单、参数区间（含可选非空名称）、转换边与最优转换路由。
- **图 JSON 往返一致性**：将任意合法 `Graph` 经 `DumpJson` 导出并由 `LoadJson` 重新加载，完整保留顶点数、1 基节点顺序、节点定义、原始作者权重（含 $(1, 1 + n \cdot 2^{-52}]$ 内的 binary64 超额）、`entryCount` 以及（`entryCount >= 1` 时的）编译后 Core IR，覆盖 0 入口可复用片段与组合图。导出时将 `subgraphs`、`instances`、可选元数据与子图实例 DAG 溯源展平为规范扁平形式。
- **图 JSON 降阶健全性**：每当降阶 `ogmr-graph/1.0.0` 载荷成功时：

  1. 传入的每个外部 `Graph` 均属于同一 `Context`，且与其源 `Lexicon` 符号一致。
  2. 每个子图实例（内联子图或跨词典外部 `Graph`）均嵌入父图的上下文全局测度与概念 ID，并在每个节点保持符号身份不变。
  3. 产出的 `Graph` 非空、保留无环子图实例 DAG 与双向溯源、通过作者层校验，且当且仅当 `entryCount >= 1` 时编译合法良类型的 Core IR。
- **构建器 `LoadJson` 原子替换**：`LoadJson` 原子替换构建器暂存内容并在失败时完全回滚：

  1. **提交或回滚暂存**：候选内容仅在词法、Schema 与语义校验全部通过后提交；任何失败均保持先前暂存状态不变（语义校验失败按构建器错误契约更新 `lastError`）。
  2. **`LexiconBuilder.LoadJson`**：对预编译 `imports` 强制同 `Context` 归属，按上下文全局 ID 合并导入符号（菱形重导入幂等，拒绝不同 ID 同名冲突），允许匿名位置参数同时要求显式 `"name"` 非空，仅为新声明的 JSON 符号分配单调新 ID，出错时同时回滚暂存词典状态与 ID 分配器计数。
  3. **`GraphBuilder.LoadJson`**：保留构建器的 `Context` 与目标 `Lexicon`，校验全部外部 `Graph` 资产同属该 `Context`，成功时暂存可构建图，出错时保持先前暂存内容不变。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_json_codec](verification.zh-CN.md#proof-iface_json_codec)

---

## 5. 状态码、标量值域与回调权限

### 5.1 状态码

| 状态码 | 语义 |
|---|---|
| `OK` | 操作成功。 |
| `INVALID_ARGUMENT` | 缺少必填输入、缺失作用域回调令牌（含只读 `OUT(NONE)`）、空名称、采用拒绝策略的标量参数越界或非有限（见第 5.2 节）、0 基位置索引越界（未知非零领域 ID 返回 `NOT_FOUND`）、跨上下文资产或活跃外部回调令牌，或哨兵 `0` ID。 |
| `INVALID_STATE` | 回调令牌已过期（无论原属哪个上下文）、终态 `Execution`（`FINISHED`/`CANCELLED`），或当前回调角色不允许的操作。 |
| `VALIDATION_FAILED` | 词典套利环、0 节点空图、次马尔可夫出边权重和超过 $1 + n \cdot 2^{-52}$、测度转换不可达、非收缩零延迟环、`Adapter.ValidateGraph` 或 `Execution.Create` 中的 0 入口图或静态覆盖不足、`AdapterBuilder.Build` 中部分配置的全局回调集或缺失 `IN` 处理器，或非法 JSON 载荷 / 循环子图引用。 |
| `ALREADY_EXISTS` | 同一词典命名空间内名称重复，或原子 `Import` 中不同 ID 发生同名冲突。 |
| `REENTRANT_CALL` | 对当前正处于 `Adapter` 回调中的 `Execution` 发起控制调用（`Step` 或 `Cancel`，直接或经嵌套回调）。自定义分配器回调重入可变构建器属于 Tier 3。 |
| `NOT_FOUND` | 只读查找查询中的未知非零领域 ID（测度、概念、节点或实例）或缺失符号名（位置索引越界返回 `INVALID_ARGUMENT`）。 |
| `OUT_OF_MEMORY` | 底层内存分配器无法满足分配请求。 |

### 5.2 标量输入值域（拒绝与钳制对照）

作者层参数、步长与命中增益对越界或非有限值直接返回 `INVALID_ARGUMENT` 拒绝，而运行时开启带宽、供给与消耗回调对越界输入执行钳制并触发诊断事件：

| 操作与参数 | 合法值域 | 特殊取值 | 越界行为 |
|---|---|---|---|
| `Context.Create`（`quantumEpsilon`） | 有限 $\ge 0$ | `0` 选用默认值 `1e-9` | $< 0$、`NaN` 或 $\pm\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |
| `Context.Create`（`maxActivationsPerStep`） | 非负整数 | `0` 选用默认值 `65536` | $< 0$ 或非整数时**拒绝**（`INVALID_ARGUMENT`；无符号整数类型下恒合法） |
| `LexiconBuilder.AddConversion`（`rate`） | 有限 $> 0$ | — | $\le 0$、`NaN` 或 $\pm\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |
| `LexiconBuilder.AddConversion`（`loss`） | 有限 $[0, 1)$ | `0` = 无损 | $< 0$、$\ge 1$、`NaN` 或 $\pm\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |
| `LexiconBuilder.AddConcept`（`ParamDesc.range`） | `min <= max`，无 `NaN` | `min` 允许 $-\infty$（不可 $+\infty$）；`max` 允许 $+\infty$（不可 $-\infty$） | `NaN`、`min > max`、`min` $= +\infty$ 或 `max` $= -\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |
| `GraphBuilder.AddNode`（`threshold`、`leak`） | 有限 $\ge 0$ | `threshold = 0` 允许任意有限 `leak >= 0`（降阶时忽略） | $< 0$、`NaN` 或 $\pm\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |
| `GraphBuilder.AddNode`（`params[i]`） | 任意有限 binary64 | 超出 `[min, max]` 的有限值会被接受并在编译期钳制 | `NaN` 或 $\pm\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |
| `GraphBuilder.AddChannel`（`weight`） | 有限 $[0, 1]$ | 出边组和落在 $(1, 1 + n \cdot 2^{-52}]$ 时于 `Build` 阶段在 Core IR 向下投影 | $< 0$、$> 1$、`NaN` 或 $\pm\infty$ 时**拒绝**（`INVALID_ARGUMENT`；组和 $> 1 + n \cdot 2^{-52}$ 时 `Build` 返回 `VALIDATION_FAILED`） |
| `GraphBuilder.AddChannel`（`bandwidth`）*（作者层内部）* | $[0, +\infty]$（无 `NaN`） | **`0` 与 $+\infty$ 均降阶为无界 $+\infty$**（对照下方 `OpenScope.SetBandwidth`） | $< 0$、`NaN` 或 $-\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |
| `Execution.Step`（`dTau`） | 有限 $\ge 0$ | `0` = 零时长步进（零有限带宽容量；瞬时工作与关闭仍可执行） | $< 0$、`NaN` 或 $\pm\infty$ 时**拒绝**（`INVALID_ARGUMENT`，在 `REENTRANT_CALL` 之后检查） |
| `OpenScope.SetBandwidth`（`bandwidth`）*（运行时边界）* | $[0, +\infty]$ | 默认 $+\infty$；**`0` 将信道密封保持持仓**（对照上方作者层内部 `bandwidth`） | $< 0$、`NaN` 或 $-\infty$ **钳制**为 `0`（`OK` + `BANDWIDTH_CLAMPED`） |
| `InScope.Supply` / `OutScope.Consume`（`amount`） | 有限 $[0, \text{budget}]$ | 默认 `0` | $< 0$ 或非有限**钳制**为 `0`，有限 $> \text{budget}$ **钳制**为 `budget`（`OK` + `SUPPLIED_CLAMPED` / `CONSUMED_CLAMPED`） |
| `OutScope.AddMatch`（`gain`） | 有限 $\ge 0$ | 单次回调内总和 $> 1$ 时按比例归一化该次回调的全部增益（`MATCH_GAIN_CLAMPED`） | $< 0$、`NaN` 或 $\pm\infty$ 时**拒绝**（`INVALID_ARGUMENT`） |

### 5.3 回调作用域权限矩阵

| 操作 | `IN` | `OUT(concept)` | `OUT(NONE)` | 作用域外 |
|---|---|---|---|---|
| `OpenScope.SetBandwidth` | 允许（`inChannelOpen`，默认 $+\infty$，$0$ = 持仓） | 允许（`outChannelOpen`，默认 $+\infty$，$0$ = 持仓） | 不调用（无 `outChannelOpen`） | `INVALID_STATE` |
| `OpenScope.SetOutLocus` | 允许（`inChannelOpen`） | 允许（`outChannelOpen`） | 不调用（无 `outChannelOpen`） | `INVALID_STATE` |
| `OpenScope.Close` | 允许（`inChannelOpen`，以 `BY_WORLD` 关闭） | 允许（`outChannelOpen`，导向 `REST` 并以 `BY_WORLD` 关闭） | 不调用（无 `outChannelOpen`） | `INVALID_STATE` |
| `InScope.Supply` | 允许（`inChannelStep`，钳制至 `[0, budget]`） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `INVALID_STATE` |
| `InScope.SetOutLocus` | 允许（`inChannelStep`） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `INVALID_STATE` |
| `InScope.Close` | 允许（`inChannelStep`，以 `BY_WORLD` 关闭） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `INVALID_STATE` |
| `OutScope.Consume` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（钳制至 `[0, budget]`） | 不签发令牌（缺失令牌返回 `INVALID_ARGUMENT`；过期令牌返回 `INVALID_STATE`） | `INVALID_STATE` |
| `OutScope.AddMatch` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（有限增益 $\ge 0$） | 不签发令牌（缺失令牌返回 `INVALID_ARGUMENT`；过期令牌返回 `INVALID_STATE`） | `INVALID_STATE` |
| `OutScope.SetOutLocus` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许 | 不签发令牌（缺失令牌返回 `INVALID_ARGUMENT`；过期令牌返回 `INVALID_STATE`） | `INVALID_STATE` |
| `OutScope.Close` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（`outChannelStream`：解封 $q_{\text{after}}$ 并以 `BY_WORLD` 关闭；`outChannelPulse`：返回 `OK` 的空操作） | 不签发令牌（缺失令牌返回 `INVALID_ARGUMENT`；过期令牌返回 `INVALID_STATE`） | `INVALID_STATE` |
| `LocusSink.Write` | 允许（仅 `mergeLoci`） | 允许（仅 `mergeLoci`） | 允许（仅 `mergeLoci`） | `INVALID_STATE` |

### 5.4 输入钳制与诊断

输入钳制规则与诊断触发条件见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断)（第 4 节），`UnhandledLocusPolicy` 下的 `UNHANDLED_LOCUS` 分发见第 2.3 节。在抽象接口边界上，`OutScope.AddMatch` 在追加前即以 `INVALID_ARGUMENT` 拒绝负增益或非有限增益（见第 5.2 节），因此 `MATCH_GAIN_CLAMPED` 仅在单次回调内正增益之和 $> 1$ 时触发。

### 5.5 非重入与令牌隔离

#### 按执行实例非重入保护

按 `Execution` 实例的非重入保护由 `Context` 的活跃回调栈维护：

1. 在任意嵌套深度（含 `A → B → A` 等间接回路）下，对已处于活跃回调栈中的 `Execution` 调用 `Step`（无论步长 $\Delta\tau$ 为何，先于负步长校验）或 `Cancel` 均返回 `REENTRANT_CALL` 且不修改状态；对其调用 `Release` 为空操作。
2. 不在活跃回调栈中的其他执行实例不受阻塞，可自由步进或取消。
3. 退出回调帧时恢复先前的活跃回调栈与活跃作用域集合，同时单调递增作用域 ID。

**核心性质**

- **嵌套重入保护与作用域令牌过期**：六个签发令牌的回调（`inChannelOpen`、`outChannelOpen`、`inChannelStep`、`outChannelPulse`、`outChannelStream`、`mergeLoci`）的受保护派发执行三条帧生命周期规则：

  1. 每帧签发的作用域令牌在回调退出时立即失效；只读 `OUT(NONE)` 交付不签发写令牌，且 `outChannelPulse` 中的 `OutScope.Close` 不改变关闭状态。
  2. 任何在回调帧结束后继续使用的已保存令牌，在全部十一项同上下文作用域操作上均返回 `INVALID_STATE`——无论在返回后立即调用还是在后续任意回调帧内调用。
  3. 实现须在每次回调进出时压栈与出栈活跃回调栈，使嵌套重入保护在任意回调深度下均成立。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_reentrancy](verification.zh-CN.md#proof-iface_reentrancy)

#### 作用域回调令牌权限

四类作用域回调令牌（`OpenScope`、`InScope`、`OutScope` 与 `LocusSink`）在全部 11 个 `Adapter` 回调（见第 3.3 节）中执行第 5.3 节的 11 项操作权限矩阵：

1. **按角色签发与拒绝**：每个活跃回调仅签发其指定令牌，并对超出允许子集的操作返回 `INVALID_STATE`。只读 `OUT(NONE)` 交付（不调用 `outChannelOpen`）与只读回调（`inChannelClose`、`outChannelClose`、`classifyLocus`、`diagnostic`、`cancelResidual`）不签发写令牌；携缺失令牌调用任意作用域操作返回 `INVALID_ARGUMENT`，携过期令牌调用返回 `INVALID_STATE`。
2. **命中增益值域守卫**：`OutScope.AddMatch` 接受有限 `gain >= 0`，并以 `INVALID_ARGUMENT` 拒绝负增益或非有限增益。
3. **脉冲关闭语义**：在 `OUT(concept)` 的 `outChannelPulse` 中，`OutScope.Close` 为返回 `OK` 的空操作（脉冲恒以 `DEPLETED` 关闭）；而在 `outChannelStream` 中，其请求以 `BY_WORLD` 关闭并解封持仓测度。

**核心性质**

- **跨上下文回调令牌隔离**：跨不同 `Context` 实例传入来自另一 `Context` 的活跃回调令牌时，全部十一项作用域操作（`OpenScope`、`InScope`、`OutScope` 与 `LocusSink`）均返回 `INVALID_ARGUMENT`——即使目标 `Context` 恰有相同数字作用域 ID 的活跃回调帧。过期令牌无论原属哪个 `Context`，一律返回 `INVALID_STATE`。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_scoped_tokens](verification.zh-CN.md#proof-iface_scoped_tokens)

---

## 6. 抽象接口投影要求

1. **忠实的核心语义与回调表面**：保留零回调 `Execution.Create`/`Release`、`Step`/`Cancel` 按次传入宿主世界状态，以及支持可选全局回退与按 `(LocusTag, MeasureId, ConceptId)` 特化的处理器、可选 `classifyLocus`、`AdapterStrictFlags`、`UnhandledLocusPolicy` 与 `Adapter.ValidateGraph` 的无状态不可变 `Adapter` 句柄。维护单调值类型 `ChannelId` 关联键（`0` 表示无信道）、开启期处理器固定、跨物理回调投影的逻辑耗散记账、按执行实例非重入以及全部 8 个状态码结果。
2. **图正交性与 Locus 上下文隔离**：保持运行期 `Adapter` 回调独立于子图实例 ID、节点 ID、内部拓扑及下游出口权重（`FLOW`、`MATCH` 或 `REST`；`budget` 已扣除 `FLOW` 份额）。隔离上游 `inLocus` 与世界自有 `outLocus`（$x_{\text{in}} \perp x_{\text{out}}$），并将静态图自省限定在回调之外的 `Graph` 冷路径查询中。
3. **规范 JSON 互换与原子加载**：将 `ogmr-lexicon/1.0.0`（支持预编译 `imports`）与递归 `ogmr-graph/1.0.0`（支持外部 `Graph` 资产、深至 64 层的无环内联 `subgraphs` 及对称 `from`/`to` 端点）的 `LoadJson` 实现为原子构建器替换：任一失败均回滚暂存内容与 ID 分配器状态，并在语义校验失败时记录于 `lastError`（见第 4.2 节）。将 `DumpJson` 实现为规范导出——词典无损，展平图在行为、原始作者权重与节点定义上无损。
4. **可观测所有权、借用与错误边界**：在具体绑定中保持可观测的所有权与错误边界：共享不可变句柄（`Context`、`Lexicon`、`Graph`、`Adapter`）在任意释放顺序下只要仍被引用即保持有效；作用域回调令牌在回调返回时立即失效且不可保留；借用回调视图（`inLocus`、`outLocus`、`locus`、`params`、`entries`）如需跨回调保存须及时拷贝。借用子图（`InstanceInfo.graph`）在父图存活期间有效，超出父生命周期前须显式保留独立所有权；已释放 `Execution` 句柄须置为失效而非解引用；高层扩展须经由已校验的核心流图降阶，不破坏状态优先级或回调隔离。

> **具体二进制 ABI 投影**：覆盖 v1.0 核心的具体原生二进制 ABI 参考见 [c-api.zh-CN.md](c-api.zh-CN.md)。

---

## 7. 形式化验证与宿主 TCB

Tier 2 抽象接口不变式由 Lean 4 定理证明，宿主运行时边界义务汇总于验证附录。

- [Tier 2 宿主接口 TCB 清单 → verification.zh-CN.md#tcb-tier2](verification.zh-CN.md#tcb-tier2)
- [Tier 2 表格证明追溯 → verification.zh-CN.md#backing-interface](verification.zh-CN.md#backing-interface)

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.0.0`）从 Lean 4 形式化源码自动生成。*
