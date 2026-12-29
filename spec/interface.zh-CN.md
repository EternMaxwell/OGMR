# OGMR 抽象接口规范（v1.0）

> Tier 2 — 语言无关对象模型、模块化作者层、JSON 互换与回调权限

本文档定义 OGMR 的语言无关抽象接口：对象生命周期、模块化图组合、规范 JSON 互换、状态码优先级与回调作用域权限。

运行时步进语义见 [runtime.zh-CN.md](runtime.zh-CN.md)，具体原生二进制 ABI 投影见 [c-api.zh-CN.md](c-api.zh-CN.md)，Lean 4 定理签名与宿主 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。

## 目录

- [1. 对象关系与执行流程](#1-对象关系与执行流程)
- [2. 对象模型、所有权与生命周期](#2-对象模型所有权与生命周期)
- [3. 构建、嵌套组合与 JSON 互换](#3-构建嵌套组合与-json-互换)
- [4. 状态码、回调权限与安全边界](#4-状态码回调权限与安全边界)
- [5. 抽象接口投影要求](#5-抽象接口投影要求)
- [6. 形式化验证与宿主 TCB](#6-形式化验证与宿主-tcb)

---

## 1. 对象关系与执行流程

OGMR 将已编译规则、无状态回调表、单次运行状态与宿主世界数据划分为四层：

- **不可变编译资产**（`Lexicon`、`Graph`）：一次编译校验，支持多线程与多实例无锁共享。
- **无状态回调表**（`Adapter`）：可复用的 10 回调分发接口（5 项必填、5 项可选），不持有世界状态。
- **独占可变运行实例**（`Execution`）：维护单次执行的缓冲、累积器与单调 `ChannelId`。
- **按次传入的宿主状态**（`world`）：每次调用 `Step(dTau, world)` 或 `Cancel(world)` 时现场传入，不存入 `Adapter` 或 `Execution`。

```text
Context（分配策略、保护上限、全局 Measure/Concept ID 命名空间）
  ├── LexiconBuilder  ──Build()──▶  Lexicon  （共享不可变，无锁并发读）
  ├── GraphBuilder    ──Build()──▶  Graph    （共享不可变；可复用资产，可执行时含 Core IR）
  ├── AdapterBuilder  ──Build()──▶  Adapter  （共享不可变，无状态 10 回调）
  │
  └── Execution.Create(Graph, Adapter)  [0 回调；要求 entryCount >= 1]
        │
        ├── Step(dTau, world)  ──▶  触发 Adapter 回调并签发栈帧作用域令牌：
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

// 4. 构建无状态 Adapter（注册全部 5 项必填回调；5 项可选回调省略）
adpB = AdapterBuilder.Create(ctx)
adpB.OnInStep(|world, chId, budget, inScope| { inScope.Supply(min(10.0, budget)); inScope.Close() })
adpB.OnOutOpen(|world, chId, flowKind, openScope| { /* 可选配置 B_eff / outLocus / Close */ })
adpB.OnOutPulse(|world, chId, concept, budget, outScope| { if outScope != none: outScope.Consume(budget) })
adpB.OnOutStream(|world, chId, concept, budget, outScope| { if outScope != none: outScope.Consume(budget) })
adpB.OnOutClose(|world, chId, reason| { /* 撤销可逆宿主效果 */ })
adapter = adpB.Build()                                           // 检查 status == OK

// 5. 创建 Execution（0 回调），传入实时 world 步进并释放
exec = Execution.Create(graph, adapter, initLocus)               // 检查 status == OK
while exec.GetState() == ACTIVE:
    status = exec.Step(dTau = 0.016, world = myWorld)            // 首次 Step 时开启自动 IN 信道
    if status != OK: break                                       // 遇错（如 OUT_OF_MEMORY）停止循环
// 如需提前中止并触发关闭/余量回调，先调用 exec.Cancel(world = myWorld) 再 Release
exec.Release()                                                   // 0 回调；释放顺序任意
```

### 1.1 接口分层

| 接口层级 | 覆盖能力 | 稳定性与验证要求 |
|---|---|---|
| **核心最小接口** | `Context`、`Lexicon`、`Graph`、无状态 10 回调 `Adapter`（5 项必填、5 项可选）、`Execution` 生命周期（`Create`/`Step`/`Cancel`/`Release`/`GetState`）、值类型 `ChannelId`、4 类回调作用域令牌与只读查询。 | 一致性分类条目（非独立定理追溯表项；对象与回调证明见第 2–4 节）：Core v1.0 一致性必选，1.x 内保持稳定。 |
| **模块化作者层** | 多源 `Lexicon` 导入（菱形幂等）、统一 `GraphBuilder`（`AddNode`/`AddInstance`/`GetInstanceNode`/`AddChannel`）、无环子图实例 DAG、冷路径溯源查询、1-ULP 向下权重投影、`GetLastError` 与 `Clear`。 | 一致性分类条目（非独立定理追溯表项；构建与组合证明见第 3 节）：Core v1.0 一致性必选；降阶至 Core IR 同时保持运行期回调正交性。 |
| **JSON 互换层** | `ogmr-lexicon/1.0.0` 与递归 `ogmr-graph/1.0.0`（支持深至 64 层的内联 `subgraphs`、对称 `from`/`to` 端点、可选 `id`/`lexicon` 元数据）、原子 `LoadJson` 与规范 `DumpJson`（词典无损；图就展平拓扑、作者权重、节点定义与可执行行为而言无损，并省略可选元数据与实例 DAG 溯源）。 | 一致性分类条目（非独立定理追溯表项；编解码证明与宿主 TCB 见第 3 与第 6 节）：Core v1.0 一致性必选；词法解析与 JSON Schema 校验位于宿主互换边界。 |
| **未来扩展与语法糖** | 高层构建器、批量辅助接口、强类型包装与领域专用加载器。 | 一致性分类条目（非独立定理追溯表项；降阶健全性见第 3 节）：Core 一致性之外的可选扩展；须经由已校验的核心流图降阶，且不得破坏运行时不变式或回调正交性。 |

---

## 2. 对象模型、所有权与生命周期

### 2.1 三类所有权模型

OGMR 的全部对象分为三类可观测所有权：

- **共享不可变资产**（`Context`、`Lexicon`、`Graph`、`Adapter`）：支持多线程无锁并发读取，只要仍有依赖对象引用它们即保持存活。**释放顺序任意**——在 `Execution` 或父 `Graph` 存活期间提前释放 `Lexicon`、子 `Graph` 或 `Adapter` 均合法。嵌套子图实例构成无环 DAG，不会产生所有权环。
- **独占可变对象**（`LexiconBuilder`、`GraphBuilder`、`AdapterBuilder`、`Execution`）：跨线程访问须外部同步。构建器在 `Build` 后保留暂存内容，经 `Clear` 重置且不回收上下文全局测度/概念 ID。`Execution.Create` 与 `Execution.Release` 触发**零次适配器回调**（自动 `IN` 信道于首次 `Step` 开启），提前结束若需关闭通知或余量排空须在 `Release` 前调用 `Cancel(world)`。具体绑定须使已释放句柄失效，不得解引用已销毁对象。
- **非拥有借用视图与栈帧令牌**：作用域回调令牌（`OpenScope`、`InScope`、`OutScope`、`LocusSink`）与回调载荷视图（`inLocus`、`outLocus`、`params`）在所属回调帧返回时失效，需跨回调保存的数据须在回调内拷贝。携缺失令牌调用作用域操作返回 `INVALID_ARGUMENT`，携过期令牌调用返回 `INVALID_STATE`。同样，`InstanceInfo.graph` 返回的借用子图 `Graph` 视图仅在父 `Graph` 存活期间有效，超出父生命周期存储前须保留独立所有权。

### 2.2 对象分类

| 对象 | 所属层 | 职责、所有权与并发性 |
|---|---|---|
| `Context` | 核心 | 根共享句柄，管理内存分配策略、步进保护阈值与全局测度/概念 ID 命名空间。支持并发共享使用；只要仍有依赖对象持有引用即保持有效，且释放顺序任意。 |
| `Lexicon` | 核心 | 不可变无套利词典，预计算最优转换路由。支持无锁并发读取；只要仍有依赖的构建器、`Graph` 或 `Execution` 持有引用即保持有效，且释放顺序任意。 |
| `Graph` | 核心 / 作者层 | 不可变已编译 `Graph` 资产，保留作者拓扑、无环子图实例依赖 DAG、双向溯源与（`entryCount >= 1` 时的）可执行 Core IR。任意 `entryCount >= 0` 均可经 `AddInstance` 复用，`entryCount >= 1` 时可执行；支持无锁并发读取，释放顺序任意。`InstanceInfo.graph` 返回的借用子图仅在父 `Graph` 存活期间有效，超出父生命周期存储前须保留独立所有权。 |
| `Adapter` | 核心 | 无状态不可变 10 回调分发表，在 `Execution.Create` 时绑定：5 项必填回调（`inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream`、`outChannelClose`）与 5 项可选回调（`inChannelOpen`、`inChannelClose`、`mergeLoci`、`diagnostic`、`cancelResidual`）。缺少必填回调时构建 `Adapter` 返回 `VALIDATION_FAILED`。可跨世界与并发执行实例安全共享，释放顺序任意。 |
| `Execution` | 核心 | 独占所有权的可变运行实例，由可执行 `Graph`（`entryCount >= 1`；0 入口 `Graph` 资产返回 `VALIDATION_FAILED`）创建。每次 `Step`/`Cancel` 接收实时世界状态；`Create`/`Release` 零回调；按实例非重入。在抽象多实例模型中，`GetState` 对哨兵 `0` 及不存在或已释放 ID 返回 `FINISHED`；具体绑定须使已释放的原生句柄失效，不得解引用已销毁对象。 |
| `OpenScope / InScope / OutScope / LocusSink` | 核心 | 非拥有栈帧令牌，仅在签发它的 `Context` 的当前开启、输入步进、输出步进（`OUT(NONE)` 不签发写令牌）或 `mergeLoci` 回调期间有效。携缺失令牌调用作用域操作返回 `INVALID_ARGUMENT`，携过期令牌调用返回 `INVALID_STATE`。 |
| `LexiconBuilder / GraphBuilder / AdapterBuilder` | 核心 / 作者层 | 与 `Lexicon`、`Graph`、`Adapter` 1:1 配对的独占可变构建器。`Build` 后保留暂存状态，经 `Clear` 重置，跨线程访问需外部同步。作者层构建器（`LexiconBuilder`、`GraphBuilder`）还支持原子 `LoadJson` 替换（失败时保留先前暂存的作者内容，以及 `LexiconBuilder` 上的 ID 分配器状态）与只读 `GetLastError`（`GetLastError`/`GetInstanceNode` 等只读查询保留所存诊断；被接受的可变操作在入口处重置并在校验失败时写入新诊断）。 |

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

单个 `Context` 可同时运行多个并发 `Execution` 实例，每个实例各自绑定 `Lexicon`、`Graph`、无状态不可变 `Adapter` 与步进配置。调用方在每次 `Step` 与 `Cancel` 时传入实时宿主世界状态，而非将世界状态保存在 `Adapter` 或 `Execution` 内部。每个 `Execution` 维护独立的运行状态与从 `1` 递增的单调 `ChannelId` 序列（`0` 表示无信道）；`Context` 维护活跃回调栈以及跨嵌套调用单调递增的回调作用域 ID。

**核心性质**

- **零回调创建与销毁**：`Execution.Create` 与 `Execution.Release` 不触发任何 `Adapter` 回调——既不触发五项必填回调（`inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream`、`outChannelClose`），也不触发五项可选回调（`inChannelOpen`、`inChannelClose`、`mergeLoci`、`diagnostic`、`cancelResidual`）——且不修改宿主世界状态。创建时将已校验的无状态 `Adapter`（缺少任一必填回调时构建 `Adapter` 返回 `VALIDATION_FAILED`）绑定至新执行 ID；销毁（含哨兵 `0` 空操作）不影响其他并发执行实例。自动 `IN` 信道在首次 `Execution.Step` 时开启；若宿主需要 `CANCELLED` 关闭回调或余量排空，须在 `Execution.Release` 之前调用 `Execution.Cancel`。
- **跨执行实例状态隔离与终态守卫**：步进或取消活跃 `Execution` 保持整个 `Context` 的运行时守恒与结构不变式，且不影响其他并发 `Execution`。`Cancel` 使 `Execution.GetState` 转为 `CANCELLED`。对非零 ID，活跃回调重入优先返回 `REENTRANT_CALL`，早于负步长返回的 `INVALID_ARGUMENT`。对终态 `Execution`（`FINISHED` 或 `CANCELLED`）调用 `Step` 或 `Cancel` 返回 `INVALID_STATE`。
- **`Execution.GetState` 语义**：在抽象多执行实例模型中，`Execution.GetState` 对哨兵 `0` 以及不存在或已释放的执行 ID 返回 `FINISHED`，对存活 `Execution` 返回当前生命周期状态（`ACTIVE`、`FINISHED` 或 `CANCELLED`）。具体绑定须使已释放的原生句柄失效，不得解引用已销毁对象。
- **零入口图执行守卫**：`Execution.Create` 要求传入至少包含一个自动 `IN` 入口的可执行 `Graph`（`entryCount >= 1`）。传入可复用的 0 入口 `Graph` 直接返回 `VALIDATION_FAILED`，不触发任何 `Adapter` 回调，也不修改 `Context` 状态。对 `GraphBuilder.Build` 产出的任意 `Graph`，被零入口守卫拒绝当且仅当 `entryCount == 0`。
- **控制调用守卫优先级**：哨兵 `0` 返回 `INVALID_ARGUMENT`。对非零执行 ID，`Step` 与 `Cancel` 按序检查守卫：先对活跃回调重入返回 `REENTRANT_CALL`，再对负 `Step` 步长返回 `INVALID_ARGUMENT`，最后对不存在、已释放或终态 `Execution` 返回 `INVALID_STATE`。相比之下，构建器与自省查找对未知非零领域 ID 返回 `NOT_FOUND`（而 0 基位置索引越界返回 `INVALID_ARGUMENT`）。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_multirun](verification.zh-CN.md#proof-iface_multirun)

---

## 3. 构建、嵌套组合与 JSON 互换

OGMR 支持三种构建方式，产出经校验的不可变资产（可执行图同时编译为统一 Core IR）：

- **词典构建**：测度与概念各自拥有独立 UTF-8 命名空间，转换边经无套利校验后编译为规范最优路由，多源 `Import` 原子执行且菱形幂等。
- **统一 `GraphBuilder` 与 `Graph`**：可直接调用 `AddNode`/`AddChannel` 搭建流图（无需实例包装），也可混用 `AddInstance` + `GetInstanceNode` 任意深度嵌套可复用子图。非空 0 入口图可作为可复用片段构建，而 `Execution.Create` 要求 `entryCount >= 1`。冷路径溯源查询（`GetInstanceCount`/`GetInstanceAt`/`GetInstanceInfo`、`NodeInfo.(instanceId, sourceNodeId)`、`ChannelInfo.instanceId`）面向编辑器与调试工具，并与运行期回调隔离。
- **JSON 互换**：提供 `ogmr-lexicon/1.0.0` 与统一递归 `ogmr-graph/1.0.0` 两种规范格式，支持构建器原子 `LoadJson` 替换与规范 `DumpJson` 导出（词典无损；图就展平拓扑、作者权重、节点定义与可执行行为而言无损，并省略可选元数据与实例 DAG 溯源）。

### 3.1 示例：嵌套图 JSON（`ogmr-graph/1.0.0`）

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

`GraphBuilder.LoadJson` 原子校验并暂存这套层级结构（保留供冷路径查询的实例溯源）。`Graph.DumpJson` 导出规范扁平形式——就展平拓扑、作者权重、节点定义、`entryCount` 与可执行行为而言无损，同时省略可选 `lexicon`/`id` 元数据、`subgraphs`、`instances` 及子图实例 DAG 溯源。

### 3.2 构建、组合与互换细则

#### 词典导入与构建健全性

`LexiconBuilder` 通过 `Import` 合并同一 `Context` 下的独立词典，并经 `Build` 编译为不可变 `Lexicon`：

1. 导入来自其他 `Context` 的 `Lexicon` 返回 `INVALID_ARGUMENT`。
2. 若测度或概念命名空间中存在两个不同上下文 ID 共用同一 UTF-8 名称，`Import` 原子失败并返回 `ALREADY_EXISTS`，保留先前暂存的作者内容（以及 `LexiconBuilder` 的 ID 分配器状态），同时按构建器错误契约在入口重置 `lastError`。
3. 重复导入同一 `Lexicon`（包括菱形依赖）幂等。
4. `Build` 将稀疏上下文测度 ID 按升序压缩为紧凑内部索引以保持确定性平局决胜，保留各概念的 `allowedMeasures` 白名单与参数区间（含可选非空名称），校验转换参数，并验证全局无套利条件（Tier 0 第 1 节）。
5. 对一组已分配上下文全局 ID 的固定符号，置换已暂存的测度、概念与转换边记录产出相同的编译符号索引与规范路由表；首次注册符号时分配上下文全局 ID。

**核心性质**

- **构建器状态码优先级与校验**：`LexiconBuilder` 与 `GraphBuilder` 共享一致的错误优先级，并将静态检查委托给 Tier 0–1 校验器：

  1. 哨兵 `0` ID、重复白名单项、非法参数区间（`min > max`、`NaN`、下界 $+\infty$ 或上界 $-\infty$；允许下界 $-\infty$ 与上界 $+\infty$）、重复的非空参数名（允许匿名位置参数）以及非法构建器标量（负阈值或负漏率、负的作者层内部带宽、超出 `[0, 1]` 的信道权重、非正转换率、超出 `[0, 1)` 的转换损耗，或除作者层内部带宽 $+\infty$ 外的非有限构建器标量；超出 `[lo, hi]` 的有限概念参数值会被接受并在编译期钳制）优先返回 `INVALID_ARGUMENT`，早于未知非零领域 ID 查找返回的 `NOT_FOUND`（而自省查询中 0 基位置索引越界返回 `INVALID_ARGUMENT`）。
  2. 概念测度解析遵循 `allowedMeasures`：空表要求显式传入测度；单元素 `[m]` 允许省略测度（继承 `m`）或显式传入 `m`；两个及以上元素要求显式传入表中成员。
  3. 节点阈值与漏率遵循 Tier 1 节点规则（$\Theta = 0$ 接受任意 $\gamma \ge 0$），信道出口遵循 Tier 1 出口规则；作者层内部信道带宽以 `INVALID_ARGUMENT` 拒绝负值并将 `0` 降阶为无界（$+\infty$）（区别于边界 `OpenScope.SetBandwidth`：`0` 表示密封持仓，负值钳制为 `0` 并报告 `BANDWIDTH_CLAMPED`）。
  4. `GraphBuilder.AddInstance` 以 `INVALID_ARGUMENT` 拒绝来自其他 `Context` 的子图；`GraphBuilder.GetInstanceNode` 先以 `INVALID_ARGUMENT` 拒绝哨兵 `0` ID，再对未知非零实例或子节点 ID 返回 `NOT_FOUND`；`GraphBuilder.Build` 产出经校验可供复用或执行的 `Graph` 资产。
- **构建器 `Clear` 语义**：在任一作者层构建器上调用 `Clear` 幂等地清空暂存条目，同时保持其 `Context` 与 `Lexicon` 绑定不变：

  1. `LexiconBuilder.Clear` 清空暂存测度、概念与转换边，但不重置或回收上下文全局测度/概念 ID。
  2. `GraphBuilder.Clear` 清空暂存节点、信道与子图实例，保留所属 `Context` 与目标 `Lexicon`，并让局部 1 基节点 ID 与实例 ID 重新从 `1` 编号。
- **构建器结构化校验错误契约**：`LexiconBuilder` 与 `GraphBuilder` 各自维护一个独立于暂存作者内容的结构化 `ValidationError` 诊断槽，可通过 `GetLastError` 查询：

  1. 新建构建器的错误槽为空（错误码 `NONE`，全部 ID 与 `value` 为 `0`）。被接受的可变构建器操作（含 `Clear`、`Build` 与 `LoadJson`）在入口处将 `lastError` 重置为空，并在校验失败时将新的结构化 `ValidationError` 写入 `lastError`，同时保留先前暂存的作者内容（以及 `LexiconBuilder` 上的 ID 分配器状态）。
  2. 只读查询（`GetLastError` 与 `GetInstanceNode`）保留 `lastError` 且不修改暂存内容：`GetLastError` 在缺少必填参数时返回 `INVALID_ARGUMENT`，否则返回 `lastError` 副本。（原生输出槽清零与自定义分配器回调重入属于 Tier 3。）
  3. `LexiconBuilder.Build` 返回 `VALIDATION_FAILED` 时填充 `lastError`——当套利环的有理增益超过 $1$ 时报告 `ARBITRAGE_CYCLE`（附带涉事测度 ID）；由于 binary64 诊断字段 `value` 在次 ULP 增益下可能舍入为 `1.0`，调用方须以错误码判定而非断言 `value > 1.0`。
  4. `GraphBuilder.Build` 返回 `VALIDATION_FAILED` 时填充 `lastError`：0 节点空图报 `EMPTY_GRAPH`，权重溢出报 `EXIT_WEIGHT_OVERFLOW`（附带 1 基 `nodeId` 与所属 `instanceId`），非收缩零延迟环报 `ZERO_LATENCY_CYCLE`（附带 `nodeId`、`instanceId` 与环增益 `value >= 1`），不可达测度转换报 `UNREACHABLE_CONVERSION`（附带 `nodeId`、`instanceId`、`measureId` 与 `toMeasureId`）。
  5. `AddNode`、`AddInstance` 与 `AddChannel` 按涉事符号或节点溯源填充 `UNRESOLVED_MEASURE`、`UNALLOWED_MEASURE`、`UNRESOLVED_CONCEPT`、`INVALID_PARAM_COUNT` 与 `INVALID_EXIT_KIND`。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_lexicon_builder](verification.zh-CN.md#proof-iface_lexicon_builder)

#### 统一图构建、嵌套组合与置换不变性

统一 `GraphBuilder` 构建与无环子图实例 DAG 组合将作者 `Graph` 资产（拓扑、子图实例 DAG 与溯源）与可执行 Core IR 分离，不向运行期回调暴露组合结构：

1. `GraphBuilder.Build` 以 `EMPTY_GRAPH`（`VALIDATION_FAILED`）拒绝 0 节点空图，将非空 0 入口 `Graph` 资产作为不含可执行 Core IR 的可复用子图接受，并在 `entryCount >= 1` 时编译可执行 Core IR。
2. 在混合本地节点、子图 `Graph` 实例与信道的组合 `Graph` 资产中：本地节点成为自动 `IN` 入口当且仅当无概念且无入边；子图实例节点成为自动 `IN` 入口当且仅当其在子图中原为入口且未收到来自父图的入边。
3. **展平透明性**：若组合 `Graph` 资产展平后的流拓扑与直接手写图一致，两者编译为相同的 Core IR（不向回调暴露溯源），并在任意世界、适配器、配置与调度下产出相同的运行轨迹。
4. **实例顺序不变性**：交换两个相邻子图实例的注册顺序并同步更新信道端点得到同构流图；只要各自动 `IN` 入口的拓扑签名互异，其规范开启顺序不变。

**核心性质**

- **统一图构建器健全性**：`GraphBuilder.Build` 将 0 入口可复用片段与可执行图统一校验并编译为同一种不可变 `Graph` 资产句柄：

  1. 空图（0 节点）失败，返回 `VALIDATION_FAILED` 与结构化错误 `EMPTY_GRAPH`。
  2. 每次成功 `Build` 产出非空 `Graph` 资产，无损保留作者拓扑、无环子图实例依赖 DAG 与节点/信道溯源，并在编译期间经向下权重投影容忍 $(1, 1 + n \cdot 2^{-52}]$ 范围内的 binary64 舍入超额。
  3. 仅当 `entryCount >= 1` 时编译可执行 Core IR；`entryCount == 0` 的非空 `Graph` 资产不编译 Core IR（可供 `AddInstance` 复用，在 `Execution.Create` 处返回 `VALIDATION_FAILED`）。
  4. 只要 `entryCount >= 1`，`Build` 即编译出合法良类型的可执行 Core IR 供 `Execution.Create` 使用。
- **作者层 1-ULP 向下权重投影**：由于 `0.1 + 0.9`（有理和 $1 + 2^{-55} > 1$）等 binary64 权重在表示舍入后可能略大于 `1`，`GraphBuilder.Build` 在编译 Core IR 时执行确定性向下权重投影，同时原样保留作者权重：

  1. 对同一 `(node, exit)` 出边组内 $n$ 条有理和为 $S = \sum w_i$ 的正权重：
     - 若 $S \le 1$，权重原样通过；
     - 若 $1 < S \le 1 + n \cdot 2^{-52}$，编译期将该组向下投影为满足 $0 < w'_i \le w_i$ 且 $\sum w'_i \le 1$ 的权重：对 binary64 输入，反复将当前最大正权重向下递减 1 个 binary64 ULP（等权时按最小边索引决胜）直至 $\sum w'_i \le 1$（对非 binary64 有理数回退至有理比例缩放 $w_i / S$）。作者 `Graph` 资产与 `DumpJson` 输出无损保留原始作者权重；
     - 若 $S > 1 + n \cdot 2^{-52}$，编译失败并报 `EXIT_WEIGHT_OVERFLOW`。
  2. 在整图范围内，投影保留全部端点、出口类别、带宽与正权符号，确保 Core IR 内满足次马尔可夫守恒（$\sum w'_i \le 1$）。
- **节点、信道与实例双向溯源健全性**：冷路径自省在父 `Graph`（或 `GraphBuilder`）与其直接子图实例之间维护双向溯源映射：

  1. **前向对应**：`GraphBuilder.GetInstanceNode(instanceId, childNodeId)` 与已构建 `Graph` 上的 `Graph.GetInstanceInfo(instanceId)` 保持一致：构建器查找成功返回父图 `nodeId`，当且仅当 `Graph.GetInstanceInfo(instanceId)` 报告连续父节点切片 `[firstNodeId, firstNodeId + nodeCount)`、满足 `1 <= childNodeId <= nodeCount` 且 `nodeId = firstNodeId + (childNodeId - 1)`，此时 `Graph.GetNodeInfo(nodeId)` 报告 `(instanceId, sourceNodeId = childNodeId)`。
  2. **反向查询**：对已构建 `Graph` 中的每个 1 基 `nodeId`，`Graph.GetNodeInfo(nodeId)` 标识直接本地节点（`instanceId == 0` 且 `sourceNodeId == 0`，不落于任何子实例切片内）或实例化子节点（`instanceId != 0`，`Graph.GetInstanceInfo(instanceId)` 覆盖 `nodeId = firstNodeId + (sourceNodeId - 1)` 并与 `GraphBuilder.GetInstanceNode(instanceId, sourceNodeId)` 一致）。
  3. **信道溯源**：`Graph.GetChannelAt` 报告的每条信道均满足 `instanceId == 0`（父图直接添加）或指向合法的直接子图 `instanceId`，且与两端点在 `Graph.GetNodeInfo` 中的所属实例一致。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_composition](verification.zh-CN.md#proof-iface_composition)

#### 扩展降阶健全性

建立在 OGMR 之上的任意高层构建器、领域 DSL 或自定义加载器在降阶至核心流图校验器时满足三条健全性规则：

1. 编译成功当且仅当扩展降阶得到通过全部静态校验的流图；
2. 每次成功编译自动继承 Core IR 全部类型与合法性保证，以及任意调度下的测度守恒、唯一 `ChannelId` 分配与全局无套利估值界；
3. 降阶为同一流图的两种扩展编译出相同的 Core IR，并在任意执行调度下产出相同的运行轨迹。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_extension](verification.zh-CN.md#proof-iface_extension)

#### 类型化 JSON 互换编解码与无损往返

OGMR 定义两种规范 JSON 互换格式——词典格式 `ogmr-lexicon/1.0.0` 与递归图格式 `ogmr-graph/1.0.0`——提供确定性降阶、原子构建器加载与规范导出：

1. **解析、元数据与参数命名**：词法解析与 JSON Schema 校验先于语义降阶执行并报告结构化错误诊断。词典在核心中不保存名称：输入中的 `id` 与 `lexicon` 为可选元数据，导出时省略。在 JSON 编码中，匿名位置概念参数省略 `"name"`，而显式提供的 `"name"` 须非空且在概念内唯一。
2. **递归图加载**：`ogmr-graph/1.0.0` 解析外部预编译 `Graph` 资产（允许多个不同别名指向同一 `Graph` 句柄）、词法作用域内联 `subgraphs`（无环实例依赖 DAG，深度上限 64；可选 `format`/`lexicon`/`id` 可省略以继承外层上下文）、直接本地 `nodes`（1 基 `1..L`）、命名或匿名 `instances`（1 基 `1..K`，其展平父节点 ID 紧随本地节点从 `L+1..` 起编）以及对称连接本地或实例端点的 `channels`。省略 `measure` 时继承概念唯一绑定测度；参数支持位置数组或命名对象；省略、`null` 或 `0` 内部信道带宽降阶为无界（$+\infty$），负带宽拒绝。0 节点空图与循环子图引用校验失败（流图反馈环在收缩或经缓冲时合法）；0 入口可复用 `Graph` 资产正常加载而不编译可执行 Core IR。
3. **原子构建器替换**：`LexiconBuilder` 与 `GraphBuilder` 上被接受的 `LoadJson` 在入口处重置 `lastError`，仅在全部检查通过后提交暂存作者内容；任何失败均保留先前暂存的作者内容（以及 `LexiconBuilder` 的 ID 分配器状态），语义校验失败则将新的结构化校验错误记录到 `lastError`（`GetLastError` 与 `GetInstanceNode` 等只读查询保留 `lastError`）。
4. **规范导出**：`DumpJson` 输出测度、转换边、概念白名单、参数区间（对匿名位置参数省略 `"name"`）、1 基节点顺序与扁平本地端点信道，使每个已编译 `Lexicon` 无损往返，并使每个合法 `Graph` 资产（含 $(1, 1 + n \cdot 2^{-52}]$ 舍入超额与 0 入口片段）就展平拓扑、作者权重、节点定义与可执行行为而言无损导出（省略可选元数据与实例 DAG 溯源）。

**核心性质**

- **词典 JSON 往返一致性**：将任意已编译 `Lexicon` 经 `DumpJson` 导出并由 `LoadJson` 重新加载始终无损往返，保留全部测度与概念名称、`allowedMeasures` 白名单、参数区间（含可选非空名称）、转换边与最优转换路由。
- **图 JSON 往返一致性**：将任意合法 `Graph` 资产（含 $(1, 1 + n \cdot 2^{-52}]$ binary64 舍入超额、0 入口可复用片段与组合图）经 `DumpJson` 导出并由 `LoadJson` 重新加载，就展平拓扑、作者权重、节点定义与可执行行为而言无损（省略可选元数据与实例 DAG 溯源）：顶点数、1 基节点顺序、节点定义、作者权重、`entryCount` 以及（`entryCount >= 1` 时的）编译后可执行 Core IR 均一致，而 `subgraphs`、`instances`、可选元数据与子图实例 DAG 溯源在导出时展平。
- **图 JSON 降阶健全性**：每当加载 `ogmr-graph/1.0.0` 载荷成功时：

  1. 传入加载器的每个外部预编译 `Graph` 资产均属于同一 `Context`，且与其源 `Lexicon` 符号一致；
  2. 每个实例化子图（无论内联子图还是跨词典外部 `Graph` 资产）均嵌入父图的上下文全局测度与概念 ID，并在每个顶点保持符号身份一致；
  3. 产出的 `Graph` 资产非空、记录无环子图实例 DAG 与双向溯源、通过作者层校验，且当且仅当 `entryCount >= 1` 时编译合法良类型的可执行 Core IR。
- **构建器 `LoadJson` 原子替换**：`LexiconBuilder` 与 `GraphBuilder` 上的 `LoadJson` 均原子替换暂存作者内容并在失败时回滚：

  1. 被接受的 `LoadJson` 调用在入口处重置 `lastError`，仅当全部校验通过后才提交候选暂存内容；任何语法、Schema 或语义失败均保留先前暂存的作者内容（以及 `LexiconBuilder` 的 ID 分配器状态），并在校验失败时将新的结构化校验错误记录到 `lastError`。只读查询（`GetLastError` 与 `GetInstanceNode`）保留 `lastError`。
  2. `LexiconBuilder.LoadJson`（支持可选预编译 `imports`）强制同 `Context` 归属，合并导入时保留上下文全局符号 ID（菱形重复导入幂等，拒绝不同 ID 同名冲突），接受省略 `"name"` 的匿名位置参数（要求显式给出的 `"name"` 非空），仅为新声明的 JSON 符号分配单调新 ID，并在任何失败下保持 ID 分配器与先前暂存词典内容不变。
  3. `GraphBuilder.LoadJson` 保留所属 `Context` 与目标 `Lexicon`，对全部外部 `Graph` 资产强制同 `Context` 归属；成功时暂存可构建图状态，失败时保持先前暂存图内容不变。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_json_codec](verification.zh-CN.md#proof-iface_json_codec)

---

## 4. 状态码、回调权限与安全边界

### 4.1 状态码

| 状态码 | 语义 |
|---|---|
| `OK` | 操作成功。 |
| `INVALID_ARGUMENT` | 缺少必填输入或缺失作用域回调令牌（含只读 `OUT(NONE)`）、空名称、拒绝标量域上的越界或非有限标量——具体包括负阈值或负漏率、负的作者层内部信道带宽 $B < 0$（作者层 $B = 0$ 与 $+\infty$ 均降阶为 $+\infty$）、超出 `[0, 1]` 的信道权重、非正转换率、超出 `[0, 1)` 的转换损耗、非法参数区间（`min > max`、`NaN`、下界 $+\infty$ 或上界 $-\infty$；参数区间允许下界 $-\infty$ 与上界 $+\infty$）、负或非有限 $\Delta\tau$、负或非有限 `OutScope.AddMatch` 增益，或非有限构建器标量（作者层内部带宽允许 $+\infty$，参数区间允许下界 $-\infty$ / 上界 $+\infty$；超出 `[lo, hi]` 的有限概念参数值会被接受并在编译期钳制至 `[lo, hi]`；相比之下，边界 `OpenScope.SetBandwidth` 将 $0$ 视为密封持仓并将 $< 0$ / `NaN` / $-\infty$ 钳制为 $0$ 且报告 `BANDWIDTH_CLAMPED`，而 `InScope.Supply` 与 `OutScope.Consume` 对越界或非有限值执行钳制并报告 `SUPPLIED_CLAMPED` / `CONSUMED_CLAMPED`）——0 基位置索引越界（未知非零领域 ID 返回 `NOT_FOUND`）、跨上下文资产或活跃外部回调令牌，或哨兵 0 ID。 |
| `INVALID_STATE` | 回调令牌已过期（无论原属哪个上下文）、终态 `Execution`（`FINISHED`/`CANCELLED`），或当前回调角色不允许的操作。 |
| `VALIDATION_FAILED` | 词典套利环、0 节点空图、次马尔可夫权重和超过 $1 + n \cdot 2^{-52}$、测度转换不可达、非收缩零延迟环、在 `Execution.Create` 中执行 0 入口 `Graph` 资产、构建缺少必填回调（`inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream` 或 `outChannelClose`）的 `Adapter`，或非法 JSON 载荷 / 循环子图引用。 |
| `ALREADY_EXISTS` | 同一词典命名空间内名称重复，或原子 `Import` 中不同 ID 发生同名冲突。 |
| `REENTRANT_CALL` | 对当前正处于 `Adapter` 回调中的 `Execution` 发起控制调用（`Step` 或 `Cancel`，直接或经嵌套回调）。自定义分配器回调重入可变构建器属于 Tier 3。 |
| `NOT_FOUND` | 只读查找查询中的未知非零领域 ID（测度、概念、节点或实例）或缺失符号名（位置索引越界返回 `INVALID_ARGUMENT`）。 |
| `OUT_OF_MEMORY` | 底层内存分配器无法满足分配请求。 |

### 4.2 回调作用域权限矩阵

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

### 4.3 输入钳制与诊断

输入钳制规则与诊断触发条件以 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断)（第 4 节）为准。

### 4.4 非重入与令牌隔离

#### 按执行实例非重入保护

按 `Execution` 实例的非重入保护由 `Context` 的活跃回调栈维护：

1. 在任意嵌套深度（含 `A → B → A` 等间接回路）下，对已处于活跃回调栈中的 `Execution` 调用 `Step`（无论步长 $\Delta\tau$ 为何，先于负步长校验）或 `Cancel` 均返回 `REENTRANT_CALL` 且不修改状态；对其调用 `Release` 为空操作。
2. 不在活跃回调栈中的其他执行实例不受阻塞，可自由步进或取消。
3. 退出回调帧时恢复先前的活跃回调栈与活跃作用域集合，同时单调递增作用域 ID。

**核心性质**

- **嵌套重入保护与作用域令牌过期**：`inChannelOpen`、`outChannelOpen`、`inChannelStep`、`outChannelPulse`、`outChannelStream` 与 `mergeLoci` 的受保护回调派发执行三条帧生命周期规则：

  1. 回调退出时，本帧签发的作用域令牌立即失效；只读 `OUT(NONE)` 交付不签发写令牌（缺失令牌返回 `INVALID_ARGUMENT`，过期令牌返回 `INVALID_STATE`），且 `outChannelPulse` 中的 `OutScope.Close` 不改变关闭状态。
  2. 任何在回调帧结束后继续使用的已保存 `OpenScope`、`InScope`、`OutScope` 或 `LocusSink` 令牌，在全部十一项同上下文作用域操作上均返回 `INVALID_STATE`——无论在返回后立即调用还是在后续任意回调帧内调用。
  3. 实现须在回调进出时压栈与出栈活跃回调栈，使上述嵌套重入保护在任意回调深度下均成立。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_reentrancy](verification.zh-CN.md#proof-iface_reentrancy)

#### 作用域回调令牌权限

四类作用域回调令牌（`OpenScope`、`InScope`、`OutScope` 与 `LocusSink`）在全部 10 个 `Adapter` 回调（5 项必填：`inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream`、`outChannelClose`；5 项可选：`inChannelOpen`、`inChannelClose`、`mergeLoci`、`diagnostic`、`cancelResidual`）中执行第 4.2 节的 11 项操作权限矩阵：

1. **按角色签发与拒绝**：每个活跃回调仅签发其指定令牌，并对超出允许子集的操作返回 `INVALID_STATE`。只读 `OUT(NONE)` 交付（不调用 `outChannelOpen`）与只读通知（`inChannelClose`、`outChannelClose`、`diagnostic`、`cancelResidual`）不签发写令牌；携缺失令牌调用任意作用域操作返回 `INVALID_ARGUMENT`，携过期令牌调用返回 `INVALID_STATE`。
2. **命中增益值域守卫**：`OutScope.AddMatch` 接受有限 `gain >= 0`，并以 `INVALID_ARGUMENT` 拒绝负增益或非有限增益。
3. **脉冲关闭语义**：在 `OUT(concept)` 的 `outChannelPulse` 中，`OutScope.Close` 为返回 `OK` 的纯空操作（脉冲恒以 `DEPLETED` 关闭）；而在 `outChannelStream` 中，其请求以 `BY_WORLD` 关闭并解封持仓测度。

**核心性质**

- **跨上下文回调令牌隔离**：跨不同 `Context` 实例传入来自另一 `Context` 的活跃回调令牌时，全部十一项作用域操作（`OpenScope`、`InScope`、`OutScope` 与 `LocusSink`）均返回 `INVALID_ARGUMENT`——即使目标 `Context` 恰有相同数字作用域 ID 的活跃回调帧。过期令牌无论原属哪个 `Context`，一律返回 `INVALID_STATE`。

> **形式化验证**：[证明与定理签名 → verification.zh-CN.md#proof-iface_scoped_tokens](verification.zh-CN.md#proof-iface_scoped_tokens)

---

## 5. 抽象接口投影要求

1. **忠实的核心语义与回调表面**：保留零回调 `Execution.Create`/`Release`、具 5 项必填（`inChannelStep`、`outChannelOpen`、`outChannelPulse`、`outChannelStream`、`outChannelClose`）与 5 项可选（`inChannelOpen`、`inChannelClose`、`mergeLoci`、`diagnostic`、`cancelResidual`）回调且按 `Step`/`Cancel` 调用接收世界状态的无状态不可变 `Adapter`、单调值类型 `ChannelId` 关联键（`0` 表示无信道）、跨物理回调投影的逻辑耗散记账、按执行实例非重入以及全部 8 个状态码结果。
2. **图正交性与 Locus 上下文隔离**：保持运行期 `Adapter` 回调独立于子图实例 ID、节点 ID、内部图拓扑及下游出口权重（`FLOW`、`MATCH` 或 `REST`；`budget` 已预先扣除 `FLOW` 份额），并隔离上游 `inLocus` 与世界自有 `outLocus`（$x_{\text{in}} \perp x_{\text{out}}$）。`Graph` 上的冷路径静态自省与回调分离。
3. **规范 JSON 互换与原子加载**：在 `LexiconBuilder`（支持预编译 `imports`）与 `GraphBuilder`（支持外部预编译 `Graph` 资产）上将 `LoadJson` 实现为原子替换，支持 `ogmr-lexicon/1.0.0` 与递归 `ogmr-graph/1.0.0`（可选 `id`/`lexicon` 元数据、深至 64 层的无环内联 `subgraphs`、对称 `from`/`to` 端点）；将 `DumpJson` 实现为规范导出——词典无损，图就展平拓扑、作者权重、节点定义与可执行行为而言无损（省略可选元数据与实例 DAG 溯源）。被接受的 `LoadJson` 调用在入口处重置 `lastError`；语法、Schema 或语义失败均保留先前暂存的作者内容（以及 `LexiconBuilder` 上的 ID 分配器状态），并在语义校验失败时将新的结构化校验错误记录到 `lastError`。
4. **可观测所有权、借用与错误边界**：在具体 API 投影中保持可观测生命周期与错误契约：共享不可变资产（`Context`、`Lexicon`、`Graph`、`Adapter`）在任意释放顺序下只要仍有依赖引用即保持有效；作用域回调令牌在回调返回时必然失效（永不可保留）；借用回调载荷（`inLocus`、`outLocus`、`params`）如需在回调返回后使用须在回调内拷贝；借用子图（`InstanceInfo.graph`）在父图存活期间有效，仅在事先保留独立所有权后方可超出父图生命周期；已释放 `Execution` 句柄须置为失效而非解引用；高层扩展经由已校验的核心流图降阶，不破坏状态优先级或回调隔离。

> **具体二进制 ABI 投影**：覆盖 v1.0 核心的具体原生二进制 ABI 参考见 [c-api.zh-CN.md](c-api.zh-CN.md)。

---

## 6. 形式化验证与宿主 TCB

Tier 2 抽象接口不变式由 Lean 4 定理证明，宿主运行时边界义务汇总于验证附录。

- [Tier 2 宿主接口 TCB 清单 → verification.zh-CN.md#tcb-tier2](verification.zh-CN.md#tcb-tier2)
- [Tier 2 表格证明追溯 → verification.zh-CN.md#backing-interface](verification.zh-CN.md#backing-interface)

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.0.0`）从 Lean 4 形式化源码自动生成。*
