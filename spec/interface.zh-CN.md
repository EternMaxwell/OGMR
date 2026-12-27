# OGMR 抽象接口规范（v1.0）

> Tier 2 — 对象模型、模块化作者层、JSON 互换与回调权限

本文档定义语言无关的 OGMR 抽象接口契约，用于约束宿主语言绑定与后续扩展 API。

运行时语义见 [runtime.zh-CN.md](runtime.zh-CN.md)，原生二进制 ABI 见 [c-api.zh-CN.md](c-api.zh-CN.md)，Lean 4 定理签名与宿主 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。

## 目录

- [1. 接口分层](#1-接口分层)
- [2. 对象模型与多执行实例隔离](#2-对象模型与多执行实例隔离)
- [3. 模块化作者层、JSON 互换与扩展](#3-模块化作者层json-互换与扩展)
- [4. 状态码、回调权限与输入钳制](#4-状态码回调权限与输入钳制)
- [5. 语言绑定投影准则](#5-语言绑定投影准则)
- [6. 形式化验证与宿主 TCB](#6-形式化验证与宿主-tcb)

---

## 1. 接口分层

| 接口层级 | 覆盖能力 | 稳定性与验证要求 |
|---|---|---|
| **核心最小接口（Core Minimal）** | `Context`、`Lexicon` 注册与编译、`Graph` 编译、无状态 9 回调不可变 `Adapter`、`Execution` 生命周期（按次传入世界状态）、值类型 `ChannelId`、4 组作用域回调令牌（`OpenScope` / `InScope` / `OutScope` / `LocusSink`）与只读自省查询。 | 所有语言绑定必须实现的 v1.0 核心；在 1.x 系列保持稳定。 |
| **模块化作者层扩展（Modular Authoring）** | 多源 `LexiconImport`（菱形幂等）、可复用 `Pattern` 流图片段、多实例 `GraphBuilder` 组合，以及支持 `Clear` 复用的构建器。 | 经 Lean（`OGMR.Interface.Authoring`）证明保语义降阶至 Core IR 并保持图正交性。 |
| **内置 JSON 互换配置（Integrated JSON Interchange）** | 类型化 JSON 互换模型（`JsonLexicon`、`JsonPattern`、`JsonGraph`）、构建器原子替换 `LoadJson` 与规范 `DumpJson` 导出。 | 经 Lean（`OGMR.Interface.JsonCodec`）证明降阶健全性与精确往返完备性；词法解析与 Schema 校验列为受审宿主 TCB。 |
| **未来便利与领域语法糖（Future Sugar）** | 更高层构建器、批处理辅助、强类型封装及各语言惯用 API。 | 准入核心前须先证明 `extension_lowering_soundness`。 |

---

## 2. 对象模型与多执行实例隔离

### 2.1 对象分类

| 对象 | 所属层 | 职责、所有权与并发性 |
|---|---|---|
| `Context` | 核心 | 管理内存分配策略、精度/激活上限配置与全局测度/概念 ID 命名空间；共享不可变根对象。 |
| `Lexicon` | 核心 | 不可变无套利词汇表与全测度对规范最优转换路由表；支持跨线程无锁并发读取。 |
| `Pattern` | 作者扩展 | 用于模块化组合的不可变可复用流图片段 $G = (V, E)$；支持跨线程无锁并发读取。 |
| `Graph` | 核心 | 已编译的可执行 Core IR 图（编译要求至少包含 1 个自动 `IN` 入口）；支持并发读取并由活跃执行实例内部保活。 |
| `Adapter` | 核心 | 无状态不可变回调分发表，可跨多执行实例并发共享；在每次 `Step`/`Cancel` 调用时接收世界状态。 |
| `Execution` | 核心 | 独占所有权的可变执行实例，在每次 `Step`/`Cancel` 调用时接收世界状态；`Create`/`Release` 不触发回调，并按实例强制非重入。 |
| `OpenScope / InScope / OutScope / LocusSink` | 核心 | 非拥有栈帧作用域令牌，仅在签发上下文的当前 `inChannelOpen`/`outChannelOpen`、`inChannelStep`、`outChannelPulse`/`outChannelStream`（`OUT(NONE)` 不签发）或 `mergeLoci` 回调期间有效。 |
| `Lexicon / Pattern / Graph / Adapter Builders` | 核心 / 作者扩展 | 独占所有权的可变暂存构建器，Build 后保持不变、支持 `Clear` 重置与原子 `LoadJson`；跨线程访问须外部同步。 |

### 2.2 多执行实例上下文与隔离

#### 多执行实例上下文与并发隔离

单个 `Context` 可并发管理多个异构 `Execution` 实例（各自拥有独立词典、图、无状态不可变 `Adapter` 与配置），可变宿主世界 $W$ 在每次 `Step` / `Cancel` 调用时传入。跨上下文共享令牌时须具备不同上下文标识。每个 `Execution` 拥有独立运行状态、从 `1` 开始单调递增的值类型 `ChannelId` 序列（`0` 表示无信道）与独立不变式；上下文同时维护活跃回调栈与单调递增的作用域编号。

**核心性质**

- **创建与销毁不触发回调**：`Execution.Create` 与 `Execution.Release` 不调用适配器回调，也不修改宿主世界 $W$。创建时绑定无状态 `Adapter` 并分配不冲突的实例标识；销毁（含哨兵 `0` 空操作）不影响其他并发 `Execution`。自动 `IN` 信道在首次 `Execution.Step` 时开启；如需 `CANCELLED` 关闭通知，须在销毁前显式调用 `Execution.Cancel`。
- **跨执行实例状态隔离与终态守卫**：在多执行实例 `Context` 中对任一活跃 `Execution` 执行 `Step` 或 `Cancel`，保持上下文及全部执行实例不变式，不触碰其他并发 `Execution`。`Cancel` 将实例状态转为 `CANCELLED`；对非零实例 ID，重入检查（`REENTRANT_CALL`）优先于负步长检查（`INVALID_ARGUMENT`），终态实例（`FINISHED` / `CANCELLED`）返回 `INVALID_STATE`。
- **`Execution.GetState` 状态查询**：`Execution.GetState` 对哨兵 `0` 或已销毁/不存在的实例返回 `FINISHED`，对存活实例返回当前生命周期状态（`ACTIVE`、`FINISHED` 或 `CANCELLED`）。
- **控制调用守卫优先级**：哨兵 `0` 返回 `INVALID_ARGUMENT`。对非零实例 ID，守卫按以下顺序生效：重入返回 `REENTRANT_CALL` → 负 `Step` 步长返回 `INVALID_ARGUMENT` → 不存在或已销毁实例返回 `INVALID_STATE`。构建器查找未知非零资产 ID 时返回 `NOT_FOUND`。

> **形式化证明**：[`OGMR.ApiContract.MultiRunContext` 及 4 条性质定理 → verification.zh-CN.md#proof-iface_multirun](verification.zh-CN.md#proof-iface_multirun)

---

## 3. 模块化作者层、JSON 互换与扩展

### 多源词典构建、菱形导入与编译

跨领域词典作者层通过 `Import` 合并同一 `Context` 下的独立词典并编译：

1. 导入不同 `Context` 的词典返回 `INVALID_ARGUMENT`；
2. 同一命名空间（测度或概念）内若不同 ID 占用相同 UTF-8 名称，导入原子失败并返回 `ALREADY_EXISTS`；
3. 重复导入同一源词典为恒等操作（菱形导入幂等）；
4. 编译按上下文测度 ID 升序映射为稠密索引（保持字典序决胜顺序一致），保留 `allowedMeasures` 白名单与命名参数区间，并验证转换边合法及全局无套利估值（`IsValidValuation`，见 Tier 0 第 1 节）；
5. 任意重排测度、概念或转换边的声明顺序，编译得到相同的符号索引与规范转换路由表。

**核心性质**

- **构建器状态码优先级与校验委托**：`LexiconBuilder`、`PatternBuilder` 与 `GraphBuilder` 遵循统一的校验规则与错误优先级：

  - 哨兵 `0` ID、重复白名单项、非法参数区间、重名参数及越界标量（`INVALID_ARGUMENT`）先于存在性查找（`NOT_FOUND`）；
  - 概念测度白名单解析：空表需显式测度，单元素支持自动继承或匹配，两个及以上需显式白名单成员；
  - 节点阈值/漏率委托 Tier 1 基础节点校验（$\Theta = 0$ 时允许任意 $\gamma \ge 0$），出口兼容性委托 Tier 1 出口规则；表面内部信道带宽拒绝 $< 0$ 并将 `0` 降阶为 $+\infty$，使暂存信道满足 Core IR 的 `validInternalBandwidth` 约束；
  - `GraphBuilder.AddInstance` 要求同上下文资产，`GraphBuilder.Build` 保证产物结构合法且良类型。
- **构建器 `Clear` 重置与单调上下文 ID**：对任意构建器调用 `Clear` 仅清空本地暂存条目，保留所属 `Context` / 已编译词典绑定且幂等：

  1. `LexiconBuilder.Clear` 清空暂存测度、概念与转换边，不回退上下文全局单调 ID 计数器（后续注册不复用旧 ID）；
  2. `PatternBuilder.Clear` 清空暂存节点与内部信道，后续 `AddNode` 从 `1` 重新分配局部节点 ID；
  3. `GraphBuilder.Clear` 清空暂存实例与跨实例信道，后续 `AddInstance` 从 `1` 重新分配局部实例 ID。

> **形式化证明**：[`OGMR.lexiconBuilder_import_and_build_sound` 及 2 条性质定理 → verification.zh-CN.md#proof-iface_lexicon_builder](verification.zh-CN.md#proof-iface_lexicon_builder)

### 构建器、模块化组合与置换不变性

可复用流图片段（`Pattern`）、`PatternBuilder` 与多实例 `GraphBuilder` 均降阶为统一的 Core IR，运行期行为与回调独立于作者层组合来源（图正交性）：

1. `PatternBuilder` 编译产出合法非空 `Pattern`，或直接编译出包含至少一个自动 `IN` 入口的可执行 `Graph`；
2. 多实例组合中，某节点成为自动 `IN` 入口当且仅当它是源 `Pattern` 的零入度无概念节点且未接收任何跨实例连线；
3. 多实例组合展平并通过静态校验后，与手写等价图编译得到相同的 Core IR，在任意调度下运行结果一致；
4. 交换前两个实例并重映射跨实例信道保持图同构。

**核心性质**

- **Pattern 与独立 Graph 编译**：`PatternBuilder` 编译 `Pattern` 产出合法非空的可复用流图片段；直接编译独立 `Graph` 时额外校验至少存在一个自动 `IN` 入口，产出良类型的可执行 Core IR。

> **形式化证明**：[`OGMR.authoring_builder_and_composition_sound` 及 1 条性质定理 → verification.zh-CN.md#proof-iface_composition](verification.zh-CN.md#proof-iface_composition)

### 扩展与语法糖降阶契约

上层扩展编译成功，当且仅当它降阶为通过静态校验的合法流图并生成对应 Core IR。编译产物继承全部 Core IR 结构不变式与运行时守恒、信道及全局李雅普诺夫定理；降阶为同一流图的两种扩展在任意调度下观察等价。

> **形式化证明**：[`OGMR.extension_lowering_soundness` → verification.zh-CN.md#proof-iface_extension](verification.zh-CN.md#proof-iface_extension)

### 类型化 JSON 互换与精确往返

类型化 JSON 互换模型（`JsonLexicon`、`JsonPattern`、`JsonGraph`）定义 JSON 与核心结构之间的降阶、原子替换与规范导出：

- 词法解析与结构 Schema 校验先于类型化降阶执行，失败时报告结构化 `JsonErrorCode`；
- 降阶过程解析符号引用（含外部与内联 `Pattern`、命名实例与跨实例信道）、自动继承唯一绑定测度、支持位置或命名参数、将缺失、`null` 或 `0` 带宽映射为 $+\infty$（负带宽返回 `valueOutOfRange`），并委托 Tier 0–1 核心校验器完成语义验证；
- 构建器 `LoadJson` 仅在全部语义校验通过时替换暂存状态，错误时原状态不变；
- `DumpJson` 保留测度、原始转换边、概念白名单、命名参数区间、节点顺序与内部信道，使已编译词典与合法 `Pattern` 精确往返。

**核心性质**

- **Pattern JSON 向可执行 Graph 降阶**：Pattern JSON 成功编译为可执行 `CoreGraph` 时，产物满足全部 Tier 0–1 静态与良类型不变式。
- **词典 JSON 精确往返**：任意已编译词典经规范 JSON 导出再重新加载均会成功，且测度、概念（含白名单与命名参数区间）、原始转换边与编译所得最优路由表保持一致。
- **Pattern JSON 精确往返**：任意合法 `Pattern` 经规范 JSON 导出再重新加载均会成功，且节点数、各索引位置节点定义（保持节点顺序）及完整内部信道列表保持一致。
- **模块化 Graph JSON 解析与展平**：包含外部/内联 `Pattern`、命名实例与跨实例信道的模块化 Graph JSON 降阶展平后，产物满足全部 Tier 0–1 静态与良类型不变式。
- **构建器 JSON 原子替换与回滚**：三类构建器（`LexiconBuilder`、`PatternBuilder`、`GraphBuilder`）的 `LoadJson` 满足原子替换语义：

  1. 成功时保留所属 `Context` / 词典绑定并更新暂存状态（`LexiconBuilder` 单调推进上下文 ID 计数器）；
  2. 语法、Schema 或语义错误时保持构建器原有暂存状态与 ID 分配器不变。

> **形式化证明**：[`OGMR.JsonLexicon` 及 5 条性质定理 → verification.zh-CN.md#proof-iface_json_codec](verification.zh-CN.md#proof-iface_json_codec)

---

## 4. 状态码、回调权限与输入钳制

### 4.1 状态码

| 状态码 | 语义 |
|---|---|
| `OK` | 操作成功。 |
| `INVALID_ARGUMENT` | 缺少必填输入、空名称、越界或非有限标量、$B < 0$（注：$B = 0$ 默认降阶为 $+\infty$）、负/非有限 $\Delta\tau$、跨上下文资产或活跃外部回调令牌，或哨兵 0 ID。 |
| `INVALID_STATE` | 回调令牌已过期（无论原属哪个上下文）、终态 `Execution`（`FINISHED`/`CANCELLED`），或在当前信道角色下不允许的操作。 |
| `VALIDATION_FAILED` | 词典存在套利环、次马尔可夫权重和 $> 1$、测度转换不可达、非收缩零延迟环、缺少自动 `IN` 入口，或非法 JSON 载荷。 |
| `ALREADY_EXISTS` | 同一词典命名空间内名称重复，或原子 `Import` 中不同 ID 占用相同名称。 |
| `REENTRANT_CALL` | 对正在执行适配器回调的 `Execution` 发起 `Step`/`Cancel`，或在同线程分配器回调中重入可变构建器。 |
| `NOT_FOUND` | 未知非零测度、概念、节点或实例 ID，或只读查询中符号不存在。 |
| `OUT_OF_MEMORY` | 底层内存分配器无法满足内存分配请求。 |

### 4.2 回调作用域权限矩阵

| 操作 | `IN` | `OUT(concept)` | `OUT(NONE)` | 作用域外 |
|---|---|---|---|---|
| `OpenScope.SetBandwidth` | 允许（`inChannelOpen`，默认 $+\infty$，$0$ = 持仓） | 允许（`outChannelOpen`，默认 $+\infty$，$0$ = 持仓） | 不调用（无 `outChannelOpen`） | `INVALID_STATE` |
| `OpenScope.SetOutLocus` | 允许（`inChannelOpen`） | 允许（`outChannelOpen`） | 不调用（无 `outChannelOpen`） | `INVALID_STATE` |
| `OpenScope.Close` | 允许（`inChannelOpen`，以 `BY_WORLD` 关闭） | 允许（`outChannelOpen`，导向 `REST` 并关闭） | 不调用（无 `outChannelOpen`） | `INVALID_STATE` |
| `InScope.Supply` | 允许（`inChannelStep`，钳制至 `[0, budget]`） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `INVALID_STATE` |
| `InScope.SetOutLocus` | 允许（`inChannelStep`） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `INVALID_STATE` |
| `InScope.Close` | 允许（`inChannelStep`，以 `BY_WORLD` 关闭） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `INVALID_STATE` |
| `OutScope.Consume` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（钳制至 `[0, budget]`） | 只读（不签发写上下文） | `INVALID_STATE` |
| `OutScope.AddMatch` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（有限增益 $\ge 0$） | 只读（不签发写上下文） | `INVALID_STATE` |
| `OutScope.SetOutLocus` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许 | 只读（不签发写上下文） | `INVALID_STATE` |
| `OutScope.Close` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（`outChannelStream` 解封 $q_{\text{after}}$ 并以 `BY_WORLD` 关闭；`outChannelPulse` 为返回 `OK` 的空操作） | 只读（不签发写上下文） | `INVALID_STATE` |
| `LocusSink.Write` | 允许（仅 `mergeLoci`） | 允许（仅 `mergeLoci`） | 允许（仅 `mergeLoci`） | `INVALID_STATE` |

### 4.3 输入钳制与诊断

| 输入来源 | 越界 / 非法输入 | 核心强制动作 | 诊断事件 |
|---|---|---|---|
| `IN` `inChannelOpen` 或 `OUT(concept)` `outChannelOpen` 带宽 $B_{\text{eff}}$ | `NaN`、$-\infty$ 或 $< 0$ | 钳制为 $0$（密封持仓）；$+\infty$ 与默认值保持无界 | `BANDWIDTH_CLAMPED` |
| `IN` `inChannelStep` 供给量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$（$\Delta\tau = 0$ 时为 $0$） | `SUPPLIED_CLAMPED` |
| `OUT(concept)` `outChannelPulse` / `outChannelStream` 消耗量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$ | `CONSUMED_CLAMPED` |
| 单步累计 `AddMatch` 增益 | 单步累计增益和 $\sum g_k > 1$ | 按比例归一化至总和为 $1$，保持两两比值不变 | `MATCH_GAIN_CLAMPED` |
| 同步级联 / 因果波激活次数 | 达到 `maxActivationsPerStep` 且仍有未完成任务 | 剩余就绪令牌与 LIF 节点保留至下一步 | `ACTIVATION_LIMIT_HIT` |

### 4.4 非重入与令牌隔离

#### 按执行实例非重入保护

非重入限制通过按 `Execution` 维护的活跃回调调用栈动态执行：

1. 任意嵌套深度（含 `A → B → A`）下，对处于活跃回调栈中的实例调用 `Step`（优先于负步长检查）或 `Cancel` 均返回 `REENTRANT_CALL` 且不修改状态；`Release` 为空操作；
2. 不在活跃回调栈中的其他执行实例不受阻塞；
3. 退出回调帧时恢复调用栈与活跃作用域集合，作用域编号单调递增不回退。

**核心性质**

- **嵌套重入保护与作用域令牌过期**：受保护回调派发帧在任意嵌套深度下保持三条隔离性质：

  - 退出 `inChannelOpen`、`outChannelOpen`、`inChannelStep`、`outChannelPulse`、`outChannelStream` 或 `mergeLoci` 回调帧时恢复活跃栈、推进单调作用域编号，并立即使该帧签发的作用域令牌失效（只读 `OUT(NONE)` 不签发写令牌，`outChannelPulse` 的 `Close` 不改变关闭状态）；
  - 即使外层或深层嵌套回调保存了 `OpenScope`、`InScope`、`OutScope` 或 `LocusSink` 令牌，在退出原帧后或后续任意回调帧内使用均返回 `INVALID_STATE`；
  - 在 `A → B → A` 嵌套回调中封锁 `A` 与 `B` 的控制重入，同时允许控制其他实例 `C`。

> **形式化证明**：[`OGMR.ApiContract.api_perRun_nonReentrancy_guard` 及 1 条性质定理 → verification.zh-CN.md#proof-iface_reentrancy](verification.zh-CN.md#proof-iface_reentrancy)

#### 作用域回调权限与信道角色限制

四组作用域令牌（`OpenScope`、`InScope`、`OutScope`、`LocusSink`）按回调种类限制十一项作用域操作：

1. 已过期令牌与未提供写令牌：所有操作均返回 `INVALID_STATE`；
2. `OpenScope`（`inChannelOpen` / `outChannelOpen`）：允许 `SetBandwidth`、`SetOutLocus` 与 `Close`；`OUT(NONE)` 不触发 `outChannelOpen`；
3. `InScope`（`inChannelStep`）：允许 `Supply`、`SetOutLocus` 与 `Close`；
4. `OutScope`（`outChannelPulse` / `outChannelStream`）：在 `OUT(concept)` 上允许 `Consume`、非负 `AddMatch`（负增益返回 `INVALID_ARGUMENT`）、`SetOutLocus` 与 `Close`（其中 `outChannelPulse` 的 `Close` 为返回 `OK` 的纯空操作，`outChannelStream` 的 `Close` 解封剩余缓冲并以 `BY_WORLD` 关闭）；在只读 `OUT(NONE)` 上不签发写令牌；
5. `LocusSink`（`mergeLoci`）：仅在活跃 `mergeLoci` 帧内允许 `Write`。

**核心性质**

- **跨上下文回调令牌隔离**：来自不同 `Context` 的活跃作用域令牌（`active = true`）在全部十一项操作上均返回 `INVALID_ARGUMENT`，即使局部作用域编号恰好相同也不影响目标上下文的活跃帧；已过期令牌（`active = false`）无论原属哪个上下文均返回 `INVALID_STATE`。

> **形式化证明**：[`OGMR.ApiContract.scoped_callback_firewall_exact` 及 1 条性质定理 → verification.zh-CN.md#proof-iface_scoped_tokens](verification.zh-CN.md#proof-iface_scoped_tokens)

---

## 5. 语言绑定投影准则

将 Tier 2 投影到具体宿主语言绑定时，须满足以下四条规则：

1. **保留核心最小接口语义**：保留无回调 `Execution.Create`/`Release`、在 `Step`/`Cancel` 按次接收世界状态的无状态不可变 `Adapter`、值类型 `ChannelId`（`0` 表示无信道）、按执行实例非重入与全部 8 个抽象状态码。
2. **保持图正交性**：禁止向适配器回调暴露 `Pattern` 实例 ID、节点 ID 或内部图拓扑，并保持上游 `inLocus` 与世界自有 `outLocus` 隔离（$x_{\text{in}} \perp x_{\text{out}}$）。
3. **规范 JSON 互换与原子加载**：将 `LoadJson` 实现为暂存构建器上的原子替换，将 `DumpJson` 实现为保持词典与 `Pattern` 精确往返的规范导出；语法与 Schema 错误不得修改构建器状态。
4. **扩展先证后加**：新增任何简化构建器、领域语法糖或数据加载器时，须先证明 `extension_lowering_soundness`，再暴露公开 API。

> **原生绑定**：覆盖 v1.0.0 核心的原生二进制 ABI 投影见 [c-api.zh-CN.md](c-api.zh-CN.md)。

---

## 6. 形式化验证与宿主 TCB

Tier 2 抽象接口的核心不变式均由 Lean 4 定理证明；其余 `13` 项宿主运行时边界义务（分配失败、并发线程安全、回调栈帧生命周期以及 JSON 词法/Schema 校验）列为受审 TCB。

- [Tier 2 宿主接口 TCB 清单 → verification.zh-CN.md#tcb-tier2](verification.zh-CN.md#tcb-tier2)
- [Tier 2 表格证明追溯 → verification.zh-CN.md#backing-interface](verification.zh-CN.md#backing-interface)

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.0.0`；基础公理：`propext`, `Classical.choice`, `Quot.sound`）从 Lean 4 形式化源码自动生成。*
