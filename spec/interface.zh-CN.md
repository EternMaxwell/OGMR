# OGMR 抽象接口与扩展规范（v0.9.0）

> Tier 2（语言无关接口规范）——对象模型、作者层抽象、回调防火墙与扩展 API 降阶准则

本文档定义**语言无关**的 OGMR 抽象接口规范，用于指导 C11、C++23、Rust、Python 等具体语言绑定以及未来各类简化/语法糖扩展 API 的设计与验证。

具体 C11 头文件签名与 64 位二进制 ABI 投影请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。

## 目录

- [1. 核心最小接口、作者层扩展与非核心模块划分](#1-核心最小接口作者层扩展与非核心模块划分)
- [2. 抽象对象模型、所有权与多 Run 并发隔离](#2-抽象对象模型所有权与多-run-并发隔离)
- [3. 作者层抽象与扩展 API 降阶完备性](#3-作者层抽象与扩展-api-降阶完备性)
- [4. 抽象状态码、回调防火墙与数值消毒契约](#4-抽象状态码回调防火墙与数值消毒契约)
- [5. 语言绑定投影准则](#5-语言绑定投影准则)

---

## 1. 核心最小接口、作者层扩展与非核心模块划分

许多面向工程便利的抽象（如 `Pattern`、`Composition`、`LexiconImport` 及未来语法糖）在纯数学核心理论中并不存在。本节清晰划分最小核心接口、经 Lean 证明的标准作者扩展、未来语法糖准入准则，以及暂缓的 JSON 与只读查询扩展。

| 接口层级 | 覆盖能力 | 稳定性与 Lean 验证要求 |
|---|---|---|
| **核心最小接口（Core Minimal）** | `Context`、`Lexicon` 注册与无套利构建、直接 `FlowGraph` 编译、`Run` 生命周期（`Create`、`Step`、`Cancel`、`Release`、`GetState`）、一等 `Channel`（`GetRun`、`Wake`）以及 `Adapter` 回调与作用域令牌。 | 所有语言绑定必须实现的规范核心；进入 1.0 后保持长期稳定。 |
| **标准作者层扩展（Standard Authoring）** | 多源 `LexiconImport`（菱形幂等）、可复用 `Pattern` 子图（允许 0 个自动 `IN`）与多实例 `Composition` 连线组合。 | 经 Lean（`OGMR.Interface.Authoring`）证明无损降阶至 Core IR，运行期零来源 ID 泄露。 |
| **未来便利与领域语法糖（Future Sugar）** | 更高层构建器、批处理辅助、强类型封装及各语言惯用简化 API。 | 准入前必须在 Lean 中实例化 `extension_lowering_soundness` 证明降阶完备性。 |
| **搁置的非核心扩展（JSON 与只读查询）** | JSON 数据交换 Schema/辅助库（`ogmr_json.h`、`spec/schemas/*.json`、`spec/vectors/*.json`）以及词典/图的只读反射查询接口（如按名查 ID 与结构自省）。 | 明确不属于形式化核心；待核心定型后再以同等优先级独立纳入 Lean 形式化与生成流水线。 |

---

## 2. 抽象对象模型、所有权与多 Run 并发隔离

### 2.1 抽象对象分类与并发所有权

| 抽象对象 | 所属层 | 生命周期与并发语义 |
|---|---|---|
| `Context` | 核心 | 持有分配器策略、`maxActivationsPerStep`/`quantumEpsilon` 守卫及上下文全局测度/概念 ID 命名空间。 |
| `Lexicon` | 核心 | 不可变无套利词典，内置规范四元全源最优转换路由；支持多线程无锁共享读取。 |
| `Graph` | 核心 | 不可变已编译 Core IR 可执行图（$\ge 1$ 自动 `IN` 入口）；支持多线程无锁共享读取，由活跃 Run 内部保活。 |
| `Run` | 核心 | 单持有者可变运行时实例；零回调 `Create`/`Release`；严格按 Run 非重入。 |
| `Channel` | 核心 | 所属 `Run` 内存池持有的一等边界信道身份（`Run` 释放前始终有效；$O(1)$ 查所属 `Run`；无独立引用计数）。 |
| `OpenScope / StepScope / LocusSink` | 核心 | 仅在所属适配器回调栈帧内有效的非拥有作用域操作令牌。 |
| `Pattern` | 作者扩展 | 不可变可复用纯子图 $G = (V, E)$（允许 0 个自动 `IN` 入口）；支持多线程无锁共享读取。 |
| `Lexicon / Pattern / Composition Builders` | 作者扩展 | 单持有者可变暂存构建器，Build 后保持完整可继续复用；跨线程共享需外部同步。 |

### 2.2 形式化对象模型与多 Run 隔离契约

#### 一等内存池归属信道句柄

边界信道的一等不透明身份（`none` / `NULL` 表示空句柄，无独立引用计数）。每个边界信道分配在所属 `Run` 的内存池中，在所属 `Run` 被释放之前始终保持有效；`GetRun` 以 $O(1)$ 解析所属 `Run`，且不同并发 `Run` 分配的信道句柄永不冲突。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.ChannelHandle</code>)</summary>

```lean
structure OGMR.ChannelHandle where
  runId : Nat
  slotId : Nat
```

</details>

#### 多 Run 上下文与并发隔离

单个 `Context` 可同时承载任意多个共享同一可变宿主世界 $W$ 的并发 `Run` 实例。每个 `Run` 拥有独立执行状态、单调无碰撞的专属信道内存池及各自的 `RunInv`。针对某一 `Run` 的步进或唤醒操作绝不会读写或干扰任何其他并发 `Run` 的内部状态。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.ApiContract.MultiRunContext</code>)</summary>

```lean
structure OGMR.ApiContract.MultiRunContext {nM : Nat} {nC : Nat} {nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) (W : Type) (Locus : Type) where
  world : W
  nextRunId : Nat
  runs : List (OGMR.ApiContract.RunEntry cg Locus)
  inCallbackRunId : Option Nat
```

</details>

#### 零回调 Run 创建与销毁

`Run.Create` 与 `Run.Release` **绝不**调用任何适配器回调（包括 `openChannel`、`stepChannel`、`closeChannel`、`mergeLoci` 或 `onDiagnostic`），亦不解引用适配器上下文指针。自动 `IN` 信道于首次 `Run.Step` 时按规范拓扑序开启；若需在销毁前向开放信道派发 `CANCELLED` 关闭通知，调用方应在释放前显式调用 `Run.Cancel`。该契约彻底消除构造/析构顺序相关的重入与悬垂引用风险。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks</code>)</summary>

```lean
theorem OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : OGMR.ApiContract.MultiRunContext cg W Locus) (initLocus : Locus)
    (sourceTag runId : Nat),
    (OGMR.ApiContract.ctxCreateRun ctx initLocus sourceTag).fst.world = ctx.world ∧
      (OGMR.ApiContract.ctxReleaseRun ctx runId).world = ctx.world
```

</details>

#### 步进与唤醒的跨 Run 严格状态隔离

在多 `Run` 上下文中对任一活跃 `Run` 执行 `Step` 或 `Wake` 时，上下文级不变式（`ContextInv`）与每个 `Run` 自身的 `RunInv` 均严格保持，且所有其他并发 `Run`（`otherId ≠ targetRunId`）的状态完全不受影响。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv</code>)</summary>

```lean
theorem OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) {cg : OGMR.CoreGraph nM nC nCV}
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (ctx ctx' : OGMR.ApiContract.MultiRunContext cg W Locus) (runId : Nat) (dTau : Rat),
    OGMR.ApiContract.ContextInv ctx →
      OGMR.ApiContract.ctxStepRun clex adp cfg ctx runId dTau = Except.ok ctx' →
        OGMR.ApiContract.ContextInv ctx' ∧
          ∀ (otherId : Nat),
            otherId ≠ runId →
              OGMR.ApiContract.ctxFindLiveRun ctx' otherId =
                OGMR.ApiContract.ctxFindLiveRun ctx otherId
```

</details>

---

## 3. 作者层抽象与扩展 API 降阶完备性

所有高于核心流图的作者层构造与未来便利 API 必须满足同一黄金法则：**在编译/构建期无损降阶为通过静态校验的表面流图，运行期零来源 ID 泄露，自动继承全部 Tier 0 与 Tier 1 守恒性质**。

### 概念参数区间与编译期钳制

概念参数的值域为闭非空实数区间 $[\text{lo}, \text{hi}] \subseteq [-\infty, +\infty]$，允许单侧或双侧无界端点。当图节点传入有限参数值时，构建/编译阶段将每个参数值确定性地钳制至对应概念已校验的 `ParamRange` 内。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.ParamRange</code>)</summary>

```lean
structure OGMR.ParamRange where
  lo : Option Rat
  hi : Option Rat
```

</details>

### 多源词典导入与菱形幂等合并

跨领域词典作者层通过将同一 `Context` 下的独立词典导入合并构建器并补充桥接转换边来完成组合：

- **菱形导入幂等**：经由多条依赖分支重复导入同一词典（因而携带相同上下文唯一 ID）为严格幂等合并；
- **命名冲突原子拒绝**：同一命名空间（测度或概念）内若出现不同 ID 占用相同 UTF-8 名称，导入原子失败并返回 `ALREADY_EXISTS`，构建器保持原状不变；
- **跨上下文隔离**：导入不同 `Context` 的词典明确返回 `INVALID_ARGUMENT`。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.lexiconBuilderImport_diamond_idempotent</code>)</summary>

```lean
theorem OGMR.lexiconBuilderImport_diamond_idempotent :
  ∀ (dst base merged : OGMR.LexiconBuilderState),
    OGMR.lexiconBuilderImport dst base = Except.ok merged →
      OGMR.WellFormedBuilder merged →
        (∀ (m1 : OGMR.RawMeasureDef),
            m1 ∈ merged.measures →
              ∀ (m2 : OGMR.RawMeasureDef),
                m2 ∈ base.measures → m1.id = m2.id → m1.name = m2.name) →
          (∀ (c1 : OGMR.RawConceptDef),
              c1 ∈ merged.concepts →
                ∀ (c2 : OGMR.RawConceptDef),
                  c2 ∈ base.concepts → c1.id = c2.id → c1.name = c2.name) →
            OGMR.lexiconBuilderImport merged base = Except.ok merged
```

</details>

### 模块化模式与组合的无损展平透明性

可复用模块化子图（`Pattern`，允许零个自动 `IN` 入口）与多实例组合（`Composition`）属于纯作者层抽象，在编译期无损展平为一张纯 Core IR 图，运行期零额外开销、零来源标识（`instanceId`/`nodeId`）泄露。将任意独立 `Pattern` 包装为单实例无连线 `Composition` 后，所得 Core IR 与任意世界、适配器、配置及调度下的运行轨迹完全恒等。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.composition_single_instance_runtime_equiv</code>)</summary>

```lean
theorem OGMR.composition_single_instance_runtime_equiv :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (p : OGMR.Pattern nM nC nV),
    OGMR.validateGraph clex p.toFlowGraph = true →
      ∀ {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
        (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
        (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
        have comp := { instances := [{ nV := nV, pattern := p }], wires := [] };
        ∀ (cg : OGMR.CoreGraph nM nC (2 * OGMR.compTotalNodes comp.instances)),
          OGMR.compileComposition clex comp = some cg →
            have rComp :=
              OGMR.runStepsCore clex cg adp cfg
                (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
            have rDir :=
              OGMR.runStepsCore clex (OGMR.lowerGraph clex p.toFlowGraph) adp cfg
                (OGMR.createRunCore (OGMR.lowerGraph clex p.toFlowGraph) w0 initLocus
                  sourceTag runId)
                schedule;
            rComp.world = rDir.world
```

</details>

### 扩展与语法糖 API 降阶完备性契约

任何更高层的作者抽象、领域语法糖或未来的数据交换加载器，只要将其外部表示 `ext` 降阶为通过 `validateGraph` 校验的表面流图 `FlowGraph`，即自动继承全部 Core IR 结构不变式（`CoreGraphValid`、`CoreGraphWellTyped`）与全部运行时守恒及信道不变式（`RunInv`、`ChannelIdInv`），在任意世界、适配器、配置与调度下均零来源 ID 泄露，且无需修改已冻结的核心数学层。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.extension_lowering_soundness</code>)</summary>

```lean
theorem OGMR.extension_lowering_soundness :
  ∀ {nM nC nV : Nat} {Ext : Type} (clex : OGMR.CompiledLexicon nM nC)
    (lowerExt : Ext → Option (OGMR.FlowGraph nM nC nV)) (ext : Ext)
    (g : OGMR.FlowGraph nM nC nV),
    lowerExt ext = some g →
      OGMR.validateGraph clex g = true →
        ∀ {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
          (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
          (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
          have cg := OGMR.lowerGraph clex g;
          have rFinal :=
            OGMR.runStepsCore clex cg adp cfg
              (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
          OGMR.CoreGraphValid cg ∧
            OGMR.CoreGraphWellTyped clex cg ∧
              OGMR.RunInv cg rFinal.run ∧ OGMR.ChannelIdInv rFinal.run
```

</details>

---

## 4. 抽象状态码、回调防火墙与数值消毒契约

任何语言绑定在向宿主适配器暴露回调入口时，均必须强制实施以下状态码判别、按 Run 非重入保护、作用域权限矩阵、不可拒绝 `OUT(NONE)` 防火墙以及非有限/越界数值消毒。

### 4.1 语言无关状态结果集

| 状态码 | 规范语义 |
|---|---|
| `OK` | 操作成功。 |
| `INVALID_ARGUMENT` | 缺少必填输入、空名称、越界或非有限标量、$B \le 0$、负/非有限 $\Delta\tau$、跨上下文资产或哨兵 0 ID。 |
| `INVALID_STATE` | 回调令牌已过期、终态 `Run`（`FINISHED`/`CANCELLED`）、信道已关闭，或在 `IN` / 终端 `OUT(NONE)` 上调用受限操作。 |
| `VALIDATION_FAILED` | 词典存在套利环、次马尔可夫权重和 $> 1$、测度转换不可达、非压缩零延迟环，或缺少自动 `IN` 入口。 |
| `ALREADY_EXISTS` | 同一词典命名空间内名称重复，或原子 `Import` 中不同 ID 占用相同名称。 |
| `REENTRANT_CALL` | 在某 `Run` 正在执行适配器回调期间对其自身发起 `Step`、`Cancel` 或 `Wake`。 |
| `NOT_FOUND` | 未知非零测度、概念、节点或实例 ID（或查询扩展中未找到符号）。 |
| `OUT_OF_MEMORY` | 底层内存分配器无法满足内存分配请求。 |

### 4.2 回调栈帧作用域权限矩阵

| 抽象操作 | `IN` 信道 | `OUT(concept)` 信道 | 终端 `OUT(NONE)` | 回调作用域外 |
|---|---|---|---|---|
| `OpenScope.SetLocus` | 允许 | 允许 | `INVALID_STATE` | `INVALID_STATE` |
| `OpenScope.Close` | 允许（以 `BY_WORLD` 关闭） | 允许（跳过 step 直交 `REST`） | `INVALID_STATE` | `INVALID_STATE` |
| `StepScope.SetLocus` | 允许 | 允许 | `INVALID_STATE` | `INVALID_STATE` |
| `StepScope.AddMatch` | `INVALID_STATE` | 允许（有限增益 $\ge 0$） | `INVALID_STATE` | `INVALID_STATE` |
| `StepScope.Close` | 允许（以 `BY_WORLD` 关闭） | 允许（解封 $q_{\text{after}}$） | `INVALID_STATE` | `INVALID_STATE` |
| `LocusSink.Write` | 不适用（仅 `mergeLoci`） | 不适用（仅 `mergeLoci`） | 不适用（仅 `mergeLoci`） | `INVALID_STATE` |

### 4.3 数值消毒与诊断事件防火墙

| 外部输入来源 | 越界 / 非法值 | 核心强制动作 | 抽象诊断事件 |
|---|---|---|---|
| `openChannel` 返回有效带宽 $B_{\text{eff}}$ | `NaN` 或 $< 0$ | 钳制为 $0$（自动 `IN` 立即以 `BY_WORLD` 关闭） | `BANDWIDTH_CLAMPED` |
| `IN` `stepChannel` 返回供给量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$ | `SUPPLIED_CLAMPED` |
| `OUT(concept)` `stepChannel` 返回消耗量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$ | `CONSUMED_CLAMPED` |
| 单步累计 `AddMatch` 增益 | 同拍增益和 $\sum g_k > 1$ | 按比例归一化使总和为 $1$，保持两两比值不变 | `MATCH_GAIN_CLAMPED` |
| 同步级联 / 波推进激活次数 | 达到 `maxActivationsPerStep` 上限 | 剩余就绪令牌与 LIF 节点完好顺延至下一拍 | `ACTIVATION_LIMIT_HIT` |

### 4.4 形式化非重入与防火墙定理

#### 按 `Run` 作用域的非重入防护

非重入限制按单个 `Run` 实例强制执行：在某 `Run` 正在执行适配器回调期间，若回调内部针对**同一个** `Run` 调用 `Step`、`Cancel` 或 `Wake`，核心无条件返回 `REENTRANT_CALL` 且不修改任何状态；针对**其他不同** `Run` 的调用完全独立。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.ApiContract.api_channelWake_reentrant_sameRun_rejected</code>)</summary>

```lean
theorem OGMR.ApiContract.api_channelWake_reentrant_sameRun_rejected :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : OGMR.ApiContract.MultiRunContext cg W Locus) (ch : OGMR.ChannelHandle),
    ch.slotId ≠ 0 →
      ctx.inCallbackRunId = some ch.runId →
        OGMR.ApiContract.ctxChannelWake ctx (some ch) =
          Except.error OGMR.ApiStatus.reentrantCall
```

</details>

#### 运行时状态校验与终态拒绝契约

全部运行时入口在修改状态或触发任何适配器回调前执行严格状态码判别：

- 传入非法步长（$\Delta\tau < 0$、非有限浮点）或空/非法句柄，返回 `INVALID_ARGUMENT`；
- 对已进入 `FINISHED` 或 `CANCELLED` 的终态 `Run` 调用 `Step`、`Cancel` 或 `Wake`，无副作用地返回 `INVALID_STATE`；
- 在 `ACTIVE` `Run` 上调用 `Wake`，当且仅当目标句柄对应尚未关闭的 `IN` 或 `OUT(concept)` 信道时成功，否则返回 `INVALID_STATE`。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.engine_status_checks_exact</code>)</summary>

```lean
theorem OGMR.engine_status_checks_exact :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg W Locus),
    (∀ (dTau : Rat),
        dTau < 0 →
          OGMR.stepRunChecked clex cg adp cfg vr dTau =
            Except.error OGMR.ApiStatus.invalidArgument) ∧
      (vr.run.status = OGMR.RunStatus.active →
          ∀ (dTau : Rat),
            0 ≤ dTau →
              OGMR.stepRunChecked clex cg adp cfg vr dTau =
                Except.ok (OGMR.stepRunCore clex cg adp cfg vr dTau)) ∧
        (vr.run.status = OGMR.RunStatus.active →
            OGMR.cancelRunChecked cg adp vr = Except.ok (OGMR.cancelRunCore cg adp vr)) ∧
          OGMR.wakeChannelChecked vr none = Except.error OGMR.ApiStatus.invalidArgument ∧
            (vr.run.status = OGMR.RunStatus.active →
              ∀ (ch : OGMR.ChannelHandle),
                ch.slotId ≠ 0 →
                  ch.runId = vr.run.runId →
                    OGMR.wakeChannelChecked vr (some ch) =
                      if OGMR.isOpenWakeTarget vr.run ch.slotId = true then
                        Except.ok (OGMR.wakeChannelCore vr ch)
                      else Except.error OGMR.ApiStatus.invalidState)
```

</details>

#### 已关闭信道与终端耗散汇的内存池安全拒绝

由于每个 `Channel` 均分配在所属 `Run` 的内存池中，已关闭信道与终端 `OUT(NONE)` 耗散汇的句柄在 `Run` 释放前始终保持有效。对其调用 `Wake` 安全返回 `INVALID_STATE`，绝不产生释放后使用（UAF）未定义行为。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState</code>)</summary>

```lean
theorem OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (ctx : OGMR.ApiContract.MultiRunContext cg W Locus) (ch : OGMR.ChannelHandle)
    (e : OGMR.ApiContract.RunEntry cg Locus),
    ch.slotId ≠ 0 →
      ctx.inCallbackRunId ≠ some ch.runId →
        OGMR.ApiContract.ctxFindLiveRun ctx ch.runId = some e →
          e.state.status ≠ OGMR.RunStatus.active ∨
              OGMR.isOpenWakeTarget e.state ch.slotId = false →
            OGMR.ApiContract.ctxChannelWake ctx (some ch) =
              Except.error OGMR.ApiStatus.invalidState
```

</details>

#### 不可拒绝终端耗散汇回调防火墙

终端 `OUT(NONE)` 信道（`conceptId = none`）构成**不可拒绝的耗散防火墙**：核心完全忽略适配器在 `openChannel` 或 `stepChannel` 中返回的任意原始数值，将全部耗散测度计入未处理账本；在接口层面，针对终端 `OUT(NONE)` 信道调用 `OpenScope.SetLocus`、`OpenScope.Close`、`StepScope.SetLocus`、`StepScope.AddMatch`、`StepScope.Close` 或 `Channel.Wake` 均严格返回 `INVALID_STATE`。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.engine_unhandled_unrefusable_firewall</code>)</summary>

```lean
theorem OGMR.engine_unhandled_unrefusable_firewall :
  ∀ {nM nC : Nat} {W1 W2 Locus : Type} (adp1 : OGMR.Adapter nM nC W1 Locus) (w1 : W1)
    (adp2 : OGMR.Adapter nM nC W2 Locus) (w2 : W2) (nextId : Nat)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat)
    (locus : Locus) (persistKey : Option OGMR.UnhandledKey) (srcTag : optParam Nat 0)
    (runId : optParam Nat 1),
    have r1 :=
      OGMR.emitUnhandled adp1 w1 nextId chs m dTau amt locus persistKey srcTag runId;
    have r2 :=
      OGMR.emitUnhandled adp2 w2 nextId chs m dTau amt locus persistKey srcTag runId;
    r1.snd.fst = r2.snd.fst ∧
      List.map
          (fun u =>
            (u.channelId, u.key, u.measureId, u.fedThisTick, u.closed, u.pendingAmt,
              u.pendingDt))
          r1.snd.snd =
        List.map
          (fun u =>
            (u.channelId, u.key, u.measureId, u.fedThisTick, u.closed, u.pendingAmt,
              u.pendingDt))
          r2.snd.snd
```

</details>

---

## 5. 语言绑定投影准则

编写任意宿主语言绑定（如 C11、C++23、Rust 或 Python）时必须遵守以下投影准则：

1. **忠实投影核心最小接口**：保留零回调 `Run.Create`/`Release`、一等内存池归属 `Channel`、按 `Run` 非重入与全部 8 个抽象状态结果；
2. **严守图正交性**：禁止向适配器回调暴露 `Pattern` 实例 ID、节点 ID 或图拓扑结构；
3. **扩展先证后加**：新增任何简化构建器、批处理语法糖或数据加载器时，先在 `formal/OGMR/Interface/` 证明其降阶满足 `extension_lowering_soundness`，再同步投影到绑定层；
4. **参考绑定**：C11 权威参考绑定与 64 位二进制 ABI 见 [c-api.zh-CN.md](c-api.zh-CN.md)。JSON 数据交换与只读词典/图查询接口暂缓，待核心锁定后作为独立扩展规范纳入 Lean 验证。

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`）直接反射已编译的 Lean 4 四层内核环境自动生成（基础公理集合：`propext`, `Classical.choice`, `Quot.sound`）。*
