# OGMR 抽象接口与扩展规范（v0.9）

> Tier 2（语言无关接口规范 · 显式宿主 TCB）——对象模型、作者层抽象、回调防火墙与扩展 API 降阶准则

本文档定义**语言无关**的 OGMR 抽象接口规范，用于指导各类宿主语言绑定以及未来各类简化/语法糖扩展 API 的设计与验证，并以 CompCert 风格明确列出全部宿主边界 TCB 义务。

具体参考原生二进制 ABI 投影请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。

## 目录

- [1. 核心最小接口、作者层扩展与非核心模块划分](#1-核心最小接口作者层扩展与非核心模块划分)
- [2. 抽象对象模型、所有权与多 Run 并发隔离](#2-抽象对象模型所有权与多-run-并发隔离)
- [3. 作者层抽象与扩展 API 降阶完备性](#3-作者层抽象与扩展-api-降阶完备性)
- [4. 抽象状态码、回调防火墙与数值消毒契约](#4-抽象状态码回调防火墙与数值消毒契约)
- [5. 语言绑定投影准则](#5-语言绑定投影准则)
- [6. 宿主接口层受审 TCB 边界清单](#6-宿主接口层受审-tcb-边界清单)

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

| 抽象对象 | 所属层 | 生命周期与并发语义 | 形式化支撑 |
|---|---|---|---|
| `Context` | 核心 | 持有分配器策略、`maxActivationsPerStep`/`quantumEpsilon` 守卫及上下文全局测度/概念 ID 命名空间。 | `api_createRun_preserves_contextInv`; TCB（门禁 4（宿主一致性测试套件）） |
| `Lexicon` | 核心 | 不可变无套利词典，内置规范四元全源最优转换路由；支持多线程无锁共享读取。 | `validateLexicon_sound`; `compileApsp_canonical_optimal_and_invariant`; TCB（门禁 4（宿主一致性测试套件）） |
| `Graph` | 核心 | 不可变已编译 Core IR 可执行图（$\ge 1$ 自动 `IN` 入口）；支持多线程无锁共享读取，由活跃 Run 内部保活。 | `lowerGraph_wellTyped`; TCB（门禁 4（宿主一致性测试套件）） |
| `Run` | 核心 | 单持有者可变运行时实例；零回调 `Create`/`Release`；严格按 Run 非重入。 | `api_createRun_and_releaseRun_zero_callbacks`; `api_perRun_nonReentrancy_guard`; TCB（门禁 4（宿主一致性测试套件）） |
| `Channel` | 核心 | 所属 `Run` 内存池持有的一等边界信道身份（`Run` 释放前始终有效；$O(1)$ 查所属 `Run`；无独立引用计数）。 | `channelHandle_disjoint_across_runs`; `api_channelGetRun_exact`; TCB（门禁 4（宿主一致性测试套件）） |
| `OpenScope / StepScope / LocusSink` | 核心 | 非拥有作用域令牌仅在签发上下文的所属适配器回调栈帧内有效。 | `scoped_callback_firewall_exact`; `api_cross_context_token_isolation`; `api_guardedDispatch_reentrancy_and_scope_lifetime`; TCB（门禁 4（宿主一致性测试套件）） |
| `Pattern` | 作者扩展 | 不可变可复用纯子图 $G = (V, E)$（允许 0 个自动 `IN` 入口）；支持多线程无锁共享读取。 | `patternBuilderBuild_sound`; TCB（门禁 4（宿主一致性测试套件）） |
| `Lexicon / Pattern / Composition Builders` | 作者扩展 | 单持有者可变暂存构建器，Build 后保持完整可继续复用；跨线程共享需外部同步。 | `builders_status_matrix_sound`; `lexiconBuilder_import_and_build_sound` |

### 2.2 形式化对象模型与多 Run 隔离契约

#### 多 Run 上下文与并发隔离

共享令牌的上下文须使用不同的标识。同线程分配器回调重入可变构建器时返回 `REENTRANT_CALL`。单个 `Context` 可同时承载任意多个共享同一可变宿主世界 $W$ 的异构并发 `Run` 实例（各自拥有独立词典、图、适配器与配置）。每个 `Run` 持有独立执行状态、单调无碰撞信道内存池与各自的 `RunInv`，并由上下文维护按 `Run` 追踪的活跃回调栈 `activeCallbackRuns`。

**已验证性质（Lean 4 定理）**

- **零回调 Run 创建与销毁** (`OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks`)：`Run.Create` 与 `Run.Release` **绝不**调用任何适配器回调且绝不修改宿主世界 $W$；创建与释放（含 0 哨兵空操作）均严格保持 `ContextInv` 且不干扰任何其他并发 `Run`。自动 `IN` 信道于首次 `Run.Step` 开启；若需 `CANCELLED` 通知须在释放前显式调用 `Run.Cancel`。
- **跨 Run 状态隔离与终态守卫** (`OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv`)：对任一活跃 `Run` 执行 `Step`、`Cancel` 或 `Wake` 均严格保持 `ContextInv` 与每个 `Run` 的 `RunInv`，完全不触碰任何其他并发 `Run`；`Wake` 绝不修改 `world`；`Cancel` 立即将 `Run.GetState` 转入 `CANCELLED`；通过重入与参数检查后，终态（`FINISHED` / `CANCELLED`）`Run` 拒绝 `Step` 与 `Cancel` 并返回 `INVALID_STATE`。
- **`Run.GetState` 对哨兵、已释放与活跃 Run 的精确语义** (`OGMR.ApiContract.api_runGetState_exact`)：`Run.GetState` 对哨兵 `0` 或任意不存在/已释放的 `Run` ID 统一返回 `FINISHED`，对任意存活 `Run` 精确返回其当前生命周期状态（`ACTIVE`、`FINISHED` 或 `CANCELLED`）。
- **经 `Channel.GetRun` 直接投影所属 Run** (`OGMR.ApiContract.api_channelGetRun_exact`)：`Channel.GetRun` 对空哨兵或来自其他上下文的句柄返回 `none`，对本上下文的句柄无需扫描上下文即直接投影其所属 `runId`（具体宿主绑定将常数时间 $O(1)$ 查找与内存池有效性作为受审 TCB 义务加以保证）。
- **跨上下文的信道身份** (`OGMR.ApiContract.channelHandle_disjoint_across_contexts`)：即使两个内存池分配相同的运行编号和槽位编号，不同的上下文编号也能区分句柄。
- **零哨兵、负步长与缺失 Run 控制守卫** (`OGMR.ApiContract.api_stepRun_cancelRun_guards_complete`)：`ctxStepRun` 与 `ctxCancelRun` 对零哨兵返回 `INVALID_ARGUMENT`，非重入下的负 $\Delta\tau$ 返回 `INVALID_ARGUMENT`，对非零标识先检查重入（`REENTRANT_CALL`），再检查参数（`INVALID_ARGUMENT`），通过后才对缺失或已释放的 Run 返回 `INVALID_STATE`。构建器查询未知非零资产标识时返回 `NOT_FOUND`。

<details>
<summary>形式化 Lean 4 规范（结构 <code>OGMR.ApiContract.MultiRunContext</code> + 6 条已证明性质定理）</summary>

```lean
structure OGMR.ApiContract.MultiRunContext (W : Type) (Locus : Type) where
  contextId : Nat
  world : W
  nextRunId : Nat
  runs : List (OGMR.ApiContract.RunEntry W Locus)
  activeCallbackRuns : List Nat
  nextScopeId : Nat
  activeScopeIds : List Nat
```

```lean
theorem OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks :
  ∀ {nM nC nCV : Nat} {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus)
    (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (initLocus : Locus)
    (sourceTag runId : Nat),
    OGMR.ApiContract.ContextInv ctx →
      (OGMR.ApiContract.ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).fst.world =
          ctx.world ∧
        OGMR.ApiContract.ContextInv
            (OGMR.ApiContract.ctxCreateRun ctx clex cg adp cfg initLocus sourceTag).fst ∧
          (OGMR.ApiContract.ctxReleaseRun ctx runId).world = ctx.world ∧
            OGMR.ApiContract.ContextInv (OGMR.ApiContract.ctxReleaseRun ctx runId)
```

```lean
theorem OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv :
  ∀ {W Locus : Type} [inst : DecidableEq Locus],
    (∀ (ctx ctx' : OGMR.ApiContract.MultiRunContext W Locus) (runId : Nat) (dTau : Rat),
        OGMR.ApiContract.ContextInv ctx →
          OGMR.ApiContract.ctxStepRun ctx runId dTau = Except.ok ctx' →
            OGMR.ApiContract.ContextInv ctx' ∧
              ∀ (otherId : Nat),
                otherId ≠ runId →
                  OGMR.ApiContract.ctxFindLiveRun ctx' otherId =
                    OGMR.ApiContract.ctxFindLiveRun ctx otherId) ∧
      (∀ (ctx ctx' : OGMR.ApiContract.MultiRunContext W Locus) (runId : Nat),
          OGMR.ApiContract.ContextInv ctx →
            OGMR.ApiContract.ctxCancelRun ctx runId = Except.ok ctx' →
              OGMR.ApiContract.ContextInv ctx' ∧
                (∀ (otherId : Nat),
                    otherId ≠ runId →
                      OGMR.ApiContract.ctxFindLiveRun ctx' otherId =
                        OGMR.ApiContract.ctxFindLiveRun ctx otherId) ∧
                  OGMR.ApiContract.ctxRunGetState ctx' runId = OGMR.RunStatus.cancelled) ∧
        (∀ (ctx ctx' : OGMR.ApiContract.MultiRunContext W Locus)
            (ch : OGMR.ChannelHandle),
            OGMR.ApiContract.ContextInv ctx →
              OGMR.ApiContract.ctxChannelWake ctx (some ch) = Except.ok ctx' →
                OGMR.ApiContract.ContextInv ctx' ∧
                  ctx'.world = ctx.world ∧
                    ∀ (otherId : Nat),
                      otherId ≠ ch.runId →
                        OGMR.ApiContract.ctxFindLiveRun ctx' otherId =
                          OGMR.ApiContract.ctxFindLiveRun ctx otherId) ∧
          ∀ (ctx : OGMR.ApiContract.MultiRunContext W Locus) (runId : Nat) (dTau : Rat)
            (e : OGMR.ApiContract.RunEntry W Locus),
            runId ≠ 0 →
              ¬dTau < 0 →
                ¬runId ∈ ctx.activeCallbackRuns →
                  OGMR.ApiContract.ctxFindLiveRun ctx runId = some e →
                    e.state.status ≠ OGMR.RunStatus.active →
                      OGMR.ApiContract.ctxStepRun ctx runId dTau =
                          Except.error OGMR.ApiStatus.invalidState ∧
                        OGMR.ApiContract.ctxCancelRun ctx runId =
                          Except.error OGMR.ApiStatus.invalidState
```

```lean
theorem OGMR.ApiContract.api_runGetState_exact :
  ∀ {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    OGMR.ApiContract.ctxRunGetState ctx 0 = OGMR.RunStatus.finished ∧
      (∀ (rid : Nat),
          OGMR.ApiContract.ctxFindLiveRun ctx rid = none →
            OGMR.ApiContract.ctxRunGetState ctx rid = OGMR.RunStatus.finished) ∧
        ∀ (rid : Nat) (e : OGMR.ApiContract.RunEntry W Locus),
          rid ≠ 0 →
            OGMR.ApiContract.ctxFindLiveRun ctx rid = some e →
              OGMR.ApiContract.ctxRunGetState ctx rid = e.state.status
```

```lean
theorem OGMR.ApiContract.api_channelGetRun_exact :
  ∀ {W L : Type} (ctx : OGMR.ApiContract.MultiRunContext W L) (ch : OGMR.ChannelHandle),
    OGMR.ApiContract.ctxChannelGetRun ctx none = none ∧
      OGMR.ApiContract.ctxChannelGetRun ctx (some ch) =
        if ch.contextId = ctx.contextId then some ch.runId else none
```

```lean
theorem OGMR.ApiContract.channelHandle_disjoint_across_contexts :
  ∀ (a b : OGMR.ChannelHandle), a.contextId ≠ b.contextId → a ≠ b
```

```lean
theorem OGMR.ApiContract.api_stepRun_cancelRun_guards_complete :
  ∀ {W Locus : Type} [inst : DecidableEq Locus]
    (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    (∀ (dTau : Rat),
        OGMR.ApiContract.ctxStepRun ctx 0 dTau =
          Except.error OGMR.ApiStatus.invalidArgument) ∧
      OGMR.ApiContract.ctxCancelRun ctx 0 = Except.error OGMR.ApiStatus.invalidArgument ∧
        (∀ (runId : Nat) (dTau : Rat),
            runId ≠ 0 →
              ¬runId ∈ ctx.activeCallbackRuns →
                dTau < 0 →
                  OGMR.ApiContract.ctxStepRun ctx runId dTau =
                    Except.error OGMR.ApiStatus.invalidArgument) ∧
          ∀ (runId : Nat) (dTau : Rat),
            runId ≠ 0 →
              ¬runId ∈ ctx.activeCallbackRuns →
                ¬dTau < 0 →
                  OGMR.ApiContract.ctxFindLiveRun ctx runId = none →
                    OGMR.ApiContract.ctxStepRun ctx runId dTau =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.ctxCancelRun ctx runId =
                        Except.error OGMR.ApiStatus.invalidState
```

</details>

---

## 3. 作者层抽象与扩展 API 降阶完备性

本节列出多源词典构建、可复用模式组合与未来语法糖扩展向 Core IR 无损降阶的内核验证契约。

### 多源词典构建、菱形导入与编译完备性

跨领域词典作者层通过 `lexiconBuilderImport` 合并同一上下文的独立词典并经 `lexiconBuilderBuild` 编译：

1. **跨上下文隔离**：导入不同 `Context` 的词典明确返回 `INVALID_ARGUMENT`；
2. **命名空间冲突原子拒绝**：同一命名空间（测度或概念）内若不同上下文 ID 占用相同 UTF-8 名称，导入原子失败并返回 `ALREADY_EXISTS`；
3. **菱形导入幂等**：重复导入同一源词典为严格恒等操作；
4. **规范编译完备性**：`lexiconBuilderBuild` 将稀疏上下文测度 ID 严格升序映射为稠密 `Fin nM`（保持四元第四键规范性），并保证每条边满足 `ValidEdge` 及定理 2 全局无套利估值 `IsValidValuation`；
5. **声明/导入序置换不变性**：任意排列测度、概念或转换边的声明顺序，均得到完全一致的符号索引与完全恒等的规范 `ConvRoute` 转换路由表。

*主定理：`OGMR.lexiconBuilder_import_and_build_sound`*

**已验证性质（Lean 4 定理）**

- **全构建器状态码矩阵与 Tier 0/1 校验器复用健全性** (`OGMR.builders_status_matrix_sound`)：覆盖 `LexiconBuilder`、`PatternBuilder` 与 `CompositionBuilder` 的完整状态码与校验委托证明：哨兵 `0` ID 与标量域错误（`INVALID_ARGUMENT`）严格先于存在性/越界查找（`NOT_FOUND`）；节点阈值与漏率委托 Tier 1 共享 `validNodeBasic`（允许 $\Theta = 0$ 配任意 $\gamma \ge 0$）；出口兼容性委托 `validChannelExit`；`CompositionBuilder.AddInstance` 强制跨上下文隔离；`CompositionBuilder.BuildGraph` 保证输出满足 `CoreGraphValid` 与 `CoreGraphWellTyped`。

<details>
<summary>形式化 Lean 4 证明（主定理 <code>OGMR.lexiconBuilder_import_and_build_sound</code> + 1 条附属性质定理）</summary>

```lean
theorem OGMR.lexiconBuilder_import_and_build_sound :
  (∀ (dst src : OGMR.LexiconBuilderState),
      dst.contextId ≠ src.contextId →
        OGMR.lexiconBuilderImport dst src = Except.error OGMR.ApiStatus.invalidArgument) ∧
    (∀ (dst src : OGMR.LexiconBuilderState),
        dst.contextId = src.contextId →
          (OGMR.lexiconBuilderImport dst src = Except.error OGMR.ApiStatus.alreadyExists ↔
            (∃ sm,
                sm ∈ src.measures ∧
                  ∃ dm, dm ∈ dst.measures ∧ dm.name = sm.name ∧ dm.id ≠ sm.id) ∨
              ∃ sc,
                sc ∈ src.concepts ∧
                  ∃ dc, dc ∈ dst.concepts ∧ dc.name = sc.name ∧ dc.id ≠ sc.id)) ∧
      (∀ (dst base merged : OGMR.LexiconBuilderState),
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
                  OGMR.lexiconBuilderImport merged base = Except.ok merged) ∧
        (∀ (b : OGMR.LexiconBuilderState) (res : OGMR.BuiltLexicon),
            OGMR.lexiconBuilderBuild b = Except.ok res →
              (∀ (i j : Fin res.nM), ↑i < ↑j → res.mIds i < res.mIds j) ∧
                (∀ (m : OGMR.RawMeasureDef),
                    m ∈ b.measures →
                      ∃ i, res.mIds i = m.id ∧ res.clex.lexicon.measureNames i = m.name) ∧
                  (∀ (e : OGMR.ConvEdge res.nM Rat),
                      e ∈ res.clex.lexicon.converts → OGMR.ValidEdge e) ∧
                    OGMR.IsValidValuation res.clex.lexicon.converts
                      (OGMR.bf res.clex.lexicon.converts res.nM)) ∧
          ∀ (b1 b2 : OGMR.LexiconBuilderState) (res1 : OGMR.BuiltLexicon),
            b1.measures.Perm b2.measures →
              b1.concepts.Perm b2.concepts →
                b1.converts.Perm b2.converts →
                  OGMR.lexiconBuilderBuild b1 = Except.ok res1 →
                    ∃ res2,
                      OGMR.lexiconBuilderBuild b2 = Except.ok res2 ∧
                        ∃ hM hC,
                          (∀ (i : Fin res1.nM), res2.mIds (hM ▸ i) = res1.mIds i) ∧
                            (∀ (j : Fin res1.nC), res2.cIds (hC ▸ j) = res1.cIds j) ∧
                              ∀ (u v : Fin res1.nM),
                                res2.clex.routes (hM ▸ u) (hM ▸ v) =
                                  hM ▸ res1.clex.routes u v
```

```lean
theorem OGMR.builders_status_matrix_sound :
  (∀ (b : OGMR.LexiconBuilderState) (fromId toId : Nat) (rate loss : Rat),
      fromId = 0 ∨ toId = 0 ∨ OGMR.validConvEdgeParams rate loss = false →
        OGMR.lexiconBuilderAddConversion b fromId toId rate loss =
          Except.error OGMR.ApiStatus.invalidArgument) ∧
    (∀ (b : OGMR.LexiconBuilderState) (fromId toId : Nat) (rate loss : Rat),
        fromId ≠ 0 →
          toId ≠ 0 →
            OGMR.validConvEdgeParams rate loss = true →
              (b.measures.any fun m => decide (m.id = fromId)) = false ∨
                  (b.measures.any fun m => decide (m.id = toId)) = false →
                OGMR.lexiconBuilderAddConversion b fromId toId rate loss =
                  Except.error OGMR.ApiStatus.notFound) ∧
      (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC)
          (desc : OGMR.RawNodeDesc nM nC),
          OGMR.validNodeBasic desc.threshold desc.leak = false →
            OGMR.patternBuilderAddNode pb desc =
              Except.error OGMR.ApiStatus.invalidArgument) ∧
        (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC) (m : Fin nM) (leak : Rat),
            0 ≤ leak →
              OGMR.patternBuilderAddNode pb { measureId := some m, leak := leak } =
                Except.ok
                  ({ clex := pb.clex,
                      nodes := pb.nodes ++ [{ measure := m, leak := leak }],
                      edges := pb.edges },
                    pb.nodes.length + 1)) ∧
          (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC)
              (ch : OGMR.RawChannelDesc),
              ch.fromNodeId = 0 ∨
                  ch.toNodeId = 0 ∨
                    OGMR.validChannelWeight ch.weight = false ∨
                      OGMR.validInternalBandwidth ch.bandwidth = false →
                OGMR.patternBuilderAddChannel pb ch =
                  Except.error OGMR.ApiStatus.invalidArgument) ∧
            (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC)
                (ch : OGMR.RawChannelDesc),
                ch.fromNodeId ≠ 0 →
                  ch.toNodeId ≠ 0 →
                    OGMR.validChannelWeight ch.weight = true →
                      OGMR.validInternalBandwidth ch.bandwidth = true →
                        ch.fromNodeId > pb.nodes.length ∨ ch.toNodeId > pb.nodes.length →
                          OGMR.patternBuilderAddChannel pb ch =
                            Except.error OGMR.ApiStatus.notFound) ∧
              (∀ {nM1 nC1 nM2 nC2 nV : Nat} (cb : OGMR.CompositionBuilderState nM2 nC2)
                  (srcCtx : Nat) (pat : OGMR.Pattern nM1 nC1 nV)
                  (eM : Fin nM1 → Option (Fin nM2)) (eC : Fin nC1 → Option (Fin nC2)),
                  cb.contextId ≠ srcCtx →
                    OGMR.compositionBuilderAddInstance cb srcCtx pat eM eC =
                      Except.error OGMR.ApiStatus.invalidArgument) ∧
                (∀ {nM nC : Nat} (cb : OGMR.CompositionBuilderState nM nC)
                    (w : OGMR.WireDesc),
                    w.fromInstanceId = 0 ∨
                        w.fromNodeId = 0 ∨
                          w.toInstanceId = 0 ∨
                            w.toNodeId = 0 ∨
                              OGMR.validChannelWeight w.weight = false ∨
                                OGMR.validInternalBandwidth w.bandwidth = false →
                      OGMR.compositionBuilderAddWire cb w =
                        Except.error OGMR.ApiStatus.invalidArgument) ∧
                  ∀ {nM nC : Nat} (cb : OGMR.CompositionBuilderState nM nC)
                    (cg : OGMR.CoreGraph nM nC (2 * OGMR.compTotalNodes cb.instances)),
                    OGMR.compositionBuilderBuildGraph cb = Except.ok cg →
                      OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped cb.clex cg
```

</details>

### 构建器到拓扑忠实性、模块化组合与置换不变性

可复用模块化子图（`Pattern`，允许零个自动 `IN` 入口）、`PatternBuilder` 与多实例连线组合（`Composition`）无损降阶为统一 Core IR 且零来源 ID 泄露：

1. **构建器到核心完备性**：`patternBuilderBuildPattern` 产出非空合法 `Pattern`，`patternBuilderBuildGraph` 产出满足 `CoreGraphValid` 与 `CoreGraphWellTyped` 的可执行 `CoreGraph`；
2. **自动 `IN` 边界精确充要推导**：对任意多实例连线组合，解析节点成为自动 `IN` 入口**当且仅当**它既是源模式的自动 `IN` 节点且未接收任何跨实例连线；
3. **一般多实例连线组合运行等价性**：只要多实例连线组合展平并通过静态图校验，即编译出完全恒等的 `CoreGraph`，在任意世界、适配器、配置及有限调度下产生完全恒等的最终 `(world, run)` 状态；
4. **前两实例交换图同构**：交换前两个模式实例并重映射连线诱导图同构 `FlowGraphIso`。

*主定理：`OGMR.authoring_builder_and_composition_sound`*

**已验证性质（Lean 4 定理）**

- **模式与独立图构建器编译健全性** (`OGMR.patternBuilderBuild_sound`)：`patternBuilderBuildPattern` 保证产出满足 `validateModularPattern` 的非空模块化 `Pattern`（允许 0 自动 `IN`），`patternBuilderBuildGraph` 保证产出满足 `CoreGraphValid` 与 `CoreGraphWellTyped` 的非空独立可执行 `CoreGraph`。

<details>
<summary>形式化 Lean 4 证明（主定理 <code>OGMR.authoring_builder_and_composition_sound</code> + 1 条附属性质定理）</summary>

```lean
theorem OGMR.authoring_builder_and_composition_sound :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC),
    (∀ (pb : OGMR.PatternBuilderState nM nC),
        (∀ (p : OGMR.Pattern nM nC pb.nodes.length),
            OGMR.patternBuilderBuildPattern pb = Except.ok p →
              0 < pb.nodes.length ∧ OGMR.validateModularPattern pb.clex p = true) ∧
          ∀ (cg : OGMR.CoreGraph nM nC (2 * pb.nodes.length)),
            OGMR.patternBuilderBuildGraph pb = Except.ok cg →
              0 < pb.nodes.length ∧
                OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped pb.clex cg) ∧
      (∀ (comp : OGMR.Composition nM nC)
          (fg : OGMR.FlowGraph nM nC (OGMR.compTotalNodes comp.instances)),
          OGMR.flattenComposition comp = some fg →
            ∀ (instId nodeId : Nat) (v : Fin (OGMR.compTotalNodes comp.instances)),
              OGMR.compResolveEndpoint comp.instances instId nodeId = some v →
                ∃ inst hk,
                  comp.instances[instId - 1]? = some inst ∧
                    (v ∈ OGMR.autoInNodes fg ↔
                      ⟨nodeId - 1, hk⟩ ∈ OGMR.autoInNodes inst.pattern.toFlowGraph ∧
                        ∀ (w : OGMR.WireDesc),
                          w ∈ comp.wires →
                            ¬(w.toInstanceId = instId ∧ w.toNodeId = nodeId))) ∧
        (∀ (comp : OGMR.Composition nM nC)
            (manualFg : OGMR.FlowGraph nM nC (OGMR.compTotalNodes comp.instances)),
            OGMR.flattenComposition comp = some manualFg →
              OGMR.validateGraph clex manualFg = true →
                ∀ {W Locus : Type} [inst : DecidableEq Locus]
                  (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (w0 : W)
                  (initLocus : Locus) (sourceTag runId : Nat)
                  (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
                  OGMR.compileComposition clex comp =
                      some (OGMR.lowerGraph clex manualFg) ∧
                    ∀
                      (cg :
                        OGMR.CoreGraph nM nC (2 * OGMR.compTotalNodes comp.instances)),
                      OGMR.compileComposition clex comp = some cg →
                        have rComp :=
                          OGMR.runStepsCore clex cg adp cfg
                            (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
                        have rMan :=
                          OGMR.runStepsCore clex (OGMR.lowerGraph clex manualFg) adp cfg
                            (OGMR.createRunCore (OGMR.lowerGraph clex manualFg) w0
                              initLocus sourceTag runId)
                            schedule;
                        rComp.world = rMan.world ∧ rComp.run = rMan.run) ∧
          ∀ (i1 i2 : OGMR.PatternInstance nM nC)
            (rest : List (OGMR.PatternInstance nM nC)) (wires : List OGMR.WireDesc)
            (fg1 : OGMR.FlowGraph nM nC (OGMR.compTotalNodes (i1 :: i2 :: rest))),
            OGMR.flattenComposition { instances := i1 :: i2 :: rest, wires := wires } =
                some fg1 →
              ∃ fg2,
                OGMR.flattenComposition
                      { instances := i2 :: i1 :: rest,
                        wires := OGMR.swapFirstTwoWires wires } =
                    some fg2 ∧
                  OGMR.FlowGraphIso fg1 (cast ⋯ fg2) fun v =>
                    cast ⋯ (OGMR.swapFirstTwoBlock v)
```

```lean
theorem OGMR.patternBuilderBuild_sound :
  ∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC),
    (∀ (p : OGMR.Pattern nM nC pb.nodes.length),
        OGMR.patternBuilderBuildPattern pb = Except.ok p →
          0 < pb.nodes.length ∧ OGMR.validateModularPattern pb.clex p = true) ∧
      ∀ (cg : OGMR.CoreGraph nM nC (2 * pb.nodes.length)),
        OGMR.patternBuilderBuildGraph pb = Except.ok cg →
          0 < pb.nodes.length ∧
            OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped pb.clex cg
```

</details>

### 扩展与语法糖 API 降阶完备性契约

`compileExtension clex lowerExt ext` 返回 `some cg` 当且仅当存在表面流图 `g`，使 `lowerExt ext = some g`、`validateGraph clex g = true` 且 `cg = lowerGraph clex g`。编译成功后自动继承全部 Core IR 结构不变式（`CoreGraphValid`、`CoreGraphWellTyped`）与全部运行时守恒、信道与全局热力学李雅普诺夫不变式（`RunInv`、`ChannelIdInv`、`LedgerLyapunov`），且降阶到同一流图的两种扩展在任意调度下观察等价。

*主定理：`OGMR.extension_lowering_soundness`*

<details>
<summary>形式化 Lean 4 证明（定理 <code>OGMR.extension_lowering_soundness</code>）</summary>

```lean
theorem OGMR.extension_lowering_soundness :
  ∀ {nM nC nV : Nat} {Ext : Type} (clex : OGMR.CompiledLexicon nM nC)
    (lowerExt : Ext → Option (OGMR.FlowGraph nM nC nV)) {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
    (∀ (ext : Ext) (cg : OGMR.CoreGraph nM nC (2 * nV)),
        (OGMR.compileExtension clex lowerExt ext = some cg ↔
            ∃ g,
              lowerExt ext = some g ∧
                OGMR.validateGraph clex g = true ∧ cg = OGMR.lowerGraph clex g) ∧
          (OGMR.compileExtension clex lowerExt ext = some cg →
            OGMR.CoreGraphValid cg ∧
              OGMR.CoreGraphWellTyped clex cg ∧
                have rFinal :=
                  OGMR.runStepsCore clex cg adp cfg
                    (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
                OGMR.RunInv cg rFinal.run ∧
                  OGMR.ChannelIdInv rFinal.run ∧
                    OGMR.LedgerLyapunov (OGMR.bf clex.lexicon.converts nM)
                      rFinal.run.ledger)) ∧
      ∀ (ext1 ext2 : Ext),
        lowerExt ext1 = lowerExt ext2 →
          OGMR.compileExtension clex lowerExt ext1 =
              OGMR.compileExtension clex lowerExt ext2 ∧
            ∀ (cg : OGMR.CoreGraph nM nC (2 * nV)),
              OGMR.compileExtension clex lowerExt ext1 = some cg →
                ∀ (cg2 : OGMR.CoreGraph nM nC (2 * nV)),
                  OGMR.compileExtension clex lowerExt ext2 = some cg2 →
                    have r1 :=
                      OGMR.runStepsCore clex cg adp cfg
                        (OGMR.createRunCore cg w0 initLocus sourceTag runId) schedule;
                    have r2 :=
                      OGMR.runStepsCore clex cg2 adp cfg
                        (OGMR.createRunCore cg2 w0 initLocus sourceTag runId) schedule;
                    r1.world = r2.world ∧ r1.run = r2.run
```

</details>

---

## 4. 抽象状态码、回调防火墙与数值消毒契约

本节列出下述受审表项与形式化定理所规定的抽象状态码、按 Run 非重入保护、作用域权限矩阵、不可拒绝 `OUT(NONE)` 防火墙以及数值消毒规则。

### 4.1 语言无关状态结果集

| 状态码 | 规范语义 | 形式化支撑 |
|---|---|---|
| `OK` | 操作成功。 | `engine_status_checks_exact` |
| `INVALID_ARGUMENT` | 缺少必填输入、空名称、越界或非有限标量、$B \le 0$、负/非有限 $\Delta\tau$、跨上下文资产或哨兵 0 ID。 | `builders_status_matrix_sound`; `api_stepRun_cancelRun_guards_complete`; TCB（门禁 4（宿主一致性测试套件）） |
| `INVALID_STATE` | 回调令牌已过期、终态 `Run`（`FINISHED`/`CANCELLED`）、信道已关闭，或在 `IN` / 终端 `OUT(NONE)` 上调用受限操作。 | `scoped_callback_firewall_exact`; `api_channelWake_rejects_closed_and_unhandled_concrete`; `api_stepRun_and_cancelRun_terminal_rejected` |
| `VALIDATION_FAILED` | 词典存在套利环、次马尔可夫权重和 $> 1$、测度转换不可达、非压缩零延迟环，或缺少自动 `IN` 入口。 | `lexiconBuilder_import_and_build_sound`; `patternBuilderBuild_sound`; `builders_status_matrix_sound` |
| `ALREADY_EXISTS` | 同一词典命名空间内名称重复，或原子 `Import` 中不同 ID 占用相同名称。 | `lexiconBuilderImport_collision_iff`; `lexiconBuilder_import_and_build_sound` |
| `REENTRANT_CALL` | 在某 `Run` 正在执行适配器回调期间对其自身发起 `Step`、`Cancel` 或 `Wake`，或在同线程分配器回调中重入可变构建器。 | `api_perRun_nonReentrancy_guard`; `api_guardedDispatch_reentrancy_and_scope_lifetime`; TCB（门禁 4（宿主一致性测试套件）） |
| `NOT_FOUND` | 未知非零测度、概念、节点或实例 ID（或查询扩展中未找到符号）。 | `builders_status_matrix_sound` |
| `OUT_OF_MEMORY` | 底层内存分配器无法满足内存分配请求。 | TCB（门禁 4（宿主一致性测试套件）） |

### 4.2 回调栈帧作用域权限矩阵

| 抽象操作 | `IN` 信道 | `OUT(concept)` 信道 | 终端 `OUT(NONE)` | 回调作用域外 | 形式化支撑 |
|---|---|---|---|---|---|
| `OpenScope.SetLocus` | 允许 | 允许 | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `api_guardedDispatch_reentrancy_and_scope_lifetime` |
| `OpenScope.Close` | 允许（以 `BY_WORLD` 关闭） | 允许（跳过 step 直交 `REST`） | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `engine_out_openShouldClose_exact_trace_and_rest` |
| `StepScope.SetLocus` | 允许 | 允许 | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `api_guardedDispatch_reentrancy_and_scope_lifetime` |
| `StepScope.AddMatch` | `INVALID_STATE` | 允许（有限增益 $\ge 0$） | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; TCB（门禁 4（宿主一致性测试套件）） |
| `StepScope.Close` | 允许（以 `BY_WORLD` 关闭） | 允许（解封 $q_{\text{after}}$） | `INVALID_STATE` | `INVALID_STATE` | `scoped_callback_firewall_exact`; `theorem1_conservation` |
| `LocusSink.Write` | 不适用（仅 `mergeLoci`） | 不适用（仅 `mergeLoci`） | 不适用（仅 `mergeLoci`） | `INVALID_STATE` | `scoped_callback_firewall_exact`; `api_guardedDispatch_reentrancy_and_scope_lifetime` |

### 4.3 数值消毒与诊断事件防火墙

| 外部输入来源 | 越界 / 非法值 | 核心强制动作 | 抽象诊断事件 | 形式化支撑 |
|---|---|---|---|---|
| `openChannel` 返回有效带宽 $B_{\text{eff}}$ | `NaN` 或 $< 0$ | 钳制为 $0$（自动 `IN` 立即以 `BY_WORLD` 关闭） | `BANDWIDTH_CLAMPED` | `engine_diag_bandwidthClamped_on_outOpen`; `engine_openAutoInStep_exact_trace`; TCB（门禁 4（宿主一致性测试套件）） |
| `IN` `stepChannel` 返回供给量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$ | `SUPPLIED_CLAMPED` | `engine_diag_suppliedClamped_on_inStep`; `engine_diag_suppliedClamped_on_inWake`; `engine_stepInChannel_supply_cap_clamped`; TCB（门禁 4（宿主一致性测试套件）） |
| `OUT(concept)` `stepChannel` 返回消耗量 | `NaN`、$\pm\infty$、$< 0$ 或 $> \text{budget}$ | 非有限或 $< 0 \to 0$；$> \text{budget} \to \text{budget}$ | `CONSUMED_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`; `theorem1_adversarial_safety`; TCB（门禁 4（宿主一致性测试套件）） |
| 单步累计 `AddMatch` 增益 | 同拍增益和 $\sum g_k > 1$ | 按比例归一化使总和为 $1$，保持两两比值不变 | `MATCH_GAIN_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`; `engine_normalizeMatches_ratio_exact` |
| 同步级联 / 波推进激活次数 | 达到 `maxActivationsPerStep` 上限且仍有未完成波次工作 | 剩余就绪令牌与 LIF 节点完好顺延至下一拍 | `ACTIVATION_LIMIT_HIT` | `engine_diag_activationLimitHit_iff`; `engine_stage3_keepAlive_and_flush` |

### 4.4 形式化非重入与防火墙定理

#### 按 `Run` 非重入防护与受保护回调派发

非重入限制通过按 `Run` 维护的回调调用栈（`activeCallbackRuns`，由 `withCallbackGuard` 管理）动态强制执行：

1. **任意嵌套深度（含 `A → B → A`）**：对位于活跃回调栈上的任意 Run `targetId`，调用 `Step`（优先于 `dTau < 0`）、`Cancel` 或 `Wake` 均返回 `REENTRANT_CALL` 且不修改状态；`ctxReleaseRun` 受保护为空操作；
2. **跨 Run 独立性**：不在回调栈内的其他 Run 不受阻塞，可独立控制；
3. **调用栈精确恢复**：退出 `withCallbackGuard` 无条件恢复外层栈。

*主定理：`OGMR.ApiContract.api_perRun_nonReentrancy_guard`*

**已验证性质（Lean 4 定理）**

- **任意深度嵌套重入（`A → B → A`）与嵌套截留令牌作用域过期** (`OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime`)：在 `ContextInv` 下，基于结构化可任意嵌套回调程序（`CallbackProg`）的受保护回调派发帧（`dispatchOpenFrame`、`dispatchStepFrame`、`dispatchMergeFrame`）退出时保持 `ContextInv`、精确恢复 `activeCallbackRuns` 与 `activeScopeIds`，并跨任意嵌套深度严格单调推进 `nextScopeId`（结构上杜绝外层回调回滚内层作用域 ID），使返回令牌立即失效（`active = false`）；即便外层或任意深层嵌套内层回调将活跃令牌（`active = true`，满足 `ctx.nextScopeId ≤ saved.scopeId < res.1.nextScopeId`）截留至 `world` 中，退出帧后以及进入任意后续回调帧时，经上下文存活性校验的作用域操作（`ctxOpenScope*`、`ctxStepScope*`、`ctxLocusSinkWrite`）仍无条件返回 `INVALID_STATE`（杜绝外层与内层作用域 ID 复用复活）；并在 `A → B → A` 嵌套栈中同时封锁 `A` 与 `B` 而放行独立的 `C`（回调入口压栈/出栈由受审 Tier 2/3 宿主义务保证）。

<details>
<summary>形式化 Lean 4 证明（主定理 <code>OGMR.ApiContract.api_perRun_nonReentrancy_guard</code> + 1 条附属性质定理）</summary>

```lean
theorem OGMR.ApiContract.api_perRun_nonReentrancy_guard :
  ∀ {W Locus : Type} [inst : DecidableEq Locus]
    (ctx : OGMR.ApiContract.MultiRunContext W Locus) (activeRunId : Nat)
    (body : OGMR.ApiContract.CallbackProg W Locus),
    (∀ (targetId : Nat),
        targetId ∈ ctx.activeCallbackRuns →
          (targetId ≠ 0 →
              ∀ (dTau : Rat),
                OGMR.ApiContract.ctxStepRun ctx targetId dTau =
                  Except.error OGMR.ApiStatus.reentrantCall) ∧
            (targetId ≠ 0 →
                OGMR.ApiContract.ctxCancelRun ctx targetId =
                  Except.error OGMR.ApiStatus.reentrantCall) ∧
              (∀ (ch : OGMR.ChannelHandle),
                  ch.slotId ≠ 0 →
                    ch.contextId = ctx.contextId →
                      ch.runId = targetId →
                        OGMR.ApiContract.ctxChannelWake ctx (some ch) =
                          Except.error OGMR.ApiStatus.reentrantCall) ∧
                OGMR.ApiContract.ctxReleaseRun ctx targetId = ctx) ∧
      (∀ (otherRunId : Nat),
          have ctxNested :=
            { contextId := ctx.contextId, world := ctx.world, nextRunId := ctx.nextRunId,
              runs := ctx.runs,
              activeCallbackRuns := otherRunId :: activeRunId :: ctx.activeCallbackRuns,
              nextScopeId := ctx.nextScopeId, activeScopeIds := ctx.activeScopeIds };
          activeRunId ∈ ctxNested.activeCallbackRuns ∧
            otherRunId ∈ ctxNested.activeCallbackRuns) ∧
        (∀ (otherId : Nat),
            ¬otherId ∈ ctx.activeCallbackRuns →
              (∀ (dTau : Rat),
                  OGMR.ApiContract.ctxStepRun ctx otherId dTau ≠
                    Except.error OGMR.ApiStatus.reentrantCall) ∧
                OGMR.ApiContract.ctxCancelRun ctx otherId ≠
                    Except.error OGMR.ApiStatus.reentrantCall ∧
                  ∀ (ch : OGMR.ChannelHandle),
                    ch.runId = otherId →
                      OGMR.ApiContract.ctxChannelWake ctx (some ch) ≠
                        Except.error OGMR.ApiStatus.reentrantCall) ∧
          (OGMR.ApiContract.withCallbackGuard ctx activeRunId body).activeCallbackRuns =
            ctx.activeCallbackRuns
```

```lean
theorem OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime :
  ∀ {W Locus : Type} [inst : DecidableEq Locus]
    (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    OGMR.ApiContract.ContextInv ctx →
      ∀ (runA runB : Nat) (role : OGMR.ApiContract.CallbackChannelRole),
        (∀ (onEnter : W → OGMR.ApiContract.OpenScopeToken Locus → W)
            (body : OGMR.ApiContract.CallbackProg W Locus) (effB : W → OGMR.Bandwidth Rat)
            (gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
            (p2 : OGMR.ApiContract.CallbackProg W Locus)
            (f2 : OGMR.ApiContract.ScopeFrames Locus),
            have resO :=
              OGMR.ApiContract.dispatchOpenFrame ctx runA role onEnter body effB;
            have ctxG := OGMR.ApiContract.withCallbackGuard resO.fst runB gBody;
            have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
            have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
            OGMR.ApiContract.ContextInv resO.fst ∧
              OGMR.ApiContract.ContextInv ctxG ∧
                resO.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                  resO.fst.activeScopeIds = ctx.activeScopeIds ∧
                    ctx.nextScopeId < resO.fst.nextScopeId ∧
                      resO.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                        resO.snd.snd.active = false ∧
                          OGMR.ApiContract.openScopeClose resO.snd.snd =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            (∀ (loc : Locus),
                                OGMR.ApiContract.openScopeSetLocus resO.snd.snd loc =
                                  Except.error OGMR.ApiStatus.invalidState) ∧
                              ∀ (sid : Nat),
                                ctx.nextScopeId ≤ sid →
                                  sid < resO.fst.nextScopeId →
                                    OGMR.ApiContract.AllRetiredScopeOpsRejected resO.fst
                                        sid ∧
                                      OGMR.ApiContract.AllRetiredScopeOpsRejected ctxG
                                          sid ∧
                                        OGMR.ApiContract.AllRetiredScopeOpsRejected
                                            ctxEnter2 sid ∧
                                          OGMR.ApiContract.AllRetiredScopeOpsRejected
                                            ctxExec2 sid) ∧
          (∀ (onEnter : W → OGMR.ApiContract.StepScopeToken Locus → W)
              (body : OGMR.ApiContract.CallbackProg W Locus) (amt : W → Rat)
              (gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
              (p2 : OGMR.ApiContract.CallbackProg W Locus)
              (f2 : OGMR.ApiContract.ScopeFrames Locus),
              have resS :=
                OGMR.ApiContract.dispatchStepFrame ctx runA role onEnter body amt;
              have ctxG := OGMR.ApiContract.withCallbackGuard resS.fst runB gBody;
              have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
              have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
              OGMR.ApiContract.ContextInv resS.fst ∧
                OGMR.ApiContract.ContextInv ctxG ∧
                  resS.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                    resS.fst.activeScopeIds = ctx.activeScopeIds ∧
                      ctx.nextScopeId < resS.fst.nextScopeId ∧
                        resS.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                          resS.snd.snd.active = false ∧
                            OGMR.ApiContract.stepScopeClose resS.snd.snd =
                                Except.error OGMR.ApiStatus.invalidState ∧
                              (∀ (loc : Locus),
                                  OGMR.ApiContract.stepScopeSetLocus resS.snd.snd loc =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    ∀ (g : Rat),
                                      OGMR.ApiContract.stepScopeAddMatch resS.snd.snd loc
                                          g =
                                        Except.error OGMR.ApiStatus.invalidState) ∧
                                ∀ (sid : Nat),
                                  ctx.nextScopeId ≤ sid →
                                    sid < resS.fst.nextScopeId →
                                      OGMR.ApiContract.AllRetiredScopeOpsRejected resS.fst
                                          sid ∧
                                        OGMR.ApiContract.AllRetiredScopeOpsRejected ctxG
                                            sid ∧
                                          OGMR.ApiContract.AllRetiredScopeOpsRejected
                                              ctxEnter2 sid ∧
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                              ctxExec2 sid) ∧
            (∀ (onEnter : W → OGMR.ApiContract.LocusSinkToken Locus → W)
                (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
                (p2 : OGMR.ApiContract.CallbackProg W Locus)
                (f2 : OGMR.ApiContract.ScopeFrames Locus),
                have resM := OGMR.ApiContract.dispatchMergeFrame ctx runA onEnter body;
                have ctxG := OGMR.ApiContract.withCallbackGuard resM.fst runB gBody;
                have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
                have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
                OGMR.ApiContract.ContextInv resM.fst ∧
                  OGMR.ApiContract.ContextInv ctxG ∧
                    resM.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                      resM.fst.activeScopeIds = ctx.activeScopeIds ∧
                        ctx.nextScopeId < resM.fst.nextScopeId ∧
                          resM.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                            resM.snd.snd.active = false ∧
                              (∀ (loc : Locus),
                                  OGMR.ApiContract.locusSinkWrite resM.snd.snd loc =
                                    Except.error OGMR.ApiStatus.invalidState) ∧
                                ∀ (sid : Nat),
                                  ctx.nextScopeId ≤ sid →
                                    sid < resM.fst.nextScopeId →
                                      OGMR.ApiContract.AllRetiredScopeOpsRejected resM.fst
                                          sid ∧
                                        OGMR.ApiContract.AllRetiredScopeOpsRejected ctxG
                                            sid ∧
                                          OGMR.ApiContract.AllRetiredScopeOpsRejected
                                              ctxEnter2 sid ∧
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                              ctxExec2 sid) ∧
              have ctxA :=
                { contextId := ctx.contextId, world := ctx.world,
                  nextRunId := ctx.nextRunId, runs := ctx.runs,
                  activeCallbackRuns := runA :: ctx.activeCallbackRuns,
                  nextScopeId := ctx.nextScopeId, activeScopeIds := ctx.activeScopeIds };
              have ctxAB :=
                { contextId := ctxA.contextId, world := ctxA.world,
                  nextRunId := ctxA.nextRunId, runs := ctxA.runs,
                  activeCallbackRuns := runB :: ctxA.activeCallbackRuns,
                  nextScopeId := ctxA.nextScopeId,
                  activeScopeIds := ctxA.activeScopeIds };
              (runA ≠ 0 →
                  ∀ (dTau : Rat),
                    OGMR.ApiContract.ctxStepRun ctxAB runA dTau =
                      Except.error OGMR.ApiStatus.reentrantCall) ∧
                (runA ≠ 0 →
                    OGMR.ApiContract.ctxCancelRun ctxAB runA =
                      Except.error OGMR.ApiStatus.reentrantCall) ∧
                  (∀ (ch : OGMR.ChannelHandle),
                      ch.slotId ≠ 0 →
                        ch.contextId = ctx.contextId →
                          ch.runId = runA →
                            OGMR.ApiContract.ctxChannelWake ctxAB (some ch) =
                              Except.error OGMR.ApiStatus.reentrantCall) ∧
                    OGMR.ApiContract.ctxReleaseRun ctxAB runA = ctxAB ∧
                      (runB ≠ 0 →
                          ∀ (dTau : Rat),
                            OGMR.ApiContract.ctxStepRun ctxAB runB dTau =
                              Except.error OGMR.ApiStatus.reentrantCall) ∧
                        ∀ (runC : Nat),
                          runC ≠ runA →
                            runC ≠ runB →
                              ¬runC ∈ ctx.activeCallbackRuns →
                                (∀ (dTau : Rat),
                                    OGMR.ApiContract.ctxStepRun ctxAB runC dTau ≠
                                      Except.error OGMR.ApiStatus.reentrantCall) ∧
                                  OGMR.ApiContract.ctxCancelRun ctxAB runC ≠
                                    Except.error OGMR.ApiStatus.reentrantCall
```

</details>

#### 作用域回调令牌防火墙与信道角色权限矩阵

`OpenScope`、`StepScope` 与 `LocusSink` 令牌状态机无条件强制执行作用域回调权限矩阵的每一个单元格：

1. **已过期 / 作用域外令牌（`active = false`）**：全部六项作用域操作无条件返回 `INVALID_STATE`；
2. **终端 `OUT(NONE)` 耗散汇**：全部五项信道作用域操作无条件返回 `INVALID_STATE`；
3. **`IN` 供给信道**：允许 `SetLocus` 与 `Close`，以 `INVALID_STATE` 拒绝 `StepScope.AddMatch`；
4. **`OUT(concept)` 动作信道**：允许 `SetLocus`、`Close` 及满足 `0 ≤ gain` 的 `StepScope.AddMatch`（负增益返回 `INVALID_ARGUMENT`）；
5. **`LocusSink.Write`**：当且仅当在活跃 `mergeLoci` 帧（`active = true`）内调用时成功。

*主定理：`OGMR.ApiContract.scoped_callback_firewall_exact`*

**已验证性质（Lean 4 定理）**

- **跨上下文回调令牌隔离** (`OGMR.ApiContract.api_cross_context_token_isolation`)：上下文标识不同时，六项操作均拒绝来自另一上下文的令牌并返回 INVALID_STATE。即使局部作用域编号相同，活跃帧也保持不变。

<details>
<summary>形式化 Lean 4 证明（主定理 <code>OGMR.ApiContract.scoped_callback_firewall_exact</code> + 1 条附属性质定理）</summary>

```lean
theorem OGMR.ApiContract.scoped_callback_firewall_exact :
  ∀ {Locus : Type},
    (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
        (st : OGMR.ApiContract.StepScopeToken Locus)
        (lt : OGMR.ApiContract.LocusSinkToken Locus) (loc : Locus) (g : Rat),
        ot.active = false →
          st.active = false →
            lt.active = false →
              OGMR.ApiContract.openScopeSetLocus ot loc =
                  Except.error OGMR.ApiStatus.invalidState ∧
                OGMR.ApiContract.openScopeClose ot =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  OGMR.ApiContract.stepScopeSetLocus st loc =
                      Except.error OGMR.ApiStatus.invalidState ∧
                    OGMR.ApiContract.stepScopeAddMatch st loc g =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.stepScopeClose st =
                          Except.error OGMR.ApiStatus.invalidState ∧
                        OGMR.ApiContract.locusSinkWrite lt loc =
                          Except.error OGMR.ApiStatus.invalidState) ∧
      (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
          (st : OGMR.ApiContract.StepScopeToken Locus) (loc : Locus) (g : Rat),
          ot.role = OGMR.ApiContract.CallbackChannelRole.outNone →
            st.role = OGMR.ApiContract.CallbackChannelRole.outNone →
              OGMR.ApiContract.openScopeSetLocus ot loc =
                  Except.error OGMR.ApiStatus.invalidState ∧
                OGMR.ApiContract.openScopeClose ot =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  OGMR.ApiContract.stepScopeSetLocus st loc =
                      Except.error OGMR.ApiStatus.invalidState ∧
                    OGMR.ApiContract.stepScopeAddMatch st loc g =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.stepScopeClose st =
                        Except.error OGMR.ApiStatus.invalidState) ∧
        (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
            (st : OGMR.ApiContract.StepScopeToken Locus) (loc : Locus) (g : Rat),
            ot.active = true →
              ot.role = OGMR.ApiContract.CallbackChannelRole.inCh →
                st.active = true →
                  st.role = OGMR.ApiContract.CallbackChannelRole.inCh →
                    OGMR.ApiContract.openScopeSetLocus ot loc =
                        Except.ok
                          { contextId := ot.contextId, active := ot.active,
                            role := ot.role, scopeId := ot.scopeId, locus := some loc,
                            shouldClose := ot.shouldClose } ∧
                      OGMR.ApiContract.openScopeClose ot =
                          Except.ok
                            { contextId := ot.contextId, active := ot.active,
                              role := ot.role, scopeId := ot.scopeId, locus := ot.locus,
                              shouldClose := true } ∧
                        OGMR.ApiContract.stepScopeSetLocus st loc =
                            Except.ok
                              { contextId := st.contextId, active := st.active,
                                role := st.role, scopeId := st.scopeId, locus := some loc,
                                matchReports := st.matchReports,
                                shouldClose := st.shouldClose } ∧
                          OGMR.ApiContract.stepScopeAddMatch st loc g =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            OGMR.ApiContract.stepScopeClose st =
                              Except.ok
                                { contextId := st.contextId, active := st.active,
                                  role := st.role, scopeId := st.scopeId,
                                  locus := st.locus, matchReports := st.matchReports,
                                  shouldClose := true }) ∧
          (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
              (st : OGMR.ApiContract.StepScopeToken Locus) (loc : Locus) (g : Rat),
              ot.active = true →
                ot.role = OGMR.ApiContract.CallbackChannelRole.outConcept →
                  st.active = true →
                    st.role = OGMR.ApiContract.CallbackChannelRole.outConcept →
                      OGMR.ApiContract.openScopeSetLocus ot loc =
                          Except.ok
                            { contextId := ot.contextId, active := ot.active,
                              role := ot.role, scopeId := ot.scopeId, locus := some loc,
                              shouldClose := ot.shouldClose } ∧
                        OGMR.ApiContract.openScopeClose ot =
                            Except.ok
                              { contextId := ot.contextId, active := ot.active,
                                role := ot.role, scopeId := ot.scopeId, locus := ot.locus,
                                shouldClose := true } ∧
                          OGMR.ApiContract.stepScopeSetLocus st loc =
                              Except.ok
                                { contextId := st.contextId, active := st.active,
                                  role := st.role, scopeId := st.scopeId,
                                  locus := some loc, matchReports := st.matchReports,
                                  shouldClose := st.shouldClose } ∧
                            OGMR.ApiContract.stepScopeClose st =
                                Except.ok
                                  { contextId := st.contextId, active := st.active,
                                    role := st.role, scopeId := st.scopeId,
                                    locus := st.locus, matchReports := st.matchReports,
                                    shouldClose := true } ∧
                              (g < 0 →
                                  OGMR.ApiContract.stepScopeAddMatch st loc g =
                                    Except.error OGMR.ApiStatus.invalidArgument) ∧
                                (¬g < 0 →
                                  OGMR.ApiContract.stepScopeAddMatch st loc g =
                                    Except.ok
                                      { contextId := st.contextId, active := st.active,
                                        role := st.role, scopeId := st.scopeId,
                                        locus := st.locus,
                                        matchReports :=
                                          st.matchReports ++
                                            [{ hitLocus := loc, gain := g }],
                                        shouldClose := st.shouldClose })) ∧
            ∀ (lt : OGMR.ApiContract.LocusSinkToken Locus) (loc : Locus),
              lt.active = true →
                OGMR.ApiContract.locusSinkWrite lt loc =
                  Except.ok
                    { contextId := lt.contextId, active := lt.active,
                      scopeId := lt.scopeId, written := some loc }
```

```lean
theorem OGMR.ApiContract.api_cross_context_token_isolation :
  ∀ {W Locus : Type} (a b : OGMR.ApiContract.MultiRunContext W Locus),
    a.contextId ≠ b.contextId →
      ∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
        (st : OGMR.ApiContract.StepScopeToken Locus)
        (mt : OGMR.ApiContract.MergeScopeToken Locus),
        ot.contextId = a.contextId →
          st.contextId = a.contextId →
            mt.contextId = a.contextId →
              ∀ (loc : Locus) (gain : Rat) (fs : OGMR.ApiContract.ScopeFrames Locus),
                OGMR.ApiContract.ctxOpenScopeSetLocus b ot loc =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  OGMR.ApiContract.ctxOpenScopeClose b ot =
                      Except.error OGMR.ApiStatus.invalidState ∧
                    OGMR.ApiContract.ctxStepScopeSetLocus b st loc =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.ctxStepScopeAddMatch b st loc gain =
                          Except.error OGMR.ApiStatus.invalidState ∧
                        OGMR.ApiContract.ctxStepScopeClose b st =
                            Except.error OGMR.ApiStatus.invalidState ∧
                          OGMR.ApiContract.ctxLocusSinkWrite b mt loc =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            OGMR.ApiContract.execCallbackProg
                                  (OGMR.ApiContract.CallbackProg.callOpenSetLocus
                                    (fun x => ot) fun x => loc)
                                  b fs =
                                (b, fs) ∧
                              OGMR.ApiContract.execCallbackProg
                                    (OGMR.ApiContract.CallbackProg.callOpenClose fun x =>
                                      ot)
                                    b fs =
                                  (b, fs) ∧
                                OGMR.ApiContract.execCallbackProg
                                      (OGMR.ApiContract.CallbackProg.callStepSetLocus
                                        (fun x => st) fun x => loc)
                                      b fs =
                                    (b, fs) ∧
                                  OGMR.ApiContract.execCallbackProg
                                        (OGMR.ApiContract.CallbackProg.callStepAddMatch
                                          (fun x => st) (fun x => loc) fun x => gain)
                                        b fs =
                                      (b, fs) ∧
                                    OGMR.ApiContract.execCallbackProg
                                          (OGMR.ApiContract.CallbackProg.callStepClose
                                            fun x => st)
                                          b fs =
                                        (b, fs) ∧
                                      OGMR.ApiContract.execCallbackProg
                                          (OGMR.ApiContract.CallbackProg.callLocusWrite
                                            (fun x => mt) fun x => loc)
                                          b fs =
                                        (b, fs)
```

</details>

#### 已关闭信道与终端耗散汇的内存池安全拒绝

**宿主绑定 ABI 义务与 `Channel.Wake` 严格错误优先级**：在具体裸指针语言绑定中，每个 `Channel` 均分配在所属 `Run` 的内存池内，使已关闭信道与终端 `OUT(NONE)` 耗散汇句柄在 `Run.Release` 之前始终保持内存有效。在形式化句柄模型 `ctxChannelWake` 中，守卫按严格顺序判别：

1. 空哨兵 `none` 或 `ch.slotId = 0` 返回 `INVALID_ARGUMENT`；
2. 若 `contextId` 不匹配，返回 `INVALID_STATE`。
3. 否则若 `ch.runId ∈ ctx.activeCallbackRuns`，优先返回 `REENTRANT_CALL`。
4. 否则，不存在/已释放的 `Run`、非 `ACTIVE` `Run`、已关闭信道或终端 `OUT(NONE)` 耗散汇均安全返回 `INVALID_STATE`。

*主定理：`OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState`*

**已验证性质（Lean 4 定理）**

- **基于 `ChannelIdInv` 的具体已关闭与 `OUT(NONE)` 信道唤醒拒绝** (`OGMR.ApiContract.api_channelWake_rejects_closed_and_unhandled_concrete`)：对任意非重入的存活 `RunEntry e`，经由 `ChannelIdInv` 保证调用 `ctxChannelWake` 针对其内部任意已关闭 `IN` 信道、任意已关闭 `OUT(concept)` 信道或任意终端 `OUT(NONE)` 信道（无论开闭）均无条件返回 `INVALID_STATE`。
- **拒绝其他上下文的信道** (`OGMR.ApiContract.ctxChannelWake_rejects_foreign_context`)：来自其他上下文的非零槽位句柄不能唤醒信道，也不能查询本地运行编号。

<details>
<summary>形式化 Lean 4 证明（主定理 <code>OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState</code> + 2 条附属性质定理）</summary>

```lean
theorem OGMR.ApiContract.api_channelWake_closed_or_unhandled_returns_invalidState :
  ∀ {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    OGMR.ApiContract.ctxChannelWake ctx none =
        Except.error OGMR.ApiStatus.invalidArgument ∧
      (∀ (ch : OGMR.ChannelHandle),
          ch.slotId = 0 →
            OGMR.ApiContract.ctxChannelWake ctx (some ch) =
              Except.error OGMR.ApiStatus.invalidArgument) ∧
        (∀ (ch : OGMR.ChannelHandle),
            ch.slotId ≠ 0 →
              ch.contextId = ctx.contextId →
                ch.runId ∈ ctx.activeCallbackRuns →
                  OGMR.ApiContract.ctxChannelWake ctx (some ch) =
                    Except.error OGMR.ApiStatus.reentrantCall) ∧
          (∀ (ch : OGMR.ChannelHandle),
              ch.slotId ≠ 0 →
                ¬ch.runId ∈ ctx.activeCallbackRuns →
                  OGMR.ApiContract.ctxFindLiveRun ctx ch.runId = none →
                    OGMR.ApiContract.ctxChannelWake ctx (some ch) =
                      Except.error OGMR.ApiStatus.invalidState) ∧
            ∀ (ch : OGMR.ChannelHandle) (e : OGMR.ApiContract.RunEntry W Locus),
              ch.slotId ≠ 0 →
                ¬ch.runId ∈ ctx.activeCallbackRuns →
                  OGMR.ApiContract.ctxFindLiveRun ctx ch.runId = some e →
                    e.state.status ≠ OGMR.RunStatus.active ∨
                        OGMR.isOpenWakeTarget e.state ch.slotId = false →
                      OGMR.ApiContract.ctxChannelWake ctx (some ch) =
                        Except.error OGMR.ApiStatus.invalidState
```

```lean
theorem OGMR.ApiContract.api_channelWake_rejects_closed_and_unhandled_concrete :
  ∀ {W Locus : Type} (ctx : OGMR.ApiContract.MultiRunContext W Locus)
    (e : OGMR.ApiContract.RunEntry W Locus),
    OGMR.ApiContract.ctxFindLiveRun ctx e.runId = some e →
      ¬e.runId ∈ ctx.activeCallbackRuns →
        (∀ (c : OGMR.InChState e.nM e.nCV Locus),
            c ∈ e.state.inChannels →
              c.closed = true →
                c.channelId ≠ 0 →
                  OGMR.ApiContract.ctxChannelWake ctx
                      (some (OGMR.mkCh ctx.contextId e.runId c.channelId)) =
                    Except.error OGMR.ApiStatus.invalidState) ∧
          (∀ (c : OGMR.OutChState e.nM e.nC e.nCV Locus),
              c ∈ e.state.outChannels →
                c.closed = true →
                  c.channelId ≠ 0 →
                    OGMR.ApiContract.ctxChannelWake ctx
                        (some (OGMR.mkCh ctx.contextId e.runId c.channelId)) =
                      Except.error OGMR.ApiStatus.invalidState) ∧
            ∀ (u : OGMR.UnhandledChState e.nM Locus),
              u ∈ e.state.unhandledChs →
                u.channelId ≠ 0 →
                  OGMR.ApiContract.ctxChannelWake ctx
                      (some (OGMR.mkCh ctx.contextId e.runId u.channelId)) =
                    Except.error OGMR.ApiStatus.invalidState
```

```lean
theorem OGMR.ApiContract.ctxChannelWake_rejects_foreign_context :
  ∀ {W L : Type} (ctx : OGMR.ApiContract.MultiRunContext W L) (ch : OGMR.ChannelHandle),
    ch.contextId ≠ ctx.contextId →
      ch.slotId ≠ 0 →
        OGMR.ApiContract.ctxChannelWake ctx (some ch) =
            Except.error OGMR.ApiStatus.invalidState ∧
          OGMR.ApiContract.ctxChannelGetRun ctx (some ch) = none
```

</details>

---

## 5. 语言绑定投影准则

以下列出经 Lean 声明并由定理背书的宿主语言绑定投影准则：

1. **忠实投影核心最小接口**：保留零回调 `Run.Create`/`Release`、一等内存池归属 `Channel`、按 `Run` 非重入与全部 8 个抽象状态结果。 (`api_createRun_and_releaseRun_zero_callbacks`; `api_perRun_nonReentrancy_guard`; `api_channelGetRun_exact`)
2. **严守图正交性**：禁止向适配器回调暴露 `Pattern` 实例 ID、节点 ID 或图拓扑结构。 (`authoring_builder_and_composition_sound`; TCB（门禁 4（宿主一致性测试套件））)
3. **扩展先证后加**：新增任何简化构建器、批处理语法糖或数据加载器时，先在 `formal/OGMR/Interface/` 证明其降阶满足 `extension_lowering_soundness`，再同步投影到绑定层。 (`extension_lowering_soundness`)

> **参考绑定与非核心扩展**：权威参考原生二进制 ABI 投影见 [c-api.zh-CN.md](c-api.zh-CN.md)。JSON 数据交换与只读词典/图查询接口暂缓，待核心锁定后作为独立扩展规范纳入 Lean 验证。

---

## 6. 宿主接口层受审 TCB 边界清单

> **Tier 0 与 Tier 1 的显式 TCB 义务为零**。内核在所列前提下验证 `@[ogmr_prop]` 的形式命题，审计检查定理引用、来源层级及公理依赖。审计无法保证文字和表格涵盖全部运行时行为。仅语言无关宿主接口层（Tier 2）与具体绑定 ABI 层（Tier 3）引入下文明确列出的受审宿主/ABI 边界义务。

| 涉及对象 / API | 宿主 / ABI 边界义务 | 验证门禁 |
|---|---|---|
| `Context` | 宿主内存分配器与不可变句柄的无锁跨线程共享 | 门禁 4（宿主一致性测试套件） |
| `Lexicon`, `Pattern` | 原子引用计数与不可变资产的跨线程无锁共享读取 | 门禁 4（宿主一致性测试套件） |
| `Graph` | 依赖对象内部保活与任意释放顺序的内存安全 | 门禁 4（宿主一致性测试套件） |
| `Run`, `REENTRANT_CALL` | 宿主运行时回调派发在每次适配器回调入口与出口精确压栈/出栈所属 Run 的活跃回调栈 | 门禁 4（宿主一致性测试套件） |
| `Channel` | 裸信道句柄在所属 `Run.Release` 前的内存池有效性及 $O(1)$ 直接所属 Run 查找 | 门禁 4（宿主一致性测试套件） |
| `OpenScope / StepScope / LocusSink` | 回调栈帧内作用域令牌宿主指针/引用的瞬时生命周期约束 | 门禁 4（宿主一致性测试套件） |
| `INVALID_ARGUMENT` | 空指针与 IEEE-754 `NaN`/`±INFINITY` 非法标量输入拒绝 | 门禁 4（宿主一致性测试套件） |
| `OUT_OF_MEMORY` | 宿主分配器 `malloc`/`realloc` 失败时无损坏地返回 `OUT_OF_MEMORY` | 门禁 4（宿主一致性测试套件） |
| `StepScope.AddMatch` | 非有限 IEEE-754 `gain` 以 `INVALID_ARGUMENT` 严格拒绝 | 门禁 4（宿主一致性测试套件） |
| `BANDWIDTH_CLAMPED` | IEEE-754 `NaN` 带宽返回值消毒钳制为 `0` | 门禁 4（宿主一致性测试套件） |
| `SUPPLIED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` 供给返回值消毒钳制为 `0` | 门禁 4（宿主一致性测试套件） |
| `CONSUMED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` 消耗返回值消毒钳制为 `0` | 门禁 4（宿主一致性测试套件） |
| `BindingProjection.graphOrthogonality` | 具体宿主绑定回调载荷不包含模式实例 ID、节点 ID 与内部图拓扑 | 门禁 4（宿主一致性测试套件） |

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v0.9.0`）直接反射已编译的 Lean 4 四层内核环境自动生成（基础公理集合：`propext`, `Classical.choice`, `Quot.sound`）。*
