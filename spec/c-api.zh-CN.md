# OGMR C11 表面 API 与二进制 ABI 规范（v0.9.0）

> `native/include/ogmr/ogmr.h` 权威接口契约、API 层适配器约束与 64 位标准布局 ABI

本文档是 OGMR C11 头文件 [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h)（`v0.9.0`）的唯一权威接口与二进制 ABI 规范，涵盖全部 12 个不透明句柄、4 个值标识符、**API 层面适配器回调限制与安全防火墙**、7 个 32 位定宽枚举、16 个 64 位标准布局结构体以及全部 38 个导出函数。

协议底层的数学守恒定理、Core IR 降阶与概念世界模型请参阅 [ogmr.zh-CN.md](ogmr.zh-CN.md)。

## 目录

- [形式化验证摘要](#形式化验证摘要)
- [1. 头文件约定、通用 ABI 契约与自定义分配器](#1-头文件约定通用-abi-契约与自定义分配器)
- [2. 不透明句柄模型、值标识符与多 Run 并发隔离](#2-不透明句柄模型值标识符与多-run-并发隔离)
- [3. API 层适配器限制与运行时安全防火墙](#3-api-层适配器限制与运行时安全防火墙)
- [4. 权威枚举定义（7 个 `*_FORCE32` 4 字节枚举）](#4-权威枚举定义7-个-_force32-4-字节枚举)
- [5. 标准布局结构体与已验证 64 位二进制 ABI（16 个结构体）](#5-标准布局结构体与已验证-64-位二进制-abi16-个结构体)
- [6. 完整导出函数参考（共 38 个函数）](#6-完整导出函数参考共-38-个函数)
- [7. 最小完整 C11 调用示例](#7-最小完整-c11-调用示例)

## 形式化验证摘要

| 验证维度 | 内核反射实测结果 |
|---|---|
| 导出 C11 函数数量 | `38` |
| 不透明句柄 / 值标识符 | `12` / `4` |
| 定宽 4 字节枚举（`*_FORCE32`） | `7` (`sizeof == 4`) |
| 标准布局结构体（64 位 `sizeof`/`offsetof` 已证） | `16` |
| 反射的 C11 API 契约声明（`@[ogmr_spec]`） | `8` |
| 基础公理集合 | `propext`, `Classical.choice`, `Quot.sound` |

---

## 1. 头文件约定、通用 ABI 契约与自定义分配器

- **版本宏**：`OGMR_VERSION_MAJOR = 0`、`OGMR_VERSION_MINOR = 9`、`OGMR_VERSION_PATCH = 0`；
- **调用与可见性宏**：导出函数统一声明为 `OGMR_API <ret> OGMR_CALL <name>(...)`；
- **基础标量与哨兵**：`OgmrBool` 为 4 字节 `uint32_t`（`OGMR_FALSE = 0`、`OGMR_TRUE = 1`）；`OGMR_STRLEN = SIZE_MAX` 用于指示 `OgmrStringView` 按以 `\0` 结尾的 C 字符串自动测长。

### 1.1 通用 ABI 契约

- **输出指针入口清零**：凡接收非 NULL 输出句柄或 ID 指针（`out*`）的函数，均在校验任何其他参数之前，于入口处无条件将其清零为 `NULL` 或 `0`（`OGMR_*_ID_NONE`）。
- **空安全释放与任意释放序**：全部 8 个 `ogmr*Release` 函数对 `NULL` 均为空操作。不可变编译资产（`OgmrLexicon`、`OgmrPattern`、`OgmrGraph`）由依赖对象内部保活，可按任意顺序释放。
- **Locus 16 字节对齐保证**：核心传入适配器回调的每个非空 `OgmrBytesView.data` 均保证至少按 `alignof(max_align_t)`（64 位平台为 16 字节；`size == 0` 时 `data == NULL`）对齐，C/C++ 适配器可直接安全强转为标准布局结构体而无未对齐访问 UB。
- **计数在前指针在后约定**：所有数组视图统一遵循 `(count, ptr)` 顺序，且要求 `count == 0 || ptr != NULL`。
- **并发与线程安全模型**：不可变编译资产（`OgmrLexicon`、`OgmrPattern`、`OgmrGraph`）支持跨线程无锁并发共享读取。可变构建器、`OgmrContext` ID 分配以及单个 `OgmrRun` 若跨线程共享须由调用方自行加锁同步。

### 1.2 自定义内存分配器契约（`OgmrAllocator`）

- 当 `OgmrContextDesc.allocator` 非 `NULL` 时，三个回调（`allocate`、`reallocate`、`deallocate`）**必须**全部非 `NULL`，否则 `ogmrContextCreate` 返回 `OGMR_STATUS_INVALID_ARGUMENT`。
- 核心保证 `alignment` 恒为非零 2 的幂次；`size` 不保证是 `alignment` 的整数倍。
- 核心绝不以 `size == 0` 或 `newSize == 0` 调用 `allocate` / `reallocate`；`reallocate` 必接收非 `NULL` 的 `ptr` 及原 `(oldSize, alignment)`，且失败返回 `NULL` 时必须保持原 `ptr` 内容完好；核心绝不以 `NULL` 调用 `deallocate`。
- `allocator.userdata` 的生命周期必须长于 `OgmrContext` 及由其派生的一切 Lexicon、Pattern、Graph、Builder 与 Run。

---

## 2. 不透明句柄模型、值标识符与多 Run 并发隔离

### 2.1 不透明指针句柄（12 个）

| 句柄类型 | 所属分组 | 语义职责与生命周期 |
|---|---|---|
| `OgmrContext` | 引擎上下文与不可变编译资产 | 持有内存分配器配置、数值/激活上限守卫及上下文全局测度/概念 ID 分配器。 |
| `OgmrLexicon` | 引擎上下文与不可变编译资产 | 已编译的不可变无套利词典，内置规范四元全源转换路由；支持多线程无锁共享读取。 |
| `OgmrPattern` | 引擎上下文与不可变编译资产 | 已编译的不可变可复用纯子图 $G = (V, E)$（允许 0 个自动 IN 入口）；支持多线程无锁共享读取。 |
| `OgmrGraph` | 引擎上下文与不可变编译资产 | 已编译的不可变可执行 Core IR 图（至少包含 1 个自动 IN 入口）；支持多线程无锁共享读取。 |
| `OgmrLexiconBuilder` | 单持有者可变构建器 | 单持有者可变词典构建器，支持原子性多源菱形导入；Build 后保持构建器完整可继续复用。 |
| `OgmrPatternBuilder` | 单持有者可变构建器 | 单持有者可变模式构建器，可编译为可复用 OgmrPattern 或直接编译为可执行 OgmrGraph。 |
| `OgmrCompositionBuilder` | 单持有者可变构建器 | 单持有者可变组合构建器，将多实例模式与跨实例连线无损展平为可执行 OgmrGraph。 |
| `OgmrRun` | 运行时实例与一等信道句柄 | 单持有者可变运行时实例，满足零回调 Create/Release 与按 Run 非重入约束。 |
| `OgmrChannel` | 运行时实例与一等信道句柄 | 一等内存池归属边界信道句柄（NULL = 无；零引用计数；所属 Run 释放前始终内存有效）。 |
| `OgmrOpenContext` | 回调栈帧作用域令牌 | 仅在单次 openChannel 回调栈帧内有效的非拥有作用域令牌。 |
| `OgmrStepContext` | 回调栈帧作用域令牌 | 仅在单次 stepChannel 回调栈帧内有效的非拥有作用域令牌。 |
| `OgmrLocusSink` | 回调栈帧作用域令牌 | 仅在单次 mergeLoci 回调栈帧内有效的非拥有输出写入令牌。 |

### 2.2 值标识符类型（4 个）

| 类型名 | 底层 C 类型 | 语义职责与生命周期 |
|---|---|---|
| `OgmrMeasureId` | `uint32_t` | 上下文全局单调递增的测度标识符（0 = OGMR_MEASURE_ID_NONE）。 |
| `OgmrConceptId` | `uint32_t` | 上下文全局单调递增的概念标识符（0 = OGMR_CONCEPT_ID_NONE）。 |
| `OgmrNodeId` | `uint32_t` | 单个 OgmrPattern 内的 1-based 局部节点标识符（0 = OGMR_NODE_ID_NONE）。 |
| `OgmrInstanceId` | `uint32_t` | 单个 OgmrComposition 内的 1-based 局部实例标识符（0 = OGMR_INSTANCE_ID_NONE）。 |

### 2.3 形式化对象模型与多 Run 隔离契约

#### 一等内存池归属 `OgmrChannel` 句柄

`OgmrChannel` 为由所属 `OgmrRun` 内存池持有的一等不透明指针句柄（`NULL` 表示空句柄，无独立引用计数）。句柄在整个所属 `OgmrRun` 存活期间（直至调用 `ogmrRunRelease`）始终保持内存有效；`ogmrChannelGetRun` 以 $O(1)$ 解析其所属 `OgmrRun`（`NULL → NULL`），且不同并发 Run 分配的信道句柄永不冲突。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.ChannelHandle</code>)</summary>

```lean
structure OGMR.ChannelHandle where
  runId : Nat
  slotId : Nat
```

</details>

#### 多 Run 上下文与并发隔离

单个 `OgmrContext` 可同时承载任意多个共享同一可变宿主世界 $W$ 的并发 `OgmrRun` 实例。每个 Run 拥有独立执行状态、单调无碰撞的专属 `OgmrChannel` 内存池及各自的 `RunInv`。针对某一 Run 的步进或唤醒操作绝不会读写或干扰任何其他并发 Run 的内部状态。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.ApiContract.MultiRunContext</code>)</summary>

```lean
structure OGMR.ApiContract.MultiRunContext (nM : Nat) (nC : Nat) (nCV : Nat) (cg : OGMR.CoreGraph nM nC nCV) (W : Type) (Locus : Type) where
  world : W
  nextRunId : Nat
  runs : List (OGMR.ApiContract.RunEntry cg Locus)
  inCallbackRunId : Option Nat
```

</details>

#### 零回调 Run 创建与销毁

`ogmrRunCreate` 与 `ogmrRunRelease` **绝不**调用任何适配器回调（包括 `openChannel`、`stepChannel`、`closeChannel`、`mergeLoci` 或 `onDiagnostic`），亦不解引用 `adapter.userdata`。自动 `IN` 信道于首次 `ogmrRunStep` 调用时按规范拓扑序开启；若需在销毁前向开放信道派发 `CANCELLED` 关闭通知，调用方应在 `ogmrRunRelease` 前显式调用 `ogmrRunCancel`。该契约彻底消除构造/析构顺序相关的重入与悬垂指针风险。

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

在多 Run 上下文中对任一活跃 Run 执行 `ogmrRunStep` 或 `ogmrChannelWake` 时，上下文级不变式（`ContextInv`）与每个 Run 自身的 `RunInv` 均严格保持，且所有其他并发 Run（`otherId ≠ targetRunId`）的状态完全不受影响。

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

## 3. API 层适配器限制与运行时安全防火墙

概念适配器向核心暴露三个必填回调（`openChannel`、`stepChannel`、`closeChannel`）和两个可选回调（`mergeLoci`、`onDiagnostic`）。在 C11 API 层，核心通过按 Run 非重入锁、栈帧作用域令牌矩阵、终端 `OUT(NONE)` 不可拒绝防火墙及 IEEE-754 数值消毒，在宿主适配器存在误用或越界返回时依然强制维系核心守恒与内存安全。

### 3.1 形式化非重入、状态校验与耗散防火墙定理

#### 按 `OgmrRun` 作用域的非重入防护

非重入限制按单个 `OgmrRun` 实例强制执行：在某 Run 正在执行适配器回调期间，若回调内部针对**同一个** `OgmrRun` 调用 `ogmrRunStep`、`ogmrRunCancel` 或 `ogmrChannelWake`，核心无条件返回 `OGMR_STATUS_REENTRANT_CALL` 且不修改任何状态；针对**其他不同** `OgmrRun` 的调用完全独立。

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

#### 运行时参数校验与终态拒绝契约

全部运行时入口在修改状态或触发任何适配器回调前执行严格状态码判别：

- 传入非法步长（$\Delta\tau < 0$，或 C11 中的 `NaN` / $\pm\infty$）或空/非法句柄，返回 `OGMR_STATUS_INVALID_ARGUMENT`；
- 对已进入 `FINISHED` 或 `CANCELLED` 的终态 Run 调用 `ogmrRunStep`、`ogmrRunCancel` 或 `ogmrChannelWake`，无副作用地返回 `OGMR_STATUS_INVALID_STATE`；
- 在 `ACTIVE` Run 上调用 `ogmrChannelWake`，当且仅当目标句柄对应尚未关闭的 `IN` 或 `OUT(concept)` 信道时成功，否则返回 `OGMR_STATUS_INVALID_STATE`。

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

由于每个 `OgmrChannel` 均分配在其所属 `OgmrRun` 的内存池中，已关闭信道与终端 `OUT(NONE)` 耗散汇的句柄在 `ogmrRunRelease` 之前始终保持内存可读。对其调用 `ogmrChannelWake` 安全返回 `OGMR_STATUS_INVALID_STATE`，绝不产生释放后使用（UAF）未定义行为。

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

终端 `OUT(NONE)` 信道（`conceptId == OGMR_CONCEPT_ID_NONE`）构成**不可拒绝的耗散防火墙**：核心完全忽略适配器在 `openChannel` 或 `stepChannel` 中返回的任意原始数值，将全部耗散测度计入 `unhandled`；在 C11 API 层面，针对终端 `OUT(NONE)` 信道调用 `ogmrOpenContextSetLocus`、`ogmrOpenContextClose`、`ogmrStepContextSetLocus`、`ogmrStepContextAddMatch`、`ogmrStepContextClose` 或 `ogmrChannelWake` 均严格返回 `OGMR_STATUS_INVALID_STATE`。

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

### 3.2 回调栈帧作用域操作权限矩阵

| 函数 | `IN` 信道 | `OUT(concept)` 信道 | 终端 `OUT(NONE)` | 回调作用域外 |
|---|---|---|---|---|
| `ogmrOpenContextSetLocus` | 允许 | 允许 | INVALID_STATE | INVALID_STATE |
| `ogmrOpenContextClose` | 允许（以 BY_WORLD 关闭） | 允许（跳过 step 直交 REST） | INVALID_STATE | INVALID_STATE |
| `ogmrStepContextSetLocus` | 允许 | 允许 | INVALID_STATE | INVALID_STATE |
| `ogmrStepContextAddMatch` | INVALID_STATE | 允许（有限增益 ≥ 0） | INVALID_STATE | INVALID_STATE |
| `ogmrStepContextClose` | 允许（以 BY_WORLD 关闭） | 允许（解封 q_after） | INVALID_STATE | INVALID_STATE |
| `ogmrLocusSinkWrite` | 不适用（仅 mergeLoci） | 不适用（仅 mergeLoci） | 不适用（仅 mergeLoci） | INVALID_STATE |

### 3.3 IEEE-754 数值消毒与诊断防火墙表

| 外部输入来源 | 越界 / 非法值 | 核心强制动作 | 触发诊断码 |
|---|---|---|---|
| openChannel 返回值（`B_eff`） | `NaN` 或 `< 0.0` | 钳制为 `0.0`（自动 `IN` 立即以 `BY_WORLD` 关闭） | `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` |
| IN stepChannel 返回值（`supplied`） | `NaN`、`+-INFINITY`、`< 0.0` 或 `> budget` | 非有限或 `< 0.0` 钳为 `0.0`；`> budget` 钳为 `budget` | `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` |
| OUT(concept) stepChannel 返回值 | `NaN`、`+-INFINITY`、`< 0.0` 或 `> budget` | 非有限或 `< 0.0` 钳为 `0.0`；`> budget` 钳为 `budget` | `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` |
| 单步累计 `AddMatch` 增益 | 同拍增益之和 `> 1.0` | 按比例归一化使总和等于 `1.0`，保持两两比值不变 | `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` |
| 同步级联 / 波推进上限 | 激活次数达到 `maxActivationsPerStep` | 剩余就绪令牌与 LIF 节点完好保留至下一拍 `ogmrRunStep` | `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` |

---

## 4. 权威枚举定义（7 个 `*_FORCE32` 4 字节枚举）

所有枚举均包含 `0x7FFFFFFF` 哨兵成员以确保在主流 C11/C++ ABI 下固定占用 4 字节（`sizeof == 4`）。

### `OgmrStatus`

覆盖构建、符号查询、作用域回调及运行时的统一 C11 状态码。

| 枚举成员 | 整型值 | 规范语义 |
|---|---|---|
| `OGMR_STATUS_OK` | `0` | 操作成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `1` | 空指针、空名称、NaN/非法浮点数、非法区间或参数个数、B <= 0、负/非有限 dTau、跨上下文资产或 0 哨兵 ID。 |
| `OGMR_STATUS_INVALID_STATE` | `2` | 回调令牌已过期、Run 非 ACTIVE、信道已关闭，或在 IN / 终端 OUT(NONE) 信道上调用了受限操作。 |
| `OGMR_STATUS_VALIDATION_FAILED` | `3` | 词典存在套利环、次马尔可夫权重和 > 1、测度转换不可达、非压缩无穷带宽环，或缺少自动 IN 入口。 |
| `OGMR_STATUS_ALREADY_EXISTS` | `4` | 同一词典命名空间内测度/概念重名，或导入时不同 ID 发生同名冲突。 |
| `OGMR_STATUS_REENTRANT_CALL` | `5` | 在某 Run 的适配器回调执行期间对其自身发起了重入运行时调用。 |
| `OGMR_STATUS_NOT_FOUND` | `6` | 未知非零测度/概念/节点/实例 ID，或词典中不存在指定符号名称。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | `7` | 内存分配失败（分配器返回 NULL）。 |
| `OGMR_STATUS_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrExitKind`

内部信道与组合连线的出边出口类别约束。

| 枚举成员 | 整型值 | 规范语义 |
|---|---|---|
| `OGMR_EXIT_KIND_NONE` | `0` | 无概念内部节点（conceptId == 0）的出边。 |
| `OGMR_EXIT_KIND_FLOW` | `1` | 世界动作节点（conceptId != 0）的静态预分流 FLOW 出边。 |
| `OGMR_EXIT_KIND_MATCH` | `2` | 世界动作节点的客观接触/命中耦合 MATCH 出边。 |
| `OGMR_EXIT_KIND_REST` | `3` | 世界动作节点的余量补集 REST 出边。 |
| `OGMR_EXIT_KIND_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrStepMode`

步内 LIF 跨阈时机处理模式。

| 枚举成员 | 整型值 | 规范语义 |
|---|---|---|
| `OGMR_STEP_MODE_FIXED` | `0` | 单步先注水后切片模式（连续信道满足严格半群不变性）。 |
| `OGMR_STEP_MODE_EXACT_SUBSTEP` | `1` | 步内 LIF 跨阈按精确时刻 tau0 切分并向下游传递 remDt = dTau - tau0。 |
| `OGMR_STEP_MODE_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrRunState`

`OgmrRun` 生命周期状态（`0 = FINISHED` 保证零初始化安全）。

| 枚举成员 | 整型值 | 规范语义 |
|---|---|---|
| `OGMR_RUN_STATE_FINISHED` | `0` | 自然排空终止态（对 NULL 句柄亦返回此值）。 |
| `OGMR_RUN_STATE_ACTIVE` | `1` | 活跃运行态，接受 ogmrRunStep、ogmrRunCancel 与 ogmrChannelWake。 |
| `OGMR_RUN_STATE_CANCELLED` | `2` | 经 ogmrRunCancel 显式取消的终态。 |
| `OGMR_RUN_STATE_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrChannelDirection`

边界信道相对于核心流图的方向。

| 枚举成员 | 整型值 | 规范语义 |
|---|---|---|
| `OGMR_CHANNEL_DIRECTION_IN` | `0` | 自动开启的无概念 世界 → 流图 供给信道。 |
| `OGMR_CHANNEL_DIRECTION_OUT` | `1` | 流图 → 世界 动作信道（conceptId != 0）或终端耗散汇（conceptId == 0）。 |
| `OGMR_CHANNEL_DIRECTION_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrCloseReason`

边界信道关闭时在 `closeChannel` 中报告的终止原因。

| 枚举成员 | 整型值 | 规范语义 |
|---|---|---|
| `OGMR_CLOSE_REASON_DEPLETED` | `0` | 测度自然排空或 Run 静默耗尽。 |
| `OGMR_CLOSE_REASON_BY_WORLD` | `1` | 由适配器主动关闭（Open/StepContextClose），或 IN 信道 openChannel 返回 B_eff == 0。 |
| `OGMR_CLOSE_REASON_CANCELLED` | `2` | 宿主显式调用 ogmrRunCancel。 |
| `OGMR_CLOSE_REASON_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrDiagnosticCode`

运行时钳制与激活上限诊断码。

| 枚举成员 | 整型值 | 规范语义 |
|---|---|---|
| `OGMR_DIAGNOSTIC_CODE_NONE` | `0` | 哨兵值 / 无诊断。 |
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | `1` | openChannel 返回 NaN 或负带宽，已钳制为 0.0。 |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | `2` | IN stepChannel 返回 NaN、+-INFINITY、< 0.0 或 > budget，已钳制。 |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | `3` | OUT(concept) stepChannel 返回 NaN、+-INFINITY、< 0.0 或 > budget，已钳制。 |
| `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` | `4` | 单步累计 AddMatch 增益之和超过 1.0，已按比例归一化。 |
| `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `5` | 触及 maxActivationsPerStep 上限，剩余就绪任务已顺延至下一拍。 |
| `OGMR_DIAGNOSTIC_CODE_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

---

## 5. 标准布局结构体与已验证 64 位二进制 ABI（16 个结构体）

全部 16 个公开结构体均采用零隐式依赖的 C11 标准布局；以下 `sizeof`、`alignof`、填充字节与逐字段 `offsetof` 均由 Lean 4 内核计算并通过 C11 `_Static_assert` 与 `ogmr.h` 逐一交叉锁定（LP64 / LLP64 64 位目标平台）。

### 5.1 64 位布局总览

| 结构体 | `sizeof` (64-bit) | `alignof` | 填充字节 | 用途 |
|---|---|---|---|---|
| `OgmrBytesView` | `16` | `8` | `0` | 非拥有不透明字节切片，表示世界上下文 Locus x（核心传入非空切片时保证 16 字节对齐）。 |
| `OgmrStringView` | `16` | `8` | `0` | 非拥有 UTF-8 字节切片（以 NUL 结尾的 C 字符串可传 OGMR_STRLEN）。 |
| `OgmrRange` | `16` | `8` | `0` | 闭非空实数区间 [min, max]，支持 -INFINITY 与 +INFINITY 无界端点。 |
| `OgmrAllocator` | `32` | `8` | `0` | 可选自定义对齐内存分配器（于 ogmrContextCreate 时按值拷贝）。 |
| `OgmrContextDesc` | `24` | `8` | `4` | 引擎级数值与防 DoS 安全配置（全零初始化即采用安全默认值）。 |
| `OgmrConceptDesc` | `32` | `8` | `0` | 词典概念描述符（32 字节，零填充）。 |
| `OgmrNodeDesc` | `40` | `8` | `4` | 表面图节点描述符（40 字节）。 |
| `OgmrChannelDesc` | `32` | `8` | `4` | 纯内部有向测度队列描述符（32 字节）。 |
| `OgmrWireDesc` | `40` | `8` | `4` | 组合中跨模式直连边描述符（40 字节）。 |
| `OgmrRunDesc` | `32` | `8` | `4` | 可选每 Run 配置，于 ogmrRunCreate 时按值拷贝（32 字节）。 |
| `OgmrChannelOpen` | `64` | `8` | `0` | 纯信道创建载荷（64 字节单缓存行，零填充，不含任何图节点/实例来源标识）。 |
| `OgmrChannelStep` | `72` | `8` | `0` | 覆盖全部有效带宽 [0, +INFINITY] 的统一测度传输载荷（72 字节，零填充）。 |
| `OgmrChannelClose` | `64` | `8` | `4` | 必然送达的信道关闭载荷（64 字节单缓存行）。 |
| `OgmrLocusMergeEntry` | `24` | `8` | `0` | 传入 N 元 mergeLoci 的加权位置条目（24 字节，零填充）。 |
| `OgmrDiagnostic` | `32` | `8` | `4` | 运行时钳制与激活上限诊断载荷（32 字节）。 |
| `OgmrAdapter` | `48` | `8` | `0` | 纯回调适配器虚表，于 ogmrRunCreate 时按值拷贝（48 字节，零填充）。 |

### 5.2 逐结构体字段与偏移定义

#### `OgmrBytesView`

非拥有不透明字节切片，表示世界上下文 Locus x（核心传入非空切片时保证 16 字节对齐）。 64 位二进制布局：`sizeof = 16`、`alignof = 8`、填充字节 = `0`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `data` | `const void*` | `8` | 字节指针（仅当 size == 0 时允许为 NULL）。 |
| `+8` | `size` | `size_t` | `8` | 字节长度。 |

#### `OgmrStringView`

非拥有 UTF-8 字节切片（以 NUL 结尾的 C 字符串可传 OGMR_STRLEN）。 64 位二进制布局：`sizeof = 16`、`alignof = 8`、填充字节 = `0`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `data` | `const char*` | `8` | UTF-8 字节指针（仅当 length == 0 时允许为 NULL）。 |
| `+8` | `length` | `size_t` | `8` | UTF-8 字节数（非码点数），或 OGMR_STRLEN。 |

#### `OgmrRange`

闭非空实数区间 [min, max]，支持 -INFINITY 与 +INFINITY 无界端点。 64 位二进制布局：`sizeof = 16`、`alignof = 8`、填充字节 = `0`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `min` | `double` | `8` | 下界（非 NaN、非 +INFINITY，且 min <= max）。 |
| `+8` | `max` | `double` | `8` | 上界（非 NaN、非 -INFINITY，且 min <= max）。 |

#### `OgmrAllocator`

可选自定义对齐内存分配器（于 ogmrContextCreate 时按值拷贝）。 64 位二进制布局：`sizeof = 32`、`alignof = 8`、填充字节 = `0`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `userdata` | `void*` | `8` | 不透明分配器上下文（须长于 OgmrContext 及全部派生对象存活）。 |
| `+8` | `allocate` | `OgmrAllocateFn` | `8` | 必填对齐内存分配回调。 |
| `+16` | `reallocate` | `OgmrReallocateFn` | `8` | 必填对齐内存重分配回调。 |
| `+24` | `deallocate` | `OgmrDeallocateFn` | `8` | 必填对齐内存释放回调。 |

#### `OgmrContextDesc`

引擎级数值与防 DoS 安全配置（全零初始化即采用安全默认值）。 64 位二进制布局：`sizeof = 24`、`alignof = 8`、填充字节 = `4`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `allocator` | `const OgmrAllocator*` | `8` | 自定义分配器，传 NULL 使用标准系统堆。 |
| `+8` | `maxActivationsPerStep` | `uint32_t` | `4` | 单步同步级联与 LIF 激活上限（0 = 默认 65536）。 |
| `+16` | `quantumEpsilon` | `double` | `8` | 无量纲相对微尘比率（<0/NaN/Inf 非法；0.0 = 默认 1e-9）。 |

#### `OgmrConceptDesc`

词典概念描述符（32 字节，零填充）。 64 位二进制布局：`sizeof = 32`、`alignof = 8`、填充字节 = `0`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | 必填非空 UTF-8 概念名，在概念命名空间内唯一。 |
| `+16` | `measureId` | `OgmrMeasureId` | `4` | 可选绑定测度（0 = 未绑定无量纲算子；非 0 则须已注册于构建器）。 |
| `+20` | `paramRangeCount` | `uint32_t` | `4` | 概念参数个数。 |
| `+24` | `paramRanges` | `const OgmrRange*` | `8` | 参数钳制区间数组（计数在前指针在后；仅 paramRangeCount == 0 时可为 NULL）。 |

#### `OgmrNodeDesc`

表面图节点描述符（40 字节）。 64 位二进制布局：`sizeof = 40`、`alignof = 8`、填充字节 = `4`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | 0 = 继承自绑定概念（当 conceptId == 0 或概念未绑定测度时必填非 0）。 |
| `+4` | `conceptId` | `OgmrConceptId` | `4` | 0 = 内部/自动 IN 节点；非 0 = 自动世界 OUT 动作节点。 |
| `+8` | `threshold` | `double` | `8` | 有限 LIF 阈值 Theta >= 0.0。 |
| `+16` | `leak` | `double` | `8` | 有限 LIF 漏率 gamma >= 0.0（Theta == 0 时允许 > 0，降阶时忽略）。 |
| `+24` | `paramCount` | `uint32_t` | `4` | conceptId == 0 时须为 0，否则须等于 concept.paramRangeCount。 |
| `+32` | `params` | `const double*` | `8` | 有限参数值数组，编译期钳制至 concept.paramRanges。 |

#### `OgmrChannelDesc`

纯内部有向测度队列描述符（32 字节）。 64 位二进制布局：`sizeof = 32`、`alignof = 8`、填充字节 = `4`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | 1-based 起点节点 ID（须 != 0）。 |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | 1-based 终点节点 ID（须 != 0）。 |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | 内部源节点须为 NONE；概念源节点须为 FLOW、MATCH 或 REST。 |
| `+16` | `weight` | `double` | `8` | 有限次马尔可夫权重，取值 [0.0, 1.0]。 |
| `+24` | `bandwidth` | `double` | `8` | 严格正信道容量，取值 (0.0, +INFINITY]。 |

#### `OgmrWireDesc`

组合中跨模式直连边描述符（40 字节）。 64 位二进制布局：`sizeof = 40`、`alignof = 8`、填充字节 = `4`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `fromInstanceId` | `OgmrInstanceId` | `4` | 1-based 源实例 ID。 |
| `+4` | `fromNodeId` | `OgmrNodeId` | `4` | 源模式内的 1-based 节点 ID。 |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | 按源节点 conceptId 校验出口类别。 |
| `+12` | `toInstanceId` | `OgmrInstanceId` | `4` | 1-based 目标实例 ID。 |
| `+16` | `toNodeId` | `OgmrNodeId` | `4` | 目标模式内的 1-based 节点 ID。 |
| `+24` | `weight` | `double` | `8` | 有限次马尔可夫权重，取值 [0.0, 1.0]。 |
| `+32` | `bandwidth` | `double` | `8` | 严格正连线容量，取值 (0.0, +INFINITY]。 |

#### `OgmrRunDesc`

可选每 Run 配置，于 ogmrRunCreate 时按值拷贝（32 字节）。 64 位二进制布局：`sizeof = 32`、`alignof = 8`、填充字节 = `4`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `initialLocus` | `OgmrBytesView` | `16` | 由核心拷贝并传入规范自动 IN 信道开启的初始位置。 |
| `+16` | `sourceTag` | `uint64_t` | `8` | 宿主不透明施法者/归属标签（0 合法且核心不解释）。 |
| `+24` | `stepMode` | `OgmrStepMode` | `4` | FIXED（0）或 EXACT_SUBSTEP（1）。 |

#### `OgmrChannelOpen`

纯信道创建载荷（64 字节单缓存行，零填充，不含任何图节点/实例来源标识）。 64 位二进制布局：`sizeof = 64`、`alignof = 8`、填充字节 = `0`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `channel` | `OgmrChannel` | `8` | 一等内存池归属信道句柄。 |
| `+8` | `direction` | `OgmrChannelDirection` | `4` | IN 或 OUT。 |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | 0 = 自动 IN 或终端 OUT(NONE) 耗散汇。 |
| `+20` | `paramCount` | `uint32_t` | `4` | 已钳制参数个数（IN 与 OUT(NONE) 为 0）。 |
| `+24` | `params` | `const double*` | `8` | 不可变已钳制参数数组（paramCount == 0 时为 NULL）。 |
| `+32` | `topologyBandwidth` | `double` | `8` | 核心推导的传递式单位一致拓扑瓶颈，取值 (0.0, +INFINITY]。 |
| `+40` | `locus` | `OgmrBytesView` | `16` | 16 字节对齐的初始上下文位置。 |
| `+56` | `sourceTag` | `uint64_t` | `8` | 所属 Run 的 sourceTag。 |

#### `OgmrChannelStep`

覆盖全部有效带宽 [0, +INFINITY] 的统一测度传输载荷（72 字节，零填充）。 64 位二进制布局：`sizeof = 72`、`alignof = 8`、填充字节 = `0`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `channel` | `OgmrChannel` | `8` | 一等内存池归属信道句柄。 |
| `+8` | `direction` | `OgmrChannelDirection` | `4` | IN 或 OUT。 |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | 0 = IN 或终端 OUT(NONE) 耗散汇。 |
| `+20` | `paramCount` | `uint32_t` | `4` | 已钳制参数个数。 |
| `+24` | `params` | `const double*` | `8` | 不可变已钳制参数数组。 |
| `+32` | `dTau` | `double` | `8` | 精确生效时长（Stage-0 唤醒时为 0.0；EXACT_SUBSTEP 或提前排空时为子步时长）。 |
| `+40` | `budget` | `double` | `8` | 标量传输上限（无上限 IN 为 +INFINITY；Stage-0 唤醒为 0.0）。 |
| `+48` | `locus` | `OgmrBytesView` | `16` | 16 字节对齐的实时上下文位置。 |
| `+64` | `sourceTag` | `uint64_t` | `8` | 所属 Run 的 sourceTag。 |

#### `OgmrChannelClose`

必然送达的信道关闭载荷（64 字节单缓存行）。 64 位二进制布局：`sizeof = 64`、`alignof = 8`、填充字节 = `4`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `channel` | `OgmrChannel` | `8` | 一等信道句柄（在 ogmrRunRelease 前保持内存有效）。 |
| `+8` | `direction` | `OgmrChannelDirection` | `4` | IN 或 OUT。 |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | 0 = IN 或终端 OUT(NONE) 耗散汇。 |
| `+20` | `reason` | `OgmrCloseReason` | `4` | DEPLETED、BY_WORLD 或 CANCELLED。 |
| `+24` | `paramCount` | `uint32_t` | `4` | 已钳制参数个数。 |
| `+32` | `params` | `const double*` | `8` | 不可变已钳制参数数组。 |
| `+40` | `locus` | `OgmrBytesView` | `16` | 16 字节对齐的终态上下文位置。 |
| `+56` | `sourceTag` | `uint64_t` | `8` | 所属 Run 的 sourceTag。 |

#### `OgmrLocusMergeEntry`

传入 N 元 mergeLoci 的加权位置条目（24 字节，零填充）。 64 位二进制布局：`sizeof = 24`、`alignof = 8`、填充字节 = `0`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `locus` | `OgmrBytesView` | `16` | 16 字节对齐的输入分支位置。 |
| `+16` | `weight` | `double` | `8` | 未归一化的正标量测度权重（无需和为 1）。 |

#### `OgmrDiagnostic`

运行时钳制与激活上限诊断载荷（32 字节）。 64 位二进制布局：`sizeof = 32`、`alignof = 8`、填充字节 = `4`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `code` | `OgmrDiagnosticCode` | `4` | 诊断码（1..5）。 |
| `+8` | `channel` | `OgmrChannel` | `8` | 触发诊断的信道句柄（ACTIVATION_LIMIT_HIT 时为 NULL）。 |
| `+16` | `reported` | `double` | `8` | 适配器返回的原始值、增益和或激活上限。 |
| `+24` | `clamped` | `double` | `8` | 核心实际生效的消毒后数值。 |

#### `OgmrAdapter`

纯回调适配器虚表，于 ogmrRunCreate 时按值拷贝（48 字节，零填充）。 64 位二进制布局：`sizeof = 48`、`alignof = 8`、填充字节 = `0`。

| `offsetof` | 字段名 | C11 类型 | 字节数 | 字段说明 |
|---|---|---|---|---|
| `+0` | `userdata` | `void*` | `8` | 宿主世界不透明指针（ogmrRunCreate 与 ogmrRunRelease 绝不访问）。 |
| `+8` | `openChannel` | `OgmrOpenChannelFn` | `8` | 必填：返回权威有效带宽 B_eff ∈ [0.0, +INFINITY]。 |
| `+16` | `stepChannel` | `OgmrStepChannelFn` | `8` | 必填：返回有限供给或消耗量，取值 [0.0, budget]。 |
| `+24` | `closeChannel` | `OgmrCloseChannelFn` | `8` | 必填：必然送达的信道关闭通知（在此撤销可逆世界调制）。 |
| `+32` | `mergeLoci` | `OgmrMergeLociFn` | `8` | 可选：N 元加权重心合并（NULL = 选取最大权重分支）。 |
| `+40` | `onDiagnostic` | `OgmrDiagnosticFn` | `8` | 可选：接收运行时钳制与激活上限诊断通知。 |

---

## 6. 完整导出函数参考（共 38 个函数）

以下按功能分组列出 `ogmr.h` 全部 38 个导出 C11 函数的精确原型、前置条件、语义契约与 `OgmrStatus` 返回矩阵。

### 上下文管理（Context） (2)

#### `ogmrContextCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrContextCreate(const OgmrContextDesc* desc, OgmrContext* outContext);
```

创建新的 `OgmrContext`，管理自定义分配器、数值/防 DoS 守卫配置及全局测度/概念 ID 分配。

**前置条件**

- `outContext` 必须非 `NULL`（入口处先清零为 `NULL`）。
- `desc` 可为 `NULL`（采用默认系统堆、`maxActivationsPerStep = 65536`、`quantumEpsilon = 1e-9`）。
- 若 `desc->allocator` 非 `NULL`，三个分配器回调必须全部非 `NULL`。
- `desc->quantumEpsilon` 须为有限非负数（`0.0` 选用默认值 `1e-9`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 上下文创建成功并写入 `*outContext`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `outContext == NULL`、分配器回调不完整，或 `quantumEpsilon` 为负/NaN/无穷大。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 分配器分配失败。 |

#### `ogmrContextRelease`

```c
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);
```

释放 `OgmrContext` 句柄。传入 `NULL` 为安全空操作；派生对象内部自行保活所需状态。

**前置条件**

- `context` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

### 词典构建与符号查询（Lexicon） (10)

#### `ogmrLexiconBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderCreate(OgmrContext context, OgmrLexiconBuilder* outBuilder);
```

创建关联至 `context` 的可变 `OgmrLexiconBuilder`。

**前置条件**

- `context` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 词典构建器创建成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` 或 `outBuilder == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrLexiconBuilderImport`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderImport(OgmrLexiconBuilder builder, OgmrLexicon sourceLexicon);
```

将 `sourceLexicon` 的全部测度、概念与转换边原子导入 `builder`，严格保留上下文唯一 ID。相同 ID 的菱形重复导入为幂等合并；同一命名空间内不同 ID 发生同名冲突时原子失败且不修改 `builder`。

**前置条件**

- `builder` 与 `sourceLexicon` 必须非 `NULL` 且同属一个 `OgmrContext`。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 符号与转换边合并完成。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、`sourceLexicon == NULL` 或跨上下文不匹配。 |
| `OGMR_STATUS_ALREADY_EXISTS` | 测度或概念命名空间内存在不同 ID 同名冲突（`builder` 保持未修改）。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败（`builder` 保持未修改）。 |

#### `ogmrLexiconBuilderAddMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);
```

在测度命名空间中注册非空唯一 UTF-8 测度名，并分配上下文唯一的 `OgmrMeasureId`。

**前置条件**

- `builder` 与 `outMeasureId` 必须非 `NULL`（入口处 `*outMeasureId` 清零为 `0`）。
- `name` 必须非空（`data != NULL` 且解析后长度 `> 0`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 测度注册成功并写入 `*outMeasureId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空句柄/输出指针，或 `name` 为空/非法。 |
| `OGMR_STATUS_ALREADY_EXISTS` | `builder` 中已存在精确同名的测度。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrLexiconBuilderAddConversion`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConversion(OgmrLexiconBuilder builder, OgmrMeasureId fromMeasureId, OgmrMeasureId toMeasureId, double rate, double loss);
```

添加有向转换边 `(fromMeasureId -> toMeasureId)`，指定转换率 `rate` 与损耗比例 `loss`。允许同对测度间存在多条平行边，编译期自动择优。

**前置条件**

- `builder != NULL`、`fromMeasureId != 0`、`toMeasureId != 0`。
- `rate` 有限且 `> 0.0`；`loss` 有限且 `0.0 <= loss < 1.0`。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 转换边添加成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、哨兵 `0` ID，或 `rate` / `loss` 超出合法值域。 |
| `OGMR_STATUS_NOT_FOUND` | `fromMeasureId` 或 `toMeasureId` 未注册于 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrLexiconBuilderAddConcept`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddConcept(OgmrLexiconBuilder builder, const OgmrConceptDesc* desc, OgmrConceptId* outConceptId);
```

在概念命名空间中注册非空唯一 UTF-8 概念名、可选绑定测度（`0` = 未绑定无量纲算子）及已校验的参数区间数组（支持 `-INFINITY`/`+INFINITY` 无界端点）。

**前置条件**

- `builder`、`desc` 与 `outConceptId` 必须非 `NULL`（入口处 `*outConceptId` 清零为 `0`）。
- `desc->name` 必须非空；`desc->paramRangeCount == 0 || desc->paramRanges != NULL`。
- 每个 `OgmrRange` 须满足 `!isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max`。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 概念注册成功并写入 `*outConceptId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针、空名称、非零计数配空 `paramRanges`，或非法 `OgmrRange`。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `desc->measureId` 未注册于 `builder`。 |
| `OGMR_STATUS_ALREADY_EXISTS` | `builder` 中已存在精确同名的概念。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrLexiconBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderBuild(OgmrLexiconBuilder builder, OgmrLexicon* outLexicon);
```

执行全局 Bellman-Ford 无套利校验（任意环满足 `prod(rate / (1 - loss)) <= 1`）并预计算规范四元全源最优转换路由，生成不可变 `OgmrLexicon`。构建器保持完整可继续编辑。

**前置条件**

- `builder` 与 `outLexicon` 必须非 `NULL`（入口处 `*outLexicon` 清零为 `NULL`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 不可变 `OgmrLexicon` 构建成功并写入 `*outLexicon`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outLexicon == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 转换图中存在套利环（`prod(rate / (1 - loss)) > 1`）。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrLexiconBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);
```

释放可变 `OgmrLexiconBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

#### `ogmrLexiconFindMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindMeasure(OgmrLexicon lexicon, OgmrStringView name, OgmrMeasureId* outMeasureId);
```

在已编译 `lexicon` 中按精确 UTF-8 名称解析已注册测度的上下文唯一 `OgmrMeasureId`。

**前置条件**

- `lexicon` 与 `outMeasureId` 必须非 `NULL`（入口处 `*outMeasureId` 清零为 `0`）。
- `name` 必须非空。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 找到对应测度并将 ID 写入 `*outMeasureId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空句柄/输出指针，或 `name` 为空/非法。 |
| `OGMR_STATUS_NOT_FOUND` | `lexicon` 中不存在该精确 UTF-8 名称的测度。 |

#### `ogmrLexiconFindConcept`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconFindConcept(OgmrLexicon lexicon, OgmrStringView name, OgmrConceptId* outConceptId);
```

在已编译 `lexicon` 中按精确 UTF-8 名称解析已注册概念的上下文唯一 `OgmrConceptId`。

**前置条件**

- `lexicon` 与 `outConceptId` 必须非 `NULL`（入口处 `*outConceptId` 清零为 `0`）。
- `name` 必须非空。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 找到对应概念并将 ID 写入 `*outConceptId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空句柄/输出指针，或 `name` 为空/非法。 |
| `OGMR_STATUS_NOT_FOUND` | `lexicon` 中不存在该精确 UTF-8 名称的概念。 |

#### `ogmrLexiconRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);
```

释放不可变 `OgmrLexicon`（`NULL` 安全空操作；由依赖的模式、图与构建器内部保活）。

**前置条件**

- `lexicon` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

### 模式构建与直接编译（Pattern） (7)

#### `ogmrPatternBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderCreate(OgmrLexicon lexicon, OgmrPatternBuilder* outBuilder);
```

创建绑定至已编译 `lexicon` 的纯 `G = (V, E)` 模式构建器 `OgmrPatternBuilder`。

**前置条件**

- `lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 模式构建器创建成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` 或 `outBuilder == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderAddNode`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddNode(OgmrPatternBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);
```

向 `builder` 添加表面节点，立即校验绑定概念测度一致性与严格参数个数，并写入 1-based 局部 `OgmrNodeId`。

**前置条件**

- `builder`、`desc` 与 `outNodeId` 必须非 `NULL`（入口处 `*outNodeId` 清零为 `0`）。
- `threshold` 与 `leak` 必须为有限非负数。
- 若 `conceptId == 0`：`measureId != 0` 且 `paramCount == 0`；若 `conceptId != 0`：`paramCount == concept.paramRangeCount`、全部 `params[i]` 有限，且 `measureId` 要么继承（`0`，限已绑定概念）要么等于 `concept.measureId`。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 节点添加成功并将 1-based ID 写入 `*outNodeId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针、内部/未绑定节点缺测度、绑定测度冲突、参数个数不符，或非法浮点数。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `measureId` 或 `conceptId` 不存在于构建器所属 `OgmrLexicon`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderAddChannel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderAddChannel(OgmrPatternBuilder builder, const OgmrChannelDesc* desc);
```

添加有向内部测度队列 `(fromNodeId -> toNodeId)`，带宽严格为正 `B ∈ (0, +INFINITY]`，权重满足有限次马尔可夫约束 `[0, 1]`。

**前置条件**

- `builder` 与 `desc` 必须非 `NULL`；`fromNodeId != 0` 且 `toNodeId != 0`。
- `exitKind == OGMR_EXIT_KIND_NONE` 当且仅当源节点 `conceptId == 0`，否则为 `FLOW`、`MATCH` 或 `REST`。
- `weight` 有限且位于 `[0.0, 1.0]`；`bandwidth > 0.0`（有限或 `+INFINITY`，不可为 `NaN`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 内部信道添加成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针、哨兵 `0` 节点 ID、`exitKind` 不匹配、非法权重，或 `bandwidth <= 0` / `NaN`。 |
| `OGMR_STATUS_NOT_FOUND` | `fromNodeId` 或 `toNodeId` 在 `builder` 中不存在。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderBuild`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuild(OgmrPatternBuilder builder, OgmrPattern* outPattern);
```

校验并编译可复用不可变 `OgmrPattern`（允许 0 个自动 `IN` 入口以便作为子模块组合）。构建器保持完整。

**前置条件**

- `builder` 与 `outPattern` 必须非 `NULL`（入口处 `*outPattern` 清零为 `NULL`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 不可变 `OgmrPattern` 编译成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outPattern == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 空模式、出边权重和 `> 1.0`、测度转换不可达，或存在非压缩无穷带宽环。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderBuildGraph`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrPatternBuilderBuildGraph(OgmrPatternBuilder builder, OgmrGraph* outGraph);
```

将独立模式直接编译为可执行 Core IR `OgmrGraph`：推导规范自动 `IN` 入口（要求 `>= 1`）与自动 `OUT` 节点，校验权重和、APSP 可达性与零延迟压缩环，并推导传递式 `topologyBandwidth`。

**前置条件**

- `builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 可执行 `OgmrGraph` 编译成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outGraph == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 缺少自动 `IN` 入口、出边权重和 `> 1.0`、转换不可达，或存在非压缩无穷带宽环。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrPatternBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternBuilderRelease(OgmrPatternBuilder builder);
```

释放 `OgmrPatternBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

#### `ogmrPatternRelease`

```c
OGMR_API void OGMR_CALL ogmrPatternRelease(OgmrPattern pattern);
```

释放已编译 `OgmrPattern`（`NULL` 安全空操作；由依赖的组合内部保活）。

**前置条件**

- `pattern` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

### 模块化组合与图生命周期（Composition & Graph） (6)

#### `ogmrCompositionBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderCreate(OgmrLexicon lexicon, OgmrCompositionBuilder* outBuilder);
```

创建面向统一已编译 `lexicon` 的模块化组合构建器 `OgmrCompositionBuilder`。

**前置条件**

- `lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 组合构建器创建成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` 或 `outBuilder == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrCompositionBuilderAddInstance`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddInstance(OgmrCompositionBuilder builder, OgmrPattern pattern, OgmrInstanceId* outInstanceId);
```

在 `builder` 中实例化 `pattern` 并写入其 1-based 局部 `OgmrInstanceId`。`pattern` 所引用的全部测度与概念 ID 必须同属同一 `OgmrContext` 且均已存在于 `builder` 的目标词典中。

**前置条件**

- `builder`、`pattern` 与 `outInstanceId` 必须非 `NULL`（入口处 `*outInstanceId` 清零为 `0`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 模式实例化成功并写入 `*outInstanceId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针或跨上下文 `pattern`。 |
| `OGMR_STATUS_NOT_FOUND` | `pattern` 引用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrCompositionBuilderAddWire`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderAddWire(OgmrCompositionBuilder builder, const OgmrWireDesc* desc);
```

添加跨实例内部直连边 `(fromInstanceId, fromNodeId, exitKind) -> (toInstanceId, toNodeId)`，带宽严格为正 `B > 0`。

**前置条件**

- `builder` 与 `desc` 必须非 `NULL`；四个实例/节点 ID 均须非零。
- `exitKind`、`weight ∈ [0, 1]` 与 `bandwidth > 0` 遵循与 `ogmrPatternBuilderAddChannel` 相同的校验规则。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 跨实例连线添加成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针、哨兵 `0` ID、`exitKind` 不匹配、非法权重，或 `bandwidth <= 0` / `NaN`。 |
| `OGMR_STATUS_NOT_FOUND` | 未知实例 ID 或目标模式中不存在对应节点 ID。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrCompositionBuilderBuildGraph`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrCompositionBuilderBuildGraph(OgmrCompositionBuilder builder, OgmrGraph* outGraph);
```

将全部实例与连线无损展平（零来源 ID 泄露）为纯 Core IR `OgmrGraph`，在目标词典下统一校验合并权重和、全局 APSP 可达性、自动 `IN` 入口（`>= 1`）与零延迟压缩环。构建器保持完整。

**前置条件**

- `builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 可执行 `OgmrGraph` 编译成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outGraph == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 无实例、缺少自动 `IN` 入口、合并权重和 `> 1.0`、跨实例转换不可达，或存在非压缩无穷带宽环。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrCompositionBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrCompositionBuilderRelease(OgmrCompositionBuilder builder);
```

释放 `OgmrCompositionBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

#### `ogmrGraphRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);
```

释放已编译 `OgmrGraph`（`NULL` 安全空操作；由活跃 Run 内部保活）。

**前置条件**

- `graph` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

### 回调作用域上下文操作（Scoped Callbacks） (6)

#### `ogmrOpenContextSetLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextSetLocus(OgmrOpenContext context, OgmrBytesView locus);
```

在 `openChannel` 回调期间更新信道初始位置（核心立即拷贝字节；多次写入以最后一次为准）。

**前置条件**

- `context` 必须为当前活跃 `IN` 或 `OUT(concept)` `openChannel` 调用的有效令牌。
- `locus.size == 0 || locus.data != NULL`。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 初始位置更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` 或 `locus.size > 0 && locus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在 `openChannel` 作用域外调用，或在终端 `OUT(NONE)` 耗散汇上调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝位置缓冲区失败。 |

#### `ogmrOpenContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOpenContextClose(OgmrOpenContext context);
```

在 `openChannel` 期间立即关闭 `IN` 或 `OUT(concept)` 信道：忽略返回带宽，跳过 `stepChannel`（零 `FLOW`、零吸收），将到达的 `Q` 直接转交 `REST`，并派发 `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`。

**前置条件**

- `context` 必须为当前活跃 `IN` 或 `OUT(concept)` `openChannel` 调用的有效令牌。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 已排期立即关闭。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在 `openChannel` 作用域外调用，或在不可拒绝的终端 `OUT(NONE)` 耗散汇上调用。 |

#### `ogmrStepContextSetLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextSetLocus(OgmrStepContext context, OgmrBytesView locus);
```

在 `stepChannel` 回调期间更新信道实时位置 `x(tau)`（核心立即拷贝字节；多次写入以最后一次为准）。

**前置条件**

- `context` 必须为当前活跃 `IN` 或 `OUT(concept)` `stepChannel` 调用的有效令牌。
- `locus.size == 0 || locus.data != NULL`。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 实时位置更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL` 或 `locus.size > 0 && locus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在 `stepChannel` 作用域外调用，或在终端 `OUT(NONE)` 耗散汇上调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝位置缓冲区失败。 |

#### `ogmrStepContextAddMatch`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextAddMatch(OgmrStepContext context, OgmrBytesView hitLocus, double gain);
```

在 `OUT(concept)` 的 `stepChannel` 中追加无量纲接触/命中耦合增益（`gain >= 0`，每拍可调用 `0..N` 次且保序）。信道开放时仅作用于 `r_slice`，关闭时作用于 `r_slice + q_after`。若单步累计增益和超过 `1.0`，核心按比例归一化并触发 `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`。

**前置条件**

- `context` 必须为当前活跃 `OUT(concept)` `stepChannel` 调用的有效令牌。
- `hitLocus.size == 0 || hitLocus.data != NULL`；`gain` 有限且 `>= 0.0`。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 命中条目追加成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`、非法 `hitLocus`，或 `gain` 为 `NaN`、`+-INFINITY` 或 `< 0.0`。 |
| `OGMR_STATUS_INVALID_STATE` | 在 `stepChannel` 作用域外调用，或在 `IN` / 终端 `OUT(NONE)` 信道上调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 追加命中条目失败。 |

#### `ogmrStepContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrStepContextClose(OgmrStepContext context);
```

请求于当前 `stepChannel` 结束时关闭信道，对 `OUT(concept)` 解封缓冲池 `P = r_slice + q_after` 并派发 `closeChannel(OGMR_CLOSE_REASON_BY_WORLD)`。

**前置条件**

- `context` 必须为当前活跃 `IN` 或 `OUT(concept)` `stepChannel` 调用的有效令牌。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 已排期于本步结束时关闭。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在 `stepChannel` 作用域外调用，或在不可拒绝的终端 `OUT(NONE)` 耗散汇上调用。 |

#### `ogmrLocusSinkWrite`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);
```

在 `mergeLoci` 回调中写入合并后的重心位置（核心立即拷贝字节；以最后一次写入为准）。若 `mergeLoci` 返回 `OGMR_FALSE` 则忽略；若返回 `OGMR_TRUE` 但未写入则回退至最大权重分支。

**前置条件**

- `sink` 必须为当前活跃 `mergeLoci` 调用的有效令牌。
- `locus.size == 0 || locus.data != NULL`。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 合并位置写入成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `sink == NULL` 或 `locus.size > 0 && locus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 在 `mergeLoci` 作用域外调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝位置缓冲区失败。 |

### 运行时步进与一等信道控制（Runtime & Channel） (7)

#### `ogmrRunCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrRunCreate(OgmrGraph graph, const OgmrAdapter* adapter, const OgmrRunDesc* desc, OgmrRun* outRun);
```

按值拷贝 `*adapter` 与 `*desc` 并创建 `ACTIVE` 态 `OgmrRun`。创建期间**绝不**调用任何适配器回调；全部自动 `IN` 信道于首次 `ogmrRunStep` 调用时按规范拓扑序开启。

**前置条件**

- `graph`、`adapter` 与 `outRun` 必须非 `NULL`（入口处 `*outRun` 清零为 `NULL`）。
- `adapter->openChannel`、`adapter->stepChannel` 与 `adapter->closeChannel` 必须非 `NULL`（`mergeLoci` 与 `onDiagnostic` 可选）。
- `desc` 可为 `NULL`（默认空 `initialLocus`、`sourceTag = 0`、`OGMR_STEP_MODE_FIXED`）；若非 `NULL`，其字段须合法。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 活跃 Run 创建成功并写入 `*outRun`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空必填指针、缺少必填回调、非法 `initialLocus` 或未知 `stepMode`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrRunStep`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrRunStep(OgmrRun run, double dTau);
```

以有限时间增量 `dTau >= 0.0`（`0.0` 执行纯事件与唤醒排空）将活跃 Run 推进确定性 Stage 0..3 流水线。

**前置条件**

- `run != NULL`、`run` 处于 `OGMR_RUN_STATE_ACTIVE` 且 `dTau` 有限非负。
- 严禁在 `run` 正在执行的适配器回调内部重入调用。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 本步执行完成（Run 可能保持 `ACTIVE` 或转入 `FINISHED`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `run == NULL`，或 `dTau` 为 `NaN`、负数或无穷大。 |
| `OGMR_STATUS_INVALID_STATE` | `run` 已进入 `FINISHED` 或 `CANCELLED` 终态。 |
| `OGMR_STATUS_REENTRANT_CALL` | 在 `run` 当前回调栈内发生重入调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 步进过程中内存分配失败。 |

#### `ogmrRunCancel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrRunCancel(OgmrRun run);
```

显式取消活跃 Run：直接向所有尚未关闭的 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道派发 `closeChannel(OGMR_CLOSE_REASON_CANCELLED)`（零 `stepChannel`、零级联）并转入 `OGMR_RUN_STATE_CANCELLED`。

**前置条件**

- `run != NULL` 且 `run` 处于 `OGMR_RUN_STATE_ACTIVE`。
- 严禁在 `run` 正在执行的适配器回调内部重入调用。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 全部开放信道已以 `CANCELLED` 关闭，Run 转入 `CANCELLED`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `run == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | `run` 已进入 `FINISHED` 或 `CANCELLED` 终态。 |
| `OGMR_STATUS_REENTRANT_CALL` | 在 `run` 当前回调栈内发生重入调用。 |

#### `ogmrRunRelease`

```c
OGMR_API void OGMR_CALL ogmrRunRelease(OgmrRun run);
```

销毁 `run` 及其完整 `OgmrChannel` 内存池（`NULL` 安全空操作）。绝不调用任何适配器回调；若开放信道需要关闭通知，须先调用 `ogmrRunCancel`。

**前置条件**

- `run` 可为 `NULL`；严禁在 `run` 当前回调栈内销毁其自身。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

#### `ogmrRunGetState`

```c
OGMR_API OgmrRunState OGMR_CALL ogmrRunGetState(OgmrRun run);
```

查询 Run 状态：对 `NULL` 或已自然排空的 Run 返回 `OGMR_RUN_STATE_FINISHED`（`0`），否则返回 `ACTIVE`（`1`）或 `CANCELLED`（`2`）。

**前置条件**

- `run` 可为 `NULL`。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

#### `ogmrChannelGetRun`

```c
OGMR_API OgmrRun OGMR_CALL ogmrChannelGetRun(OgmrChannel channel);
```

以 $O(1)$ 解析一等 `OgmrChannel` 句柄所属的 `OgmrRun`。当且仅当 `channel == NULL` 时返回 `NULL`。

**前置条件**

- `channel` 可为 `NULL`；非空句柄在所属 `OgmrRun` 被 `ogmrRunRelease` 释放前始终有效。

**返回值**：非 `OgmrStatus` 函数（见函数原型与上述说明）。

#### `ogmrChannelWake`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrChannelWake(OgmrChannel channel);
```

向 `channel` 所属的 `OgmrRun` 发送无载荷 1-bit Stage-0 唤醒信号。下次对该 Run 调用 `ogmrRunStep` 时，Stage 0 将以 `dTau = 0.0, budget = 0.0` 调用 `stepChannel`，使一切世界/位置/关闭变更均严格发生在回调内。

**前置条件**

- `channel != NULL`，其所属 `OgmrRun` 处于 `ACTIVE`，且 `channel` 为尚未关闭的 `IN` 或 `OUT(concept)` 信道。
- 严禁在所属 `OgmrRun` 当前回调栈内重入调用。

**返回状态码矩阵**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 信道已标记为所属 Run 的 Stage-0 唤醒目标。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `channel == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | `channel` 已关闭、为终端 `OUT(NONE)` 耗散汇，或其所属 Run 非 `ACTIVE`（`ogmrRunRelease` 前内存池安全）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 在所属 `OgmrRun` 当前回调栈内发生重入调用。 |

---

## 7. 最小完整 C11 调用示例

以下片段演示从创建 `OgmrContext`、注册词典、构建二节点图、运行单脉冲步进循环到按序释放资源的完整最小流程。

```c
#include <math.h>
#include <ogmr/ogmr.h>

static double on_open(void* ud, const OgmrChannelOpen* info, OgmrOpenContext ctx) {
    (void)ud; (void)ctx;
    return info->topologyBandwidth; /* or any authoritative B_eff in [0.0, +INFINITY] */
}

static double on_step(void* ud, const OgmrChannelStep* info, OgmrStepContext ctx) {
    (void)ud;
    if (info->direction == OGMR_CHANNEL_DIRECTION_IN) {
        ogmrStepContextClose(ctx);
        return 100.0; /* supply a 100-unit pulse and close IN */
    }
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) {
        return 0.0;   /* terminal unhandled dissipation sink (return ignored) */
    }
    return info->budget; /* absorb full slice budget */
}

static void on_close(void* ud, const OgmrChannelClose* info) {
    (void)ud; (void)info; /* revert reversible modulations here */
}

void run_example(void) {
    OgmrContext ctx = NULL;
    ogmrContextCreate(NULL, &ctx);

    OgmrLexiconBuilder lb = NULL;
    ogmrLexiconBuilderCreate(ctx, &lb);
    OgmrMeasureId mMana = 0;
    ogmrLexiconBuilderAddMeasure(lb, (OgmrStringView){ "mana", OGMR_STRLEN }, &mMana);

    OgmrConceptDesc cDesc = { { "burn", OGMR_STRLEN }, mMana, 0, NULL };
    OgmrConceptId cBurn = 0;
    ogmrLexiconBuilderAddConcept(lb, &cDesc, &cBurn);

    OgmrLexicon lex = NULL;
    ogmrLexiconBuilderBuild(lb, &lex);
    ogmrLexiconBuilderRelease(lb);

    OgmrPatternBuilder pb = NULL;
    ogmrPatternBuilderCreate(lex, &pb);
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    ogmrPatternBuilderAddNode(pb, &inDesc, &nIn);
    ogmrPatternBuilderAddNode(pb, &burnDesc, &nBurn);

    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, (double)INFINITY };
    ogmrPatternBuilderAddChannel(pb, &edge);

    OgmrGraph graph = NULL;
    ogmrPatternBuilderBuildGraph(pb, &graph);
    ogmrPatternBuilderRelease(pb);

    OgmrAdapter adapter = { NULL, on_open, on_step, on_close, NULL, NULL };
    OgmrRun run = NULL;
    ogmrRunCreate(graph, &adapter, NULL, &run);
    while (ogmrRunGetState(run) == OGMR_RUN_STATE_ACTIVE) {
        ogmrRunStep(run, 1.0 / 60.0);
    }

    ogmrRunRelease(run);
    ogmrGraphRelease(graph);
    ogmrLexiconRelease(lex);
    ogmrContextRelease(ctx);
}
```

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`）直接反射已编译的 Lean 4 内核环境与 `OGMR.AbiSpec` 自动生成。*
