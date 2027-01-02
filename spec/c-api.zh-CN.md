# OGMR C11 API 与二进制 ABI 参考（v1.1）

> Tier 3 — `native/include/ogmr/ogmr.h` 接口参考与 64 位标准布局 ABI

本文档说明 [`native/include/ogmr/ogmr.h`](../native/include/ogmr/ogmr.h)（规范基线 `v1.1`）：12 个不透明句柄、5 个值标识符、15 个回调类型定义、11 个 4 字节枚举、33 个 64 位标准布局结构体与 89 个导出函数。

连续理论见 [theory.zh-CN.md](theory.zh-CN.md)，运行时语义见 [runtime.zh-CN.md](runtime.zh-CN.md)，抽象接口见 [interface.zh-CN.md](interface.zh-CN.md)，形式化证明与 TCB 清单见 [verification.zh-CN.md](verification.zh-CN.md)。

## 目录

- [1. 头文件约定、通用契约与自定义分配器](#1-头文件约定通用契约与自定义分配器)
- [2. 不透明句柄、值标识符与回调类型定义](#2-不透明句柄值标识符与回调类型定义)
- [3. 回调作用域上下文与 C11 钳制差异](#3-回调作用域上下文与-c11-钳制差异)
- [4. 枚举定义（11 个 `*_FORCE32` 4 字节枚举）](#4-枚举定义11-个-_force32-4-字节枚举)
- [5. 标准布局结构体与 64 位 ABI（33 个结构体）](#5-标准布局结构体与-64-位-abi33-个结构体)
- [6. 导出 C11 函数（89 个函数）](#6-导出-c11-函数89-个函数)
- [7. 最小 C11 调用示例](#7-最小-c11-调用示例)
- [8. 形式化验证与 ABI TCB](#8-形式化验证与-abi-tcb)

---

## 1. 头文件约定、通用契约与自定义分配器

- **版本宏**：`OGMR_VERSION_MAJOR = 1` 与 `OGMR_VERSION_MINOR = 1` 将 C11 头文件锁定至规范基线 `v1.1`。`OGMR_VERSION_PATCH` 是从 `0` 起计的独立 12 位（`0..4095`）原生实现修订号，仅随缺陷修复与性能优化递增，不改变协议语义与二进制 ABI。`OGMR_MAKE_VERSION(major, minor, patch)` 将 `(major:10 | minor:10 | patch:12)` 打包为 `uint32_t`（`OGMR_VERSION`）。独立 C11 `_Static_assert` 校验宏取值、枚举宽度与取值以及 64 位结构体 `sizeof`/`alignof`/`offsetof`；类型化函数指针赋值校验导出函数与回调的签名兼容性。
- **调用与可见性宏**：每个导出函数均声明为 `OGMR_API <ret> OGMR_CALL <name>(...)`，每个回调指针类型均标注 `OGMR_CALL`。`OGMR_API` 按构建模式选择静态链接（`OGMR_STATIC`）、Windows DLL 导入/导出（经 `OGMR_EXPORTS` 切换 `__declspec(dllimport)` / `__declspec(dllexport)`）或 ELF/Mach-O 默认可见性；`OGMR_CALL` 在 Windows/Cygwin 下为 `__cdecl`，其余平台为默认 C ABI。结构体须保持自然平台对齐（禁止在 `#pragma pack(1)` 下包含 `ogmr.h`）。
- **基础标量与哨兵**：`OgmrBool` 为 4 字节 `uint32_t`（`OGMR_FALSE = 0`、`OGMR_TRUE = 1`）；`OGMR_STRLEN = SIZE_MAX` 指示 `OgmrStringView` 对以 NUL 结尾的 C 字符串调用 `strlen` 测长；五类值标识符均以 `0`（`OGMR_*_ID_NONE`）作为缺失哨兵（其中 `OgmrChannelId` 为 64 位 `uint64_t`）。

```c
#define OGMR_VERSION_MAJOR 1u
#define OGMR_VERSION_MINOR 1u
#define OGMR_VERSION_PATCH 0u
#define OGMR_MAKE_VERSION(major, minor, patch) \
    ((((uint32_t)(major) & 0x3FFu) << 22) | (((uint32_t)(minor) & 0x3FFu) << 12) | ((uint32_t)(patch) & 0xFFFu))
#define OGMR_VERSION OGMR_MAKE_VERSION(OGMR_VERSION_MAJOR, OGMR_VERSION_MINOR, OGMR_VERSION_PATCH)

#ifndef OGMR_API
#  if defined(OGMR_STATIC)
#    define OGMR_API
#  elif defined(_WIN32) || defined(__CYGWIN__)
#    if defined(OGMR_EXPORTS)
#      define OGMR_API __declspec(dllexport)
#    else
#      define OGMR_API __declspec(dllimport)
#    endif
#  elif (defined(__GNUC__) && __GNUC__ >= 4) || defined(__clang__)
#    define OGMR_API __attribute__((visibility("default")))
#  else
#    define OGMR_API
#  endif
#endif

#ifndef OGMR_CALL
#  if defined(_WIN32) || defined(__CYGWIN__)
#    define OGMR_CALL __cdecl
#  else
#    define OGMR_CALL
#  endif
#endif

typedef uint32_t OgmrBool;
#define OGMR_FALSE  ((OgmrBool)0u)
#define OGMR_TRUE   ((OgmrBool)1u)
#define OGMR_STRLEN SIZE_MAX
```

### 1.1 通用 ABI 契约

- **输出指针入口清零**：凡接收非 `NULL` 输出句柄、值标识符或输出结构体指针（`out*`，含 `*Info`、`OgmrConversionRoute`、`OgmrJsonError` 与 `OgmrValidationError`）的函数，均在校验其他参数前先将其清零或全零初始化（`NULL`、`0` / `OGMR_*_ID_NONE` 或全零字段）。
- **NULL 安全引用计数与任意释放顺序**：全部 `ogmr*AddRef` 与 `ogmr*Release` 函数对 `NULL` 均为空操作。共享不可变句柄（`OgmrContext`、`OgmrLexicon`、`OgmrGraph`、`OgmrAdapter`）采用内部原子引用计数并由依赖对象内部保活，可按任意顺序释放。一旦句柄的最后一个引用被释放（或独占构建器、`OgmrExecution` 传入 `ogmr*Release`），其可用生命周期即告结束，此后不得再传给任何 API 函数（例如 `ogmrExecutionGetState` 仅接受 `NULL` 或存活 `OgmrExecution`，不接受已释放句柄）。
- **Locus 16 字节对齐保证**：核心传入适配器回调的每个非空 `OgmrBytesView.data` 至少按 `max(16, alignof(max_align_t))` 字节对齐（64 位平台为 16 字节；`size == 0` 时 `data == NULL`）。这满足标准布局结构体的 C11 对齐要求，但宿主代码仍须自行遵守 C11 有效类型（effective type）、对象表示与生命周期规则。
- **数组视图（计数在前、指针在后）约定**：所有数组视图统一采用 `(count, ptr)` 顺序，并要求 `count == 0 || ptr != NULL`。
- **并发与线程安全**：共享不可变句柄（`OgmrContext`、`OgmrLexicon`、`OgmrGraph`、`OgmrAdapter`）支持跨线程无锁并发读取（`OgmrAdapter` 无状态，世界 `userdata` 在每次 `Step`/`Cancel` 调用时传入并只需在单次调用期间有效）。独占所有权的可变构建器（`OgmrLexiconBuilder`、`OgmrGraphBuilder`、`OgmrAdapterBuilder`）与 `OgmrExecution` 跨线程访问须由调用方进行外部同步。
- **借用视图与回调载荷生命周期**：只读查询输出（包含 `OgmrStringView`、`const OgmrMeasureId*`、`const OgmrParamDesc*`、`const double*` 或 `OgmrInstanceInfo.graph` 中借用子图 `OgmrGraph` 句柄的 `*Info` 结构体）不执行堆分配，在被查询的 `OgmrLexicon` 或 `OgmrGraph` 存活期间保持有效且线程安全（如需独立持有借用子图句柄，请调用 `ogmrGraphAddRef`）。回调载荷指针及其内嵌视图（`inLocus`、`outLocus`、`locus`、`params`、`entries`）仅在当前回调执行期间借用有效。`ogmrLexiconDumpJson` 与 `ogmrGraphDumpJson` 传给 `OgmrStringSinkFn` 的 UTF-8 切片仅在该同步回调期间有效，并在返回前经 `OgmrContext` 分配器释放。
- **编译期有理数校验与单次舍入物化**：构建期校验与图编译（`ogmrLexiconBuilderBuild`、`ogmrGraphBuilderBuild`）对传入的 IEEE-754 输入执行有理数运算，覆盖次马尔可夫权重和、无套利环检查、规范 APSP 路由、平行无限边合并、零延迟收缩环与拓扑带宽求解。落在 `(1, 1 + n * 2^-52]` 内的出边 `(node, exit)` binary64 权重和（例如 `0.1 + 0.9`，其有理和为 `1 + 2^-55`）会被接受，并在降阶至 Core IR 时采用确定性注水式（water-filling）投影：反复将当前最大正权重向下递减 1 个可表示 binary64 ULP（等权时按最小边索引决胜）直至有理和 `<= 1`，同时保持各权重为正并在 `OgmrGraph` 中原样保留作者权重。有限正 `topologyBandwidth` 以单次就近偶舍入物化并钳制至 `[DBL_TRUE_MIN, DBL_MAX]`。
- **运行期 IEEE-754 Binary64 边界与不造量**：每次 `ogmrExecutionStep` 在有界工作量内终止（受 `maxActivationsPerStep` 与有限图规模约束）、保证不造量并以零堆分配提交回调后状态。所有 `double` 输入均按其实际 IEEE-754 binary64 数值求值，向下安全的内部扣减确保流量、消耗、命中、余量与耗散总和不超过已供给测度。在回调边界上，`budget` 对 `OUT(concept)` 公布向下安全的扣除 `FLOW` 后预算（上限 `DBL_MAX`），对 `OUT(NONE)` 公布合并或离散耗散量，对 `IN` 公布 `inChannelStep` 上限（`dTau == 0.0` 时为 `0.0`，无界 `B_eff == +INFINITY` 且 `dTau > 0.0` 时为 `+INFINITY`，有限 `B_eff` 且 `dTau > 0.0` 时为数学乘积 `B_eff * dTau` 的向下安全 binary64 投影并在有限溢出时饱和至 `DBL_MAX`，例如 `B_eff = DBL_MAX, dTau = 2.0` 公布 `DBL_MAX`）。对任意 `OUT(NONE)` 输出汇或 `ogmrExecutionCancel` 余量槽位，超过 `DBL_MAX` 的数值按至多 `16` 次有限 `DBL_MAX` 回调加至多 `4` 个可表示余数分片排空（每汇每步或每取消槽位上限 `20` 次回调，绝不发出 `INFINITY`）；超过 `16 * DBL_MAX` 的超出部分在权威内部账本中饱和且不再派发后续回调。有限支付（`<= DBL_MAX`）向下投影（`<= exact`，误差 `<= 1 ULP`）。对于低于 `DBL_TRUE_MIN`（`2^-1074`）的正内部余量：在连续 `OUT(NONE)` 刷新与 `ogmrExecutionCancel` 余量槽位上予以保留或省略而不发出零值回调；在离散 `OUT(NONE)` 溢出上，正的次 `DBL_TRUE_MIN` 余量在 C11 回调边界向下投影为 `0.0`。
- **运行期定宽精度与解析 LIF 衰减**：运行期数值算术采用无堆分配的定宽表示。核心在回调结算前预先保留可失败的暂存存储，并以零堆分配提交结果状态（与 `OGMR_STATUS_OUT_OF_MEMORY` 契约一致）。对 `leak > 0.0` 的 LIF 节点，C11 运行时计算解析指数衰减 `exp(-leak * dTau)`（在 `OGMR_STEP_MODE_EXACT_SUBSTEP` 下亦采用解析指数跨阈求解）。在有界相对指数窗口内，节点累积器、信道队列与持久缓冲保留余量而不造量、不将正余额当作微尘丢弃。超出该动态范围的超稀疏子窗口余量（以及深度抵消或非二进制有理数再汇合）以向下安全舍入保守暂存至后续步排空，保持不造量与因果容量约束。形式化参考模型与 TCB 对比见 [verification.zh-CN.md#tcb-tier3](verification.zh-CN.md#tcb-tier3)。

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

## 2. 不透明句柄、值标识符与回调类型定义

### 2.1 不透明指针句柄（12 个）

| 句柄类型 | 所属分组 | 职责 |
|---|---|---|
| `OgmrContext` | 共享不可变与根句柄 | 根共享句柄，管理内存分配策略、数值精度与单步激活上限配置，以及上下文全局测度/概念 ID 分配。 |
| `OgmrLexicon` | 共享不可变与根句柄 | 已编译的不可变无套利词典，预计算全测度对规范最优转换路由，支持只读查询与规范 JSON 导出。 |
| `OgmrGraph` | 共享不可变与根句柄 | 已编译的不可变流图 G = (V, E)，无损保留作者图面、直接子图实例 DAG、节点/信道溯源以及（entryCount >= 1 时的）Core IR；任意 entryCount >= 0 均可在 OgmrGraphBuilder 中复用，entryCount >= 1 时可在 ogmrExecutionCreate 中执行，支持只读自省与规范扁平 JSON 导出。 |
| `OgmrAdapter` | 共享不可变与根句柄 | 无状态不可变回调分发表（全局回退及可选 (locusTag, measureId, conceptId) 特化处理器、strictFlags、classifyLocus 与 unhandledLocusPolicy），可跨执行实例与世界并发复用；世界 userdata 在每次 Step/Cancel 调用时传入。 |
| `OgmrLexiconBuilder` | 独占所有权可变句柄 | 可变词典构建器，支持原子菱形导入、原子 LoadJson 与 Clear 复用；Build 后保持暂存状态不变。 |
| `OgmrGraphBuilder` | 独占所有权可变句柄 | 统一图构建与嵌套子图组合构建器，支持直接节点、子图 OgmrGraph 实例、统一信道、原子 LoadJson、Clear 复用与 GetLastError 诊断，编译产出 OgmrGraph。 |
| `OgmrAdapterBuilder` | 独占所有权可变句柄 | 可变适配器构建器，支持全局回调、特化 IN/OUT/mergeLoci 处理器、strictFlags、classifyLocus、unhandledLocusPolicy 配置与 Clear 复用；Build 后保持配置不变。 |
| `OgmrExecution` | 独占所有权可变句柄 | 可变执行实例；每次调用 Step/Cancel 时传入世界 userdata，Create/Release 不触发适配器回调，禁止对同一实例重入。 |
| `OgmrChannelOpenContext` | 回调作用域令牌 | 仅在当前活跃 inChannelOpen 或 outChannelOpen 回调内有效的非拥有作用域令牌。 |
| `OgmrInChannelContext` | 回调作用域令牌 | 仅在当前活跃 inChannelStep 回调内有效的非拥有作用域令牌。 |
| `OgmrOutChannelContext` | 回调作用域令牌 | 仅在当前活跃 OUT(concept) 的 outChannelPulse 或 outChannelStream 回调内有效的非拥有作用域令牌（只读 OUT(NONE) 上为 NULL）。 |
| `OgmrLocusSink` | 回调作用域令牌 | 仅在当前活跃 mergeLoci 回调内有效的非拥有 Locus 写入槽。 |

### 2.2 值标识符类型（5 个）

| 类型名 | 底层 C 类型 | 职责 |
|---|---|---|
| `OgmrMeasureId` | `uint32_t` | 上下文全局单调递增的测度标识符（0 = OGMR_MEASURE_ID_NONE）。 |
| `OgmrConceptId` | `uint32_t` | 上下文全局单调递增的概念标识符（0 = OGMR_CONCEPT_ID_NONE）。 |
| `OgmrNodeId` | `uint32_t` | 单个 OgmrGraph 或 OgmrGraphBuilder 内从 1 开始的局部节点标识符（0 = OGMR_NODE_ID_NONE）。 |
| `OgmrInstanceId` | `uint32_t` | 单个 OgmrGraph 或 OgmrGraphBuilder 内从 1 开始的局部子图实例标识符（0 = OGMR_INSTANCE_ID_NONE）。 |
| `OgmrChannelId` | `uint64_t` | 单个执行实例内从 1 开始单调递增的 64 位信道关联键（0 = OGMR_CHANNEL_ID_NONE）。 |

### 2.3 回调类型定义（15 个）

#### `OgmrAllocateFn`

```c
typedef void* (OGMR_CALL *OgmrAllocateFn)(void* userdata, size_t size, size_t alignment);
```

自定义分配器回调（当 `OgmrContextDesc.allocator` 非 `NULL` 时必填）。分配至少 `size` 字节（绝不为 `0`）且按非零 2 的幂 `alignment` 对齐的内存（`size` 不必为 `alignment` 的整数倍），失败时返回 `NULL`；`userdata` 须长于 `OgmrContext` 及全部派生对象存活。

#### `OgmrReallocateFn`

```c
typedef void* (OGMR_CALL *OgmrReallocateFn)(void* userdata, void* ptr, size_t oldSize, size_t newSize, size_t alignment);
```

自定义分配器回调（当 `OgmrContextDesc.allocator` 非 `NULL` 时必填）。将非 `NULL` 指针 `ptr` 按原 2 的幂 `alignment` 从 `oldSize` 调整至非零 `newSize`，返回新指针或在失败时返回 `NULL` 且保持 `ptr` 原内容不变；`userdata` 须长于 `OgmrContext` 及全部派生对象存活。

#### `OgmrDeallocateFn`

```c
typedef void (OGMR_CALL *OgmrDeallocateFn)(void* userdata, void* ptr, size_t size, size_t alignment);
```

自定义分配器回调（当 `OgmrContextDesc.allocator` 非 `NULL` 时必填）。释放先前按 `(size, alignment)` 分配的非 `NULL` 指针 `ptr`（核心绝不传入 `NULL`）；`userdata` 须长于 `OgmrContext` 及全部派生对象存活。

#### `OgmrInChannelOpenFn`

```c
typedef void (OGMR_CALL *OgmrInChannelOpenFn)(void* userdata, const OgmrInChannelOpenInfo* info, OgmrChannelOpenContext context);
```

可选适配器回调（`NULL` 默认采用 `+INFINITY` 带宽、`outLocus = inLocus` 并保持开放）。在首步对每条自动 `IN` 入口调用一次，通过 `context` 配置有效带宽 `B_eff`、初始 `outLocus` 或即时关闭；`info`、其借用的 `inLocus` 视图与 `context` 仅在回调期间有效，`userdata` 为本次 `ogmrExecutionStep` 传入的指针。

#### `OgmrInChannelStepFn`

```c
typedef void (OGMR_CALL *OgmrInChannelStepFn)(void* userdata, const OgmrInChannelStepInfo* info, OgmrInChannelContext context);
```

`IN` 供给回调（配置 `OgmrInHandler` 或全局 `IN` 回退时必填）。每步对每条活跃 `IN` 信道调用一次，通过 `ogmrInChannelContextSupply` 提交供给、更新 `outLocus` 或关闭；`info`、借用 Locus 视图与 `context` 仅在回调期间有效，`userdata` 为本次 `ogmrExecutionStep` 传入的指针。

#### `OgmrInChannelCloseFn`

```c
typedef void (OGMR_CALL *OgmrInChannelCloseFn)(void* userdata, const OgmrInChannelCloseInfo* info);
```

可选适配器回调（`NULL` 忽略 `IN` 关闭通知）。开放 `IN` 信道关闭时调用一次（`BY_WORLD` 或 `CANCELLED`；`ogmrExecutionRelease` 跳过回调）；`info` 与其借用的 `inLocus`/`outLocus` 视图仅在回调期间有效。

#### `OgmrOutChannelOpenFn`

```c
typedef void (OGMR_CALL *OgmrOutChannelOpenFn)(void* userdata, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext context);
```

`OUT(concept)` 开启回调（配置全局 `OUT` 回退或 `OUT(concept)` 特化 `OgmrOutHandler` 时必填；`OUT(NONE)` `OgmrOutHandler` 须为 `NULL`）。在 `OUT(concept)` 信道开启时调用（`OUT(NONE)` 不调用），通过 `context` 配置 `B_eff`、初始 `outLocus` 或即时关闭；`info`、借用的 `params`/`inLocus` 视图与 `context` 仅在回调期间有效。

#### `OgmrOutChannelPulseFn`

```c
typedef void (OGMR_CALL *OgmrOutChannelPulseFn)(void* userdata, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext context);
```

`OUT` 脉冲回调（配置 `OgmrOutHandler` 或全局 `OUT` 回退时必填）。交付瞬时 `OUT(concept)` 脉冲（`B_eff == +INFINITY`，非 `NULL` `context`）及离散只读 `OUT(NONE)` 耗散（`conceptId == 0`，`context == NULL`）；`info`、借用的 `params`/Locus 视图与 `context` 仅在回调期间有效。

#### `OgmrOutChannelStreamFn`

```c
typedef void (OGMR_CALL *OgmrOutChannelStreamFn)(void* userdata, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext context);
```

`OUT` 流式回调（配置 `OgmrOutHandler` 或全局 `OUT` 回退时必填）。交付按时间步进的 `OUT(concept)` 切片（非 `NULL` `context`）及按步合并的连续只读 `OUT(NONE)` 耗散（`conceptId == 0`，`context == NULL`）；`info`、借用的 `params`/Locus 视图与 `context` 仅在回调期间有效。

#### `OgmrOutChannelCloseFn`

```c
typedef void (OGMR_CALL *OgmrOutChannelCloseFn)(void* userdata, const OgmrOutChannelCloseInfo* info);
```

`OUT(concept)` 关闭回调（配置全局 `OUT` 回退或 `OUT(concept)` 特化 `OgmrOutHandler` 时必填；`OUT(NONE)` `OgmrOutHandler` 须为 `NULL`）。在自然终止（`DEPLETED`/`BY_WORLD`）与取消（`CANCELLED`）下与 `outChannelOpen` 1:1 配对，`ogmrExecutionRelease` 跳过回调，且从不对 `OUT(NONE)` 调用；`info` 与其借用的 `params`/Locus 视图仅在回调期间有效。

#### `OgmrMergeLociFn`

```c
typedef OgmrBool (OGMR_CALL *OgmrMergeLociFn)(void* userdata, uint32_t entryCount, const OgmrLocusMergeEntry* entries, OgmrLocusSink sink);
```

可选适配器回调（`NULL` 选择确定性首现最大权重回退；亦可通过 `ogmrAdapterBuilderSetMergeLociForLocus` 按非零 `locusTag` 注册覆盖）。通过 `ogmrLocusSinkWrite` 写入合并结果并返回 `OGMR_TRUE` 以合并 `entryCount >= 2` 条内部逻辑权重为正的 Locus；返回 `OGMR_FALSE` 或未成功调用 `ogmrLocusSinkWrite` 时触发基于内部逻辑正权重计算的确定性首现最大权重回退。核心可能将 `entries[i].weight` 统一缩放以适配 binary64，极小相对权重可能向下投影为 `0.0`，因此自定义 `mergeLoci` 回调须容忍 `0.0` 权重条目。`entries`、内嵌 Locus 视图与 `sink` 仅在回调期间有效。

#### `OgmrDiagnosticFn`

```c
typedef void (OGMR_CALL *OgmrDiagnosticFn)(void* userdata, const OgmrDiagnostic* diagnostic);
```

可选适配器回调（`NULL` 关闭运行时诊断）。在步进期间接收只读钳制、激活上限与未匹配 Locus 通知；`diagnostic` 仅在回调期间借用有效。

#### `OgmrCancelResidualFn`

```c
typedef void (OGMR_CALL *OgmrCancelResidualFn)(void* userdata, const OgmrCancelResidualInfo* info);
```

可选适配器回调（`NULL` 仅抑制余量通知；`ogmrExecutionCancel` 期间仍会执行开放信道的关闭回调）。接收 `ogmrExecutionCancel` 期间排空的拓扑无关正持仓余量；`info` 与其借用的 `locus` 视图仅在回调期间有效。

#### `OgmrClassifyLocusFn`

```c
typedef uint32_t (OGMR_CALL *OgmrClassifyLocusFn)(void* userdata, OgmrBytesView locus);
```

可选无状态 Locus 分类器回调（`NULL` 关闭分类，所有 Locus 视为标签 `0`）。在执行实例非重入守卫下携带本次 `ogmrExecutionStep` 或 `ogmrExecutionCancel` 的 `userdata` 调用，将 16 字节对齐的 `locus` 视图映射为 `uint32_t` 类型 `locusTag`（`0` 表示通配/未分类，非零值用于选择按 Locus 特化处理器及 `mergeLociForLocus` 覆盖）；`locus` 仅在回调期间借用有效。

#### `OgmrStringSinkFn`

```c
typedef void (OGMR_CALL *OgmrStringSinkFn)(void* userdata, OgmrStringView text);
```

传给 `ogmrLexiconDumpJson` 与 `ogmrGraphDumpJson` 的必填同步 JSON 输出回调（必须非 `NULL`）。接收仅在回调期间有效的借用 UTF-8 JSON 切片 `text`（通过所属 `OgmrContext` 分配器分配并在导出函数返回前释放）；`userdata` 原样透传。

---

## 3. 回调作用域上下文与 C11 钳制差异

[interface.zh-CN.md](interface.zh-CN.md#53-回调作用域权限矩阵) 第 5.3 节与 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断) 第 4 节的 C11 投影。下列十一项作用域回调操作对 `NULL` 或来自其他 `OgmrContext` 的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`，对过期或错位作用域令牌返回 `OGMR_STATUS_INVALID_STATE`。

### 3.1 回调作用域上下文映射

| 函数 | `IN` | `OUT(concept)` | `OUT(NONE)` | 作用域外 |
|---|---|---|---|---|
| `ogmrChannelOpenContextSetBandwidth` | 允许（`inChannelOpen`，默认 $+\infty$，$0$ = 持仓） | 允许（`outChannelOpen`，默认 $+\infty$，$0$ = 持仓） | 不调用（无 `outChannelOpen`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrChannelOpenContextSetOutLocus` | 允许（`inChannelOpen`） | 允许（`outChannelOpen`） | 不调用（无 `outChannelOpen`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrChannelOpenContextClose` | 允许（`inChannelOpen`，以 `BY_WORLD` 关闭） | 允许（`outChannelOpen`，导向 `REST` 并以 `BY_WORLD` 关闭） | 不调用（无 `outChannelOpen`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrInChannelContextSupply` | 允许（`inChannelStep`，钳制至 `[0, budget]`） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrInChannelContextSetOutLocus` | 允许（`inChannelStep`） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrInChannelContextClose` | 允许（`inChannelStep`，以 `BY_WORLD` 关闭） | 不适用（仅 `inChannelStep`） | 不适用（仅 `inChannelStep`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrOutChannelContextConsume` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（钳制至 `[0, budget]`） | 传入 `NULL` 上下文（`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`；过期令牌返回 `OGMR_STATUS_INVALID_STATE`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrOutChannelContextAddMatch` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（有限增益 $\ge 0$） | 传入 `NULL` 上下文（`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`；过期令牌返回 `OGMR_STATUS_INVALID_STATE`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrOutChannelContextSetOutLocus` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许 | 传入 `NULL` 上下文（`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`；过期令牌返回 `OGMR_STATUS_INVALID_STATE`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrOutChannelContextClose` | 不适用（仅 `outChannelPulse`/`outChannelStream`） | 允许（`outChannelStream` 解封 $q_{\text{after}}$ 并以 `BY_WORLD` 关闭；`outChannelPulse` 为返回 `OK` 的空操作） | 传入 `NULL` 上下文（`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`；过期令牌返回 `OGMR_STATUS_INVALID_STATE`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |
| `ogmrLocusSinkWrite` | 允许（仅 `mergeLoci`） | 允许（仅 `mergeLoci`） | 允许（仅 `mergeLoci`） | `OGMR_STATUS_INVALID_STATE`（过期或作用域不匹配；`NULL` 或来自其他上下文的活跃令牌返回 `OGMR_STATUS_INVALID_ARGUMENT`） |

### 3.2 IEEE-754 输入钳制与 C11 诊断码

| 输入来源 | 越界 / 非法输入 | 核心强制动作 | C11 诊断码 |
|---|---|---|---|
| `ogmrChannelOpenContextSetBandwidth`（`bandwidth`） | `NaN`、`-INFINITY` 或 `< 0.0` | 钳制为 `0.0`（`+INFINITY` 保持无界；对照 `ogmrGraphBuilderAddChannel`，后者以 `OGMR_STATUS_INVALID_ARGUMENT` 拒绝 `NaN`/`< 0.0` 并将 `0.0` 降阶为 `+INFINITY`）；见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断) | `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` |
| `ogmrInChannelContextSupply`（`amount`） | `NaN`、`+-INFINITY`、`< 0.0` 或有限 `> budget` | `NaN`/`+-INFINITY`/`< 0.0` -> `0.0`；有限 `> budget` -> 公布的 `budget`（`dTau == 0.0` 时为 `0.0`，有限 `B_eff` 饱和至 `DBL_MAX`）；见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断) | `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` |
| `ogmrOutChannelContextConsume`（`amount`） | `NaN`、`+-INFINITY`、`< 0.0` 或有限 `> budget` | `NaN`/`+-INFINITY`/`< 0.0` -> `0.0`；有限 `> budget` -> 公布的 `budget`（上限 `DBL_MAX`）；见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断) | `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` |
| `ogmrOutChannelContextAddMatch`（`gain`） | 单次回调内总和 `> 1.0`（`NaN`、`+-INFINITY` 或 `< 0.0` 立即以 `OGMR_STATUS_INVALID_ARGUMENT` 拒绝） | 追加前拒绝非法 `gain`；单次回调内总和 `> 1.0` 按 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断) 归一化 | `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` |
| `ogmrExecutionStep`（`maxActivationsPerStep`） | 达到单步激活上限且仍有就绪任务未完成 | 以 `channelId == OGMR_CHANNEL_ID_NONE` 报告并顺延剩余就绪任务；见 [runtime.zh-CN.md](runtime.zh-CN.md#输入钳制与诊断) | `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` |
| 信道开启 / `OUT(NONE)` 分发（分类后的 `locusTag`） | 在当前 `strictFlags` 下无匹配的全局或特化处理器 | 发出 `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS`（`reported = (double)locusTag`、`clamped = 0.0`、`OUT(NONE)` 时 `channelId = OGMR_CHANNEL_ID_NONE`），跳过 `open`/`close`，按 `unhandledLocusPolicy` 路由 `OUT(concept)`（保持原 `flowKind` 走 `REST` 或直走 `OUT(NONE)`），以零供给关闭 `IN`，并将未匹配 `OUT(NONE)` 直接记入 `dissipated` 账目 | `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS` |

---

## 4. 枚举定义（11 个 `*_FORCE32` 4 字节枚举）

每个枚举均包含 `0x7FFFFFFF` 哨兵成员，在 64 位 LP64/LLP64 C11/C++ 平台上固定占用 4 字节（`sizeof == 4`）。

### `OgmrStatus`

覆盖构建、JSON 互换、只读查询、作用域回调及执行的统一 C11 状态码。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_STATUS_OK` | `0` | 操作成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `1` | 空必填指针、空名称、非法区间/白名单/参数个数、索引越界、跨上下文资产或活跃外部回调令牌、哨兵 0 ID、未知 strictFlags 掩码位或枚举值、非法处理器键/空指针组合，或非钳制操作上的 NaN/非法浮点数、负/非有限 dTau 或 bandwidth < 0.0（作者层内部信道、dTau、ogmrOutChannelContextAddMatch 增益与构建器标量；相比之下，ogmrChannelOpenContextSetBandwidth、ogmrInChannelContextSupply 与 ogmrOutChannelContextConsume 对越界/非有限值执行钳制并报告诊断）。 |
| `OGMR_STATUS_INVALID_STATE` | `2` | 回调令牌已过期（无论原属哪个上下文）、回调作用域不匹配或当前信道角色不允许的操作，或终态执行实例（FINISHED/CANCELLED）。 |
| `OGMR_STATUS_VALIDATION_FAILED` | `3` | 词典存在套利环、0 节点空图、次马尔可夫权重和 > 1 + n * 2^-52、测度转换不可达、非收缩零延迟环、ogmrAdapterValidateGraph / ogmrExecutionCreate 中的 0 入口图或适配器覆盖不足、ogmrAdapterBuilderBuild 中不完整或部分配置的全局回调集，或非法/循环 JSON 载荷（构建器构建错误可通过 ogmr*BuilderGetLastError 查询）。 |
| `OGMR_STATUS_ALREADY_EXISTS` | `4` | 同一词典命名空间内测度/概念重名，或原子导入时不同 ID 发生同名冲突。 |
| `OGMR_STATUS_REENTRANT_CALL` | `5` | 在执行实例的适配器回调期间重入该实例，或在同线程的分配器回调期间重入可变构建器。 |
| `OGMR_STATUS_NOT_FOUND` | `6` | 未知非零测度/概念/节点/实例 ID，或只读查询中未找到符号名。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | `7` | 内存分配失败（分配器返回 NULL）。 |
| `OGMR_STATUS_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrExitKind`

内部图信道的出边出口类别。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_EXIT_KIND_NONE` | `0` | 无概念内部节点（conceptId == 0）的出边。 |
| `OGMR_EXIT_KIND_FLOW` | `1` | 世界动作节点（conceptId != 0）的静态预分流 FLOW 出边，按 dq 切分（B_eff == +INFINITY 时为 Q，否则依据 Tier 1 分段可用窗口 t_avail 与本步先前累计排放量 D 结算律取 min(Q, max(0, B_eff * t_avail - D))）。 |
| `OGMR_EXIT_KIND_MATCH` | `2` | 世界动作节点的接触/命中耦合 MATCH 出边。 |
| `OGMR_EXIT_KIND_REST` | `3` | 世界动作节点的余量补集 REST 出边。 |
| `OGMR_EXIT_KIND_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrStepMode`

步内 LIF 跨阈时机处理模式。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_STEP_MODE_FIXED` | `0` | 单步先注水后切片（Refill-Then-Slice）执行，并在步初统一计算 LIF 衰减。 |
| `OGMR_STEP_MODE_EXACT_SUBSTEP` | `1` | 在步内 LIF 跨阈时刻 tau0 处切分演化，并将剩余步长（dTau - tau0）向下游传播（leak == 0.0 时求解线性跨阈时刻；leak > 0.0 时求解解析指数跨阈时刻）。 |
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

运行时钳制、激活上限与未匹配 Locus 诊断码。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_DIAGNOSTIC_CODE_NONE` | `0` | 哨兵值 / 无诊断。 |
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | `1` | inChannelOpen 或 outChannelOpen 带宽为 NaN、-INFINITY 或 < 0.0，已钳制为 0.0（密封持仓）。 |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | `2` | inChannelStep 供给量为 NaN、+-INFINITY、< 0.0 或 > budget，已钳制至 [0.0, budget]。 |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | `3` | outChannelPulse 或 outChannelStream 消耗量为 NaN、+-INFINITY、< 0.0 或 > budget，已钳制至 [0.0, budget]。 |
| `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` | `4` | 单次 outChannelPulse 或 outChannelStream 回调内追加的 ogmrOutChannelContextAddMatch 增益之和超过 1.0，已按比例归一化并保持两两比值不变。 |
| `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `5` | 触及 maxActivationsPerStep 上限且仍有未完成就绪任务，剩余任务顺延至下一步。 |
| `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS` | `6` | 运行时分类后的 locusTag 在当前 strictFlags 下无匹配的全局或特化处理器（reported = (double)locusTag，clamped = 0.0；IN/OUT(concept) 时 channelId 为信道 ID，OUT(NONE) 时为 OGMR_CHANNEL_ID_NONE）。 |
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
| `OGMR_JSON_ERROR_UNRESOLVED_REF` | `5` | 未知测度、概念、外部图、内联子图、实例或节点索引/名称引用。 |
| `OGMR_JSON_ERROR_DUPLICATE_NAME` | `6` | 重复的测度名、概念名、白名单项、参数名、内联子图名、局部节点名或实例名。 |
| `OGMR_JSON_ERROR_VALUE_OUT_OF_RANGE` | `7` | 空名称、非法区间、非有限标量、权重超出 [0, 1]、带宽 < 0，或负阈值/漏率。 |
| `OGMR_JSON_ERROR_VALIDATION_FAILED` | `8` | 图/词典语义不变式违反（如 0 节点空图、循环或超深度（> 64）内联子图、参数个数不符、exitKind 不兼容或静态校验失败）。 |
| `OGMR_JSON_ERROR_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrValidationErrorCode`

作者层构建器与 `ogmrAdapterValidateGraph` 在 `OgmrValidationError` 中报告的结构化静态校验错误码。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_VALIDATION_ERROR_NONE` | `0` | 无校验错误（零初始化哨兵）。 |
| `OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE` | `1` | 转换图中存在复合转换增益（prod(rate / (1 - loss))）超过 1 的套利环。 |
| `OGMR_VALIDATION_ERROR_EMPTY_GRAPH` | `2` | ogmrGraphBuilderBuild 时图不含任何节点，或 ogmrAdapterValidateGraph 时图不含自动 IN 入口（非空 0 入口图属于合法可复用子图，仅在用于执行校验时拒绝）。 |
| `OGMR_VALIDATION_ERROR_EXIT_WEIGHT_OVERFLOW` | `3` | 出边 (node, exit) 权重和超出 1 + n * 2^-52 的 binary64 舍入容差。 |
| `OGMR_VALIDATION_ERROR_ZERO_LATENCY_CYCLE` | `4` | 无穷带宽零延迟环未满足收缩条件（< 1）。 |
| `OGMR_VALIDATION_ERROR_UNREACHABLE_CONVERSION` | `5` | 信道连接的两测度在绑定词典中不存在合法转换路由。 |
| `OGMR_VALIDATION_ERROR_UNALLOWED_MEASURE` | `6` | 节点测度不在其概念的 allowedMeasures 白名单中。 |
| `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` | `7` | 显式 measureId 未注册于绑定词典中、省略 measureId（0）时概念不具备单元素白名单以自动继承，或所引用子图使用的测度不在构建器目标词典中。 |
| `OGMR_VALIDATION_ERROR_INVALID_PARAM_COUNT` | `8` | 节点参数个数与其概念参数规范不符。 |
| `OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND` | `9` | 信道 exitKind 与源节点是否绑定概念不兼容。 |
| `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` | `10` | 概念 ID 未注册于构建器绑定的词典中（直接节点作者层或子图实例化时）。 |
| `OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE` | `11` | 自动 IN 入口的 measureId 在当前 strictFlags 与 classifyLocus 配置下未被适配器覆盖（填充 measureId）。 |
| `OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT` | `12` | OUT(concept) 节点的 (measureId, conceptId) 在当前 strictFlags 与 classifyLocus 配置下未被适配器覆盖（填充 nodeId、measureId、conceptId）。 |
| `OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE` | `13` | 可发出 OUT(NONE) 的节点 measureId 在当前 strictFlags、classifyLocus 与 unhandledLocusPolicy 配置下未被适配器覆盖（填充 nodeId、measureId）。 |
| `OGMR_VALIDATION_ERROR_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrAdapterStrictFlags`

控制 `OgmrAdapter` 静态覆盖校验与运行时回退限制的位掩码常量（以 `uint32_t` 传给 `ogmrAdapterBuilderSetStrictFlags`，默认 `0 = OGMR_ADAPTER_STRICT_NONE`）。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_ADAPTER_STRICT_NONE` | `0` | 不启用回退限制（兼容 v1.0 的默认配置，允许全部全局回退）。 |
| `OGMR_ADAPTER_STRICT_IN` | `1` | 禁止自动 IN 入口回退至全局 (0, 0)，要求特化 InHandler(L, m) 覆盖。 |
| `OGMR_ADAPTER_STRICT_OUT_CONCEPT` | `2` | 禁止 OUT(concept) 节点回退至全局 (0, 0, 0)；允许概念通配 (L, 0, c) 处理器。 |
| `OGMR_ADAPTER_STRICT_OUT_CONCEPT_EXACT` | `4` | 同时禁止全局 (0, 0, 0) 回退与 (L, 0, c) 概念通配处理器，要求精确 (L, m, c) 覆盖（隐含 OGMR_ADAPTER_STRICT_OUT_CONCEPT）。 |
| `OGMR_ADAPTER_STRICT_OUT_NONE` | `8` | 禁止 OUT(NONE) 回退至默认 OutHandler(0, 0, 0) 或全局 outChannelPulse/outChannelStream，要求按测度注册 OutHandler(L, m, 0)。 |
| `OGMR_ADAPTER_STRICT_LOCUS_TOTAL` | `16` | 静态校验时要求除按 Locus 特化处理器（L != 0）外另具备通配（L == 0）覆盖，保证运行期分发全解且不触发 UNHANDLED_LOCUS。 |
| `OGMR_ADAPTER_STRICT_DEFAULT` | `3` | 推荐组合预设：OGMR_ADAPTER_STRICT_IN \| OGMR_ADAPTER_STRICT_OUT_CONCEPT（0x03）。 |
| `OGMR_ADAPTER_STRICT_ALL` | `31` | 全部五个已定义限制位的完整掩码（0x1F）。 |
| `OGMR_ADAPTER_STRICT_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

### `OgmrUnhandledLocusPolicy`

到达的 `OUT(concept)` 信道分类后的 `locusTag` 无匹配处理器时的运行时路由策略（默认 `0 = OGMR_UNHANDLED_LOCUS_POLICY_REST`）。

| 枚举成员 | 值 | 语义 |
|---|---|---|
| `OGMR_UNHANDLED_LOCUS_POLICY_REST` | `0` | 发出 OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS 并保持原 flowKind 将到达的 OUT(concept) 测度路由至节点的 REST 出口（未连边 REST 按常规溢出至 OUT(NONE)）。 |
| `OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE` | `1` | 发出 OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS 并将到达的 OUT(concept) 测度直接耗散至 OUT(NONE)，跳过下游 REST 出边。 |
| `OGMR_UNHANDLED_LOCUS_POLICY_FORCE32` | `0x7FFFFFFF` | 强制 32 位枚举宽度。 |

---

## 5. 标准布局结构体与 64 位 ABI（33 个结构体）

全部 33 个公开结构体均为 C11 标准布局类型，要求自然平台对齐（禁止在 `#pragma pack(1)` 下包含 `ogmr.h`）。C11 `_Static_assert` 对照 Lean 4 布局模型校验 64 位 `sizeof`、`alignof` 与逐字段 `offsetof`，下表中的显式填充字节数由上述经校验的布局推导得出。

### 5.1 64 位布局总览

| 结构体 | `sizeof` | `alignof` | 填充 | 用途 |
|---|---|---|---|---|
| `OgmrBytesView` | `16` | `8` | `0` | 非拥有不透明字节切片，表示 Locus 上下文；核心传入非空切片时保证 16 字节对齐。 |
| `OgmrStringView` | `16` | `8` | `0` | 非拥有 UTF-8 字节切片（以 NUL 结尾的 C 字符串可传 OGMR_STRLEN）。 |
| `OgmrRange` | `16` | `8` | `0` | 闭非空实数区间 [min, max]，支持 -INFINITY 与 +INFINITY 无界端点。 |
| `OgmrAllocator` | `32` | `8` | `0` | 可选自定义对齐内存分配器，在 ogmrContextCreate 时按值拷贝。 |
| `OgmrContextDesc` | `24` | `8` | `4` | 引擎级数值精度与单步激活上限配置（全零初始化即采用安全默认值）。 |
| `OgmrParamDesc` | `32` | `8` | `0` | 概念参数描述符，含可选 UTF-8 名称与闭钳制区间。 |
| `OgmrConceptDesc` | `40` | `8` | `0` | 词典概念描述符，含静态测度白名单与参数描述。 |
| `OgmrNodeDesc` | `40` | `8` | `4` | 用于 ogmrGraphBuilderAddNode 的图节点描述符。 |
| `OgmrChannelDesc` | `32` | `8` | `4` | OgmrGraphBuilder 中连接任意两个统一节点（本地或实例化）的有向内部信道描述符。 |
| `OgmrNamedGraph` | `24` | `8` | `0` | 传给 ogmrGraphBuilderLoadJson 的命名已编译 OgmrGraph 条目，用于外部子图引用。 |
| `OgmrJsonError` | `24` | `8` | `4` | 纯值 JSON 解析/校验诊断输出结构体。 |
| `OgmrExecutionDesc` | `32` | `8` | `4` | 单个执行实例的可选配置（ogmrExecutionCreate 会拷贝 *desc 及 initialLocus 字节内容）。 |
| `OgmrMeasureInfo` | `24` | `8` | `4` | 借自 OgmrLexicon 的只读测度元数据。 |
| `OgmrConceptInfo` | `48` | `8` | `4` | 借自 OgmrLexicon 的只读概念元数据。 |
| `OgmrConversionInfo` | `24` | `8` | `0` | 来自 OgmrLexicon 的只读原始有向转换边元数据。 |
| `OgmrConversionRoute` | `24` | `8` | `0` | 已编译的规范最优转换路由摘要。 |
| `OgmrNodeInfo` | `48` | `8` | `0` | 借自 OgmrGraph 的只读节点元数据与溯源信息。 |
| `OgmrChannelInfo` | `32` | `8` | `0` | 来自 OgmrGraph 的只读内部信道元数据与溯源信息。 |
| `OgmrInstanceInfo` | `24` | `8` | `4` | 借自 OgmrGraph 的只读直接子图实例元数据。 |
| `OgmrGraphEntryInfo` | `16` | `8` | `4` | 来自已编译 OgmrGraph 的只读自动 IN 入口预览。 |
| `OgmrInChannelOpenInfo` | `56` | `8` | `4` | 传给可选 inChannelOpen 回调的自动 IN 边界信道开启载荷。 |
| `OgmrInChannelStepInfo` | `72` | `8` | `4` | 传给 inChannelStep 回调的连续 IN 供给步进载荷。 |
| `OgmrInChannelCloseInfo` | `56` | `8` | `0` | 传给可选 inChannelClose 回调的 IN 边界信道关闭载荷。 |
| `OgmrOutChannelOpenInfo` | `64` | `8` | `0` | 传给 outChannelOpen 回调的 OUT(concept) 边界信道开启载荷（OUT(NONE) 不调用）。 |
| `OgmrOutChannelPulseInfo` | `80` | `8` | `4` | 传给 outChannelPulse 回调的瞬时脉冲结算载荷（不含 dTau；conceptId == 0 表示离散只读 OUT(NONE) 耗散；不暴露任何下游出口权重）。 |
| `OgmrOutChannelStreamInfo` | `88` | `8` | `4` | 传给 outChannelStream 回调的时间步进输出载荷（CONTINUOUS、有限带宽 PULSE 或合并的连续 OUT(NONE)；不暴露任何下游出口权重）。 |
| `OgmrOutChannelCloseInfo` | `72` | `8` | `0` | 传给 outChannelClose 回调的 OUT(concept) 关闭载荷（自然终止与取消时与 outChannelOpen 1:1 配对；Release 跳过回调；OUT(NONE) 不调用）。 |
| `OgmrLocusMergeEntry` | `24` | `8` | `0` | 传入 N 元 mergeLoci 的加权 Locus 条目。 |
| `OgmrDiagnostic` | `40` | `8` | `4` | 运行时钳制、激活上限与未匹配 Locus 诊断载荷。 |
| `OgmrValidationError` | `40` | `8` | `4` | 经构建器 GetLastError 或 ogmrAdapterValidateGraph 查询的零分配结构化静态校验错误载荷。 |
| `OgmrCancelResidualInfo` | `40` | `8` | `4` | 取消执行实例期间排空的正量物理持仓余量载荷，交付给可选 cancelResidual 回调（拓扑无关）。 |
| `OgmrInHandler` | `24` | `8` | `0` | 通过 ogmrAdapterBuilderSetInHandler 注册的特化 IN 信道处理器包。 |
| `OgmrOutHandler` | `32` | `8` | `0` | 通过 ogmrAdapterBuilderSetOutHandler 注册的统一特化 OUT 处理器包，同时覆盖 OUT(concept)（conceptId != 0）与 OUT(NONE)（conceptId == 0）。 |

### 5.2 逐结构体字段布局

#### `OgmrBytesView`

非拥有不透明字节切片，表示 Locus 上下文；核心传入非空切片时保证 16 字节对齐。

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

用于 ogmrGraphBuilderAddNode 的图节点描述符。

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

OgmrGraphBuilder 中连接任意两个统一节点（本地或实例化）的有向内部信道描述符。

*64 位 ABI 布局*：`sizeof = 32`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | OgmrGraphBuilder 中从 1 开始的统一源节点 ID（须 != 0）。 |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | OgmrGraphBuilder 中从 1 开始的统一目标节点 ID（须 != 0）。 |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | 内部源节点须为 NONE；概念源节点须为 FLOW、MATCH 或 REST。 |
| `+16` | `weight` | `double` | `8` | 有限次马尔可夫权重，取值 [0.0, 1.0]。 |
| `+24` | `bandwidth` | `double` | `8` | 非负信道容量，取值 [0.0, +INFINITY]（0.0 与 +INFINITY 均表示无限带宽）。 |

#### `OgmrNamedGraph`

传给 ogmrGraphBuilderLoadJson 的命名已编译 OgmrGraph 条目，用于外部子图引用。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `name` | `OgmrStringView` | `16` | 必填非空唯一 UTF-8 图标识符，供图 JSON 实例引用。 |
| `+16` | `graph` | `OgmrGraph` | `8` | 必填非 NULL 的同上下文已编译 OgmrGraph 句柄。 |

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

借自 OgmrGraph 的只读节点元数据与溯源信息。

*64 位 ABI 布局*：`sizeof = 48`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `id` | `OgmrNodeId` | `4` | OgmrGraph 内从 1 开始的局部节点标识符。 |
| `+4` | `instanceId` | `OgmrInstanceId` | `4` | 直接本地节点为 0，否则为所属 1 基子图 OgmrInstanceId。 |
| `+8` | `sourceNodeId` | `OgmrNodeId` | `4` | 直接本地节点为 0，否则当 instanceId != 0 时为子 OgmrGraph 内从 1 开始的 OgmrNodeId。 |
| `+12` | `measureId` | `OgmrMeasureId` | `4` | 已解析的上下文唯一测度标识符。 |
| `+16` | `conceptId` | `OgmrConceptId` | `4` | 内部节点为 0，否则为上下文唯一概念标识符。 |
| `+20` | `paramCount` | `uint32_t` | `4` | 参数个数（内部节点为 0）。 |
| `+24` | `threshold` | `double` | `8` | LIF 阈值（>= 0.0）。 |
| `+32` | `leak` | `double` | `8` | LIF 漏率（>= 0.0）。 |
| `+40` | `params` | `const double*` | `8` | 借用参数数组，在所属 OgmrGraph 存活期间有效（paramCount == 0 时为 NULL）。 |

#### `OgmrChannelInfo`

来自 OgmrGraph 的只读内部信道元数据与溯源信息。

*64 位 ABI 布局*：`sizeof = 32`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `fromNodeId` | `OgmrNodeId` | `4` | OgmrGraph 内从 1 开始的统一源节点标识符。 |
| `+4` | `toNodeId` | `OgmrNodeId` | `4` | OgmrGraph 内从 1 开始的统一目标节点标识符。 |
| `+8` | `exitKind` | `OgmrExitKind` | `4` | 出口类别（NONE、FLOW、MATCH 或 REST）。 |
| `+12` | `instanceId` | `OgmrInstanceId` | `4` | 经 ogmrGraphBuilderAddChannel 添加的直接信道为 0，展开的子图内部信道为其所属 1 基子图 OgmrInstanceId。 |
| `+16` | `weight` | `double` | `8` | 作者层原始次马尔可夫边权重，取值 [0.0, 1.0]。 |
| `+24` | `bandwidth` | `double` | `8` | 正内部信道容量，取值 (0.0, +INFINITY]。 |

#### `OgmrInstanceInfo`

借自 OgmrGraph 的只读直接子图实例元数据。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `id` | `OgmrInstanceId` | `4` | 父 OgmrGraph 内从 1 开始的直接子图实例标识符。 |
| `+4` | `firstNodeId` | `OgmrNodeId` | `4` | 该子图实例连续节点切片在父 OgmrGraph 中从 1 开始的起始 OgmrNodeId。 |
| `+8` | `nodeCount` | `uint32_t` | `4` | 该子图实例贡献的节点总数（等于 ogmrGraphGetNodeCount(graph)）。 |
| `+16` | `graph` | `OgmrGraph` | `8` | 借用的非 NULL 子图 OgmrGraph 句柄，在父 OgmrGraph 存活期间有效（调用 ogmrGraphAddRef 可独立持有）。 |

#### `OgmrGraphEntryInfo`

来自已编译 OgmrGraph 的只读自动 IN 入口预览。

*64 位 ABI 布局*：`sizeof = 16`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | 自动 IN 入口的上下文唯一测度标识符。 |
| `+8` | `topologyBandwidth` | `double` | `8` | 核心推导的正传递式瓶颈带宽，取值 (0.0, +INFINITY]。 |

#### `OgmrInChannelOpenInfo`

传给可选 inChannelOpen 回调的自动 IN 边界信道开启载荷。

*64 位 ABI 布局*：`sizeof = 56`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+12` | `entryIndex` | `uint32_t` | `4` | 从 0 开始的规范自动 IN 入口索引，取值 [0, entryCount)。 |
| `+16` | `entryCount` | `uint32_t` | `4` | 当前图中自动 IN 入口总数。 |
| `+24` | `topologyBandwidth` | `double` | `8` | 核心推导的下游传递排泄瓶颈容量，取值 (0.0, +INFINITY]。 |
| `+32` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的执行实例初始到达 Locus（与 outLocus 隔离）。 |
| `+48` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrInChannelStepInfo`

传给 inChannelStep 回调的连续 IN 供给步进载荷。

*64 位 ABI 布局*：`sizeof = 72`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+16` | `dTau` | `double` | `8` | 以 binary64 表示的步长（>= 0.0）。 |
| `+24` | `budget` | `double` | `8` | 本步公布的 binary64 供给上限：dTau == 0.0 时为 0.0，无界（B_eff == +INFINITY）且 dTau > 0.0 时为 +INFINITY，有限 B_eff 且 dTau > 0.0 时为数学乘积 B_eff * dTau 的向下安全 binary64 投影并在有限溢出时饱和至 DBL_MAX（例如 B_eff = DBL_MAX, dTau = 2.0 公布 DBL_MAX）。 |
| `+32` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的固定初始到达 Locus（不被 outLocus 覆盖）。 |
| `+48` | `outLocus` | `OgmrBytesView` | `16` | 16 字节对齐的持久世界自有 outLocus（经 ogmrChannelOpenContextSetOutLocus 或 ogmrInChannelContextSetOutLocus 设置前跟随 inLocus）。 |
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

传给 outChannelPulse 回调的瞬时脉冲结算载荷（不含 dTau；conceptId == 0 表示离散只读 OUT(NONE) 耗散；不暴露任何下游出口权重）。

*64 位 ABI 布局*：`sizeof = 80`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | OUT(concept) 为非零概念 ID；离散只读 OUT(NONE) 耗散为 OGMR_CONCEPT_ID_NONE（0）。 |
| `+16` | `paramCount` | `uint32_t` | `4` | 已钳制参数个数（OUT(NONE) 为 0）。 |
| `+24` | `params` | `const double*` | `8` | 不可变已钳制参数数组（paramCount == 0 时为 NULL）。 |
| `+32` | `budget` | `double` | `8` | OUT(concept) 为向下安全的非 FLOW 预算 (1 - W_flow) * Q（上限 DBL_MAX）；离散 OUT(NONE) 为离散溢出的向下安全 binary64 投影（溢出时最多分片为 20 次回调，正的次 DBL_TRUE_MIN 余量投影为 0.0；见第 1.1 节）。 |
| `+40` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的上游到达 Locus（不被 outLocus 覆盖）。 |
| `+56` | `outLocus` | `OgmrBytesView` | `16` | 16 字节对齐的持久世界自有 outLocus（OUT(NONE) 上等于 inLocus）。 |
| `+72` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrOutChannelStreamInfo`

传给 outChannelStream 回调的时间步进输出载荷（CONTINUOUS、有限带宽 PULSE 或合并的连续 OUT(NONE)；不暴露任何下游出口权重）。

*64 位 ABI 布局*：`sizeof = 88`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `channelId` | `OgmrChannelId` | `8` | 单个执行实例内从 1 开始单调递增的信道关联键。 |
| `+8` | `measureId` | `OgmrMeasureId` | `4` | 上下文唯一测度 ID。 |
| `+12` | `conceptId` | `OgmrConceptId` | `4` | OUT(concept) 为非零概念 ID；连续只读 OUT(NONE) 耗散为 OGMR_CONCEPT_ID_NONE（0）。 |
| `+16` | `paramCount` | `uint32_t` | `4` | 已钳制参数个数（OUT(NONE) 为 0）。 |
| `+24` | `params` | `const double*` | `8` | 不可变已钳制参数数组（paramCount == 0 时为 NULL）。 |
| `+32` | `dTau` | `double` | `8` | OUT(concept) 上信道可用时间窗口（t_avail >= 0.0）的向下安全 binary64 投影（遵循 Tier 1 分段 t_avail 与本步先前累计排放量 D 结算律），或合并连续 OUT(NONE) 上的最长待处理活动窗口。 |
| `+40` | `budget` | `double` | `8` | OUT(concept) 为向下安全的扣除 FLOW 后切片预算 (1 - W_flow) * dq（B_eff == +INFINITY 时 dq = Q，否则依据 Tier 1 分段 t_avail 与本步先前累计排放量 D 结算律取 min(Q, max(0, B_eff * t_avail - D))，上限 DBL_MAX）；OUT(NONE) 为合并耗散量。 |
| `+48` | `inLocus` | `OgmrBytesView` | `16` | 16 字节对齐的上游到达 Locus（不被 outLocus 覆盖）。 |
| `+64` | `outLocus` | `OgmrBytesView` | `16` | 16 字节对齐的持久世界自有 outLocus（写入前跟踪 inLocus；OUT(NONE) 上等于 inLocus）。 |
| `+80` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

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
| `+16` | `weight` | `double` | `8` | 未归一化的非负 binary64 测度权重（无需和为 1）。核心基于内部逻辑正权重选择条目并计算默认首现最大权重回退，随后可能将 entries[i].weight 统一缩放以适配 binary64；极小相对权重可能向下投影为 0.0，因此自定义 mergeLoci 回调须容忍 0.0 权重条目。 |

#### `OgmrDiagnostic`

运行时钳制、激活上限与未匹配 Locus 诊断载荷。

*64 位 ABI 布局*：`sizeof = 40`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `code` | `OgmrDiagnosticCode` | `4` | 诊断码（1..6）。 |
| `+8` | `channelId` | `OgmrChannelId` | `8` | 触发诊断的信道关联 ID（ACTIVATION_LIMIT_HIT 与 OUT(NONE) UNHANDLED_LOCUS 时为 OGMR_CHANNEL_ID_NONE）。 |
| `+16` | `reported` | `double` | `8` | 适配器提交的原始值、增益和、激活上限，或 UNHANDLED_LOCUS 时的 (double)locusTag。 |
| `+24` | `clamped` | `double` | `8` | 核心实际生效的钳制后数值（UNHANDLED_LOCUS 时为 0.0）。 |
| `+32` | `sourceTag` | `uint64_t` | `8` | 执行实例的 sourceTag。 |

#### `OgmrValidationError`

经构建器 GetLastError 或 ogmrAdapterValidateGraph 查询的零分配结构化静态校验错误载荷。

*64 位 ABI 布局*：`sizeof = 40`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `code` | `OgmrValidationErrorCode` | `4` | 结构化静态校验错误码（无错误时为 OGMR_VALIDATION_ERROR_NONE）。 |
| `+4` | `instanceId` | `OgmrInstanceId` | `4` | 直接本地节点、非实例错误或内联嵌套 JSON 子图内校验错误时为 0；否则为所属 1 基子图 OgmrInstanceId。 |
| `+8` | `nodeId` | `OgmrNodeId` | `4` | 涉事的统一 1 基构建器 OgmrNodeId（不适用时，或 JSON 校验错误发生在内联嵌套子图而非根图节点时为 0）。 |
| `+12` | `exitKind` | `OgmrExitKind` | `4` | 涉事出口类别（不适用时为 OGMR_EXIT_KIND_NONE）。 |
| `+16` | `measureId` | `OgmrMeasureId` | `4` | 涉事主测度或源测度 ID（不适用时为 0）。 |
| `+20` | `toMeasureId` | `OgmrMeasureId` | `4` | 转换不可达或环路涉及的目标测度 ID（不适用时为 0）。 |
| `+24` | `conceptId` | `OgmrConceptId` | `4` | 涉事概念 ID（不适用时为 0）。 |
| `+32` | `value` | `double` | `8` | 涉事数值，如溢出权重和或套利环增益（不适用时为 0.0）。对于 OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE，尽管有理数校验证明环增益 > 1，该 C11 binary64 double 诊断字段在次 ULP 套利增益（如 rate = 1、loss = 2^-54）下可能舍入为 1.0，因此调用方必须以 code == OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE 为准，不得断言 value > 1.0。 |

#### `OgmrCancelResidualInfo`

取消执行实例期间排空的正量物理持仓余量载荷，交付给可选 cancelResidual 回调（拓扑无关）。

*64 位 ABI 布局*：`sizeof = 40`，`alignof = 8`，填充 `4` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `measureId` | `OgmrMeasureId` | `4` | 被取消余量所属的上下文唯一测度 ID。 |
| `+8` | `amount` | `double` | `8` | 位于 [DBL_TRUE_MIN, DBL_MAX] 内的向下安全有限正余量，遵循第 1.1 节的 binary64 溢出分片、向下投影与低于 DBL_TRUE_MIN 省略规则。 |
| `+16` | `locus` | `OgmrBytesView` | `16` | 余量滞留处的 16 字节对齐 Locus 字节视图（输出信道 outLocus、节点 Locus 或 initLocus、内部管道 Locus 或令牌 Locus）。 |
| `+32` | `sourceTag` | `uint64_t` | `8` | 执行实例来源标签。 |

#### `OgmrInHandler`

通过 ogmrAdapterBuilderSetInHandler 注册的特化 IN 信道处理器包。

*64 位 ABI 布局*：`sizeof = 24`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `open` | `OgmrInChannelOpenFn` | `8` | 可选 IN 开启回调（NULL 表示默认 +INFINITY 带宽、outLocus = inLocus 并保持开放）。 |
| `+8` | `step` | `OgmrInChannelStepFn` | `8` | 必填非 NULL 的 IN 步进回调。 |
| `+16` | `close` | `OgmrInChannelCloseFn` | `8` | 可选 IN 关闭回调（NULL 表示空操作）。 |

#### `OgmrOutHandler`

通过 ogmrAdapterBuilderSetOutHandler 注册的统一特化 OUT 处理器包，同时覆盖 OUT(concept)（conceptId != 0）与 OUT(NONE)（conceptId == 0）。

*64 位 ABI 布局*：`sizeof = 32`，`alignof = 8`，填充 `0` 字节。

| `offsetof` | 字段 | C11 类型 | 字节 | 说明 |
|---|---|---|---|---|
| `+0` | `open` | `OgmrOutChannelOpenFn` | `8` | conceptId != 0 时必填非 NULL；conceptId == 0（OUT(NONE)）时必须为 NULL。 |
| `+8` | `pulse` | `OgmrOutChannelPulseFn` | `8` | 必填非 NULL 的脉冲结算回调。 |
| `+16` | `stream` | `OgmrOutChannelStreamFn` | `8` | 必填非 NULL 的流式结算回调。 |
| `+24` | `close` | `OgmrOutChannelCloseFn` | `8` | conceptId != 0 时必填非 NULL；conceptId == 0（OUT(NONE)）时必须为 NULL。 |

---

## 6. 导出 C11 函数（89 个函数）

以下按功能分组列出 `ogmr.h` 全部 89 个导出函数的原型、前置条件、行为与 `OgmrStatus` 返回值。逐函数的 Lean 4 定理与 TCB 追溯见 [verification.zh-CN.md#backing-capi](verification.zh-CN.md#backing-capi)。

**功能分组**：[上下文管理（Context） (3)](#上下文管理context-3) · [词典构建、查询与生命周期（Lexicon） (24)](#词典构建查询与生命周期lexicon-24) · [图构建、组合、自省与生命周期（Graph） (23)](#图构建组合自省与生命周期graph-23) · [无状态适配器构建与生命周期（Adapter） (23)](#无状态适配器构建与生命周期adapter-23) · [回调作用域操作（Scoped Callbacks） (11)](#回调作用域操作scoped-callbacks-11) · [执行实例生命周期（Execution） (5)](#执行实例生命周期execution-5)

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

#### `ogmrContextRelease`

```c
OGMR_API void OGMR_CALL ogmrContextRelease(OgmrContext context);
```

原子递减 `context` 的引用计数，归零时销毁（`NULL` 安全空操作；派生对象内部自行保活）。

**前置条件**

- `context` 可为 `NULL`。

### 词典构建、查询与生命周期（Lexicon） (24)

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

将 `sourceLexicon` 的全部测度、概念与转换边原子导入 `builder` 并保留上下文唯一 ID。相同 ID 的重复导入幂等；入口处重置先前的 `GetLastError` 诊断，失败时保持先前暂存的作者内容与上下文 ID 分配器状态不变。

**前置条件**

- `builder` 与 `sourceLexicon` 必须非 `NULL` 且同属一个 `OgmrContext`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 符号与转换边合并完成。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、`sourceLexicon == NULL` 或跨上下文不匹配。 |
| `OGMR_STATUS_ALREADY_EXISTS` | 测度或概念命名空间内存在不同 ID 同名冲突（保持先前暂存作者内容与上下文 ID 分配器状态不变）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败（保持先前暂存作者内容与上下文 ID 分配器状态不变）。 |

#### `ogmrLexiconBuilderAddMeasure`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderAddMeasure(OgmrLexiconBuilder builder, OgmrStringView name, OgmrMeasureId* outMeasureId);
```

在测度命名空间中注册非空唯一 UTF-8 测度名，并分配上下文唯一的 `OgmrMeasureId`。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存的作者内容与上下文 ID 分配器状态不变。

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

添加有向转换边 `(fromId -> toId)`，指定转换率 `rate` 与损耗比例 `loss`（允许同对测度间多条平行边，编译期选择规范最优路由）。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存的作者内容与上下文 ID 分配器状态不变。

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

在 `builder` 中注册具备可选测度白名单与经校验参数区间描述符的命名概念，并写入上下文唯一的 `OgmrConceptId`。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存的作者内容与上下文 ID 分配器状态不变。

**前置条件**

- `builder`、`desc` 与 `outConceptId` 必须非 `NULL`（入口处 `*outConceptId` 清零为 `0`）。
- `desc->name` 必须非空；`desc->allowedMeasureCount == 0 || desc->allowedMeasures != NULL`；`desc->paramCount == 0 || desc->params != NULL`。
- `desc->allowedMeasures` 中的每项均须非零、互异且已注册于 `builder`。
- 每个 `desc->params[i].range` 须合法（`!isnan(min) && !isnan(max) && min != +INFINITY && max != -INFINITY && min <= max`），且概念内所有非空参数名须唯一。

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

解析并校验 `ogmr-lexicon/1.0.0` UTF-8 JSON 文档（允许 `OGMR_STRLEN`；格式见 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节与 `spec/schemas/`），可选先导入 `imports`，成功时原子替换暂存内容。入口处重置先前的 `GetLastError` 诊断；临时解析缓冲区通过 `OgmrContext` 分配器分配并在返回前释放。失败时保持先前暂存作者内容与上下文 ID 分配器状态不变，若 `outError` 非 `NULL` 则填充 `*outError`（`OgmrJsonError`），且语义校验失败同步记录于 `ogmrLexiconBuilderGetLastError`。

**前置条件**

- `builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。
- `importCount == 0 || imports != NULL`；每个 `imports[i]` 必须非 `NULL` 且与 `builder` 同属一个 `OgmrContext`。
- `json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | JSON 解析、校验并原子加载至 `builder`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、非法 `imports` 视图或空/跨上下文导入句柄，或非法 `json` 视图（`length > 0 && data == NULL`）。 |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON 语法、Schema、引用、重名、值域或语义校验错误（`outError` 非 `NULL` 时填充；语义失败同时更新 `GetLastError`；保持先前暂存作者内容与上下文 ID 分配器状态不变）。 |
| `OGMR_STATUS_ALREADY_EXISTS` | `imports` 之间存在不同 ID 同名冲突（保持先前暂存作者内容与上下文 ID 分配器状态不变）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败（保持先前暂存作者内容与上下文 ID 分配器状态不变）。 |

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

在有理数算术下校验全局无套利条件（任意环满足 `prod(rate / (1 - loss)) <= 1`）并预计算规范最优转换路由，生成不可变 `OgmrLexicon`。保留先前暂存的作者内容，被接受时在入口处重置 `ogmrLexiconBuilderGetLastError`，并在校验失败时记录结构化 `OgmrValidationError`（非校验类失败如 `outLexicon == NULL` 返回 `OGMR_STATUS_INVALID_ARGUMENT` 或 `OGMR_STATUS_OUT_OF_MEMORY` 不生成校验错误；务必以 `code` 判定，见 `OgmrValidationError.value`）。

**前置条件**

- `builder` 与 `outLexicon` 必须非 `NULL`（入口处 `*outLexicon` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 不可变 `OgmrLexicon` 构建成功并写入 `*outLexicon`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outLexicon == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 转换图中存在套利环（有理数 `prod(rate / (1 - loss)) > 1`；在 `GetLastError` 中记录为 `OGMR_VALIDATION_ERROR_ARBITRAGE_CYCLE`；务必以 `code` 判定而非断言 `value > 1.0`）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrLexiconBuilderGetLastError`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLexiconBuilderGetLastError(OgmrLexiconBuilder builder, OgmrValidationError* outError);
```

将 `builder` 记录的最近一次结构化静态校验错误拷贝至 `*outError`，不分配内存也不修改构建器状态。只读查询保留所存诊断；被接受的可变构建器操作在入口处重置先前诊断并在校验失败时记录新的结构化校验错误（初始以及 `Clear` 或任一未失败的可变操作后全零）。

**前置条件**

- `builder` 与 `outError` 必须非 `NULL`（入口处 `*outError` 全零初始化）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 结构化校验错误已拷贝至 `*outError`（无错误时 `code == OGMR_VALIDATION_ERROR_NONE`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outError == NULL`（`outError` 非 `NULL` 时清零）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrLexiconBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconBuilderRelease(OgmrLexiconBuilder builder);
```

释放 `OgmrLexiconBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

#### `ogmrLexiconAddRef`

```c
OGMR_API void OGMR_CALL ogmrLexiconAddRef(OgmrLexicon lexicon);
```

原子递增不可变 `OgmrLexicon` 的引用计数（`NULL` 安全空操作）。

**前置条件**

- `lexicon` 可为 `NULL`。

#### `ogmrLexiconRelease`

```c
OGMR_API void OGMR_CALL ogmrLexiconRelease(OgmrLexicon lexicon);
```

原子递减不可变 `OgmrLexicon` 的引用计数（`NULL` 安全空操作；由依赖的图与构建器内部保活）。

**前置条件**

- `lexicon` 可为 `NULL`。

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

**返回值**：`uint32_t`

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

**返回值**：`uint32_t`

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

**返回值**：`uint32_t`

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

使用所属 `OgmrContext` 分配器将 `lexicon` 序列化为规范 `ogmr-lexicon/1.0.0` UTF-8 JSON（格式见 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节与 `spec/schemas/`），将借用 UTF-8 切片同步交付给 `OgmrStringSinkFn` `sink(userdata, text)`，并在返回前释放全部临时缓冲区。

**前置条件**

- `lexicon` 与 `sink` 必须非 `NULL`（`userdata` 原样透传给 `sink`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 规范 JSON 已同步交付至 `sink`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` 或 `sink == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 序列化 JSON 期间内存分配失败（不调用 `sink`）。 |

### 图构建、组合、自省与生命周期（Graph） (23)

#### `ogmrGraphBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderCreate(OgmrLexicon lexicon, OgmrGraphBuilder* outBuilder);
```

创建绑定至已编译 `lexicon` 的独占可变 `OgmrGraphBuilder`。

**前置条件**

- `lexicon` 与 `outBuilder` 必须非 `NULL`（入口处 `*outBuilder` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 图构建器创建成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `lexicon == NULL` 或 `outBuilder == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrGraphBuilderAddNode`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddNode(OgmrGraphBuilder builder, const OgmrNodeDesc* desc, OgmrNodeId* outNodeId);
```

向 `builder` 添加直接本地节点（`instanceId == 0`），校验概念测度白名单与参数个数，并写入从 1 开始的统一 `OgmrNodeId`。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存作者内容不变，并在 `GetLastError` 中记录结构化校验错误。

**前置条件**

- `builder`、`desc` 与 `outNodeId` 必须非 `NULL`（入口处 `*outNodeId` 清零为 `0`）。
- `threshold` 与 `leak` 必须为有限非负数。
- 若 `conceptId == 0`：`measureId != 0` 且 `paramCount == 0`；若 `conceptId != 0`：`paramCount == concept.paramCount`、全部 `params[i]` 必须有限（构建期钳制至 `concept.params[i].range`），且 `measureId` 必须满足概念白名单（仅当 `allowedMeasureCount == 1` 时允许 `0` 自动继承）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 节点添加成功并将 1 基统一 ID 写入 `*outNodeId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针、非唯一自动继承时缺测度、测度不在概念白名单内、`paramCount` 不符、负/非有限 `threshold` 或 `leak`，或非有限概念参数 `params[i]`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `measureId` 或 `conceptId` 不存在于构建器绑定的 `OgmrLexicon`（在 `GetLastError` 中记录 `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` 或 `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT`）。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrGraphBuilderAddInstance`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddInstance(OgmrGraphBuilder builder, OgmrGraph graph, OgmrInstanceId* outInstanceId);
```

将已编译子图 `graph`（任意 `entryCount >= 0`，支持嵌套子图）作为连续节点切片实例化到 `builder` 中，附带溯源信息拷贝其内部节点与信道，并写入从 1 开始的 `OgmrInstanceId`；`graph` 使用的全部测度与概念须同上下文且存在于目标 `OgmrLexicon` 中。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存作者内容不变，并在 `GetLastError` 中记录未解析的测度/概念错误。

**前置条件**

- `builder`、`graph` 与 `outInstanceId` 必须非 `NULL`（入口处 `*outInstanceId` 清零为 `0`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 子图实例化成功并将 1 基实例 ID 写入 `*outInstanceId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空指针或跨上下文 `graph`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_NOT_FOUND` | `graph` 引用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中（在 `GetLastError` 中记录 `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` 或 `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT` 及涉事 `instanceId`、`nodeId`）。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrGraphBuilderGetInstanceNode`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderGetInstanceNode(OgmrGraphBuilder builder, OgmrInstanceId instanceId, OgmrNodeId graphNodeId, OgmrNodeId* outNodeId);
```

将子图实例 `instanceId` 内的 1 基节点 `graphNodeId` 映射为 `builder` 中对应的 1 基统一 `OgmrNodeId`（`firstNodeId + (graphNodeId - 1)`），供 `ogmrGraphBuilderAddChannel` 连线使用。

**前置条件**

- `builder` 与 `outNodeId` 必须非 `NULL`（入口处 `*outNodeId` 清零为 `0`）。
- `instanceId != OGMR_INSTANCE_ID_NONE` 且 `graphNodeId != OGMR_NODE_ID_NONE`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 1 基统一 `OgmrNodeId` 已写入 `*outNodeId`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、`outNodeId == NULL`，或 `instanceId` / `graphNodeId` 为哨兵 `0`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `instanceId` 不存在于 `builder`，或 `graphNodeId` 超出对应子图的节点数。 |

#### `ogmrGraphBuilderAddChannel`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderAddChannel(OgmrGraphBuilder builder, const OgmrChannelDesc* desc);
```

在 `builder` 中添加直接有向内部信道（`instanceId == 0`），连接任意两个统一节点 `(fromNodeId -> toNodeId)`（本地或实例化），要求 `bandwidth >= 0.0`（`0.0` 与 `+INFINITY` 均表示无限带宽）且次马尔可夫权重位于 `[0.0, 1.0]`。入口处重置先前的 `GetLastError` 诊断；失败时保持先前暂存作者内容不变，并在 `GetLastError` 中记录 `OGMR_VALIDATION_ERROR_INVALID_EXIT_KIND` 错误。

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

#### `ogmrGraphBuilderLoadJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderLoadJson(OgmrGraphBuilder builder, uint32_t graphCount, const OgmrNamedGraph* graphs, OgmrStringView json, OgmrJsonError* outError);
```

解析并校验 `ogmr-graph/1.0.0` UTF-8 JSON 文档（允许 `OGMR_STRLEN`；格式见 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节与 `spec/schemas/`），从 `graphs` 解析外部子图引用（`OgmrNamedGraph` 条目须具唯一非空名称且可指向同一 `OgmrGraph` 句柄），成功时原子替换暂存内容。入口处重置先前的 `GetLastError` 诊断；临时解析缓冲区通过 `OgmrContext` 分配器分配并在返回前释放。失败时保持先前暂存作者内容不变，若 `outError` 非 `NULL` 则填充 `*outError`（`OgmrJsonError`），且语义校验失败同步记录于 `ogmrGraphBuilderGetLastError`（若错误发生在内联嵌套子图而非根图节点，则将 `instanceId` 与 `nodeId` 清零）。

**前置条件**

- `builder` 必须非 `NULL`；`outError` 可选（非 `NULL` 时入口清零为 `OGMR_JSON_ERROR_NONE`）。
- `graphCount == 0 || graphs != NULL`；每项 `graphs[i]` 须具备非空唯一 UTF-8 `name` 及同上下文非 `NULL` 的 `graph` 句柄（不同名称可指向同一 `OgmrGraph` 句柄）。
- `json.length == 0 || json.data != NULL`（以 NUL 结尾的 UTF-8 可传 `OGMR_STRLEN`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | JSON 解析、校验并原子加载至 `builder`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、非法 `graphs` 视图、空/重复外部图名、空/跨上下文图句柄，或非法 `json` 视图。 |
| `OGMR_STATUS_VALIDATION_FAILED` | JSON 语法、Schema、引用、重名、值域、循环或超深度内联子图、0 节点空图或语义校验错误（`outError` 非 `NULL` 时填充；语义失败同时写入 `GetLastError`，若错误发生在内联嵌套子图而非根图节点则将 `instanceId` 与 `nodeId` 清零；保持先前暂存作者内容不变）。 |
| `OGMR_STATUS_NOT_FOUND` | 所引用外部图使用的某测度或概念 ID 未包含在目标 `OgmrLexicon` 中（在 `GetLastError` 中记录 `OGMR_VALIDATION_ERROR_UNRESOLVED_MEASURE` 或 `OGMR_VALIDATION_ERROR_UNRESOLVED_CONCEPT`，若在内联嵌套子图内触发则将 `instanceId` 与 `nodeId` 清零；保持先前暂存作者内容不变）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败（保持先前暂存作者内容不变）。 |

#### `ogmrGraphBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderClear(OgmrGraphBuilder builder);
```

清空全部暂存节点、子图实例与信道以供复用，保留容量与 `OgmrLexicon` 绑定；局部 `OgmrNodeId` 与 `OgmrInstanceId` 均重新从 `1` 开始编号，已构建的 `OgmrGraph` 不受影响。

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

校验并将暂存节点、子图实例与信道编译为不可变 `OgmrGraph`，无损保留作者图面、直接子图实例 DAG 与双向溯源信息。通过向 Core IR 执行 1-ULP 向下权重投影（见第 1.1 节）容忍落在 `(1, 1 + n * 2^-52]` 内的出边 `(node, exit)` binary64 权重和，同时原样保留作者权重；凡 `entryCount >= 1` 均编译 Core IR，非空 0 入口图作为可复用子图成功构建（`entryCount == 0`，在 `ogmrAdapterValidateGraph` 与 `ogmrExecutionCreate` 时拒绝）。保留先前暂存的作者内容，被接受时在入口处重置 `ogmrGraphBuilderGetLastError`，并在校验失败时记录结构化 `OgmrValidationError`（非校验类失败如 `outGraph == NULL` 返回 `OGMR_STATUS_INVALID_ARGUMENT` 或 `OGMR_STATUS_OUT_OF_MEMORY` 不生成校验错误）。

**前置条件**

- `builder` 与 `outGraph` 必须非 `NULL`（入口处 `*outGraph` 清零为 `NULL`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 不可变 `OgmrGraph` 编译成功（当且仅当 `ogmrGraphGetEntryCount(*outGraph) >= 1` 时可直接执行）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outGraph == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 0 节点空图（`OGMR_VALIDATION_ERROR_EMPTY_GRAPH`）、合并权重和 `> 1 + n * 2^-52`、测度转换不可达，或存在非收缩无穷带宽环（可通过 `ogmrGraphBuilderGetLastError` 查询）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrGraphBuilderGetLastError`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphBuilderGetLastError(OgmrGraphBuilder builder, OgmrValidationError* outError);
```

将 `builder` 记录的最近一次结构化静态校验错误拷贝至 `*outError`，不分配内存也不修改构建器状态。只读查询（含 `ogmrGraphBuilderGetInstanceNode` 与 `ogmrGraphBuilderGetLastError`）保留所存诊断；被接受的可变构建器操作在入口处重置先前诊断并在校验失败时记录新的结构化校验错误（初始以及 `Clear` 或任一未失败的可变操作后全零）。

**前置条件**

- `builder` 与 `outError` 必须非 `NULL`（入口处 `*outError` 全零初始化）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 结构化校验错误已拷贝至 `*outError`（无错误时 `code == OGMR_VALIDATION_ERROR_NONE`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outError == NULL`（`outError` 非 `NULL` 时清零）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrGraphBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphBuilderRelease(OgmrGraphBuilder builder);
```

释放 `OgmrGraphBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

#### `ogmrGraphAddRef`

```c
OGMR_API void OGMR_CALL ogmrGraphAddRef(OgmrGraph graph);
```

原子递增不可变 `OgmrGraph` 的引用计数（`NULL` 安全空操作）。

**前置条件**

- `graph` 可为 `NULL`。

#### `ogmrGraphRelease`

```c
OGMR_API void OGMR_CALL ogmrGraphRelease(OgmrGraph graph);
```

原子递减不可变 `OgmrGraph` 的引用计数（`NULL` 安全空操作；由依赖的 `OgmrGraphBuilder`、父 `OgmrGraph` 与活跃执行实例内部保活）。

**前置条件**

- `graph` 可为 `NULL`。

#### `ogmrGraphGetNodeCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetNodeCount(OgmrGraph graph);
```

返回 `graph` 中的统一节点总数；若 `graph == NULL` 则返回 `0`。

**前置条件**

- `graph` 可为 `NULL`。

**返回值**：`uint32_t`

#### `ogmrGraphGetNodeAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetNodeAt(OgmrGraph graph, uint32_t index, OgmrNodeInfo* outInfo);
```

按索引（从 0 开始，`id = index + 1`）读取统一节点元数据与溯源（`instanceId`、`sourceNodeId`）并写入 `*outInfo`；借用的 `params` 在 `graph` 存活期间有效。

**前置条件**

- `graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `index < ogmrGraphGetNodeCount(graph)`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 节点元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`、`outInfo == NULL`，或 `index` 越界。 |

#### `ogmrGraphGetNodeInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetNodeInfo(OgmrGraph graph, OgmrNodeId nodeId, OgmrNodeInfo* outInfo);
```

读取 1 基统一 `nodeId` 对应节点的只读元数据与溯源并写入 `*outInfo`；借用的 `params` 在 `graph` 存活期间有效。

**前置条件**

- `graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `nodeId != OGMR_NODE_ID_NONE`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 节点元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`、`outInfo == NULL`，或 `nodeId == OGMR_NODE_ID_NONE`。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `nodeId` 超出 `ogmrGraphGetNodeCount(graph)`。 |

#### `ogmrGraphGetChannelCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetChannelCount(OgmrGraph graph);
```

返回 `graph` 中的内部信道总数；若 `graph == NULL` 则返回 `0`。

**前置条件**

- `graph` 可为 `NULL`。

**返回值**：`uint32_t`

#### `ogmrGraphGetChannelAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetChannelAt(OgmrGraph graph, uint32_t index, OgmrChannelInfo* outInfo);
```

按索引（从 0 开始）读取内部信道元数据与溯源（直接信道 `instanceId == 0`，子图展开信道为所属 1 基子图 `OgmrInstanceId`）并写入 `*outInfo`。

**前置条件**

- `graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `index < ogmrGraphGetChannelCount(graph)`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 信道元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`、`outInfo == NULL`，或 `index` 越界。 |

#### `ogmrGraphGetInstanceCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetInstanceCount(OgmrGraph graph);
```

返回 `graph` 中记录的直接子图实例总数；若 `graph == NULL` 则返回 `0`。

**前置条件**

- `graph` 可为 `NULL`。

**返回值**：`uint32_t`

#### `ogmrGraphGetInstanceAt`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetInstanceAt(OgmrGraph graph, uint32_t index, OgmrInstanceInfo* outInfo);
```

按索引（从 0 开始，`id = index + 1`）读取直接子图实例元数据并写入 `*outInfo`；借用的 `outInfo->graph` 在 `graph` 存活期间有效（调用 `ogmrGraphAddRef` 可独立持有）。

**前置条件**

- `graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `index < ogmrGraphGetInstanceCount(graph)`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 子图实例元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`、`outInfo == NULL`，或 `index` 越界。 |

#### `ogmrGraphGetInstanceInfo`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphGetInstanceInfo(OgmrGraph graph, OgmrInstanceId instanceId, OgmrInstanceInfo* outInfo);
```

读取 1 基直接子图实例 `instanceId` 的只读元数据并写入 `*outInfo`；借用的 `outInfo->graph` 在 `graph` 存活期间有效（调用 `ogmrGraphAddRef` 可独立持有）。

**前置条件**

- `graph` 与 `outInfo` 必须非 `NULL`（入口处 `*outInfo` 全零初始化）。
- `instanceId != OGMR_INSTANCE_ID_NONE`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 子图实例元数据已写入 `*outInfo`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL`、`outInfo == NULL`，或 `instanceId == OGMR_INSTANCE_ID_NONE`。 |
| `OGMR_STATUS_NOT_FOUND` | 非零 `instanceId` 超出 `ogmrGraphGetInstanceCount(graph)`。 |

#### `ogmrGraphGetEntryCount`

```c
OGMR_API uint32_t OGMR_CALL ogmrGraphGetEntryCount(OgmrGraph graph);
```

返回 `graph` 中规范自动 `IN` 入口总数（`graph == NULL` 或合法的 0 入口可复用子图返回 `0`）。

**前置条件**

- `graph` 可为 `NULL`。

**返回值**：`uint32_t`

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

#### `ogmrGraphDumpJson`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrGraphDumpJson(OgmrGraph graph, OgmrStringSinkFn sink, void* userdata);
```

使用所属 `OgmrContext` 分配器将 `graph` 序列化为规范扁平 `ogmr-graph/1.0.0` UTF-8 JSON（格式见 [interface.zh-CN.md](interface.zh-CN.md) 第 4 节与 `spec/schemas/`），将借用 UTF-8 切片同步交付给 `OgmrStringSinkFn` `sink(userdata, text)`，并在返回前释放全部临时缓冲区。

**前置条件**

- `graph` 与 `sink` 必须非 `NULL`（`userdata` 原样透传给 `sink`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 规范扁平 JSON 已同步交付至 `sink`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `graph == NULL` 或 `sink == NULL`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 序列化 JSON 期间内存分配失败（不调用 `sink`）。 |

### 无状态适配器构建与生命周期（Adapter） (23)

#### `ogmrAdapterBuilderCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderCreate(OgmrContext context, OgmrAdapterBuilder* outBuilder);
```

创建关联至 `context` 的 `OgmrAdapterBuilder`（所有回调与特化处理器均清空，`strictFlags = OGMR_ADAPTER_STRICT_NONE`，`unhandledLocusPolicy = OGMR_UNHANDLED_LOCUS_POLICY_REST`）。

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

在 `builder` 上设置或清除（`NULL` 表示默认 `+INFINITY` 带宽、`outLocus = inLocus`、保持开放）可选全局回退 `inChannelOpen` 回调。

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

在 `builder` 上设置或清除（`NULL`）全局回退 `inChannelStep` 回调（配置了全局 `inChannelOpen`/`inChannelClose` 或未注册任何特化 `IN` 处理器时必填）。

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

在 `builder` 上设置或清除（`NULL` 表示空操作）可选全局回退 `inChannelClose` 回调。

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

在 `builder` 上设置或清除（`NULL`）全局回退 `outChannelOpen` 回调（仅在 `conceptId != 0` 的 `OUT(concept)` 上调用；构建时全局 4 项 `OUT` 回调须全设或全为 `NULL`）。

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

在 `builder` 上设置或清除（`NULL`）全局回退 `outChannelPulse` 回调（处理 `PULSE` 且 `B_eff == +INFINITY` 的瞬时脉冲以及离散 `OUT(NONE)`；构建时全局 4 项 `OUT` 回调须全设或全为 `NULL`）。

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

在 `builder` 上设置或清除（`NULL`）全局回退 `outChannelStream` 回调（处理 `CONTINUOUS`、有限带宽 `PULSE` 以及合并的连续 `OUT(NONE)`；构建时全局 4 项 `OUT` 回调须全设或全为 `NULL`）。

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

在 `builder` 上设置或清除（`NULL`）全局回退 `outChannelClose` 回调（自然终止与取消时与 `outChannelOpen` 1:1 配对；`ogmrExecutionRelease` 跳过回调；`OUT(NONE)` 不调用；构建时全局 4 项 `OUT` 回调须全设或全为 `NULL`）。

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

在 `builder` 上设置或清除可选全局 N 元 `mergeLoci` 回调（无按 Locus `mergeLociForLocus` 覆盖适用时调用）。每当 `mergeLoci` 为 `NULL`、返回 `OGMR_FALSE` 或未成功调用 `ogmrLocusSinkWrite` 时，核心采用确定性首现最大权重回退。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以选择确定性首现最大权重回退）。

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

在 `builder` 上设置或清除（`NULL`）可选的运行时钳制、激活上限与未匹配 Locus `diagnostic` 回调。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以关闭诊断）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetCancelResidual`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetCancelResidual(OgmrAdapterBuilder builder, OgmrCancelResidualFn fn);
```

在 `builder` 上设置或清除（`NULL` 仅抑制 `cancelResidual` 通知；`ogmrExecutionCancel` 期间仍会执行开放信道的 `inChannelClose` / `outChannelClose` 回调）可选的拓扑无关 `cancelResidual` 回调。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL`，仅抑制 `cancelResidual` 通知，同时在 `ogmrExecutionCancel` 期间仍执行开放信道的关闭回调）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetStrictFlags`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetStrictFlags(OgmrAdapterBuilder builder, uint32_t strictFlags);
```

在 `builder` 上设置 5 位 `OgmrAdapterStrictFlags` 掩码，控制静态图覆盖校验与运行时处理器分发允许的全局/通配回退范围（默认 `OGMR_ADAPTER_STRICT_NONE = 0`；`ogmrAdapterBuilderClear` 将其重置为 `0`）。拒绝任何超出 `OGMR_ADAPTER_STRICT_ALL`（`0x1F`）的未知位。

**前置条件**

- `builder` 必须非 `NULL`。
- `(strictFlags & ~OGMR_ADAPTER_STRICT_ALL) == 0`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 覆盖限制标记更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`，或设置了未知位（`(strictFlags & ~OGMR_ADAPTER_STRICT_ALL) != 0`）。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetUnhandledLocusPolicy`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetUnhandledLocusPolicy(OgmrAdapterBuilder builder, OgmrUnhandledLocusPolicy policy);
```

在 `builder` 上设置到达 `OUT(concept)` 信道分类后的 `locusTag` 无匹配处理器时的运行时路由策略（默认 `OGMR_UNHANDLED_LOCUS_POLICY_REST`；`ogmrAdapterBuilderClear` 将其重置为 `REST`）。

**前置条件**

- `builder` 必须非 `NULL`。
- `policy` 必须为 `OGMR_UNHANDLED_LOCUS_POLICY_REST`（`0`）或 `OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE`（`1`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 未匹配 Locus 路由策略更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或未知 `policy` 枚举值。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetClassifyLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetClassifyLocus(OgmrAdapterBuilder builder, OgmrClassifyLocusFn fn);
```

在 `builder` 上设置或清除（`NULL` 表示关闭分类，所有 Locus 均视为标签 `0`）可选无状态 `classifyLocus` 回调。为 `NULL` 时，按 Locus 特化（`locusTag != 0`）处理器与 `mergeLociForLocus` 覆盖不可达且不计入静态图覆盖。

**前置条件**

- `builder` 必须非 `NULL`（`fn` 可为 `NULL` 以关闭 Locus 分类）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 分类器回调更新成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |

#### `ogmrAdapterBuilderSetInHandler`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetInHandler(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId, const OgmrInHandler* handler);
```

在 `builder` 上注册、替换或移除（`handler == NULL`，幂等）键为 `(locusTag, measureId)` 的特化 `IN` 信道处理器包（`locusTag == 0` 匹配任意 Locus；`measureId` 须非零）。开启期优先级：`(L, m)`（`L != 0` 时）> `(0, m)` > 全局 `(0, 0)`（未设 `STRICT_IN` 时）。

**前置条件**

- `builder` 必须非 `NULL` 且 `measureId != OGMR_MEASURE_ID_NONE`。
- 若 `handler != NULL`，`handler->step` 必须非 `NULL`（`handler->open` 与 `handler->close` 可选）；`handler == NULL` 移除 `(locusTag, measureId)` 的注册。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 特化 IN 处理器注册、替换或移除成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、`measureId == OGMR_MEASURE_ID_NONE`，或 `handler != NULL && handler->step == NULL`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 插入处理器条目时内存分配失败。 |

#### `ogmrAdapterBuilderSetOutHandler`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetOutHandler(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMeasureId measureId, OgmrConceptId conceptId, const OgmrOutHandler* handler);
```

在 `builder` 上注册、替换或移除（`handler == NULL`，幂等）键为 `(locusTag, measureId, conceptId)` 的特化 `OUT` 处理器包。当 `conceptId != 0`（`OUT(concept)`）时，`locusTag` 与 `measureId` 均可为 `0` 或非零，`handler != NULL` 要求全部 4 个回调（`open`、`pulse`、`stream`、`close`）非 `NULL`。当 `conceptId == 0`（`OUT(NONE)`）时，键 `(0, 0, 0)`、`(0, m, 0)`、`(L, m, 0)` 合法，拒绝 `(L != 0, 0, 0)` 以消除菱形歧义，且 `handler != NULL` 要求 `open == NULL && close == NULL && pulse != NULL && stream != NULL`。

**前置条件**

- `builder` 必须非 `NULL`。
- 当 `conceptId == OGMR_CONCEPT_ID_NONE` 时，禁止 `(locusTag != 0 && measureId == OGMR_MEASURE_ID_NONE)`。
- 若 `handler != NULL`：`conceptId != 0` 要求 `open`、`pulse`、`stream`、`close` 全部非 `NULL`；`conceptId == 0` 要求 `open` 与 `close` 为 `NULL` 且 `pulse` 与 `stream` 非 `NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 特化 OUT 处理器注册、替换或移除成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL`、非法 `OUT(NONE)` 键 `(locusTag != 0, 0, 0)`，或 `*handler` 回调空/非空组合非法。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 插入处理器条目时内存分配失败。 |

#### `ogmrAdapterBuilderSetMergeLociForLocus`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderSetMergeLociForLocus(OgmrAdapterBuilder builder, uint32_t locusTag, OgmrMergeLociFn fn);
```

在 `builder` 上为非零 `locusTag` 注册、替换或移除（`fn == NULL`，幂等）按 Locus 的 `mergeLoci` 覆盖回调。当 `classifyLocus != NULL` 且全部 `entryCount >= 2` 条待合并输入分类为同一非零 `locusTag` 时优先调用（若该覆盖返回 `OGMR_FALSE` 或未成功调用 `ogmrLocusSinkWrite`，核心直接回退至确定性首现最大权重条目而不调用全局 `mergeLoci`）；否则回退至全局 `mergeLoci` 及确定性首现最大权重规则。

**前置条件**

- `builder` 必须非 `NULL` 且 `locusTag != 0`（`fn == NULL` 移除该 `locusTag` 的覆盖）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 按 Locus 的 mergeLoci 覆盖更新或移除成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `locusTag == 0`。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 插入覆盖条目时内存分配失败。 |

#### `ogmrAdapterBuilderClear`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterBuilderClear(OgmrAdapterBuilder builder);
```

清空 `builder` 上全部全局回调、特化 `IN`/`OUT` 处理器、`classifyLocus`、`mergeLociForLocus` 覆盖，并将 `strictFlags` 重置为 `OGMR_ADAPTER_STRICT_NONE`（`0`）、`unhandledLocusPolicy` 重置为 `OGMR_UNHANDLED_LOCUS_POLICY_REST`（`0`），同时保留 `OgmrContext` 绑定；已构建的 `OgmrAdapter` 不受影响。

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

校验全局/特化处理器完整性并编译可跨执行实例与世界复用的无状态不可变 `OgmrAdapter`。全局 `IN` 回退须合法（`inChannelStep != NULL`）或完全未设置（`inChannelOpen == NULL && inChannelStep == NULL && inChannelClose == NULL` 且已通过 `ogmrAdapterBuilderSetInHandler` 注册至少一项特化处理器）；全局 `OUT` 回退须全部 4 项非 `NULL` 或全部 4 项为 `NULL`。部分配置的全局 `IN`/`OUT` 回调集及缺少任何 `IN` 处理器的配置均返回 `OGMR_STATUS_VALIDATION_FAILED`。构建器保持配置不变。

**前置条件**

- `builder` 与 `outAdapter` 必须非 `NULL`（入口处 `*outAdapter` 清零为 `NULL`）。
- 全局 `IN` 回调须满足 `inChannelStep != NULL`，或全部 3 项全局 `IN` 回调均为 `NULL` 且已注册至少一项特化 `IN` 处理器。
- 全局 `OUT` 回调（`outChannelOpen`、`outChannelPulse`、`outChannelStream`、`outChannelClose`）须全为非 `NULL` 或全为 `NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 无状态不可变 `OgmrAdapter` 编译成功并写入 `*outAdapter`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `builder == NULL` 或 `outAdapter == NULL`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | 部分配置全局 `IN` 回调（`inChannelStep == NULL` 但 `inChannelOpen` 或 `inChannelClose` 非 `NULL`）、部分配置全局 `OUT` 回调（仅设置 4 项中的 1 至 3 项），或既无全局 `inChannelStep` 也未注册任何特化 `IN` 处理器。 |
| `OGMR_STATUS_REENTRANT_CALL` | 同线程分配器回调重入该 `builder`。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrAdapterBuilderRelease`

```c
OGMR_API void OGMR_CALL ogmrAdapterBuilderRelease(OgmrAdapterBuilder builder);
```

释放 `OgmrAdapterBuilder`（`NULL` 安全空操作）。

**前置条件**

- `builder` 可为 `NULL`。

#### `ogmrAdapterAddRef`

```c
OGMR_API void OGMR_CALL ogmrAdapterAddRef(OgmrAdapter adapter);
```

原子递增无状态不可变 `OgmrAdapter` 的引用计数（`NULL` 安全空操作）。

**前置条件**

- `adapter` 可为 `NULL`。

#### `ogmrAdapterValidateGraph`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrAdapterValidateGraph(OgmrAdapter adapter, OgmrGraph graph, OgmrValidationError* outError);
```

纯只读、线程安全的前置校验函数，执行与 `ogmrExecutionCreate` 完全一致的静态覆盖检查：校验 `adapter` 与 `graph` 同属同一 `OgmrContext`、`ogmrGraphGetEntryCount(graph) >= 1`，并在经编译投影后的图上按 `adapter` 的 `strictFlags`、`classifyLocus` 与 `unhandledLocusPolicy` 检查每条自动 `IN` 入口、每个 `OUT(concept)` 节点以及全部五类静态 `OUT(NONE)` 发射源均已覆盖（当 `classifyLocus == NULL` 或启用 `OGMR_ADAPTER_STRICT_LOCUS_TOTAL` 时，`L != 0` 处理器不计入静态覆盖）。五类静态 `OUT(NONE)` 发射源包括：（1）binary64 1-ULP 向下投影后不完整的路由分流（无概念 `NONE` 或概念 `MATCH`/`REST` 权重和 `< 1.0`），（2）LIF 阈值存储或正漏出率（`threshold > 0.0` 或 `leak > 0.0`），（3）正权重边规范转换路由上的有损转换跳（含归属于边源节点 `nodeId` 的中间跳源测度），（4a）沿非 LIF 零延迟正权重边从任意有向非 LIF 零延迟环可达的非 LIF 节点（量子截断）及（4b）位于任意正权重无穷带宽有向环（含经 LIF 节点介导的环路）上的概念节点（重入阻断），（5）`unhandledLocusPolicy == OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE` 且通配 `(0, m, c)` 未覆盖的概念节点。`outError != NULL` 时在入口处清零，并在 `OGMR_STATUS_VALIDATION_FAILED` 时写入结构化错误详情。

**前置条件**

- `adapter` 与 `graph` 必须非 `NULL` 且同属同一 `OgmrContext`。
- `outError` 可选（允许 `NULL`；非 `NULL` 时在入口处全零初始化为 `OGMR_VALIDATION_ERROR_NONE`）。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | `graph` 可执行（`entryCount >= 1`）且在 `adapter` 当前 `strictFlags`、`classifyLocus` 与 `unhandledLocusPolicy` 下被静态覆盖（非 `NULL` 时 `*outError` 已清零）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `adapter == NULL`、`graph == NULL` 或跨上下文 `adapter` / `graph`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | `graph` 不含自动 `IN` 入口（`OGMR_VALIDATION_ERROR_EMPTY_GRAPH`），或存在未静态覆盖的自动 `IN` 入口（`OGMR_VALIDATION_ERROR_UNHANDLED_IN_MEASURE`）、`OUT(concept)` 节点（`OGMR_VALIDATION_ERROR_UNHANDLED_OUT_CONCEPT`）或可发出 `OUT(NONE)` 的节点/有损转换跳（`OGMR_VALIDATION_ERROR_UNHANDLED_OUT_NONE`），非 `NULL` 时写入 `*outError`。 |

#### `ogmrAdapterRelease`

```c
OGMR_API void OGMR_CALL ogmrAdapterRelease(OgmrAdapter adapter);
```

原子递减无状态不可变 `OgmrAdapter` 的引用计数（`NULL` 安全空操作；由活跃执行实例内部保活）。

**前置条件**

- `adapter` 可为 `NULL`。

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`，或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。 |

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`、`context` 为属于其他 `OgmrContext` 的活跃回调令牌，或 `outLocus.size > 0 && outLocus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。 |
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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`，或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `inChannelOpen` / `outChannelOpen` 作用域外调用。 |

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`，或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `inChannelStep` 作用域外调用。 |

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`、`context` 为属于其他 `OgmrContext` 的活跃回调令牌，或 `outLocus.size > 0 && outLocus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `inChannelStep` 作用域外调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝 Locus 缓冲区失败。 |

#### `ogmrInChannelContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrInChannelContextClose(OgmrInChannelContext context);
```

排期在当前 `inChannelStep` 回调结束时关闭 `IN` 信道，并派发可选 `inChannelClose(OGMR_CLOSE_REASON_BY_WORLD)`。

**前置条件**

- `context` 必须为当前活跃 `inChannelStep` 调用的有效令牌。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 已排期在当前 `inChannelStep` 回调结束时派发 `inChannelClose(BY_WORLD)`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`，或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `inChannelStep` 作用域外调用。 |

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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`（含只读 `OUT(NONE)` 调用），或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。 |

#### `ogmrOutChannelContextAddMatch`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextAddMatch(OgmrOutChannelContext context, OgmrBytesView hitLocus, double gain);
```

在 `OUT(concept)` 的 `outChannelPulse` 或 `outChannelStream` 中追加目标耦合份额（`gain >= 0.0`），作用于未消耗余量池（关闭时含解封余量）；若该单次输出回调内追加的增益之和超过 `1.0`，核心按比例归一化并报告 `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED`。

**前置条件**

- `context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。
- `hitLocus.size == 0 || hitLocus.data != NULL`；`gain` 有限且 `>= 0.0`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 命中条目追加成功。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`（含只读 `OUT(NONE)` 调用）、`context` 为属于其他 `OgmrContext` 的活跃回调令牌、非法 `hitLocus`，或 `gain` 为 `NaN`、`+-INFINITY` 或 `< 0.0`。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。 |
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
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`（含只读 `OUT(NONE)` 调用）、`context` 为属于其他 `OgmrContext` 的活跃回调令牌，或 `outLocus.size > 0 && outLocus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝 Locus 缓冲区失败。 |

#### `ogmrOutChannelContextClose`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrOutChannelContextClose(OgmrOutChannelContext context);
```

在 `outChannelStream` 中，排期于当前输出结算结束、后续级联处理之前关闭信道（`OGMR_CLOSE_REASON_BY_WORLD`）并将 `q_after` 以 `PULSE` 来源解封至 `MATCH`/`REST` 分配池。在 `outChannelPulse` 中执行返回 `OGMR_STATUS_OK` 的纯空操作（脉冲信道恒以 `OGMR_CLOSE_REASON_DEPLETED` 关闭）。

**前置条件**

- `context` 必须为当前活跃 `OUT(concept)` `outChannelPulse` / `outChannelStream` 调用的有效非 `NULL` 令牌。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 已排期关闭（`outChannelStream`）或接受空操作（`outChannelPulse`）。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `context == NULL`（含只读 `OUT(NONE)` 调用），或 `context` 为属于其他 `OgmrContext` 的活跃回调令牌。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `outChannelPulse` / `outChannelStream` 作用域外调用。 |

#### `ogmrLocusSinkWrite`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrLocusSinkWrite(OgmrLocusSink sink, OgmrBytesView locus);
```

在 `mergeLoci` 回调中向活跃 `OgmrLocusSink` 拷贝合并后的 Locus 载荷（最后一次成功写入生效）。每当 `mergeLoci` 为 `NULL`、返回 `OGMR_FALSE` 或未成功调用 `ogmrLocusSinkWrite` 时，核心回退至确定性首现最大权重输入 Locus。

**前置条件**

- `sink` 必须为当前活跃 `mergeLoci` 调用的有效非 `NULL` 令牌。
- `locus.size == 0 || locus.data != NULL`。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | Locus 已写入 Locus 写入槽。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `sink == NULL`、`sink` 为属于其他 `OgmrContext` 的活跃回调令牌，或 `locus.size > 0 && locus.data == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | 令牌已过期，或在活跃 `mergeLoci` 作用域外调用。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 拷贝 Locus 缓冲区失败。 |

### 执行实例生命周期（Execution） (5)

#### `ogmrExecutionCreate`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionCreate(OgmrGraph graph, OgmrAdapter adapter, const OgmrExecutionDesc* desc, OgmrExecution* outExecution);
```

绑定同上下文的可执行 `graph`（`ogmrGraphGetEntryCount(graph) >= 1`）与 `adapter` 并拷贝 `*desc`（含 `initialLocus` 字节），创建 `ACTIVE` 态 `OgmrExecution`。分配运行状态前执行与 `ogmrAdapterValidateGraph` 相同的静态覆盖校验，不触发任何适配器回调；自动 `IN` 信道于首次 `ogmrExecutionStep` 开启；传入 0 入口图或在 `adapter` 的 `strictFlags`/`classifyLocus`/`unhandledLocusPolicy` 下覆盖不足时返回 `OGMR_STATUS_VALIDATION_FAILED`。

**前置条件**

- `graph`、`adapter` 与 `outExecution` 必须非 `NULL`（入口处 `*outExecution` 清零为 `NULL`），且 `graph` 与 `adapter` 须同属一个 `OgmrContext`。
- `graph` 必须至少包含一个自动 `IN` 入口（`ogmrGraphGetEntryCount(graph) >= 1`）并通过 `ogmrAdapterValidateGraph(adapter, graph, ...)`。
- `desc` 可为 `NULL`（默认空 `initialLocus`、`sourceTag = 0`、`OGMR_STEP_MODE_FIXED`）；若非 `NULL`，其 `initialLocus` 与 `stepMode` 须合法。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 活跃执行实例创建成功并写入 `*outExecution`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | 空必填指针、跨上下文 `graph`/`adapter`、非法 `initialLocus` 或未知 `stepMode`。 |
| `OGMR_STATUS_VALIDATION_FAILED` | `graph` 不含自动 `IN` 入口（`ogmrGraphGetEntryCount(graph) == 0`），或 `adapter` 在当前 `strictFlags`、`classifyLocus` 与 `unhandledLocusPolicy` 下未通过静态图覆盖校验（可通过 `ogmrAdapterValidateGraph` 查询详情）。 |
| `OGMR_STATUS_OUT_OF_MEMORY` | 内存分配失败。 |

#### `ogmrExecutionStep`

```c
OGMR_API OgmrStatus OGMR_CALL ogmrExecutionStep(OgmrExecution execution, double dTau, void* userdata);
```

以有限时间步长 `dTau >= 0.0` 推进活跃 `OgmrExecution`，将 `userdata` 透传给本次调用期间触发的全部适配器回调。零时长步进（`dTau == 0.0`）提供零有限带宽传输容量：开放 `IN` 信道仍接收零预算步进，瞬时工作与显式关闭/解封可运行，且 Stage 3 保护连续概念信道免于常规排空关闭（见 Tier 1 第 4 节）。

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

显式取消活跃执行实例：携带 `userdata` 向所有未关闭 `IN` 与 `OUT(concept)` 信道派发 `inChannelClose` / `outChannelClose`（`OGMR_CLOSE_REASON_CANCELLED`），随后按规范四阶段顺序（`outChannels`、`nodeAcc`、`intBufs`、`pendingTokens`）排空全部正量物理持仓余量，记入 `cancelled` 账目并派发可选 `cancelResidual`（不触发步进或级联），清零物理持仓并转入 `OGMR_EXECUTION_STATE_CANCELLED`。排空余量槽位的 binary64 溢出分片、向下投影与低于 `DBL_TRUE_MIN` 省略规则遵循第 1.1 节。

**前置条件**

- `execution != NULL` 且 `execution` 处于 `OGMR_EXECUTION_STATE_ACTIVE`。
- `userdata` 在本次调用期间原样透传给 `inChannelClose`、`outChannelClose` 与可选 `cancelResidual` 回调。
- 不得在 `execution` 正在执行的适配器回调内部重入调用。

**返回状态码**

| 状态码 | 触发条件 |
|---|---|
| `OGMR_STATUS_OK` | 全部开放信道已以 `CANCELLED` 关闭，正量物理持仓余量已排空记入 `cancelled`（并交付可选 `cancelResidual`），执行实例转入 `CANCELLED`。 |
| `OGMR_STATUS_INVALID_ARGUMENT` | `execution == NULL`。 |
| `OGMR_STATUS_INVALID_STATE` | `execution` 已进入 `FINISHED` 或 `CANCELLED` 终态。 |
| `OGMR_STATUS_REENTRANT_CALL` | 在 `execution` 当前回调栈内发生重入调用。 |

#### `ogmrExecutionGetState`

```c
OGMR_API OgmrExecutionState OGMR_CALL ogmrExecutionGetState(OgmrExecution execution);
```

查询执行实例状态：对 `NULL` 或自然排空终态返回 `OGMR_EXECUTION_STATE_FINISHED`（`0`），否则返回 `ACTIVE`（`1`）或 `CANCELLED`（`2`）。仅接受 `NULL` 或存活句柄（不接受已释放句柄）。

**前置条件**

- `execution` 必须为 `NULL` 或存活（未释放）的 `OgmrExecution` 句柄。

**返回值**：`OgmrExecutionState`

#### `ogmrExecutionRelease`

```c
OGMR_API void OGMR_CALL ogmrExecutionRelease(OgmrExecution execution);
```

销毁 `execution`（`NULL` 安全空操作），不调用任何适配器回调并结束该句柄的可用生命周期；如需关闭通知，须先调用 `ogmrExecutionCancel`。

**前置条件**

- `execution` 可为 `NULL`；不得在 `execution` 当前回调栈内调用（若违反，核心执行空操作并保持 `execution` 不变）。

---

## 7. 最小 C11 调用示例

最小自包含 C11 示例：上下文创建、词典注册、二节点图编译、无状态适配器构建、单步执行循环与清理。

```c
#include <ogmr/ogmr.h>

static void OGMR_CALL on_in_channel_step(void* ud, const OgmrInChannelStepInfo* info, OgmrInChannelContext ctx) {
    (void)ud; (void)info;
    ogmrInChannelContextSupply(ctx, 100.0); /* supply 100 units into the continuous IN stream */
    ogmrInChannelContextClose(ctx);         /* and close IN */
}

static void OGMR_CALL on_out_channel_open(void* ud, const OgmrOutChannelOpenInfo* info, OgmrChannelOpenContext ctx) {
    (void)ud; (void)info; (void)ctx;
    /* Optional: inspect info->flowKind (CONTINUOUS vs PULSE) and configure B_eff or outLocus */
}

static void OGMR_CALL on_out_channel_pulse(void* ud, const OgmrOutChannelPulseInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* discrete read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void OGMR_CALL on_out_channel_stream(void* ud, const OgmrOutChannelStreamInfo* info, OgmrOutChannelContext ctx) {
    (void)ud;
    if (info->conceptId == OGMR_CONCEPT_ID_NONE) return; /* continuous read-only OUT(NONE); ctx == NULL */
    ogmrOutChannelContextConsume(ctx, info->budget);
}

static void OGMR_CALL on_out_channel_close(void* ud, const OgmrOutChannelCloseInfo* info) {
    (void)ud; (void)info; /* revert reversible modulations using info->channelId / info->outLocus */
}

void run_example(void) {
    OgmrContext ctx = NULL;
    OgmrLexiconBuilder lb = NULL;
    OgmrLexicon lex = NULL;
    OgmrGraphBuilder gb = NULL;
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

    if (ogmrGraphBuilderCreate(lex, &gb) != OGMR_STATUS_OK) goto cleanup;
    OgmrNodeId nIn = 0, nBurn = 0;
    OgmrNodeDesc inDesc   = { mMana, OGMR_CONCEPT_ID_NONE, 0.0, 0.0, 0, NULL };
    OgmrNodeDesc burnDesc = { 0,     cBurn,                0.0, 0.0, 0, NULL };
    if (ogmrGraphBuilderAddNode(gb, &inDesc, &nIn) != OGMR_STATUS_OK) goto cleanup;
    if (ogmrGraphBuilderAddNode(gb, &burnDesc, &nBurn) != OGMR_STATUS_OK) goto cleanup;

    /* bandwidth = 0.0 lowers to infinite (+INFINITY) capacity */
    OgmrChannelDesc edge = { nIn, nBurn, OGMR_EXIT_KIND_NONE, 1.0, 0.0 };
    if (ogmrGraphBuilderAddChannel(gb, &edge) != OGMR_STATUS_OK) goto cleanup;

    if (ogmrGraphBuilderBuild(gb, &graph) != OGMR_STATUS_OK) goto cleanup;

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
    ogmrGraphBuilderRelease(gb);
    ogmrLexiconRelease(lex);
    ogmrLexiconBuilderRelease(lb);
    ogmrContextRelease(ctx);
}
```

---

## 8. 形式化验证与 ABI TCB

C11 枚举宽度、64 位结构体布局、宏定义以及导出函数与回调类型签名均连同 Lean 4 定理追溯和受审 ABI/宿主 TCB 义务一并记录于验证附录。

- [Tier 3 C11 ABI TCB 清单 → verification.zh-CN.md#tcb-tier3](verification.zh-CN.md#tcb-tier3)
- [逐函数证明与 TCB 追溯表 → verification.zh-CN.md#backing-capi](verification.zh-CN.md#backing-capi)

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.1.0`）从 Lean 4 形式化源码自动生成。*
