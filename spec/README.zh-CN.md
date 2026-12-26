# OGMR 规范体系导读（v0.9）

> 开放图测度运行时（Open Graph Measure Runtime）——连续优先理论、离散运行时、抽象接口与 C11 ABI 四层规范总览

OGMR 将**纯连续数学核心**、**面向使用者的离散运行时与世界协作模型**、**语言无关抽象接口与扩展准入契约**以及**具体 C11 二进制 ABI** 清晰分离为四层单向依赖规范（`Theory → Runtime → Interface → Bindings`）。每层均以 Lean 4 `Definition + Properties` 形式化模块为单一真值源并由 `ogmr_spec_gen` 自动生成。

## 四层架构与演进边界

```text
┌── Tier 0: theory.zh-CN.md ──────────────────────────── [1.0 后冻结 · 0 TCB]
│   纯连续核心理论与离散逼近桥接（传输管 + 三出口边界算子）
└─────────────────────────┬───────────────────────────────────────────────────
                          │  连续 → 离散采样与收敛桥接
                          ▼
┌── Tier 1: runtime.zh-CN.md ─────────────────────────── [高度稳定 · 0 TCB]
│   离散运行时、信道角色（IN / OUT(concept) / OUT(NONE)）与世界协作指南
└─────────────────────────┬───────────────────────────────────────────────────
                          │  语言无关抽象接口与扩展降阶契约
                          ▼
┌── Tier 2: interface.zh-CN.md ───────────────────────── [核心稳 / 可扩展 · 显式 TCB]
│   最小核心接口、Pattern/Composition 与扩展准入定理
└─────────────────────────┬───────────────────────────────────────────────────
                          │  C11 头文件与 64 位二进制 ABI 机械投影
                          ▼
┌── Tier 3: c-api.zh-CN.md ───────────────────────────── [C11 绑定 ABI · 显式 TCB]
│   C11 表面 API（ogmr.h）与 _Static_assert 静态锁定布局
└─────────────────────────────────────────────────────────────────────────────
```

## 按读者角色选择阅读入口

| 稳定性层级 | 规范文档 | 目标读者 | 定位与演进边界 |
|---|---|---|---|
| Tier 0（1.0 后冻结） | [theory.zh-CN.md](theory.zh-CN.md) | 理论研究者、形式化验证者、内核架构师 | 纯连续数学核心与离散逼近桥接；零 TCB；数学形式化定型并发布 1.0 后冻结。 |
| Tier 1（高度稳定） | [runtime.zh-CN.md](runtime.zh-CN.md) | 世界设计者、适配器作者、运行时使用者 | 离散操作模型、信道角色与世界协作指南；零 TCB；全量示例无关通用定理证明。 |
| Tier 2（核心稳/可扩展） | [interface.zh-CN.md](interface.zh-CN.md) | 各语言绑定作者与上层扩展设计者 | 语言无关最小核心接口 + 经降阶证明的作者层/语法糖扩展，附显式宿主 TCB 清单。 |
| Tier 3（语言绑定 ABI） | [c-api.zh-CN.md](c-api.zh-CN.md) | C11 / FFI 集成开发者 | Tier 2 向 `ogmr.h` 与 64 位 ABI `_Static_assert` 的机械投影，附显式 ABI/宿主 TCB 清单。 |

## 版本号与演进策略

OGMR 采用单一共享的协议/ABI 兼容主锚点（`MAJOR.MINOR`），其下将形式化证明套件修订（`F`）与原生实现修订（`P`）解耦独立演进：

| 产物轨线 | 版本格式 | 递增规则 | 跨层联动 |
|---|---|---|---|
| **协议与规范基线（`spec/*.md`、`spec/schemas/`）** | `MAJOR.MINOR`（如 `0.9`、`1.0`、`1.1`、`2.0`） | **`MAJOR`**：Tier 0–3 任一层的破坏性语义或 ABI 变更；**`MINOR`**：Tier 0–1 兼容语义/性质变更并影响 Tier 2–3，或 Tier 2–3 新增向后兼容 API/扩展/语法糖（保持 Tier 0 冻结）。 | 四层规范同步推进，并将下方两类独立修订位清零（`F = 0`、`P = 0`）。 |
| **形式化证明套件（`formal/` 与规范文字勘误）** | `MAJOR.MINOR.F`（当前 `0.9.0`，记录于 `formal/lakefile.toml` 与规范页脚） | 强化或新增 Lean 4 定理、重构证明、升级 Lean 工具链、加固 `SpecGen` 门禁或修复文档/翻译勘误（**零规范语义变更、零 ABI 变更**）。 | 与原生实现解耦：**不触碰** `native/src/` 且不改变 `ogmr.h` ABI（仅共享 `AbiSpec` 文档注释更新时同步注释）。 |
| **原生实现与 C11 表面（`native/` 与 `ogmr.h`）** | `MAJOR.MINOR.P`（`OGMR_VERSION_MAJOR` / `MINOR` / `PATCH`，12 位 `P`） | 原生实现 bug 修复、性能优化、分配器/编译器兼容修复或头文件非 ABI 卫生修补（**零语义变更、零 ABI 变更**）。 | 与 `formalRev` 及 `spec/*.md` 解耦：经由 Tier 3 `AbiSpec.nativeVersionPatch` 生成至 `ogmr.h` 推进 `OGMR_VERSION_PATCH`，不修改 `formalRev`、Tier 0–2 证明或 `spec/*.md`。 |

> **1.0 定型里程碑**：当前 `0.9` 为 1.0 前的形式化规范与 C11 ABI 稳定基线（原生 C++23 运行时与 Gate 4 宿主一致性测试套件均已落地）；待真实世界可执行示例与发布冻结验收全部完备后统一升级至 `1.0`（规范 `1.0`、形式化套件 `1.0.0`、原生实现 `1.0.0`），届时 Tier 0 数学核心进入长期冻结态。

## 形式化验证摘要

| 验证维度 | 内核反射实测结果 |
|---|---|
| 规范单元与证明（`Def` / `Unit` / `Prop` / `Example`） | `14` 定义 + `16` 定理单元 + `102` 性质定理（外加 `7` 组非规范示例） |
| 分层规范条目分布（Theory / Runtime / Interface / 示例） | `31` / `82` / `19` / `7` |
| CompCert 式受审 TCB 边界（Tier 0–1 / Tier 2 / Tier 3） | Tier 0–1: `0`（严格零 TCB） / Tier 2: `13` 项宿主边界义务 / Tier 3: `19` 项 ABI 与宿主边界义务 |
| 具源码位置且排除投影及生成名称的定理（公开 / 全部） | `600` / `939` |
| 基础公理集合 | `propext`, `Classical.choice`, `Quot.sound` |
| C11 二进制 ABI 校验 | `_Static_assert` 校验宏值、7 个枚举的取值与宽度以及 64 位平台上 16 个结构体的布局。严格编译器诊断下的类型化函数指针检查校验 36 个导出函数签名（`CheckFn_`）和 8 个回调签名（`CheckCb_`）。 |

## 受审计可信计算基（CompCert 式 TCB 边界清单）

> **Tier 0 与 Tier 1 的显式 TCB 义务为零**。内核在所列前提下验证 `@[ogmr_prop]` 的形式命题，审计检查定理引用、来源层级及公理依赖。审计无法保证文字和表格涵盖全部运行时行为。仅语言无关宿主接口层（Tier 2）与具体绑定 ABI 层（Tier 3）引入下文明确列出的受审宿主/ABI 边界义务。

| 涉及对象 / API | 宿主 / ABI 边界义务 | 验证门禁 |
|---|---|---|
| `Context`, `ABI.concurrency` | 宿主内存分配器与不可变句柄的无锁跨线程共享 | 门禁 4（宿主一致性测试套件） |
| `Lexicon`, `Pattern` | 原子引用计数与不可变资产的跨线程无锁共享读取 | 门禁 4（宿主一致性测试套件） |
| `Graph` | 依赖对象内部保活与任意释放顺序的内存安全 | 门禁 4（宿主一致性测试套件） |
| `Run`, `REENTRANT_CALL`, `ogmrRunStep` 等共 6 项 | 宿主运行时回调派发在每次适配器回调入口与出口精确压栈/出栈所属 Run 的活跃回调栈 | 门禁 4（宿主一致性测试套件） |
| `Channel` | 裸信道句柄在所属 `Run.Release` 前的内存池有效性及 $O(1)$ 直接所属 Run 查找 | 门禁 4（宿主一致性测试套件） |
| `OpenScope / StepScope / LocusSink` | 回调栈帧内作用域令牌宿主指针/引用的瞬时生命周期约束 | 门禁 4（宿主一致性测试套件） |
| `INVALID_ARGUMENT` | 空指针与 IEEE-754 `NaN`/`±INFINITY` 非法标量输入拒绝 | 门禁 4（宿主一致性测试套件） |
| `OUT_OF_MEMORY` | 宿主分配器 `malloc`/`realloc` 失败时无损坏地返回 `OUT_OF_MEMORY` | 门禁 4（宿主一致性测试套件） |
| `StepScope.AddMatch`, `ogmrStepContextAddMatch` | 非有限 IEEE-754 `gain` 以 `INVALID_ARGUMENT` 严格拒绝 | 门禁 4（宿主一致性测试套件） |
| `BANDWIDTH_CLAMPED`, `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | IEEE-754 `NaN` 带宽返回值消毒钳制为 `0` | 门禁 4（宿主一致性测试套件） |
| `SUPPLIED_CLAMPED`, `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` 供给返回值消毒钳制为 `0` | 门禁 4（宿主一致性测试套件） |
| `CONSUMED_CLAMPED`, `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` 消耗返回值消毒钳制为 `0` | 门禁 4（宿主一致性测试套件） |
| `BindingProjection.graphOrthogonality` | 具体宿主绑定回调载荷不包含模式实例 ID、节点 ID 与内部图拓扑 | 门禁 4（宿主一致性测试套件） |
| `ABI.header.versionMacros`, `ABI.header.linkageAndCallConv`, `ABI.header.scalarSentinels` 等共 39 项 | C11 宏、枚举和布局静态断言以及导出函数和回调的类型化签名检查 | 门禁 3A（C11 ABI 检查） |
| `ABI.outputClearing` | 全部输出句柄/ID 指针在函数入口先清零为 `NULL` / `0` | 门禁 4（宿主一致性测试套件） |
| `ABI.nullSafeRelease`, `ogmrContextRelease`, `ogmrLexiconBuilderRelease` 等共 9 项 | `NULL` 安全释放空操作与无序释放下的内部引用计数保活 | 门禁 4（宿主一致性测试套件） |
| `ABI.locusAlignment` | 非空 `OgmrBytesView` 位置视图满足至少 `max(16, alignof(max_align_t))` 字节（64 位平台 16 字节）对齐 | 门禁 4（宿主一致性测试套件） |
| `ABI.countBeforePtr` | 计数在前数组视图（`count == 0 \|\| ptr != NULL`）校验 | 门禁 4（宿主一致性测试套件） |
| `ABI.compileTimeExactness` | 构建期精确有理数校验、规范 APSP、拓扑带宽求解与单次偶舍入 binary64 物化 | 门禁 4（宿主一致性测试套件） |
| `ABI.runtimeBinary64Boundary` | 运行期 binary64 ABI 边界：有界终止、无条件严格不造量、因果前缀与公开容量安全的 `dTau`/`budget` 投影、回调后零分配提交、至多 20 次回调溢出饱和及 `< 1 ULP` 回调支付量化 | 门禁 4（宿主一致性测试套件） |
| `ABI.runtimePrecisionAndDecay` | 定宽零堆运行期算术、保守余量守恒、原生解析指数 LIF 衰减与有理 Padé `[0/3]` 参考模型差异及域外保守不造量 | 门禁 4（宿主一致性测试套件） |
| `OgmrAllocator.allThreeRequired`, `OgmrAllocator.powerOfTwoAlign`, `OgmrAllocator.nonZeroAndFailure` 等共 5 项 | 自定义 `OgmrAllocator` 三回调完整性、2 的幂对齐、非零尺寸与 `userdata` 生命周期约束 | 门禁 4（宿主一致性测试套件） |
| `ogmrContextCreate`, `ogmrLexiconBuilderCreate`, `ogmrLexiconBuilderImport` 等共 23 项 | 宿主空指针校验、IEEE-754 `NaN`/`Inf` 过滤与内存不足（OOM）安全返回 | 门禁 4（宿主一致性测试套件） |
| `ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConcept` | UTF-8 `OgmrStringView` 长度解析（`OGMR_STRLEN`）与非空校验 | 门禁 4（宿主一致性测试套件） |
| `ogmrOpenContextSetLocus`, `ogmrOpenContextClose`, `ogmrStepContextSetLocus` 等共 6 项 | 回调栈帧内作用域上下文 C 指针的瞬时生命周期约束 | 门禁 4（宿主一致性测试套件） |
| `ogmrChannelGetRun`, `ogmrChannelWake` | 裸 `OgmrChannel` 句柄在所属 `ogmrRunRelease` 前的内存池有效性及 $O(1)$ 所属 Run 指针查找 | 门禁 4（宿主一致性测试套件） |

## 非核心搁置模块说明

- **JSON 数据交换（Schema / 测试向量 / `ogmr_json.h`）** 与 **词典/图只读自省查询接口** 均不属于形式化核心，待核心体系定型后将以同等优先级独立纳入 Lean 验证与自动生成流水线。
- 现存草稿级 Draft 2020-12 Schema 与 63 组向量位于 `spec/schemas/` 与 `spec/vectors/`，当前仅作结构级 Schema 校验（旧版 TypeScript 向量运行器留待 JSON 阶段统一对齐）。

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v0.9.0`）直接反射已编译的 Lean 4 四层内核环境自动生成。*
