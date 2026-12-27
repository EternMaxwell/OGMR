# OGMR 规范总览（v1.0）

> 开放图测度运行时（Open Graph Measure Runtime）——连续理论、运行时语义、抽象接口与 C11 ABI

OGMR 是一个领域无关的守恒标量测度流内核，用于描述守恒量在有向流图与外部宿主世界之间的演化。整套规范按单向依赖分为四个层级（`Theory → Runtime → Interface → C11 ABI`），另附形式化验证附录。

## 架构分层

```text
┌── Tier 0: theory.zh-CN.md ──────────────────────────── [连续理论 · 1.0 冻结]
│   测度代数、Skorokhod 反射、连续 LIF 与离散逼近误差界
└─────────────────────────┬────────────────────────────────────────────────────
                          │  连续 → 离散桥接
                          ▼
┌── Tier 1: runtime.zh-CN.md ─────────────────────────── [运行时语义 · 1.x 稳定]
│   表面流图、Core IR、边界信道与四阶段步进
└─────────────────────────┬────────────────────────────────────────────────────
                          │  语言无关抽象接口
                          ▼
┌── Tier 2: interface.zh-CN.md ───────────────────────── [抽象接口 · 1.x 稳定]
│   对象模型、模块化作者层、JSON 互换与回调权限
└─────────────────────────┬────────────────────────────────────────────────────
                          │  C11 ABI 投影
                          ▼
┌── Tier 3: c-api.zh-CN.md ───────────────────────────── [C11 ABI · 1.x ABI 稳定]
│   公开头文件（ogmr.h）与 64 位标准布局 ABI
└──────────────────────────────────────────────────────────────────────────────

验证附录：verification.zh-CN.md — Lean 4 定理索引、核验统计与 TCB 清单
```

## 规范文档

| 层级 | 文档 | 内容 | 稳定性 |
|---|---|---|---|
| Tier 0 | [theory.zh-CN.md](theory.zh-CN.md) | 连续测度流代数、Skorokhod 反射、连续 LIF 与离散逼近误差界。 | 1.0 冻结 |
| Tier 1 | [runtime.zh-CN.md](runtime.zh-CN.md) | 表面流图、Core IR、边界信道语义、四阶段步进与参考场景。 | 1.x 稳定 |
| Tier 2 | [interface.zh-CN.md](interface.zh-CN.md) | 语言无关接口、模块化作者层、JSON 互换与回调权限。 | 1.x 稳定（可扩展） |
| Tier 3 | [c-api.zh-CN.md](c-api.zh-CN.md) | C11 头文件（`ogmr.h`）与 64 位标准布局 ABI。 | 1.x ABI 稳定 |
| 验证附录 | [verification.zh-CN.md](verification.zh-CN.md) | Lean 4 定理索引、核验统计与 TCB 清单。 | 随证明同步更新 |

## 版本策略

四层规范共享同一兼容性基线（`MAJOR.MINOR`），形式化套件修订（`F`）与原生实现修订（`P`）各自独立递增：

| 发布轨道 | 版本格式 | 递增规则 | 跨层联动 |
|---|---|---|---|
| **协议与规范基线（`spec/*.md`、`spec/schemas/`）** | `MAJOR.MINOR`（如 `1.0`、`1.1`、`2.0`） | **`MAJOR`**：Tier 0–3 破坏性语义或 ABI 变更；**`MINOR`**：向后兼容的语义细化或 Tier 2–3 增量扩展（Tier 0 保持冻结）。 | 同步推进全部四层规范，并将 `F` 与 `P` 修订位清零。 |
| **形式化证明套件（`formal/` 与文档勘误）** | `MAJOR.MINOR.F`（当前 `1.0.0`） | 强化 Lean 4 定理、证明重构、工具链升级或文档勘误，不改变规范语义与 ABI。 | 与原生实现解耦，不修改 `native/src/` 与 `ogmr.h` 二进制布局。 |
| **原生运行时与 C11 表面（`native/` 与 `ogmr.h`）** | `MAJOR.MINOR.P`（`OGMR_VERSION_MAJOR`/`MINOR`/`PATCH`，12 位 `P`） | 缺陷修复、性能优化、编译器适配或不影响 ABI 的头文件注释与格式维护。 | 与 `formalRev` 及规范正文解耦，仅递增 `OGMR_VERSION_PATCH`。 |

> **v1.0.0 基线**：`Spec 1.0`（`formal 1.0.0`、`native 1.0.0`）冻结 Tier 0（[theory.zh-CN.md](theory.zh-CN.md)），并包含只读自省查询、`LoadJson` / `DumpJson` 互换、Draft 2020-12 Schema 与 69 组一致性测试向量。

## 核心范围与外部扩展

- **v1.0.0 核心**：连续理论、离散运行时、抽象接口、C11 ABI（`ogmr.h`）、只读自省查询与 JSON 互换（`LoadJson` / `DumpJson`，配套 `spec/schemas/` 与 `spec/vectors/`）。
- **核心之外**：引擎插件、语言绑定、可视化与外部编排工具。新增图降阶语法糖进入核心前须先证明 `extension_lowering_soundness`。

## 形式化验证

全部规范文档及 `native/include/ogmr/ogmr.h` 均由 Lean 4 形式化源码生成（`15` 条定义、`15` 组定理单元、`101` 条性质定理；共 `991` 条已验证用户定理；基础公理：`propext`, `Classical.choice`, `Quot.sound`）。Tier 0–1 不含显式 TCB 义务；Tier 2–3 记录 `13` 项宿主接口边界义务与 `20` 项 C11 ABI 边界义务。

详见 [verification.zh-CN.md](verification.zh-CN.md)。

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.0.0`）从 Lean 4 形式化源码自动生成。*
