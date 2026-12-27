# OGMR 形式化验证附录（v1.0）

> 验证附录 — Lean 4 定理索引、核验统计、定理签名与 TCB 清单

本附录汇总 [theory.zh-CN.md](theory.zh-CN.md)、[runtime.zh-CN.md](runtime.zh-CN.md)、[interface.zh-CN.md](interface.zh-CN.md) 与 [c-api.zh-CN.md](c-api.zh-CN.md) 对应的机器验证记录。

> **验证范围与 Tier 0–1 零 TCB**：Tier 0 与 Tier 1 不含显式 TCB 义务。Lean 4 内核在各自前提下验证每条形式化命题，`ogmr_spec_gen` 检查分层无环依赖、公理纯净度与文档同步。仅抽象宿主接口（Tier 2）与具体 C11 ABI（Tier 3）引入下表列出的受审边界义务。

## 目录

- [1. 验证摘要](#1-验证摘要)
- [2. 受审计可信计算基（TCB 清单）](#2-受审计可信计算基tcb-清单)
- [3. 证明索引（Lean 4 定义与定理签名）](#3-证明索引lean-4-定义与定理签名)
- [4. 表格与 C11 API 证明追溯矩阵](#4-表格与-c11-api-证明追溯矩阵)

---

## 1. 验证摘要

| 核验项 | 内核反射结果 |
|---|---|
| 规范单元与证明（`Def` / `Unit` / `Prop` / `Example`） | `15` 定义 + `15` 定理单元 + `101` 性质定理（外加 `7` 组非规范示例） |
| 分层条目数（Theory / Runtime / Interface / 示例） | `31` / `79` / `21` / `7` |
| 受审 TCB 义务（Tier 0–1 / Tier 2 / Tier 3） | Tier 0–1：`0` / Tier 2：`13` 项宿主边界义务 / Tier 3：`20` 项 ABI 与宿主边界义务 |
| 已验证用户定理（公开 / 全部） | `601` / `991` |
| 基础公理 | `propext`, `Classical.choice`, `Quot.sound` |
| C11 二进制 ABI 校验 | C11 `_Static_assert` 校验版本宏、8 个枚举的取值与宽度以及 29 个结构体的 64 位布局（`sizeof`、`alignof`、逐字段 `offsetof`）；类型化函数指针检查校验全部 84 个导出函数与 13 个回调签名。 |

---

## 2. 受审计可信计算基（TCB 清单）

<a id="tcb-tier2"></a>
### 2.1 Tier 2 — 语言无关宿主接口边界义务

| 对象 / API | 宿主 / ABI 边界义务 | 验证方式 |
|---|---|---|
| `Context` | 宿主内存分配器与不可变句柄的无锁跨线程共享 | 宿主一致性测试套件 |
| `Lexicon`, `Pattern`, `Adapter` | 原子引用计数与不可变资产的跨线程无锁共享读取 | 宿主一致性测试套件 |
| `Graph` | 依赖对象内部保活与任意释放顺序的内存安全 | 宿主一致性测试套件 |
| `Execution`, `REENTRANT_CALL` | 宿主运行时回调派发在每次适配器回调入口与出口压栈/出栈所属执行实例的活跃回调栈 | 宿主一致性测试套件 |
| `OpenScope / InScope / OutScope / LocusSink` | 回调栈帧内作用域令牌宿主引用的瞬时生命周期约束 | 宿主一致性测试套件 |
| `Lexicon / Pattern / Graph / Adapter Builders`, `BindingProjection.jsonInterchange` | 类型化 AST 降阶前的宿主 JSON 词法语法解析与 Schema 校验 | 宿主一致性测试套件 |
| `INVALID_ARGUMENT` | 缺失必填输入引用与 IEEE-754 `NaN`/`±INFINITY` 非法标量输入拒绝 | 宿主一致性测试套件 |
| `OUT_OF_MEMORY` | 宿主分配器分配失败时无损坏地返回 `OUT_OF_MEMORY` | 宿主一致性测试套件 |
| `OutScope.AddMatch` | 非有限 IEEE-754 `gain` 返回 `INVALID_ARGUMENT` | 宿主一致性测试套件 |
| `BANDWIDTH_CLAMPED` | IEEE-754 `NaN`/`-INFINITY` 开启带宽钳制为 `0` | 宿主一致性测试套件 |
| `SUPPLIED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` 供给量钳制为 `0` | 宿主一致性测试套件 |
| `CONSUMED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` 消耗量钳制为 `0` | 宿主一致性测试套件 |
| `BindingProjection.graphOrthogonality` | 具体宿主绑定回调载荷不包含模式实例 ID、节点 ID 与内部图拓扑 | 宿主一致性测试套件 |

<a id="tcb-tier3"></a>
### 2.2 Tier 3 — C11 二进制 ABI 与运行时边界义务

| 对象 / API | 宿主 / ABI 边界义务 | 验证方式 |
|---|---|---|
| `ABI.header.versionMacros`, `ABI.header.linkageAndCallConv`, `ABI.header.scalarSentinels` 等共 87 项 | C11 宏、枚举和布局静态断言以及导出函数和回调的类型化签名检查 | C11 ABI 静态校验 |
| `ABI.outputClearing` | 全部输出句柄、值 ID 与输出结构体指针在函数入口先清零或全零初始化 | 宿主一致性测试套件 |
| `ABI.nullSafeRelease`, `ogmrContextAddRef`, `ogmrContextRelease` 等共 16 项 | `NULL` 安全 `AddRef`/`Release` 空操作与无序释放下的原子引用计数保活 | 宿主一致性测试套件 |
| `ABI.locusAlignment` | 非空 `OgmrBytesView` 位置视图满足至少 `max(16, alignof(max_align_t))` 字节（64 位平台 16 字节）对齐 | 宿主一致性测试套件 |
| `ABI.countBeforePtr` | 计数在前数组视图（`count == 0 \|\| ptr != NULL`）校验 | 宿主一致性测试套件 |
| `ABI.concurrency` | 宿主内存分配器与不可变句柄的无锁跨线程共享 | 宿主一致性测试套件 |
| `ABI.borrowedViews`, `ogmrLexiconFindMeasure`, `ogmrLexiconFindConcept` 等共 19 项 | 只读查询越界检查以及绑定至所属不可变句柄生命周期的借用视图安全 | 宿主一致性测试套件 |
| `ABI.borrowedViews`, `ogmrLexiconBuilderLoadJson`, `ogmrLexiconDumpJson` 等共 6 项 | 宿主 JSON 词法语法解析、Schema 校验及经 `OgmrContext` 分配器分配并通过 `OgmrStringSinkFn` 交付的序列化 | 宿主一致性测试套件 |
| `ABI.compileTimeExactness` | 构建期精确有理数校验、规范 APSP、拓扑带宽求解与单次偶舍入 binary64 物化 | 宿主一致性测试套件 |
| `ABI.runtimeBinary64Boundary` | 运行期 binary64 ABI 边界：有界终止、不造量、向下安全的 `budget`/`dTau` 投影、回调后零分配提交、至多 20 次回调溢出饱和及 `< 1 ULP` 回调量化 | 宿主一致性测试套件 |
| `ABI.runtimePrecisionAndDecay` | 定宽无堆运行期算术、回调前预留可失败暂存与回调后零分配提交、保守余量守恒、原生解析指数 LIF 衰减与有理 Padé `[0/3]` 参考模型差异及域外保守不造量 | 宿主一致性测试套件 |
| `OgmrAllocator.allThreeRequired`, `OgmrAllocator.powerOfTwoAlign`, `OgmrAllocator.nonZeroAndFailure` 等共 5 项 | 自定义 `OgmrAllocator` 三回调完整性、2 的幂对齐、非零尺寸与 `userdata` 生命周期约束 | 宿主一致性测试套件 |
| `ogmrOutChannelContextAddMatch` | 非有限 IEEE-754 `gain` 返回 `INVALID_ARGUMENT` | 宿主一致性测试套件 |
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | IEEE-754 `NaN`/`-INFINITY` 开启带宽钳制为 `0` | 宿主一致性测试套件 |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` 供给量钳制为 `0` | 宿主一致性测试套件 |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | IEEE-754 `NaN`/`±INFINITY` 消耗量钳制为 `0` | 宿主一致性测试套件 |
| `ogmrContextCreate`, `ogmrLexiconBuilderCreate`, `ogmrLexiconBuilderImport` 等共 56 项 | 宿主空指针校验、IEEE-754 `NaN`/`Inf` 过滤与内存不足（OOM）安全返回 | 宿主一致性测试套件 |
| `ogmrLexiconBuilderAddMeasure`, `ogmrLexiconBuilderAddConcept`, `ogmrLexiconBuilderLoadJson` 等共 7 项 | UTF-8 `OgmrStringView` 长度解析（`OGMR_STRLEN`）与非空校验 | 宿主一致性测试套件 |
| `ogmrChannelOpenContextSetBandwidth`, `ogmrChannelOpenContextSetOutLocus`, `ogmrChannelOpenContextClose` 等共 11 项 | 回调栈帧内作用域上下文 C 指针的瞬时生命周期约束 | 宿主一致性测试套件 |
| `ogmrExecutionStep`, `ogmrExecutionCancel`, `ogmrExecutionRelease` | 宿主运行时回调派发在每次适配器回调入口与出口压栈/出栈所属执行实例的活跃回调栈 | 宿主一致性测试套件 |

---

## 3. 证明索引（Lean 4 定义与定理签名）

下方每条 `#proof-<unitKey>` 锚点与 [theory.zh-CN.md](theory.zh-CN.md)、[runtime.zh-CN.md](runtime.zh-CN.md) 与 [interface.zh-CN.md](interface.zh-CN.md) 中的证明链接一一对应。

### 3.1 Tier 0 — 连续核心理论（`theory.zh-CN.md`）

<a id="proof-lexicon_vocab"></a>
#### 测度、概念、参数区间与有向转换边

**主 Lean 4 声明**：`OGMR.Lexicon` (结构)

| 性质 | Lean 4 定理 |
|---|---|
| 词典校验完备性 | `OGMR.validateLexicon_sound` |
| 参数钳制闭区间约束 | `OGMR.ParamRange.clamp_contains` |
| 区间内参数不变 | `OGMR.ParamRange.clamp_eq_of_contains` |
| 参数钳制幂等 | `OGMR.ParamRange.clamp_idempotent` |
| 转换边参数域判定 | `OGMR.validConvEdgeParams_iff` |

<details>
<summary>Lean 4 签名（结构 <code>OGMR.Lexicon</code> + 5 条性质定理）</summary>

```lean
structure OGMR.Lexicon (nM : Nat) (nC : Nat) where
  measureNames : Fin nM → String
  converts : List (OGMR.ConvEdge nM Rat)
  concepts : Fin nC → OGMR.ConceptDef nM
```

```lean
theorem OGMR.validateLexicon_sound :
  ∀ {nM nC : Nat} (lex : OGMR.Lexicon nM nC),
    OGMR.validateLexicon lex = true →
      (∀ (m : Fin nM), lex.measureNames m ≠ "") ∧
        Function.Injective lex.measureNames ∧
          (∀ (c : Fin nC), (lex.concepts c).name ≠ "") ∧
            (Function.Injective fun c => (lex.concepts c).name) ∧
              (∀ (c : Fin nC), (lex.concepts c).valid = true) ∧
                (∀ (c : Fin nC), (lex.concepts c).allowedMeasures.Nodup) ∧
                  (∀ (c : Fin nC) (r : OGMR.ParamRange),
                      r ∈ (lex.concepts c).params → r.valid = true) ∧
                    (∀ (c : Fin nC),
                        (List.filterMap
                            (fun p => if p.name.isEmpty = true then none else some p.name)
                            (lex.concepts c).params).Nodup) ∧
                      (∀ (e : OGMR.ConvEdge nM Rat),
                          e ∈ lex.converts → OGMR.ValidEdge e) ∧
                        OGMR.IsValidValuation lex.converts (OGMR.bf lex.converts nM)
```

```lean
theorem OGMR.ParamRange.clamp_contains :
  ∀ (r : OGMR.ParamRange) (v : Rat), r.valid = true → r.contains (r.clamp v)
```

```lean
theorem OGMR.ParamRange.clamp_eq_of_contains :
  ∀ (r : OGMR.ParamRange) (v : Rat), r.contains v → r.clamp v = v
```

```lean
theorem OGMR.ParamRange.clamp_idempotent :
  ∀ (r : OGMR.ParamRange) (v : Rat), r.valid = true → r.clamp (r.clamp v) = r.clamp v
```

```lean
theorem OGMR.validConvEdgeParams_iff :
  ∀ {nM : Nat} (e : OGMR.ConvEdge nM Rat),
    OGMR.validConvEdgeParams e.rate e.loss = true ↔ OGMR.ValidEdge e
```

</details>

<a id="proof-lexicon_no_arb"></a>
#### 全局无套利与李雅普诺夫转换律

**主 Lean 4 声明**：`OGMR.theorem2_no_arbitrage_iff` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| Bellman-Ford 无套利判定 | `OGMR.validateConversions_iff` |
| 多跳转换李雅普诺夫单调性 | `OGMR.theorem2_multihop_lyapunov_monotone` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.theorem2_no_arbitrage_iff</code> + 2 条性质定理）</summary>

```lean
theorem OGMR.theorem2_no_arbitrage_iff :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {n : Nat}
    (edges : List (OGMR.ConvEdge n α)),
    (∀ (e : OGMR.ConvEdge n α), e ∈ edges → OGMR.ValidEdge e) →
      ((∃ val, OGMR.IsValidValuation edges val) ↔
        ∀ {s : Fin n} (c : OGMR.Walk edges s s),
          OGMR.LinearOrderedField.le (OGMR.walkGain c) OGMR.LinearOrderedField.one)
```

```lean
theorem OGMR.validateConversions_iff :
  ∀ {nM : Nat} (edges : List (OGMR.ConvEdge nM Rat)),
    OGMR.validateConversions edges = true ↔
      (∀ (e : OGMR.ConvEdge nM Rat), e ∈ edges → OGMR.ValidEdge e) ∧
        ∃ val, OGMR.IsValidValuation edges val
```

```lean
theorem OGMR.theorem2_multihop_lyapunov_monotone :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {n : Nat}
    {edges : List (OGMR.ConvEdge n α)} {val : Fin n → α},
    OGMR.IsValidValuation edges val →
      ∀ {s t : Fin n} (p : OGMR.Walk edges s t) (mu : α),
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero mu →
          (∀ (e : OGMR.ConvEdge n α), e ∈ edges → OGMR.ValidEdge e) →
            OGMR.LinearOrderedField.le
              (OGMR.LinearOrderedField.add (OGMR.hopWasteVal val p mu)
                (OGMR.LinearOrderedField.mul (val t) (OGMR.hopFinalMu p mu)))
              (OGMR.LinearOrderedField.mul (val s) mu)
```

</details>

<a id="proof-lexicon_apsp"></a>
#### 规范字典序最优转换路由

**主 Lean 4 声明**：`OGMR.compileApsp_canonical_optimal_and_invariant` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| 自转换零跳恒等 | `OGMR.compileApsp_self_identity` |
| 已编译路由转换率为正 | `OGMR.CompiledLexicon.route_rateProd_pos` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.compileApsp_canonical_optimal_and_invariant</code> + 2 条性质定理）</summary>

```lean
theorem OGMR.compileApsp_canonical_optimal_and_invariant :
  ∀ {nM : Nat} (edges : List (OGMR.ConvEdge nM Rat)),
    OGMR.validateConversions edges = true →
      (∀ (u v : Fin nM),
          ((OGMR.compileApsp edges u v).isSome = true ↔ Nonempty (OGMR.Walk edges u v)) ∧
            ∀ (w : OGMR.Walk edges u v),
              ∃ rt,
                OGMR.compileApsp edges u v = some rt ∧
                  OGMR.routeBetter (OGMR.routeOfWalk w) rt = false) ∧
        (∀ {u v : Fin nM} (w1 w2 : OGMR.Walk edges u v),
            (∀ (w : OGMR.Walk edges u v),
                OGMR.routeBetter (OGMR.routeOfWalk w) (OGMR.routeOfWalk w1) = false) →
              (∀ (w : OGMR.Walk edges u v),
                  OGMR.routeBetter (OGMR.routeOfWalk w) (OGMR.routeOfWalk w2) = false) →
                OGMR.routeOfWalk w1 = OGMR.routeOfWalk w2) ∧
          (∀ (u : Fin nM),
              OGMR.compileApsp edges u u =
                some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] }) ∧
            ∀ (edges2 : List (OGMR.ConvEdge nM Rat)),
              edges.Perm edges2 →
                OGMR.validateConversions edges2 = true ∧
                  OGMR.compileApsp edges = OGMR.compileApsp edges2
```

```lean
theorem OGMR.compileApsp_self_identity :
  ∀ {nM : Nat} (edges : List (OGMR.ConvEdge nM Rat)),
    OGMR.validateConversions edges = true →
      ∀ (u : Fin nM),
        OGMR.compileApsp edges u u =
          some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] }
```

```lean
theorem OGMR.CompiledLexicon.route_rateProd_pos :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC) (u v : Fin nM)
    (rt : OGMR.ConvRoute nM), clex.routes u v = some rt → 0 < rt.rateProd
```

</details>

<a id="proof-conduit_skorokhod"></a>
#### 连续时间 Skorokhod 反射传输管

**主 Lean 4 声明**：`OGMR.Theory.IsSkorokhodSolution` (结构)

| 性质 | Lean 4 定理 |
|---|---|
| 唯一性与容量单调性 | `OGMR.Theory.continuous_skorokhod_unique_and_monotone` |
| 常定流入闭式解 | `OGMR.Theory.continuous_skorokhod_const_inflow_closed_form` |

<details>
<summary>Lean 4 签名（结构 <code>OGMR.Theory.IsSkorokhodSolution</code> + 2 条性质定理）</summary>

```lean
structure OGMR.Theory.IsSkorokhodSolution {α : Type} [F : OGMR.LinearOrderedField α] (Q0 : α) (Ain : OGMR.Theory.CumulativeFlux α) (B : OGMR.Bandwidth α) (Q : α → α) (Φ : OGMR.Theory.CumulativeFlux α) where
  conservation : ∀ {t : α},
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
        OGMR.LinearOrderedField.add (Q t) (Φ.val t) =
          OGMR.LinearOrderedField.add Q0 (Ain.val t)
  bufNonneg : ∀ {t : α},
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero (Q t)
  rateBound : OGMR.Theory.RateBounded Φ B
  maximal : ∀ (Ψ : OGMR.Theory.CumulativeFlux α),
      OGMR.Theory.RateBounded Ψ B →
        (∀ {t : α},
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
              OGMR.LinearOrderedField.le (Ψ.val t)
                (OGMR.LinearOrderedField.add Q0 (Ain.val t))) →
          ∀ {t : α},
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
              OGMR.LinearOrderedField.le (Ψ.val t) (Φ.val t)
```

```lean
theorem OGMR.Theory.continuous_skorokhod_unique_and_monotone :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 : α)
    (Ain : OGMR.Theory.CumulativeFlux α),
    (∀ (B : OGMR.Bandwidth α) (Q1 Q2 : α → α) (Φ1 Φ2 : OGMR.Theory.CumulativeFlux α),
        OGMR.Theory.IsSkorokhodSolution Q0 Ain B Q1 Φ1 →
          OGMR.Theory.IsSkorokhodSolution Q0 Ain B Q2 Φ2 →
            ∀ {t : α},
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
                Φ1.val t = Φ2.val t ∧ Q1 t = Q2 t) ∧
      ∀ (B1 B2 : OGMR.Bandwidth α) (Q1 Q2 : α → α) (Φ1 Φ2 : OGMR.Theory.CumulativeFlux α),
        B1.le B2 →
          OGMR.Theory.IsSkorokhodSolution Q0 Ain B1 Q1 Φ1 →
            OGMR.Theory.IsSkorokhodSolution Q0 Ain B2 Q2 Φ2 →
              ∀ {t : α},
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
                  OGMR.LinearOrderedField.le (Φ1.val t) (Φ2.val t) ∧
                    OGMR.LinearOrderedField.le (Q2 t) (Q1 t)
```

```lean
theorem OGMR.Theory.continuous_skorokhod_const_inflow_closed_form :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 I b : α)
    (hQ0 : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0)
    (hI : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I)
    (hb : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b),
    have Ain := OGMR.Theory.constInflowFlux I hI;
    have Φ := OGMR.Theory.constSkorokhodOut Q0 I b hQ0 hI hb;
    have Q := fun t =>
      OGMR.LinearOrderedField.sub
        (OGMR.LinearOrderedField.add Q0 (OGMR.LinearOrderedField.mul I t)) (Φ.val t);
    OGMR.Theory.IsSkorokhodSolution Q0 Ain (OGMR.Bandwidth.finite b) Q Φ
```

</details>

<a id="proof-lif_semigroup"></a>
#### 连续指数衰减半群与 LIF 动力学

**主 Lean 4 声明**：`OGMR.ExpSemigroup` (类型类)

| 性质 | Lean 4 定理 |
|---|---|
| 连续 LIF 守恒、半群与稳态上界 | `OGMR.Theory.continuous_lif_properties` |
| 首次跨阈唯一性、下界与切分守恒 | `OGMR.Theory.continuous_lif_threshold_split` |

<details>
<summary>Lean 4 签名（类型类 <code>OGMR.ExpSemigroup</code> + 2 条性质定理）</summary>

```lean
class OGMR.ExpSemigroup (α : Type) [F : OGMR.LinearOrderedField α] where
  decay : α → α
  decay_zero : OGMR.ExpSemigroup.decay OGMR.LinearOrderedField.zero =
      OGMR.LinearOrderedField.one
  decay_add : ∀ (x y : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero y →
          OGMR.ExpSemigroup.decay (OGMR.LinearOrderedField.add x y) =
            OGMR.LinearOrderedField.mul (OGMR.ExpSemigroup.decay x)
              (OGMR.ExpSemigroup.decay y)
  decay_pos : ∀ (x : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.flt OGMR.LinearOrderedField.zero (OGMR.ExpSemigroup.decay x)
  decay_mul_taylor3_le_one : ∀ (x : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.LinearOrderedField.le
          (OGMR.LinearOrderedField.mul (OGMR.ExpSemigroup.decay x)
            (OGMR.expTaylor3 x))
          OGMR.LinearOrderedField.one
  one_sub_decay_mul_taylor3 : ∀ (x : α),
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
        OGMR.LinearOrderedField.le
          (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one
            (OGMR.LinearOrderedField.mul (OGMR.ExpSemigroup.decay x)
              (OGMR.expTaylor3 x)))
          (OGMR.fdiv
            (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.mul x x)
              (OGMR.LinearOrderedField.mul x x))
            (OGMR.natCast 24))
```

```lean
theorem OGMR.Theory.continuous_lif_properties :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α]
    (gamma I A0 t1 t2 : α),
    OGMR.flt OGMR.LinearOrderedField.zero gamma →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t1 →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t2 →
          OGMR.LinearOrderedField.add (OGMR.Theory.contLifState gamma I A0 t1)
                (OGMR.Theory.contLifLeak gamma I A0 t1) =
              OGMR.LinearOrderedField.add A0 (OGMR.LinearOrderedField.mul I t1) ∧
            OGMR.Theory.contLifState gamma I (OGMR.Theory.contLifState gamma I A0 t1) t2 =
                OGMR.Theory.contLifState gamma I A0 (OGMR.LinearOrderedField.add t1 t2) ∧
              OGMR.LinearOrderedField.add (OGMR.Theory.contLifLeak gamma I A0 t1)
                    (OGMR.Theory.contLifLeak gamma I
                      (OGMR.Theory.contLifState gamma I A0 t1) t2) =
                  OGMR.Theory.contLifLeak gamma I A0 (OGMR.LinearOrderedField.add t1 t2) ∧
                (OGMR.LinearOrderedField.le A0 (OGMR.fdiv I gamma) →
                  OGMR.LinearOrderedField.le (OGMR.Theory.contLifState gamma I A0 t1)
                    (OGMR.fdiv I gamma))
```

```lean
theorem OGMR.Theory.continuous_lif_threshold_split :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α]
    (gamma I A0 Theta tau0 delta : α),
    OGMR.Theory.contLifState gamma I A0 tau0 = Theta →
      have leak1 := OGMR.Theory.contLifLeak gamma I A0 tau0;
      have Aend := OGMR.Theory.contLifState gamma I OGMR.LinearOrderedField.zero delta;
      have leak2 := OGMR.Theory.contLifLeak gamma I OGMR.LinearOrderedField.zero delta;
      OGMR.LinearOrderedField.add
            (OGMR.LinearOrderedField.add (OGMR.LinearOrderedField.add leak1 Theta) leak2)
            Aend =
          OGMR.LinearOrderedField.add A0
            (OGMR.LinearOrderedField.mul I (OGMR.LinearOrderedField.add tau0 delta)) ∧
        (OGMR.flt OGMR.LinearOrderedField.zero gamma →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero A0 →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero tau0 →
                  OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero leak1 ∧
                    (OGMR.flt OGMR.LinearOrderedField.zero I →
                      OGMR.LinearOrderedField.le
                        (OGMR.fdiv (OGMR.LinearOrderedField.sub Theta A0) I) tau0)) ∧
          (OGMR.flt OGMR.LinearOrderedField.zero gamma →
            OGMR.flt A0 (OGMR.fdiv I gamma) →
              ∀ (tau1 tau2 : α),
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero tau1 →
                  OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero tau2 →
                    OGMR.Theory.contLifState gamma I A0 tau1 = Theta →
                      OGMR.Theory.contLifState gamma I A0 tau2 = Theta → tau1 = tau2)
```

</details>

<a id="proof-boundary_op"></a>
#### 控制体三出口边界算子与密封缓冲律

**主 Lean 4 声明**：`OGMR.controlVolumeStep` (定义)

| 性质 | Lean 4 定理 |
|---|---|
| 控制体精确守恒 | `OGMR.controlVolume_conservation` |
| 零排放持仓密封 | `OGMR.controlVolume_hold_sealing` |
| 零排放关闭解封 | `OGMR.controlVolume_close_unsealing` |
| 越界输入钳制与守恒保护 | `OGMR.controlVolume_adversarial_safety` |
| 单位缩放正一次齐次性 | `OGMR.controlVolume_scale_homogeneous` |
| 容量连续极限与 Lipschitz 稳定性 | `OGMR.theorem1_capacity_continuity_and_lipschitz` |

<details>
<summary>Lean 4 签名（定义 <code>OGMR.controlVolumeStep</code> + 6 条性质定理）</summary>

```lean
def OGMR.controlVolumeStep :
  {α : Type} →
    [F : OGMR.LinearOrderedField α] →
      α → α → α → α → List α → Bool → OGMR.ChannelStepOut α
```

```lean
theorem OGMR.controlVolume_conservation :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q w_flow dq consumed : α) (gains : List α)
    (closing : Bool),
    have out := OGMR.controlVolumeStep Q w_flow dq consumed gains closing;
    OGMR.LinearOrderedField.add
        (OGMR.LinearOrderedField.add
          (OGMR.LinearOrderedField.add (OGMR.LinearOrderedField.add out.mu_flow consumed)
            (OGMR.sumList out.mu_matches))
          out.mu_rest)
        out.q_next =
      Q
```

```lean
theorem OGMR.controlVolume_hold_sealing :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q w_flow : α) (gains : List α),
    have out :=
      OGMR.controlVolumeStep Q w_flow OGMR.LinearOrderedField.zero
        OGMR.LinearOrderedField.zero gains false;
    out.dq = OGMR.LinearOrderedField.zero ∧
      out.mu_flow = OGMR.LinearOrderedField.zero ∧
        out.budget = OGMR.LinearOrderedField.zero ∧
          out.r_slice = OGMR.LinearOrderedField.zero ∧
            out.q_after = Q ∧
              out.q_next = Q ∧
                OGMR.sumList out.mu_matches = OGMR.LinearOrderedField.zero ∧
                  out.mu_rest = OGMR.LinearOrderedField.zero
```

```lean
theorem OGMR.controlVolume_close_unsealing :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q w_flow : α) (gains : List α),
    have out :=
      OGMR.controlVolumeStep Q w_flow OGMR.LinearOrderedField.zero
        OGMR.LinearOrderedField.zero gains true;
    out.dq = OGMR.LinearOrderedField.zero ∧
      out.mu_flow = OGMR.LinearOrderedField.zero ∧
        out.budget = OGMR.LinearOrderedField.zero ∧
          out.r_slice = OGMR.LinearOrderedField.zero ∧
            out.q_after = Q ∧
              out.q_next = OGMR.LinearOrderedField.zero ∧
                OGMR.LinearOrderedField.add (OGMR.sumList out.mu_matches) out.mu_rest = Q
```

```lean
theorem OGMR.controlVolume_adversarial_safety :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q rawWFlow rawDq rawConsumed : α)
    (rawGains : List α) (closing : Bool),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q →
      have res :=
        OGMR.sanitizedControlVolumeStep Q rawWFlow rawDq rawConsumed rawGains closing;
      have out := res.fst;
      have dq' := res.snd.fst;
      have c' := res.snd.snd;
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dq' ∧
        OGMR.LinearOrderedField.le dq' Q ∧
          out.dq = dq' ∧
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_flow ∧
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero c' ∧
                OGMR.LinearOrderedField.le c' out.budget ∧
                  (∀ (m : α),
                      m ∈ out.mu_matches →
                        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero m) ∧
                    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_rest ∧
                      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.q_next ∧
                        OGMR.LinearOrderedField.add
                              (OGMR.LinearOrderedField.add
                                (OGMR.LinearOrderedField.add
                                  (OGMR.LinearOrderedField.add out.mu_flow c')
                                  (OGMR.sumList out.mu_matches))
                                out.mu_rest)
                              out.q_next =
                            Q ∧
                          (closing = false →
                              out.q_next = out.q_after ∧
                                OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add out.mu_flow c')
                                        (OGMR.sumList out.mu_matches))
                                      out.mu_rest =
                                    dq' ∧
                                  OGMR.LinearOrderedField.le
                                    (OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add out.mu_flow c')
                                        (OGMR.sumList out.mu_matches))
                                      out.mu_rest)
                                    Q) ∧
                            (closing = true → out.q_next = OGMR.LinearOrderedField.zero)
```

```lean
theorem OGMR.controlVolume_scale_homogeneous :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (lam Q w_flow dq consumed : α)
    (gains : List α) (closing : Bool),
    have out := OGMR.controlVolumeStep Q w_flow dq consumed gains closing;
    have outS :=
      OGMR.controlVolumeStep (OGMR.LinearOrderedField.mul lam Q) w_flow
        (OGMR.LinearOrderedField.mul lam dq) (OGMR.LinearOrderedField.mul lam consumed)
        gains closing;
    outS.dq = OGMR.LinearOrderedField.mul lam out.dq ∧
      outS.q_after = OGMR.LinearOrderedField.mul lam out.q_after ∧
        outS.mu_flow = OGMR.LinearOrderedField.mul lam out.mu_flow ∧
          outS.budget = OGMR.LinearOrderedField.mul lam out.budget ∧
            outS.r_slice = OGMR.LinearOrderedField.mul lam out.r_slice ∧
              outS.mu_matches =
                  List.map (fun x => OGMR.LinearOrderedField.mul lam x) out.mu_matches ∧
                outS.mu_rest = OGMR.LinearOrderedField.mul lam out.mu_rest ∧
                  outS.q_next = OGMR.LinearOrderedField.mul lam out.q_next
```

```lean
theorem OGMR.theorem1_capacity_continuity_and_lipschitz :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt w_flow consumed : α) (gains : List α)
    (b b₁ b₂ : α) (closing : Bool),
    (OGMR.LinearOrderedField.le Q (OGMR.LinearOrderedField.mul b dt) →
        OGMR.channelStep Q dt w_flow consumed gains (OGMR.Bandwidth.finite b) closing =
          OGMR.channelStep Q dt w_flow consumed gains OGMR.Bandwidth.infinite closing) ∧
      (OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
        OGMR.LinearOrderedField.le b₁ b₂ →
          OGMR.LinearOrderedField.le (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₁))
              (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₂)) ∧
            OGMR.LinearOrderedField.le
              (OGMR.LinearOrderedField.sub (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₂))
                (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b₁)))
              (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.sub b₂ b₁) dt))
```

</details>

<a id="proof-boundary_thermo"></a>
#### 开放系统全局热力学定律

**主 Lean 4 声明**：`OGMR.Theory.continuous_global_lyapunov_bound` (定理)

<details>
<summary>Lean 4 签名（定理 <code>OGMR.Theory.continuous_global_lyapunov_bound</code>）</summary>

```lean
theorem OGMR.Theory.continuous_global_lyapunov_bound :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {nM : Nat}
    (bal : OGMR.Theory.ContinuousOpenBalance nM α) (V : Fin nM → α) (t : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
      OGMR.LinearOrderedField.le
          (OGMR.Theory.sumFin fun m => OGMR.LinearOrderedField.mul (V m) (bal.convIn m t))
          (OGMR.Theory.sumFin fun m =>
            OGMR.LinearOrderedField.mul (V m) (bal.convOut m t)) →
        OGMR.LinearOrderedField.le
          (OGMR.Theory.sumFin fun m =>
            OGMR.LinearOrderedField.mul (V m)
              (OGMR.LinearOrderedField.add
                (OGMR.LinearOrderedField.add (bal.absorbed m t) (bal.held m t))
                (bal.diss m t)))
          (OGMR.Theory.sumFin fun m => OGMR.LinearOrderedField.mul (V m) (bal.inflow m t))
```

</details>

<a id="proof-bridge_conduit"></a>
#### Skorokhod 精确采样与时间细分不变性

**主 Lean 4 声明**：`OGMR.Theory.bridge_skorokhod_refill_then_slice_exact` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| 变速率流入单步误差界 | `OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.Theory.bridge_skorokhod_refill_then_slice_exact</code> + 1 条性质定理）</summary>

```lean
theorem OGMR.Theory.bridge_skorokhod_refill_then_slice_exact :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 I b dt₁ dt₂ : α)
    (hQ0 : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0)
    (hI : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I)
    (hb : OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
        have Φc := OGMR.Theory.constSkorokhodOut Q0 I b hQ0 hI hb;
        have Q1in := OGMR.LinearOrderedField.add Q0 (OGMR.LinearOrderedField.mul I dt₁);
        have dq1 := OGMR.sliceQty Q1in dt₁ (OGMR.Bandwidth.finite b);
        have q1 := OGMR.LinearOrderedField.sub Q1in dq1;
        have Q2in := OGMR.LinearOrderedField.add q1 (OGMR.LinearOrderedField.mul I dt₂);
        have dq2 := OGMR.sliceQty Q2in dt₂ (OGMR.Bandwidth.finite b);
        have q2 := OGMR.LinearOrderedField.sub Q2in dq2;
        have QTin :=
          OGMR.LinearOrderedField.add Q0
            (OGMR.LinearOrderedField.mul I (OGMR.LinearOrderedField.add dt₁ dt₂));
        have dqTot :=
          OGMR.sliceQty QTin (OGMR.LinearOrderedField.add dt₁ dt₂)
            (OGMR.Bandwidth.finite b);
        have qTot := OGMR.LinearOrderedField.sub QTin dqTot;
        dq1 = Φc.val dt₁ ∧
          dqTot = Φc.val (OGMR.LinearOrderedField.add dt₁ dt₂) ∧
            OGMR.LinearOrderedField.add dq1 dq2 = dqTot ∧ q2 = qTot
```

```lean
theorem OGMR.Theory.bridge_skorokhod_nonconstant_inflow_bound :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 b dt Imin Imax : α)
    (Ain : OGMR.Theory.CumulativeFlux α) (Q : α → α) (Φ : OGMR.Theory.CumulativeFlux α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Imin →
            (∀ {t : α},
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero t →
                  OGMR.LinearOrderedField.le t dt →
                    OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.mul Imin t)
                        (Ain.val t) ∧
                      OGMR.LinearOrderedField.le (Ain.val t)
                        (OGMR.LinearOrderedField.mul Imax t)) →
              OGMR.Theory.IsSkorokhodSolution Q0 Ain (OGMR.Bandwidth.finite b) Q Φ →
                have Φdisc :=
                  OGMR.sliceQty (OGMR.LinearOrderedField.add Q0 (Ain.val dt)) dt
                    (OGMR.Bandwidth.finite b);
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero
                    (OGMR.LinearOrderedField.sub Φdisc (Φ.val dt)) ∧
                  OGMR.LinearOrderedField.le
                    (OGMR.LinearOrderedField.sub Φdisc (Φ.val dt))
                    (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.sub Imax Imin)
                      dt)
```

</details>

<a id="proof-bridge_lif"></a>
#### 离散 LIF 精确半群采样

**主 Lean 4 声明**：`OGMR.Theory.bridge_lif_exact_semigroup` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| Padé [0/3] 误差界与正实轴阻尼 | `OGMR.Theory.bridge_pade03_local_error_and_damping` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.Theory.bridge_lif_exact_semigroup</code> + 1 条性质定理）</summary>

```lean
theorem OGMR.Theory.bridge_lif_exact_semigroup :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α]
    (gamma I A0 dt₁ dt₂ : α),
    OGMR.flt OGMR.LinearOrderedField.zero gamma →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
          have a1 := OGMR.ExpSemigroup.decay (OGMR.LinearOrderedField.mul gamma dt₁);
          have a2 := OGMR.ExpSemigroup.decay (OGMR.LinearOrderedField.mul gamma dt₂);
          have A1 := OGMR.Theory.lifNext gamma I A0 a1;
          have A2 := OGMR.Theory.lifNext gamma I A1 a2;
          have L1 := OGMR.Theory.lifLeak gamma I A0 dt₁ a1;
          have L2 := OGMR.Theory.lifLeak gamma I A1 dt₂ a2;
          A1 = OGMR.Theory.contLifState gamma I A0 dt₁ ∧
            A2 =
                OGMR.Theory.contLifState gamma I A0
                  (OGMR.LinearOrderedField.add dt₁ dt₂) ∧
              OGMR.LinearOrderedField.add L1 L2 =
                OGMR.Theory.contLifLeak gamma I A0 (OGMR.LinearOrderedField.add dt₁ dt₂)
```

```lean
theorem OGMR.Theory.bridge_pade03_local_error_and_damping :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] [E : OGMR.ExpSemigroup α] (x : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero x →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero
          (OGMR.LinearOrderedField.sub (OGMR.Theory.pade03AlphaField x)
            (OGMR.ExpSemigroup.decay x)) ∧
        OGMR.LinearOrderedField.le
            (OGMR.LinearOrderedField.sub (OGMR.Theory.pade03AlphaField x)
              (OGMR.ExpSemigroup.decay x))
            (OGMR.fdiv
              (OGMR.LinearOrderedField.mul (OGMR.LinearOrderedField.mul x x)
                (OGMR.LinearOrderedField.mul x x))
              (OGMR.natCast 24)) ∧
          (∀ (gamma dt I A0 d : α),
              OGMR.flt OGMR.LinearOrderedField.zero gamma →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
                  OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero d →
                    OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.neg d)
                        (OGMR.LinearOrderedField.sub A0 (OGMR.fdiv I gamma)) →
                      OGMR.LinearOrderedField.le
                          (OGMR.LinearOrderedField.sub A0 (OGMR.fdiv I gamma)) d →
                        have gdt := OGMR.LinearOrderedField.mul gamma dt;
                        have err :=
                          OGMR.LinearOrderedField.mul
                            (OGMR.fdiv
                              (OGMR.LinearOrderedField.mul
                                (OGMR.LinearOrderedField.mul gdt gdt)
                                (OGMR.LinearOrderedField.mul gdt gdt))
                              (OGMR.natCast 24))
                            d;
                        have diff :=
                          OGMR.LinearOrderedField.sub
                            (OGMR.Theory.lifNext gamma I A0
                              (OGMR.Theory.pade03AlphaField gdt))
                            (OGMR.Theory.contLifState gamma I A0 dt);
                        OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.neg err)
                            diff ∧
                          OGMR.LinearOrderedField.le diff err) ∧
            (OGMR.flt OGMR.LinearOrderedField.zero x →
              OGMR.flt OGMR.LinearOrderedField.zero (OGMR.Theory.pade03AlphaField x) ∧
                OGMR.flt (OGMR.Theory.pade03AlphaField x)
                    (OGMR.fdiv OGMR.LinearOrderedField.one
                      (OGMR.LinearOrderedField.add OGMR.LinearOrderedField.one x)) ∧
                  OGMR.Theory.pade03BetaField x =
                      OGMR.fdiv
                        (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one
                          (OGMR.Theory.pade03AlphaField x))
                        x ∧
                    OGMR.flt OGMR.LinearOrderedField.zero
                        (OGMR.Theory.pade03BetaField x) ∧
                      OGMR.LinearOrderedField.le (OGMR.Theory.pade03BetaField x)
                        OGMR.LinearOrderedField.one)
```

</details>

<a id="proof-bridge_collision"></a>
#### 碰撞关闭步的 $O(\Delta\tau)$ 误差界

**主 Lean 4 声明**：`OGMR.Theory.bridge_collision_close_discretization_bound` (定理)

<details>
<summary>Lean 4 签名（定理 <code>OGMR.Theory.bridge_collision_close_discretization_bound</code>）</summary>

```lean
theorem OGMR.Theory.bridge_collision_close_discretization_bound :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q b dt w_flow consumed : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt →
          OGMR.LinearOrderedField.le w_flow OGMR.LinearOrderedField.one →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero consumed →
              OGMR.LinearOrderedField.le consumed
                  (OGMR.LinearOrderedField.mul
                    (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one w_flow)
                    (OGMR.sliceQty Q dt (OGMR.Bandwidth.finite b))) →
                have out :=
                  OGMR.channelStep Q dt w_flow consumed [OGMR.LinearOrderedField.one]
                    (OGMR.Bandwidth.finite b) true;
                have P := OGMR.LinearOrderedField.add out.r_slice out.q_after;
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero
                    (OGMR.LinearOrderedField.sub P out.q_after) ∧
                  OGMR.LinearOrderedField.le (OGMR.LinearOrderedField.sub P out.q_after)
                    (OGMR.LinearOrderedField.mul
                      (OGMR.LinearOrderedField.sub OGMR.LinearOrderedField.one w_flow)
                      (OGMR.LinearOrderedField.mul b dt))
```

</details>

### 3.2 Tier 1 — 运行时语义（`runtime.zh-CN.md`）

<a id="proof-core_surface_graph"></a>
#### 表面流图 $G = (V, E)$ 与静态校验

**主 Lean 4 声明**：`OGMR.FlowGraph` (结构)

| 性质 | Lean 4 定理 |
|---|---|
| 拒绝非正内部带宽 | `OGMR.validatePattern_rejects_nonpos_bandwidth` |
| 参数个数与概念白名单校验 | `OGMR.validatePattern_node_contracts_sound` |
| 零延迟子图收缩条件 | `OGMR.validateGraph_zeroLatencyCycles_contractive` |

<details>
<summary>Lean 4 签名（结构 <code>OGMR.FlowGraph</code> + 3 条性质定理）</summary>

```lean
structure OGMR.FlowGraph (nM : Nat) (nC : Nat) (nV : Nat) where
  nodes : Fin nV → OGMR.NodeDef nM nC
  edges : List (OGMR.EdgeDef nV)
```

```lean
theorem OGMR.validatePattern_rejects_nonpos_bandwidth :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (e : OGMR.EdgeDef nV),
    e ∈ g.edges →
      ∀ (b : Rat),
        e.bandwidth = OGMR.Bandwidth.finite b →
          b ≤ 0 → OGMR.validatePattern clex g = false ∧ OGMR.validateGraph clex g = false
```

```lean
theorem OGMR.validatePattern_node_contracts_sound :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validatePattern clex g = true →
      ∀ (v : Fin nV),
        0 ≤ (g.nodes v).threshold ∧
          0 ≤ (g.nodes v).leak ∧
            ((g.nodes v).conceptId = none → (g.nodes v).params = []) ∧
              ∀ (c : Fin nC),
                (g.nodes v).conceptId = some c →
                  (g.nodes v).params.length = (clex.lexicon.concepts c).params.length ∧
                    (clex.lexicon.concepts c).acceptsMeasure (g.nodes v).measure = true
```

```lean
theorem OGMR.validateGraph_zeroLatencyCycles_contractive :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    (OGMR.validateGraph clex g = true →
        ∀ {u : Fin nV} (c : OGMR.ZeroWalk clex g u u),
          1 ≤ OGMR.zeroWalkLen c → OGMR.zeroWalkGain c < 1) ∧
      ((∀ (u : Fin nV), OGMR.rule4Reach (OGMR.rule4ZeroEdges clex g) u u = false) →
        OGMR.validateRule4ZeroLatencyCycles clex g = true ∧
          ∀ (u v : Fin nV) (w : OGMR.DirWalk (OGMR.rule4ZeroEdges clex g) u v),
            OGMR.dirWalkLen w < nV)
```

</details>

<a id="proof-core_ir_lowering"></a>
#### 三变体 Core IR 与降阶规则

**主 Lean 4 声明**：`OGMR.CoreNode` (归纳类型)

| 性质 | Lean 4 定理 |
|---|---|
| Core IR 良类型与权重界 | `OGMR.lowerGraph_wellTyped` |
| 零阈值无概念节点降阶为路由器 | `OGMR.lowerGraph_zero_threshold_is_router` |
| 自动 `IN` 入口的规范排序 | `OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant` |
| 无穷带宽边并行细分等价 | `OGMR.lowerGraph_parallel_inf_merge` |

<details>
<summary>Lean 4 签名（归纳类型 <code>OGMR.CoreNode</code> + 4 条性质定理）</summary>

```lean
inductive OGMR.CoreNode (nM : Nat) (nC : Nat) : Type where
  | router : Fin nM → OGMR.CoreNode nM nC
  | lif : Fin nM → Rat → Rat → OGMR.CoreNode nM nC
  | worldOut : Fin nM → Fin nC → List Rat → OGMR.Bandwidth Rat → OGMR.CoreNode nM nC
```

```lean
theorem OGMR.lowerGraph_wellTyped :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      OGMR.CoreGraphWellTyped clex (OGMR.lowerGraph clex g)
```

```lean
theorem OGMR.lowerGraph_zero_threshold_is_router :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (v : Fin nV),
    (g.nodes v).conceptId = none →
      (g.nodes v).threshold = 0 →
        (OGMR.lowerGraph clex g).nodes ⟨↑v, ⋯⟩ = OGMR.CoreNode.router (g.nodes v).measure
```

```lean
theorem OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g1 g2 : OGMR.FlowGraph nM nC nV)
    (π : Fin nV → Fin nV),
    OGMR.FlowGraphIso g1 g2 π →
      (List.map (OGMR.topoSig clex g1 nV) (OGMR.autoInNodes g1)).Nodup →
        OGMR.canonicalAutoInNodes clex g2 =
            List.map π (OGMR.canonicalAutoInNodes clex g1) ∧
          List.map (fun x => x.measure) (OGMR.lowerGraph clex g2).inEntries =
              List.map (fun x => x.measure) (OGMR.lowerGraph clex g1).inEntries ∧
            ∀ {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w0 : W)
              (initLocus : Locus) (tag runId : Nat),
              List.map (fun x => x.measureId)
                    (OGMR.vrEnsureInEntriesOpened adp
                          (OGMR.createRunCore (OGMR.lowerGraph clex g2) w0 initLocus tag
                            runId)).run.inChannels =
                  List.map (fun x => x.measure) (OGMR.lowerGraph clex g2).inEntries ∧
                List.map (fun x => x.measureId)
                    (OGMR.vrEnsureInEntriesOpened adp
                          (OGMR.createRunCore (OGMR.lowerGraph clex g2) w0 initLocus tag
                            runId)).run.inChannels =
                  List.map (fun x => x.measureId)
                    (OGMR.vrEnsureInEntriesOpened adp
                          (OGMR.createRunCore (OGMR.lowerGraph clex g1) w0 initLocus tag
                            runId)).run.inChannels
```

```lean
theorem OGMR.lowerGraph_parallel_inf_merge :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (pre post : List (OGMR.EdgeDef nV)) (u v : Fin nV) (ex : Option OGMR.ExitKind)
    (w : Rat) (ws : List Rat),
    have edge := fun a => { fromNode := u, toNode := v, exit := ex, weight := a };
    have split :=
      { nodes := g.nodes, edges := pre ++ edge w :: (List.map edge ws ++ post) };
    have single := { nodes := g.nodes, edges := pre ++ edge (w + ws.sum) :: post };
    OGMR.lowerIntEdges split = OGMR.lowerIntEdges single ∧
      (OGMR.canonicalAutoInNodes clex split = OGMR.canonicalAutoInNodes clex single →
        OGMR.lowerGraph clex split = OGMR.lowerGraph clex single)
```

</details>

<a id="proof-core_topo_bw"></a>
#### 传递式拓扑瓶颈带宽

**主 Lean 4 声明**：`OGMR.topoInBandwidth` (定义)

| 性质 | Lean 4 定理 |
|---|---|
| 拓扑带宽正性与参数钳制 | `OGMR.lowerGraph_topoBandwidth_and_clamped_params` |
| 不动点收敛与路由器串联不变性 | `OGMR.MetaTheorems.stateless_router_splice_topoB_invariant` |
| 平行边权重叠加等价 | `OGMR.MetaTheorems.parallel_edge_superposition_equiv` |

<details>
<summary>Lean 4 签名（定义 <code>OGMR.topoInBandwidth</code> + 3 条性质定理）</summary>

```lean
def OGMR.topoInBandwidth :
  {nM nC nV : Nat} →
    OGMR.CompiledLexicon nM nC → OGMR.FlowGraph nM nC nV → Fin nV → OGMR.Bandwidth Rat
```

```lean
theorem OGMR.lowerGraph_topoBandwidth_and_clamped_params :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      have cg := OGMR.lowerGraph clex g;
      (∀ (e : OGMR.InEntryDef nM (2 * nV)),
          e ∈ cg.inEntries → OGMR.validInternalBandwidth e.topoB = true) ∧
        ∀ (v : Fin (2 * nV)),
          match cg.nodes v with
          | OGMR.CoreNode.worldOut measure c ps tb =>
            OGMR.validTopoBandwidth tb = true ∧
              ps.length = (clex.lexicon.concepts c).params.length ∧
                ∀ (pr : Rat × OGMR.ParamRange),
                  pr ∈ ps.zip (clex.lexicon.concepts c).params → pr.snd.contains pr.fst
          | x => True
```

```lean
theorem OGMR.MetaTheorems.stateless_router_splice_topoB_invariant :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC),
    (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
        (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (OGMR.CoreEdge nCV)),
        (∀ (ce : OGMR.CoreEdge nCV), ce ∈ edges → ce.weight ≤ 1) →
          (∀ (ce : OGMR.CoreEdge nCV),
              ce ∈ edges → OGMR.validInternalBandwidth ce.bandwidth = true) →
            have D :=
              OGMR.coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges;
            (∀ (u : Fin nCV),
                OGMR.coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges D u =
                  D u) ∧
              (∀ (X : Fin nCV → OGMR.Bandwidth Rat),
                  (∀ (u : Fin nCV),
                      OGMR.bwLe (X u)
                        (OGMR.coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot
                          edges X u)) →
                    ∀ (u : Fin nCV), OGMR.bwLe (X u) (D u)) ∧
                ∀ (u : Fin nCV), OGMR.validInternalBandwidth (D u) = true) ∧
      (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
          (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (OGMR.CoreEdge nCV)),
          have activeRouters :=
            List.filter
              (fun u =>
                isRouter u && !isEntrySlot u &&
                  !(List.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))
                        edges).isEmpty)
              (List.finRange nCV);
          have S := OGMR.coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges;
          ((∀ (u : Fin nCV),
                u ∈ activeRouters →
                  OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u =
                    S u) →
              ∀ (u : Fin nCV),
                OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u =
                  S u) ∧
            (OGMR.activeRoutersAcyclic edges activeRouters = true ∧
                (activeRouters.all fun u =>
                    decide
                      (OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges
                          (OGMR.coreSupplyCap clex slotMeasure isRouter isEntrySlot edges
                            activeRouters.length)
                          u =
                        OGMR.coreSupplyCap clex slotMeasure isRouter isEntrySlot edges
                          activeRouters.length u)) =
                  true →
              (∀ (u : Fin nCV),
                  OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u =
                    S u) ∧
                ∀ (X : Fin nCV → OGMR.Bandwidth Rat),
                  (∀ (u : Fin nCV),
                      OGMR.bwLe (X u)
                        (OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot
                          edges X u)) →
                    ∀ (u : Fin nCV), OGMR.bwLe (X u) (S u))) ∧
        (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
            (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
            (edges : List (OGMR.CoreEdge nCV)) (u r v : Fin nCV)
            (e1 e2 : OGMR.CoreEdge nCV) (D S : Fin nCV → OGMR.Bandwidth Rat),
            (∀ (x : Fin nCV),
                OGMR.coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges D x =
                  D x) →
              (∀ (x : Fin nCV),
                  OGMR.coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S x =
                    S x) →
                isRouter r = true →
                  isEntrySlot r = false →
                    slotMeasure u = slotMeasure r →
                      slotMeasure r = slotMeasure v →
                        e1.fromNode = u →
                          e1.weight = 1 →
                            e2.toNode = v →
                              e2.weight = 1 →
                                List.filter
                                      (fun ce =>
                                        decide (ce.fromNode = r ∧ 0 < ce.weight) &&
                                          if isWorldOutSlot r = true then
                                            decide (ce.exit = some OGMR.ExitKind.flow)
                                          else true)
                                      edges =
                                    [e2] →
                                  List.filter
                                        (fun ce => decide (ce.toNode = r ∧ 0 < ce.weight))
                                        edges =
                                      [e1] →
                                    have downV :=
                                      if isRouter v = true then D v
                                      else OGMR.Bandwidth.infinite;
                                    OGMR.bwMin e1.bandwidth (D r) =
                                        OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth)
                                          downV ∧
                                      OGMR.bwMin e2.bandwidth (S r) =
                                        OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth)
                                          (S u)) ∧
          (∀ {nV : Nat} (g : OGMR.FlowGraph nM nC nV) (v : Fin nV) (c : Fin nC),
              (g.nodes v).threshold > 0 →
                (g.nodes v).conceptId = some c →
                  have cg := OGMR.lowerGraph clex g;
                  have vLif := ⟨↑v, ⋯⟩;
                  have vOut := ⟨nV + ↑v, ⋯⟩;
                  cg.nodes vLif =
                      OGMR.CoreNode.lif (g.nodes v).measure (g.nodes v).threshold
                        (g.nodes v).leak ∧
                    (∃ tb,
                        cg.nodes vOut =
                          OGMR.CoreNode.worldOut (g.nodes v).measure c
                            (OGMR.clampParams (clex.lexicon.concepts c).params
                              (g.nodes v).params)
                            tb) ∧
                      ∃ eid,
                        List.filter (fun ce => decide (ce.toNode = vOut)) cg.edges =
                          [{ edgeId := eid, fromNode := vLif, toNode := vOut }]) ∧
            (∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (b1 b2 : OGMR.Bandwidth Rat),
                OGMR.validInternalBandwidth b1 = true →
                  OGMR.validInternalBandwidth b2 = true →
                    OGMR.topoInBandwidth clex
                          (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
                        OGMR.topoInBandwidth clex
                          (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2))
                          ⟨0, ⋯⟩ ∧
                      OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨2, ⋯⟩ =
                          OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.directBridgeGraph m c ps
                              (OGMR.bwMin b1 b2))
                            ⟨1, ⋯⟩ ∧
                        OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
                          OGMR.bwMin b1 b2) ∧
              (∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (theta gamma : Rat),
                  0 < theta →
                    ∀ (bIn : OGMR.Bandwidth Rat),
                      OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.combinedLifWorldOutGraph m c ps theta gamma
                              bIn)
                            ⟨0, ⋯⟩ =
                          OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.explicitLifWorldOutGraph m c ps theta gamma
                              bIn)
                            ⟨0, ⋯⟩ ∧
                        OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.combinedLifWorldOutGraph m c ps theta gamma
                              bIn)
                            ⟨1, ⋯⟩ =
                          OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.explicitLifWorldOutGraph m c ps theta gamma
                              bIn)
                            ⟨2, ⋯⟩) ∧
                OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                      (OGMR.MetaTheorems.cyclicSelfLoopGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ []) =
                    true ∧
                  OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                        (OGMR.MetaTheorems.cyclicSelfLoopSplicedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ []) =
                      true ∧
                    OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                          (OGMR.MetaTheorems.cyclicSelfLoopGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ [])
                          ⟨2, ⋯⟩ =
                        OGMR.Bandwidth.finite 1 ∧
                      OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                            (OGMR.MetaTheorems.cyclicSelfLoopSplicedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                              [])
                            ⟨3, ⋯⟩ =
                          OGMR.Bandwidth.finite 1 ∧
                        OGMR.topoInBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                              (OGMR.MetaTheorems.cyclicSelfLoopGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩ [])
                              ⟨0, ⋯⟩ =
                            OGMR.Bandwidth.finite 1 ∧
                          OGMR.topoInBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                                (OGMR.MetaTheorems.cyclicSelfLoopSplicedGraph ⟨0, ⋯⟩
                                  ⟨0, ⋯⟩ [])
                                ⟨0, ⋯⟩ =
                              OGMR.Bandwidth.finite 1 ∧
                            OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                                  (OGMR.MetaTheorems.unfedCyclicRouterGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                    []) =
                                true ∧
                              OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                                    (OGMR.MetaTheorems.unfedCyclicRouterGraph ⟨0, ⋯⟩
                                      ⟨0, ⋯⟩ [])
                                    ⟨2, ⋯⟩ =
                                  OGMR.Bandwidth.finite 0 ∧
                                OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                                      (OGMR.MetaTheorems.infLoopUnfedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                        []) =
                                    true ∧
                                  OGMR.topoOutBandwidth OGMR.MetaTheorems.cyclicSpliceClex
                                        (OGMR.MetaTheorems.infLoopUnfedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                          [])
                                        ⟨2, ⋯⟩ =
                                      OGMR.Bandwidth.finite 0 ∧
                                    OGMR.validateGraph OGMR.MetaTheorems.cyclicSpliceClex
                                          (OGMR.MetaTheorems.infLoopFedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                            []) =
                                        true ∧
                                      OGMR.topoOutBandwidth
                                          OGMR.MetaTheorems.cyclicSpliceClex
                                          (OGMR.MetaTheorems.infLoopFedGraph ⟨0, ⋯⟩ ⟨0, ⋯⟩
                                            [])
                                          ⟨2, ⋯⟩ =
                                        OGMR.Bandwidth.finite 1
```

```lean
theorem OGMR.MetaTheorems.parallel_edge_superposition_equiv :
  ∀ {nCV : Nat} (pre suf : List (OGMR.CoreEdge nCV)) (e1 e2 eMerged : OGMR.CoreEdge nCV)
    (w1 w2 dq : Rat),
    0 ≤ w1 →
      0 ≤ w2 →
        e1.weight = w1 →
          e2.weight = w2 →
            eMerged.weight = w1 + w2 →
              have es1 := pre ++ [e1, e2] ++ suf;
              have es2 := pre ++ [eMerged] ++ suf;
              List.foldl (fun acc p => acc + p.snd) 0 (OGMR.allocateEdges es1 dq).fst =
                  List.foldl (fun acc p => acc + p.snd) 0
                    (OGMR.allocateEdges es2 dq).fst ∧
                (OGMR.allocateEdges es1 dq).snd = (OGMR.allocateEdges es2 dq).snd ∧
                  List.foldl (fun acc p => acc + p.snd) 0 (OGMR.allocateFlow es1 dq) =
                      List.foldl (fun acc p => acc + p.snd) 0 (OGMR.allocateFlow es2 dq) ∧
                    ∃ preA sufA d1 d2,
                      (OGMR.allocateEdges es1 dq).fst =
                          preA ++ [(e1, d1), (e2, d2)] ++ sufA ∧
                        (OGMR.allocateEdges es2 dq).fst =
                          preA ++ [(eMerged, d1 + d2)] ++ sufA
```

</details>

<a id="proof-adapter_channel_handle"></a>
#### 值类型信道标识与连续流关联

**主 Lean 4 声明**：`OGMR.ChannelId` (定义)

| 性质 | Lean 4 定理 |
|---|---|
| 信道 ID 单调且互异 | `OGMR.channelId_allocSeq_valid_and_distinct` |
| 连续流 `StreamKey` 复用与命中槽位隔离 | `OGMR.engine_streamKey_reuse_and_matchSlot_isolation` |

<details>
<summary>Lean 4 签名（定义 <code>OGMR.ChannelId</code> + 2 条性质定理）</summary>

```lean
def OGMR.ChannelId :
  Type
```

```lean
theorem OGMR.channelId_allocSeq_valid_and_distinct :
  ∀ (next count : Nat),
    1 ≤ next →
      have ids := OGMR.ChannelId.allocSeq next count;
      ids.length = count ∧
        (∀ (id : OGMR.ChannelId),
            id ∈ ids → id ≠ OGMR.ChannelId.none ∧ id.isValid = true) ∧
          ids.Nodup
```

```lean
theorem OGMR.engine_streamKey_reuse_and_matchSlot_isolation :
  ∀ {nM nC nCV : Nat} {W Locus : Type} [inst : DecidableEq Locus]
    (adp : OGMR.Adapter nM nC W Locus),
    (∀ (w : W) (tr : List (OGMR.CallbackEvent nM nC Locus)) (t : OGMR.Token nM nCV Locus)
        (tickDt : Rat) (c : OGMR.OutChState nM nC nCV Locus)
        (cs : List (OGMR.OutChState nM nC nCV Locus)),
        t.isContinuous = true →
          c.closed = false →
            c.nodeId = t.targetNode →
              c.measureId = t.measureId →
                c.streamKey = some t.streamKey →
                  ∃ w' tr' suf c',
                    OGMR.refillOutCh (OGMR.traceAdapter adp) (w, tr) t tickDt (c :: cs) =
                        some ((w', tr'), c' :: cs, c.channelId) ∧
                      tr' = tr ++ suf ∧
                        (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                            ev ∈ suf →
                              ev.isOpen = false ∧
                                ev.isStep = false ∧ ev.isClose = false) ∧
                          c'.channelId = c.channelId ∧
                            c'.q = c.q + t.amount ∧
                              c'.fedThisTick = true ∧
                                c'.closed = false ∧
                                  c'.outLocus = c.outLocus ∧
                                    c'.hasCustomOutLocus = c.hasCustomOutLocus ∧
                                      (c.hasCustomOutLocus = true →
                                        c'.effOutLocus = c.effOutLocus)) ∧
      (∀ (w : W) (t : OGMR.Token nM nCV Locus) (tickDt : Rat)
          (c : OGMR.OutChState nM nC nCV Locus)
          (cs : List (OGMR.OutChState nM nC nCV Locus)),
          c.closed = true ∨ c.streamKey ≠ some t.streamKey →
            OGMR.refillOutCh adp w t tickDt (c :: cs) =
              Option.map (fun p => (p.fst, c :: p.snd.fst, p.snd.snd))
                (OGMR.refillOutCh adp w t tickDt cs)) ∧
        ∀ (cid : OGMR.ChannelId) (v i j : Nat) (sk : OGMR.StreamKey),
          i ≠ j →
            OGMR.StreamKey.matchSlot cid sk i ≠ OGMR.StreamKey.matchSlot cid sk j ∧
              OGMR.UnhandledKey.matchSpill v i sk ≠ OGMR.UnhandledKey.matchSpill v j sk
```

</details>

<a id="proof-adapter_boundary"></a>
#### 世界—适配器边界与图正交性

**主 Lean 4 声明**：`OGMR.Adapter` (结构)

| 性质 | Lean 4 定理 |
|---|---|
| 耦合连续世界半群不变性 | `OGMR.theorem_coupled_continuous_system_invariance` |
| 核心与世界契约联合可满足性 | `OGMR.MetaTheorems.contract_joint_satisfiability_witnesses` |

<details>
<summary>Lean 4 签名（结构 <code>OGMR.Adapter</code> + 2 条性质定理）</summary>

```lean
structure OGMR.Adapter (nM : Nat) (nC : Nat) (W : Type) (Locus : Type) where
  inChannelOpen : W → OGMR.InChannelOpenInfo nM Locus → W × OGMR.OpenReply Locus
  inChannelStep : W → OGMR.InChannelStepInfo nM Locus → W × OGMR.InStepReply Locus
  inChannelClose : W → OGMR.InChannelCloseInfo nM Locus → W
  outChannelOpen : W → OGMR.OutChannelOpenInfo nM nC Locus → W × OGMR.OpenReply Locus
  outChannelPulse : W → OGMR.OutChannelPulseInfo nM nC Locus → W × OGMR.OutStepReply Locus
  outChannelStream : W → OGMR.OutChannelStreamInfo nM nC Locus → W × OGMR.OutStepReply Locus
  outChannelClose : W → OGMR.OutChannelCloseInfo nM nC Locus → W
  mergeLoci : W → List (Locus × Rat) → W × Locus
  onDiagnostic : W → OGMR.Diagnostic → W
```

```lean
theorem OGMR.theorem_coupled_continuous_system_invariance :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {W : Type}
    (adp : OGMR.ContinuousWorldAdapter W α) (w0 : W) (Q0 I b w_flow dt₁ dt₂ : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero w_flow →
            OGMR.LinearOrderedField.le w_flow OGMR.LinearOrderedField.one →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
                  have r1 := OGMR.coupledContinuousStep adp I b w_flow dt₁ (w0, Q0);
                  have r2 :=
                    OGMR.coupledContinuousStep adp I b w_flow dt₂
                      (r1.fst, r1.snd.fst.q_next);
                  have rT :=
                    OGMR.coupledContinuousStep adp I b w_flow
                      (OGMR.LinearOrderedField.add dt₁ dt₂) (w0, Q0);
                  r2.fst = rT.fst ∧
                    r2.snd.fst.q_next = rT.snd.fst.q_next ∧
                      OGMR.LinearOrderedField.add r1.snd.fst.mu_flow r2.snd.fst.mu_flow =
                          rT.snd.fst.mu_flow ∧
                        OGMR.LinearOrderedField.add r1.snd.snd r2.snd.snd = rT.snd.snd ∧
                          List.zipWith (fun x1 x2 => OGMR.LinearOrderedField.add x1 x2)
                                r1.snd.fst.mu_matches r2.snd.fst.mu_matches =
                              rT.snd.fst.mu_matches ∧
                            OGMR.LinearOrderedField.add r1.snd.fst.mu_rest
                                  r2.snd.fst.mu_rest =
                                rT.snd.fst.mu_rest ∧
                              OGMR.LinearOrderedField.le
                                  (OGMR.LinearOrderedField.add
                                    (OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add r1.snd.fst.mu_flow
                                        r1.snd.snd)
                                      (OGMR.sumList r1.snd.fst.mu_matches))
                                    r1.snd.fst.mu_rest)
                                  (OGMR.LinearOrderedField.mul b dt₁) ∧
                                OGMR.LinearOrderedField.le
                                    (OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add r2.snd.fst.mu_flow
                                          r2.snd.snd)
                                        (OGMR.sumList r2.snd.fst.mu_matches))
                                      r2.snd.fst.mu_rest)
                                    (OGMR.LinearOrderedField.mul b dt₂) ∧
                                  OGMR.LinearOrderedField.add
                                      (OGMR.LinearOrderedField.add
                                        (OGMR.LinearOrderedField.add
                                          (OGMR.LinearOrderedField.add rT.snd.fst.mu_flow
                                            rT.snd.snd)
                                          (OGMR.sumList rT.snd.fst.mu_matches))
                                        rT.snd.fst.mu_rest)
                                      rT.snd.fst.q_next =
                                    OGMR.LinearOrderedField.add Q0
                                      (OGMR.LinearOrderedField.mul I
                                        (OGMR.LinearOrderedField.add dt₁ dt₂))
```

```lean
theorem OGMR.MetaTheorems.contract_joint_satisfiability_witnesses :
  ∃ clex g adp,
    OGMR.validateGraph clex g = true ∧
      OGMR.CoreGraphValid (OGMR.lowerGraph clex g) ∧
        OGMR.CoreGraphWellTyped clex (OGMR.lowerGraph clex g) ∧
          OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.createRun clex g () ()).run ∧
            OGMR.ChannelIdInv (OGMR.createRun clex g () ()).run ∧
              OGMR.SymmetricMergeLoci adp ∧
                OGMR.ScaleInvariantMergeLoci adp ∧
                  OGMR.DimensionallySoundUnbound clex.lexicon.concepts adp
```

</details>

<a id="proof-adapter_locus"></a>
#### 凸 Locus 空间与 $N$ 元合并律

**主 Lean 4 声明**：`OGMR.SymmetricMergeLoci` (定义)

| 性质 | Lean 4 定理 |
|---|---|
| 默认最大权重选择器极大性 | `OGMR.maxWeightLocus_mem_and_max` |
| 首现打破平局 | `OGMR.maxWeightLocus_first_tie_break` |
| $N$ 元 `mergeLoci` 调用次数 | `OGMR.engine_resolvePoolLocus_exact_trace` |

<details>
<summary>Lean 4 签名（定义 <code>OGMR.SymmetricMergeLoci</code> + 3 条性质定理）</summary>

```lean
def OGMR.SymmetricMergeLoci :
  {nM nC : Nat} → {W Locus : Type} → OGMR.Adapter nM nC W Locus → Prop
```

```lean
theorem OGMR.maxWeightLocus_mem_and_max :
  ∀ {Locus : Type} (fallback : Locus) (p0 : Locus × Rat) (ps : List (Locus × Rat)),
    ∃ wBest,
      (OGMR.maxWeightLocus fallback (p0 :: ps), wBest) ∈ p0 :: ps ∧
        ∀ (p : Locus × Rat), p ∈ p0 :: ps → p.snd ≤ wBest
```

```lean
theorem OGMR.maxWeightLocus_first_tie_break :
  ∀ {Locus : Type} (fallback loc0 : Locus) (w0 : Rat) (ps : List (Locus × Rat)),
    (∀ (p : Locus × Rat), p ∈ ps → p.snd ≤ w0) →
      OGMR.maxWeightLocus fallback ((loc0, w0) :: ps) = loc0
```

```lean
theorem OGMR.engine_resolvePoolLocus_exact_trace :
  ∀ {nM nC nCV : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (tr : List (OGMR.CallbackEvent nM nC Locus)) (fb : Locus) (ex : Option (Locus × Rat))
    (inc : List (Locus × Rat)),
    have base :=
      match ex with
      | some (eloc, ew) => if decide (ew > 0) = true then [(eloc, ew)] else []
      | none => [];
    have pts := base ++ List.filter (fun p => decide (p.snd > 0)) inc;
    have res := OGMR.resolvePoolLocus (OGMR.traceAdapter adp) (w, tr) fb ex inc;
    (pts = [] → res = ((w, tr), fb)) ∧
      (∀ (loc : Locus) (wt : Rat), pts = [(loc, wt)] → res = ((w, tr), loc)) ∧
        (∀ (p1 p2 : Locus × Rat) (rest : List (Locus × Rat)),
            pts = p1 :: p2 :: rest →
              res =
                (((adp.mergeLoci w (p1 :: p2 :: rest)).fst,
                    tr ++ [OGMR.CallbackEvent.mergeLoci (p1 :: p2 :: rest)]),
                  (adp.mergeLoci w (p1 :: p2 :: rest)).snd)) ∧
          (∀ (edgeId : Nat) (m0 : Fin nM) (share : Rat) (loc : Locus) (remDt span : Rat)
              (bufs bufs' : List (OGMR.IntBuf nM nCV Locus))
              (w' : W × List (OGMR.CallbackEvent nM nC Locus)),
              OGMR.addToIntBuf (OGMR.traceAdapter adp) (w, tr) edgeId m0 share loc remDt
                    span bufs =
                  some (w', bufs') →
                w' = (w, tr)) ∧
            ∀ (b : OGMR.IntBuf nM nCV Locus) (bs : List (OGMR.IntBuf nM nCV Locus)),
              have dq := b.q * OGMR.pipeVolume (OGMR.pipeSchedule b);
              dq ≠ 0 →
                have rawPool :=
                  if b.pendingLoci.isEmpty = true then [(b.locus, b.q)]
                  else b.pendingLoci;
                have posPool := List.filter (fun p => decide (p.snd > 0)) rawPool;
                (posPool = [] →
                    (OGMR.stepOneIntBufList (OGMR.traceAdapter adp) (w, tr) b.edgeId
                          (b :: bs)).fst =
                      (w, tr)) ∧
                  (∀ (loc : Locus) (wt : Rat),
                      posPool = [(loc, wt)] →
                        (OGMR.stepOneIntBufList (OGMR.traceAdapter adp) (w, tr) b.edgeId
                              (b :: bs)).fst =
                          (w, tr)) ∧
                    ∀ (p1 p2 : Locus × Rat) (rest : List (Locus × Rat)),
                      posPool = p1 :: p2 :: rest →
                        (OGMR.stepOneIntBufList (OGMR.traceAdapter adp) (w, tr) b.edgeId
                                (b :: bs)).fst.snd =
                          tr ++ [OGMR.CallbackEvent.mergeLoci (p1 :: p2 :: rest)]
```

</details>

<a id="proof-adapter_dimensional"></a>
#### 未绑定测度概念的量纲一致性

**主 Lean 4 声明**：`OGMR.DimensionallySoundUnbound` (定义)

| 性质 | Lean 4 定理 |
|---|---|
| 尺度不变合并与未绑定概念见证 | `OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant` |
| 全引擎齐次性与尺度不变微尘终止 | `OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant` |

<details>
<summary>Lean 4 签名（定义 <code>OGMR.DimensionallySoundUnbound</code> + 2 条性质定理）</summary>

```lean
def OGMR.DimensionallySoundUnbound :
  {nM nC : Nat} →
    {W Locus : Type} → (Fin nC → OGMR.ConceptDef nM) → OGMR.Adapter nM nC W Locus → Prop
```

```lean
theorem OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant :
  ∀ {nM nC : Nat} {Locus : Type} (concepts : Fin nC → OGMR.ConceptDef nM)
    (fallback : Locus) (k : Rat),
    OGMR.ScaleInvariantMergeLoci
        (OGMR.MetaTheorems.dimensionlessUnboundAdapter fallback k) ∧
      OGMR.DimensionallySoundUnbound concepts
        (OGMR.MetaTheorems.dimensionlessUnboundAdapter fallback k)
```

```lean
theorem OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant :
  ∀ (lam : Rat),
    0 < lam →
      (∀ (a refScale qEps : Rat),
          lam * a < qEps * (lam * refScale) ↔ a < qEps * refScale) ∧
        (∀ {nCV : Nat} (es : List (OGMR.CoreEdge nCV)) (amt : Rat),
            (OGMR.allocateEdges es (lam * amt)).fst =
                List.map (fun p => (p.fst, lam * p.snd)) (OGMR.allocateEdges es amt).fst ∧
              (OGMR.allocateEdges es (lam * amt)).snd =
                  lam * (OGMR.allocateEdges es amt).snd ∧
                OGMR.allocateFlow es (lam * amt) =
                  List.map (fun p => (p.fst, lam * p.snd)) (OGMR.allocateFlow es amt)) ∧
          (∀ (Q w_flow dq consumed : Rat) (gains : List Rat) (closing : Bool),
              have out := OGMR.controlVolumeStep Q w_flow dq consumed gains closing;
              have outS :=
                OGMR.controlVolumeStep (lam * Q) w_flow (lam * dq) (lam * consumed) gains
                  closing;
              outS.dq = lam * out.dq ∧
                outS.q_after = lam * out.q_after ∧
                  outS.mu_flow = lam * out.mu_flow ∧
                    outS.budget = lam * out.budget ∧
                      outS.r_slice = lam * out.r_slice ∧
                        outS.mu_matches = List.map (fun x => lam * x) out.mu_matches ∧
                          outS.mu_rest = lam * out.mu_rest ∧
                            outS.q_next = lam * out.q_next) ∧
            (∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus),
                OGMR.ScaleInvariantMergeLoci adp →
                  OGMR.AdapterScalePair adp (OGMR.scaleAdapter lam adp) lam) ∧
              ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC)
                (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
                [inst : DecidableEq Locus] (adp1 adp2 : OGMR.Adapter nM nC W Locus)
                (cfg : OGMR.RunConfig),
                OGMR.AdapterScalePair adp1 adp2 lam →
                  ∀ (vr1 : OGMR.VerifiedRun cg W Locus)
                    (vr2 : OGMR.VerifiedRun (OGMR.scaleCoreGraph lam cg) W Locus),
                    vr2.world = vr1.world →
                      vr2.run = OGMR.scaleRunState lam vr1.run →
                        ((OGMR.cancelRunCore (OGMR.scaleCoreGraph lam cg) adp2
                                  vr2).world =
                              (OGMR.cancelRunCore cg adp1 vr1).world ∧
                            (OGMR.cancelRunCore (OGMR.scaleCoreGraph lam cg) adp2
                                  vr2).run =
                              OGMR.scaleRunState lam
                                (OGMR.cancelRunCore cg adp1 vr1).run) ∧
                          (∀ (dTau : Rat),
                              (OGMR.stepRunCore clex (OGMR.scaleCoreGraph lam cg) adp2 cfg
                                      vr2 dTau).world =
                                  (OGMR.stepRunCore clex cg adp1 cfg vr1 dTau).world ∧
                                (OGMR.stepRunCore clex (OGMR.scaleCoreGraph lam cg) adp2
                                      cfg vr2 dTau).run =
                                  OGMR.scaleRunState lam
                                    (OGMR.stepRunCore clex cg adp1 cfg vr1 dTau).run) ∧
                            ∀ (schedule : List ((W → W) × Rat)),
                              (OGMR.runStepsCore clex (OGMR.scaleCoreGraph lam cg) adp2
                                      cfg vr2 schedule).world =
                                  (OGMR.runStepsCore clex cg adp1 cfg vr1
                                      schedule).world ∧
                                (OGMR.runStepsCore clex (OGMR.scaleCoreGraph lam cg) adp2
                                      cfg vr2 schedule).run =
                                  OGMR.scaleRunState lam
                                    (OGMR.runStepsCore clex cg adp1 cfg vr1 schedule).run
```

</details>

<a id="proof-lifecycle_ledger"></a>
#### 开放系统守恒记账与归纳不变式

**主 Lean 4 声明**：`OGMR.MeasureLedger` (结构)

| 性质 | Lean 4 定理 |
|---|---|
| 跨步归纳保持运行不变式 | `OGMR.engine_stepRun_preserves_inv` |
| 端到端全局李雅普诺夫界 | `OGMR.engine_runStepsCore_global_lyapunov_bound` |
| 累计计数器单调非降 | `OGMR.ledger_primitives_monotone` |
| 创建执行实例不触发回调 | `OGMR.engine_createRunCore_zero_callbacks` |
| 自动 `IN` 入口不重复开启 | `OGMR.engine_autoIn_reopen_zero_callbacks` |
| 自动 `IN` 开启轨迹与位置隔离 | `OGMR.engine_openAutoInStep_exact_trace` |
| Stage 1 `IN` 步进与供给钳制 | `OGMR.engine_stepInChOne_exact_trace` |

<details>
<summary>Lean 4 签名（结构 <code>OGMR.MeasureLedger</code> + 7 条性质定理）</summary>

```lean
structure OGMR.MeasureLedger (α : Type) where
  inflow : α
  convIn : α
  convOut : α
  absorbed : α
  unhandled : α
```

```lean
theorem OGMR.engine_stepRun_preserves_inv :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun (OGMR.lowerGraph clex g) W Locus)
    (dTau : Rat),
    OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.stepRun clex g adp cfg vr dTau).run
```

```lean
theorem OGMR.engine_runStepsCore_global_lyapunov_bound :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (sched : List ((W → W) × Rat)),
    have V := OGMR.bf clex.lexicon.converts nM;
    have r :=
      (OGMR.runStepsCore clex cg adp cfg
          (OGMR.createRunCore cg w0 initLocus sourceTag runId) sched).run;
    (∀ (m : Fin nM), 0 < V m) ∧
      (OGMR.Theory.sumFin fun m =>
          V m *
            ((r.ledger m).absorbed + OGMR.physicalHeld cg r m + (r.ledger m).unhandled)) ≤
        OGMR.Theory.sumFin fun m => V m * (r.ledger m).inflow
```

```lean
theorem OGMR.ledger_primitives_monotone :
  ∀ {nM : Nat} (L : Fin nM → OGMR.MeasureLedger Rat) (m u v : Fin nM)
    (a b rate loss mu : Rat),
    0 ≤ a →
      0 ≤ b →
        0 ≤ rate →
          0 ≤ loss →
            loss ≤ 1 →
              0 ≤ mu →
                (∀ (k : Fin nM), OGMR.LedgerMono (L k) (OGMR.ledgerInflow L m a k)) ∧
                  (∀ (k : Fin nM), OGMR.LedgerMono (L k) (OGMR.ledgerUnhandled L m a k)) ∧
                    (∀ (k : Fin nM),
                        OGMR.LedgerMono (L k) (OGMR.ledgerWorldSettle L m a b k)) ∧
                      ∀ (k : Fin nM),
                        OGMR.LedgerMono (L k) (OGMR.ledgerConvertHop L u v rate loss mu k)
```

```lean
theorem OGMR.engine_createRunCore_zero_callbacks :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type} (w0 : W)
    (initLocus : Locus) (tag : optParam Nat 0) (runId : optParam Nat 1),
    have vr0 := OGMR.createRunCore cg w0 initLocus tag runId;
    vr0.world = w0 ∧
      vr0.run.runId = runId ∧
        vr0.run.status = OGMR.RunStatus.active ∧
          vr0.run.inEntriesOpened = false ∧
            vr0.run.nextChannelId = 1 ∧
              vr0.run.sourceTag = tag ∧ ∀ (m : Fin nM), vr0.run.ledger m = OGMR.zeroLedger
```

```lean
theorem OGMR.engine_autoIn_reopen_zero_callbacks :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus),
    vr.run.inEntriesOpened = true →
      OGMR.vrEnsureInEntriesOpened (OGMR.traceAdapter adp) vr = vr ∧
        (OGMR.vrEnsureInEntriesOpened (OGMR.traceAdapter adp) vr).world.snd = vr.world.snd
```

```lean
theorem OGMR.engine_openAutoInStep_exact_trace :
  ∀ {nM nC nCV : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (srcTag : Nat)
    (initLoc : Locus) (w : W) (tr : List (OGMR.CallbackEvent nM nC Locus))
    (chs : List (OGMR.InChState nM nCV Locus)) (cid : OGMR.ChannelId)
    (p : OGMR.InEntryDef nM nCV),
    have openInfo :=
      { channelId := cid, measureId := p.measure, topologyBandwidth := p.topoB,
        inLocus := initLoc, sourceTag := srcTag };
    have rep := (adp.inChannelOpen w openInfo).snd;
    have emitLoc := rep.newOutLocus.getD initLoc;
    have diagEvs :=
      match rep.bandwidth with
      | OGMR.Bandwidth.infinite => []
      | OGMR.Bandwidth.finite b =>
        if b < 0 then
          [OGMR.CallbackEvent.diag
              { code := OGMR.DiagnosticCode.bandwidthClamped, channelId := cid,
                reported := b }]
        else [];
    have closeEvs :=
      if rep.shouldClose = true then
        [OGMR.CallbackEvent.inChannelClose
            { channelId := cid, measureId := p.measure,
              reason := OGMR.CloseReason.byWorld, inLocus := initLoc, outLocus := emitLoc,
              sourceTag := srcTag }]
      else [];
    have res :=
      OGMR.openAutoInStep (OGMR.traceAdapter adp) srcTag initLoc ((w, tr), chs, cid) p;
    res.fst.snd =
        tr ++ ([OGMR.CallbackEvent.inChannelOpen openInfo] ++ diagEvs ++ closeEvs) ∧
      (∃ ch,
          res.snd.fst = chs ++ [ch] ∧
            ch.channelId = cid ∧
              ch.targetNode = p.targetNode ∧
                ch.measureId = p.measure ∧
                  ch.topoB = p.topoB ∧
                    ch.bandwidth = OGMR.clampBandwidth rep.bandwidth ∧
                      ch.inLocus = initLoc ∧
                        ch.effOutLocus = emitLoc ∧
                          ch.hasCustomOutLocus = rep.newOutLocus.isSome ∧
                            ch.closed = rep.shouldClose) ∧
        res.snd.snd = cid + 1
```

```lean
theorem OGMR.engine_stepInChOne_exact_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (dt : Rat)
    (cur : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus)
    (cid : OGMR.ChannelId) (ch : OGMR.InChState nM nCV Locus),
    List.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))
          cur.run.inChannels =
        some ch →
      have dtPos := OGMR.clampNonneg dt;
      have budget :=
        if dtPos ≤ 0 then OGMR.Bandwidth.finite 0
        else
          match OGMR.clampBandwidth ch.bandwidth with
          | OGMR.Bandwidth.infinite => OGMR.Bandwidth.infinite
          | OGMR.Bandwidth.finite b => OGMR.Bandwidth.finite (b * dtPos);
      have stepInfo :=
        { channelId := ch.channelId, measureId := ch.measureId, dTau := dtPos,
          budget := budget, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
          sourceTag := cur.run.sourceTag };
      have rep := (adp.inChannelStep cur.world.fst stepInfo).snd;
      have supplied :=
        match budget with
        | OGMR.Bandwidth.infinite => OGMR.clampNonneg rep.supply
        | OGMR.Bandwidth.finite cap => OGMR.fclamp rep.supply 0 cap;
      have emitLoc := rep.newOutLocus.getD ch.effOutLocus;
      have diagEvs :=
        match budget with
        | OGMR.Bandwidth.infinite =>
          if rep.supply < 0 then
            [OGMR.CallbackEvent.diag
                { code := OGMR.DiagnosticCode.suppliedClamped, channelId := ch.channelId,
                  reported := rep.supply }]
          else []
        | OGMR.Bandwidth.finite cap =>
          if (decide (rep.supply < 0) || decide (rep.supply > cap)) = true then
            [OGMR.CallbackEvent.diag
                { code := OGMR.DiagnosticCode.suppliedClamped, channelId := ch.channelId,
                  reported := rep.supply, clamped := OGMR.fclamp rep.supply 0 cap }]
          else [];
      have closeEvs :=
        if rep.shouldClose = true then
          [OGMR.CallbackEvent.inChannelClose
              { channelId := ch.channelId, measureId := ch.measureId,
                reason := OGMR.CloseReason.byWorld, inLocus := ch.inLocus,
                outLocus := emitLoc, sourceTag := cur.run.sourceTag }]
        else [];
      have res := OGMR.stepInChOne (OGMR.traceAdapter adp) dt cur cid;
      res.world.snd =
          cur.world.snd ++
            ([OGMR.CallbackEvent.inChannelStep stepInfo] ++ diagEvs ++ closeEvs) ∧
        (res.run.ledger ch.measureId).inflow =
            (cur.run.ledger ch.measureId).inflow + supplied ∧
          List.map OGMR.InChState.inLocus res.run.inChannels =
            List.map OGMR.InChState.inLocus cur.run.inChannels
```

</details>

<a id="proof-lifecycle_tick"></a>
#### 四阶段步进流水线

**主 Lean 4 声明**：`OGMR.stepRunCore` (定义)

| 性质 | Lean 4 定理 |
|---|---|
| 多步调度保持运行不变式 | `OGMR.engine_runSteps_preserves_inv` |
| 全生命周期信道 ID 不变式 | `OGMR.engine_lifecycle_preserves_channelIdInv` |
| 零时长步进（$\Delta\tau = 0$）保活连续信道 | `OGMR.engine_dt_zero_preserves_channels` |
| 单步总有限带宽合规性 | `OGMR.engine_stepRunCore_finite_bandwidth_compliance` |

<details>
<summary>Lean 4 签名（定义 <code>OGMR.stepRunCore</code> + 4 条性质定理）</summary>

```lean
def OGMR.stepRunCore :
  {nM nC nCV : Nat} →
    OGMR.CompiledLexicon nM nC →
      (cg : OGMR.CoreGraph nM nC nCV) →
        {W Locus : Type} →
          [DecidableEq Locus] →
            OGMR.Adapter nM nC W Locus →
              OGMR.RunConfig →
                OGMR.VerifiedRun cg W Locus → Rat → OGMR.VerifiedRun cg W Locus
```

```lean
theorem OGMR.engine_runSteps_preserves_inv :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun (OGMR.lowerGraph clex g) W Locus)
    (schedule : List ((W → W) × Rat)),
    OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.runSteps clex g adp cfg vr schedule).run
```

```lean
theorem OGMR.engine_lifecycle_preserves_channelIdInv :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat),
    OGMR.ChannelIdInv (OGMR.stepRunCore clex cg adp cfg vr dTau).run ∧
      OGMR.ChannelIdInv (OGMR.cancelRunCore cg adp vr).run
```

```lean
theorem OGMR.engine_dt_zero_preserves_channels :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat),
    dt ≤ 0 →
      ∀ (hitLimit : Bool),
        have res := OGMR.vrCloseDrainedChannels adp vr dt hitLimit;
        have outAfter :=
          List.map
            (fun c =>
              if (!c.closed && decide (c.q = 0) && c.streamKey.isNone) = true then
                { channelId := c.channelId, nodeId := c.nodeId, measureId := c.measureId,
                  conceptId := c.conceptId, params := c.params, flowKind := c.flowKind,
                  bandwidth := c.bandwidth, q := c.q, refScale := c.refScale,
                  inLocus := c.inLocus, outLocus := c.outLocus,
                  hasCustomOutLocus := c.hasCustomOutLocus, streamKey := c.streamKey,
                  flowStreamKey := c.flowStreamKey, fedThisTick := c.fedThisTick,
                  steppedThisTick := c.steppedThisTick,
                  dischargedThisTick := c.dischargedThisTick, closed := true,
                  availDt := c.availDt, activeSpan := c.activeSpan,
                  arrivals := c.arrivals, zeroHops := c.zeroHops,
                  zeroRejected := c.zeroRejected }
              else c)
            vr.run.outChannels;
        have anyActiveSource :=
          (((vr.run.inChannels.any fun c => !c.closed) ||
                  outAfter.any fun c => !c.closed) ||
                vr.run.intBufs.any fun b => decide (b.q > 0)) ||
              (hitLimit || !vr.run.pendingTokens.isEmpty ||
                OGMR.hasReadyLifNode cg vr.run) ||
            (List.finRange nCV).any fun v =>
              match cg.nodes v with
              | OGMR.CoreNode.lif measure threshold gamma =>
                decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
              | x => false;
        res.run.outChannels = outAfter ∧
          (∀ (c : OGMR.OutChState nM nC nCV Locus),
              c ∈ vr.run.outChannels →
                c.streamKey.isSome = true → c ∈ res.run.outChannels) ∧
            res.run.unhandledChs =
                List.map
                  (fun u =>
                    if
                        (!u.closed && decide (u.pendingAmt = 0) && !anyActiveSource) =
                          true then
                      { channelId := u.channelId, key := u.key, measureId := u.measureId,
                        inLocus := u.inLocus, fedThisTick := u.fedThisTick,
                        closed := true, pendingAmt := u.pendingAmt,
                        pendingDt := u.pendingDt }
                    else u)
                  vr.run.unhandledChs ∧
              (anyActiveSource = true → res.run.unhandledChs = vr.run.unhandledChs) ∧
                (have vrT := { world := (vr.world, []), run := vr.run, inv := ⋯ };
                  (OGMR.vrCloseDrainedChannels (OGMR.traceAdapter adp) vrT dt
                          hitLimit).world.snd =
                    List.filterMap
                      (fun c =>
                        if
                            (!c.closed && decide (c.q = 0) && c.streamKey.isNone) =
                              true then
                          some
                            (OGMR.CallbackEvent.outChannelClose
                              { channelId := c.channelId, measureId := c.measureId,
                                conceptId := c.conceptId,
                                reason := OGMR.CloseReason.depleted, params := c.params,
                                inLocus := c.inLocus, outLocus := c.effOutLocus,
                                sourceTag := vr.run.sourceTag })
                        else none)
                      vr.run.outChannels) ∧
                  ((∀ (c : OGMR.OutChState nM nC nCV Locus),
                      c ∈ vr.run.outChannels →
                        c.closed = false → c.streamKey.isSome = true ∨ c.q ≠ 0) →
                    anyActiveSource = true → res = vr)
```

```lean
theorem OGMR.engine_stepRunCore_finite_bandwidth_compliance :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat),
    vr.run.status = OGMR.RunStatus.active →
      have res := OGMR.stepRunCore clex cg adp cfg vr dTau;
      (∀ (c : OGMR.OutChState nM nC nCV Locus),
          c ∈ res.run.outChannels →
            0 ≤ c.dischargedThisTick ∧
              c.availDt ≤ OGMR.clampNonneg dTau ∧
                ∀ (b : Rat),
                  OGMR.clampBandwidth c.bandwidth = OGMR.Bandwidth.finite b →
                    c.dischargedThisTick ≤ b * OGMR.clampNonneg c.availDt ∧
                      c.dischargedThisTick ≤ b * OGMR.clampNonneg dTau) ∧
        ∀ (c : OGMR.OutChState nM nC nCV Locus) (b : Rat),
          OGMR.clampBandwidth c.bandwidth = OGMR.Bandwidth.finite b →
            0 < c.dischargedThisTick →
              b * OGMR.clampNonneg c.availDt ≤ c.dischargedThisTick →
                OGMR.outChReadyForStage2 c = false ∧
                  (0 ≤ c.q →
                    OGMR.sliceQtyRemaining c.q c.availDt (OGMR.clampBandwidth c.bandwidth)
                        c.dischargedThisTick =
                      0)
```

</details>

<a id="proof-lifecycle_pipeline"></a>
#### 因果波推进序、内部队列与子步精度

**主 Lean 4 声明**：`OGMR.MetaTheorems.stage2_causal_rank_strict_order` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| 串联管道半群不变性 | `OGMR.MetaTheorems.two_stage_skorokhod_semigroup` |
| Stage 2 内部队列切片律 | `OGMR.engine_stepOneIntBuf_exact_law` |
| 步内 LIF 跨阈精度与 32 步夹逼 | `OGMR.bisectLifCrossing_bounds_and_zero_leak_exact` |
| 子步队头令牌切分律 | `OGMR.engine_splitHeadToken_exact` |
| 平行边同节点令牌合并律 | `OGMR.engine_coalesceHeadTokens_exact` |
| 输出令牌合并的循环边界与参考尺度 | `OGMR.engine_worldOut_coalesce_dust` |
| 激活截断后的零时长续步 | `OGMR.engine_zero_step_no_internal_transfer` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.MetaTheorems.stage2_causal_rank_strict_order</code> + 7 条性质定理）</summary>

```lean
theorem OGMR.MetaTheorems.stage2_causal_rank_strict_order :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV),
    (∀ (ce1 ce2 : OGMR.CoreEdge nCV),
        ce1 ∈ cg.edges →
          0 < ce1.weight →
            OGMR.coreReach cg ce1.toNode ce1.fromNode = false →
              ce2.fromNode = ce1.toNode →
                OGMR.coreTopoRank cg ce1.fromNode < OGMR.coreTopoRank cg ce1.toNode ∧
                  OGMR.coreNodeStage2Rank cg ce1.fromNode <
                      OGMR.coreEdgeStage2Rank cg ce1 ∧
                    OGMR.coreEdgeStage2Rank cg ce1 <
                        OGMR.coreNodeStage2Rank cg ce1.toNode ∧
                      OGMR.coreEdgeStage2Rank cg ce1 < OGMR.coreEdgeStage2Rank cg ce2) ∧
      ∀ {Locus : Type} (r : OGMR.RunState nM nC nCV Locus) (steppedEdges : List Nat)
        (dt : Rat) (chosen : OGMR.Stage2Choice),
        OGMR.pickNextStage2Item cg r steppedEdges dt = some chosen →
          ∃ kChosen,
            (kChosen, chosen) ∈ OGMR.stage2Candidates cg r steppedEdges dt ∧
              ∀ (kOther : Nat × Nat) (other : OGMR.Stage2Choice),
                (kOther, other) ∈ OGMR.stage2Candidates cg r steppedEdges dt →
                  OGMR.stage2KeyLt kOther kChosen = false
```

```lean
theorem OGMR.MetaTheorems.two_stage_skorokhod_semigroup :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q1 Q2 I b1 b2 dt1 dt2 : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q1 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q2 →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b1 →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b2 →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt1 →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt2 →
                  have s1 := OGMR.MetaTheorems.twoStageSkorokhodStep Q1 Q2 I b1 b2 dt1;
                  have s2 :=
                    OGMR.MetaTheorems.twoStageSkorokhodStep s1.fst s1.snd.fst I b1 b2 dt2;
                  have st :=
                    OGMR.MetaTheorems.twoStageSkorokhodStep Q1 Q2 I b1 b2
                      (OGMR.LinearOrderedField.add dt1 dt2);
                  OGMR.LinearOrderedField.add s1.snd.snd s2.snd.snd = st.snd.snd ∧
                    s2.fst = st.fst ∧ s2.snd.fst = st.snd.fst
```

```lean
theorem OGMR.engine_stepOneIntBuf_exact_law :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (w : W) (b : OGMR.IntBuf nM nCV Locus)
    (rest : List (OGMR.IntBuf nM nCV Locus)) (vr : OGMR.VerifiedRun cg W Locus)
    (tickDt : Rat),
    have dq := b.q * OGMR.pipeVolume (OGMR.pipeSchedule b);
    have q' := b.q - dq;
    have res := OGMR.stepOneIntBufList adp w b.edgeId (b :: rest);
    have rawPool :=
      if b.pendingLoci.isEmpty = true then [(b.locus, b.q)] else b.pendingLoci;
    have posPool := List.filter (fun p => decide (p.snd > 0)) rawPool;
    have pLoc := OGMR.resolvePoolLocus adp w b.locus none posPool;
    (dq = 0 →
        res =
          (w,
            { edgeId := b.edgeId, targetNode := b.targetNode, measureId := b.measureId,
                bandwidth := b.bandwidth, q := q', locus := b.locus,
                pendingLoci := b.pendingLoci } ::
              rest,
            [])) ∧
      (dq ≠ 0 →
          res =
            (pLoc.fst,
              { edgeId := b.edgeId, targetNode := b.targetNode, measureId := b.measureId,
                  bandwidth := b.bandwidth, q := q', locus := pLoc.snd,
                  pendingLoci := if q' > 0 then [(pLoc.snd, q')] else [] } ::
                rest,
              List.map (OGMR.pipeToken b pLoc.snd) (OGMR.pipeSchedule b))) ∧
        ∀ (ib : OGMR.IntBuf nM nCV Locus),
          ib ∈ (OGMR.vrResetTickFlags vr tickDt).run.intBufs →
            (ib.q ≤ 0 → ib.availDt = 0) ∧ (ib.q > 0 → ib.availDt = tickDt)
```

```lean
theorem OGMR.bisectLifCrossing_bounds_and_zero_leak_exact :
  ∀ (decay : OGMR.DecayModel) (availDecay theta gamma a0 amt dTau : Rat),
    (0 ≤ OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau ∧
        OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau ≤
          OGMR.clampNonneg dTau) ∧
      (0 < dTau →
          0 < amt →
            gamma ≤ 0 →
              a0 ≤ theta →
                theta ≤ a0 + amt →
                  a0 +
                      amt *
                        (OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau /
                          dTau) =
                    theta) ∧
        (0 < dTau →
          0 < amt →
            0 < gamma →
              OGMR.bisectLifEval decay availDecay gamma a0 amt dTau 0 < theta →
                theta ≤ OGMR.bisectLifEval decay availDecay gamma a0 amt dTau dTau →
                  ∃ lo,
                    0 ≤ lo ∧
                      lo ≤
                          OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt
                            dTau ∧
                        OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt dTau ≤
                            dTau ∧
                          OGMR.bisectLifCrossing decay availDecay theta gamma a0 amt
                                  dTau -
                                lo =
                              dTau / 2 ^ 32 ∧
                            OGMR.bisectLifEval decay availDecay gamma a0 amt dTau lo <
                                theta ∧
                              theta ≤
                                OGMR.bisectLifEval decay availDecay gamma a0 amt dTau
                                  (OGMR.bisectLifCrossing decay availDecay theta gamma a0
                                    amt dTau))
```

```lean
theorem OGMR.engine_splitHeadToken_exact :
  ∀ {nM nCV : Nat} {Locus : Type} (t : OGMR.Token nM nCV Locus)
    (ts : List (OGMR.Token nM nCV Locus)) (amt1 tau0 remDt2 : Rat),
    0 ≤ amt1 →
      amt1 ≤ t.amount →
        have t1 := OGMR.splitHeadTokenFirst t amt1 tau0;
        have tail := OGMR.splitHeadTokenTail t ts amt1 remDt2;
        t1.amount = amt1 ∧
          t1.remDt = tau0 ∧
            (t1.spanDt = if t.isContinuous = true then tau0 else 0) ∧
              (amt1 = t.amount → tail = ts) ∧
                (amt1 < t.amount →
                  ∃ t2,
                    tail = t2 :: ts ∧
                      t2.amount = t.amount - amt1 ∧
                        t2.remDt = remDt2 ∧
                          t2.spanDt = t.tailSpan remDt2 ∧
                            t1.amount + t2.amount = t.amount)
```

```lean
theorem OGMR.engine_coalesceHeadTokens_exact :
  ∀ {nM nC nCV : Nat} {Locus : Type} [inst : DecidableEq Locus]
    (cg : OGMR.CoreGraph nM nC nCV) (t : OGMR.Token nM nCV Locus)
    (ts : List (OGMR.Token nM nCV Locus)),
    have res := OGMR.coalesceHeadTokens cg t ts;
    have matched := (OGMR.splitCoalesce (OGMR.canCoalesceToken cg t) ts).fst;
    res.fst.targetNode = t.targetNode ∧
      res.fst.measureId = t.measureId ∧
        res.fst.isContinuous = t.isContinuous ∧
          res.fst.amount = t.amount + List.foldl (fun acc x => acc + x.amount) 0 matched ∧
            res.fst.remDt = List.foldl (fun a x => OGMR.fmax a x.remDt) t.remDt matched ∧
              res.fst.spanDt =
                List.foldl (fun a x => OGMR.fmax a x.spanDt) t.spanDt matched
```

```lean
theorem OGMR.engine_worldOut_coalesce_dust :
  ∀ {nM nC nCV : Nat} {Locus : Type} [inst : DecidableEq Locus]
    (cg : OGMR.CoreGraph nM nC nCV) (t : OGMR.Token nM nCV Locus)
    (ts : List (OGMR.Token nM nCV Locus)),
    (cg.nodes t.targetNode).isWorldOut = true →
      have head := (OGMR.coalesceHeadTokens cg t ts).fst;
      have matched := List.filter (OGMR.canCoalesceToken cg t) ts;
      (∀ (x : OGMR.Token nM nCV Locus),
          x ∈ matched → (x.zeroHops < nCV ↔ t.zeroHops < nCV)) ∧
        (t.zeroHops < nCV → head.zeroHops < nCV) ∧
          head.refScale =
              List.foldl (fun a x => OGMR.fmax a x.refScale) t.refScale matched ∧
            ∀ (r : Rat),
              t.refScale = r →
                (∀ (x : OGMR.Token nM nCV Locus), x ∈ matched → x.refScale = r) →
                  head.refScale = r
```

```lean
theorem OGMR.engine_zero_step_no_internal_transfer :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (clex : OGMR.CompiledLexicon nM nC)
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg W Locus),
    vr.run.status = OGMR.RunStatus.active →
      have p := OGMR.stepRunStage1 clex adp cfg (OGMR.stepRunStage0 clex adp cfg vr 0) 0;
      have wave :=
        OGMR.vrRunStage2Wave clex adp cfg p.fst 0 [] p.snd
          (p.fst.run.intBufs.length + cg.edges.length + p.snd + 16);
      have after := OGMR.vrResolveCascade clex adp cfg wave.fst 0 wave.snd.fst;
      have flushed :=
        OGMR.vrFlushPersistentUnhandled adp
          (match cfg.stepMode with
          | OGMR.StepMode.fixed => after.fst
          | OGMR.StepMode.exactSubstep => OGMR.vrDecayAllNodes adp cfg after.fst 0 true);
      have st := OGMR.vrEmitMaxActDiag adp cfg [] 0 after.snd flushed;
      wave.snd.snd = [] ∧
        (∀ (ib : OGMR.IntBuf nM nCV Locus),
            ib ∈ p.fst.run.intBufs →
              ∀ (b : Rat),
                ib.bandwidth = OGMR.Bandwidth.finite b →
                  OGMR.sliceQty ib.q 0 (OGMR.clampBandwidth ib.bandwidth) = 0) ∧
          OGMR.stepRunCore clex cg adp cfg vr 0 =
            OGMR.vrCheckTerminationAndFlush adp
              (OGMR.vrCloseDrainedChannels adp st.fst 0 st.snd)
```

</details>

<a id="proof-lifecycle_termination"></a>
#### 正常终止、保活、慢流保护与微尘截断

**主 Lean 4 声明**：`OGMR.engine_stepRunCore_finished_exact_conservation` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| Stage 3 保活与死态刷出 | `OGMR.engine_stage3_keepAlive_and_flush` |
| 活跃上游下的 LIF 慢流保护 | `OGMR.engine_lif_trickle_protection_exact` |
| 衰减时间用尽后的微尘刷出 | `OGMR.engine_final_decay_dust` |
| 收缩环微尘截断与无环切片保护 | `OGMR.engine_quantumEpsilon_cycle_vs_dag` |
| 发放节点的局部新鲜量递减 | `OGMR.engine_clean_firing_progress` |
| 跨阈桥接继承拒绝记录 | `OGMR.engine_bridge_rejection_history` |
| 拒绝记录合并取并集 | `OGMR.engine_mergeRejections_mem_iff` |
| 被拒输入不恢复新鲜累积量 | `OGMR.engine_accumulate_rejected_clean_zero` |
| LIF 发放时的全局新鲜量单调性 | `OGMR.engine_fire_totalCleanCharge` |
| 路由时的全局新鲜量单调性 | `OGMR.engine_route_totalCleanCharge` |
| LIF 积分时的全局新鲜量单调性 | `OGMR.engine_accumulate_totalCleanCharge` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.engine_stepRunCore_finished_exact_conservation</code> + 11 条性质定理）</summary>

```lean
theorem OGMR.engine_stepRunCore_finished_exact_conservation :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat),
    vr.run.status = OGMR.RunStatus.active →
      (OGMR.stepRunCore clex cg adp cfg vr dTau).run.status = OGMR.RunStatus.finished →
        have res := OGMR.stepRunCore clex cg adp cfg vr dTau;
        OGMR.AllBoundaryClosed res.run ∧
          ∀ (m : Fin nM),
            OGMR.physicalHeld cg res.run m = 0 ∧
              (res.run.ledger m).inflow + (res.run.ledger m).convIn =
                (res.run.ledger m).absorbed + (res.run.ledger m).unhandled +
                  (res.run.ledger m).convOut
```

```lean
theorem OGMR.engine_stage3_keepAlive_and_flush :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    have isCancelled := decide (vr.run.status = OGMR.RunStatus.cancelled);
    have hasOpenIn := vr.run.inChannels.any fun c => !c.closed;
    have hasOpenOut := vr.run.outChannels.any fun c => !c.closed;
    have hasOpenUnh := vr.run.unhandledChs.any fun c => !c.closed;
    have hasIntBuf := vr.run.intBufs.any fun b => decide (b.q > 0);
    have hasPending := !vr.run.pendingTokens.isEmpty;
    have hasReadyLif := OGMR.hasReadyLifNode cg vr.run;
    have hasLeaking :=
      (List.finRange nCV).any fun v =>
        match cg.nodes v with
        | OGMR.CoreNode.lif measure threshold gamma =>
          decide (gamma > 0 ∧ vr.run.nodeAcc v > 0)
        | x => false;
    have keepAlive :=
      isCancelled || hasOpenIn || hasOpenOut || hasOpenUnh || hasIntBuf || hasPending ||
          hasReadyLif ||
        hasLeaking;
    (keepAlive = true → OGMR.vrCheckTerminationAndFlush adp vr = vr) ∧
      (vr.run.status = OGMR.RunStatus.active →
        keepAlive = false →
          have res := OGMR.vrCheckTerminationAndFlush adp vr;
          res.run.status = OGMR.RunStatus.finished ∧
            OGMR.AllBoundaryClosed res.run ∧
              (∀ (m : Fin nM), OGMR.physicalHeld cg res.run m = 0) ∧
                ∀ (v : Fin nCV), res.run.nodeAcc v = 0)
```

```lean
theorem OGMR.engine_lif_trickle_protection_exact :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (dTau : Rat)
    (useRemaining : Bool) (cur : OGMR.VerifiedRun cg W Locus) (v : Fin nCV) (m : Fin nM)
    (theta gamma : Rat),
    cg.nodes v = OGMR.CoreNode.lif m theta gamma →
      gamma > 0 ∧ cur.run.nodeAcc v > 0 ∧ cur.run.nodeAcc v < theta →
        (0 <
            if useRemaining = true then OGMR.clampNonneg (dTau - cur.run.nodeDecayedDt v)
            else dTau) →
          have effDt :=
            if useRemaining = true then OGMR.clampNonneg (dTau - cur.run.nodeDecayedDt v)
            else dTau;
          have curA := cur.run.nodeAcc v;
          have rawDelta :=
            (1 - OGMR.fclamp (cfg.decayModel.eval gamma effDt).fst 0 1) * curA;
          have qEps := OGMR.clampNonneg cfg.quantumEpsilon;
          have afterLeak := fun delta =>
            have leaked := OGMR.vrLeakNode adp cur v delta effDt true;
            OGMR.vrSetNodeDecayedDt leaked fun u =>
              if u = v then dTau else leaked.run.nodeDecayedDt u;
          (OGMR.upstreamLiveFor cg cur.run v = true →
              OGMR.decayVisit adp cfg dTau useRemaining cur v = afterLeak rawDelta) ∧
            (OGMR.upstreamLiveFor cg cur.run v = false →
              qEps > 0 →
                curA - rawDelta < qEps * theta →
                  OGMR.decayVisit adp cfg dTau useRemaining cur v = afterLeak curA)
```

```lean
theorem OGMR.engine_final_decay_dust :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (cfg : OGMR.RunConfig) (dt : Rat)
    (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV) (m : Fin nM) (th gm : Rat),
    0 < dt →
      cg.nodes v = OGMR.CoreNode.lif m th gm →
        0 < gm →
          0 < vr.run.nodeAcc v →
            vr.run.nodeAcc v < th →
              OGMR.upstreamLiveFor cg vr.run v = false →
                0 < OGMR.clampNonneg cfg.quantumEpsilon →
                  vr.run.nodeAcc v < OGMR.clampNonneg cfg.quantumEpsilon * th →
                    vr.run.nodeDecayedDt v = dt →
                      (OGMR.vrDecayAllNodes adp cfg vr dt true).run.nodeAcc v = 0
```

```lean
theorem OGMR.engine_quantumEpsilon_cycle_vs_dag :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus)
    (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
    (ht : vr.run.pendingTokens = t :: ts) (dTau qEps : Rat),
    (t.zeroHops < nCV →
        have res := OGMR.vrRouteHeadInternal adp vr dTau qEps ⋯;
        have rem := (OGMR.allocateEdges (OGMR.coreOutEdges cg t.targetNode) t.amount).snd;
        (res.run.ledger t.measureId).unhandled =
          (vr.run.ledger t.measureId).unhandled + rem) ∧
      (t.zeroHops ≥ nCV →
        qEps > 0 →
          t.amount < qEps * t.refScale →
            have res := OGMR.vrRouteHeadInternal adp vr dTau qEps ⋯;
            res.run.pendingTokens = ts ∧
              (res.run.ledger t.measureId).unhandled =
                (vr.run.ledger t.measureId).unhandled + t.amount)
```

```lean
theorem OGMR.engine_clean_firing_progress :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV)
    (amt dt : Rat) (loc : L) (es : List (OGMR.CoreEdge nCV)) (ha : 0 < amt)
    (hle : amt ≤ vr.run.nodeAcc v),
    0 < vr.run.nodeCleanAcc v →
      (OGMR.vrFireFromNode adp vr v amt dt loc es ⋯).run.nodeCleanAcc v <
        vr.run.nodeCleanAcc v
```

```lean
theorem OGMR.engine_bridge_rejection_history :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV)
    (amt dt : Rat) (loc : L) (e : OGMR.CoreEdge nCV),
    e.weight = 1 →
      e.bandwidth = OGMR.Bandwidth.infinite →
        ∀ (ha : 0 < amt) (hle : amt ≤ vr.run.nodeAcc v),
          vr.run.nodeCleanAcc v = 0 →
            have res := OGMR.vrFireFromNode adp vr v amt dt loc [e] ⋯;
            (∃ t,
                res.run.pendingTokens = t :: vr.run.pendingTokens ∧
                  t.targetNode = e.toNode ∧
                    t.amount = amt ∧
                      t.zeroRejected = vr.run.nodeZeroRejected v ∧
                        (OGMR.ZeroVisit.node e.toNode ∈ vr.run.nodeZeroRejected v →
                          OGMR.ZeroVisit.node t.targetNode ∈ t.zeroRejected)) ∧
              res.run.nodeZeroRejected v =
                if vr.run.nodeAcc v - amt = 0 then [] else vr.run.nodeZeroRejected v
```

```lean
theorem OGMR.engine_mergeRejections_mem_iff :
  ∀ {α : Type} [inst : DecidableEq α] (old incoming : List α) (a k : Rat),
    0 < a →
      0 < k →
        ∀ (x : α), x ∈ OGMR.mergeRejections a k old incoming ↔ x ∈ old ∨ x ∈ incoming
```

```lean
theorem OGMR.engine_accumulate_rejected_clean_zero :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (adp : OGMR.Adapter nM nC W L) (decay : OGMR.DecayModel)
    (vr : OGMR.VerifiedRun cg W L) (gamma : Rat) (t : OGMR.Token nM nCV L)
    (ts : List (OGMR.Token nM nCV L)) (ht : vr.run.pendingTokens = t :: ts)
    (hm : t.measureId = (cg.nodes t.targetNode).measure),
    t.zeroRejected.isEmpty = false →
      vr.run.nodeCleanAcc t.targetNode = 0 →
        (OGMR.vrAccumulateHeadToNode adp decay vr gamma ⋯).run.nodeCleanAcc t.targetNode =
          0
```

```lean
theorem OGMR.engine_fire_totalCleanCharge :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (v : Fin nCV)
    (amt dt : Rat) (loc : L) (es : List (OGMR.CoreEdge nCV))
    (ha : 0 ≤ amt ∧ amt ≤ vr.run.nodeAcc v),
    have r := (OGMR.vrFireFromNode adp vr v amt dt loc es ha).run;
    have m0 := (cg.nodes v).measure;
    (∀ (m : Fin nM), OGMR.totalCleanCharge cg r m ≤ OGMR.totalCleanCharge cg vr.run m) ∧
      (0 < vr.run.nodeCleanAcc v →
          vr.run.nodeCleanAcc v < amt →
            OGMR.totalCleanCharge cg r m0 < OGMR.totalCleanCharge cg vr.run m0) ∧
        (vr.run.nodeCleanAcc v < amt →
          ∃ added,
            r.pendingTokens = added ++ vr.run.pendingTokens ∧
              ∀ (t : OGMR.Token nM nCV L), t ∈ added → t.cleanCredit = false)
```

```lean
theorem OGMR.engine_route_totalCleanCharge :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L) (vr : OGMR.VerifiedRun cg W L) (dt eps : Rat)
    (ht : ∃ t ts, vr.run.pendingTokens = t :: ts) (m : Fin nM),
    OGMR.totalCleanCharge cg (OGMR.vrRouteHeadInternal adp vr dt eps ht).run m ≤
      OGMR.totalCleanCharge cg vr.run m
```

```lean
theorem OGMR.engine_accumulate_totalCleanCharge :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (adp : OGMR.Adapter nM nC W L) (decay : OGMR.DecayModel)
    (vr : OGMR.VerifiedRun cg W L) (gamma : Rat) (t : OGMR.Token nM nCV L)
    (ts : List (OGMR.Token nM nCV L)) (ht : vr.run.pendingTokens = t :: ts)
    (hm : t.measureId = (cg.nodes t.targetNode).measure),
    have r := (OGMR.vrAccumulateHeadToNode adp decay vr gamma ⋯).run;
    (∀ (m : Fin nM), OGMR.totalCleanCharge cg r m ≤ OGMR.totalCleanCharge cg vr.run m) ∧
      (t.cleanCredit = false → r.nodeCleanAcc = vr.run.nodeCleanAcc)
```

</details>

<a id="proof-lifecycle_cancel_wake"></a>
#### 立即取消、控制体持仓与关闭解封

**主 Lean 4 声明**：`OGMR.engine_cancelRun_exact_trace` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| 控制体持仓密封与关闭解封 | `OGMR.engine_controlVolume_hold_and_close_unseal_exact` |
| Stage 2 控制体 `OUT` 结算轨迹 | `OGMR.engine_settleOutChAt_exact_trace` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.engine_cancelRun_exact_trace</code> + 2 条性质定理）</summary>

```lean
theorem OGMR.engine_cancelRun_exact_trace :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus),
    vr.run.status = OGMR.RunStatus.active →
      have res := OGMR.cancelRunCore cg (OGMR.traceAdapter adp) vr;
      have expectedCloses :=
        OGMR.cancelInCloseEvents vr.run.sourceTag vr.run.inChannels ++
          OGMR.cancelOutCloseEvents vr.run.sourceTag vr.run.outChannels;
      res.run.status = OGMR.RunStatus.cancelled ∧
        OGMR.AllBoundaryClosed res.run ∧
          res.world.snd = vr.world.snd ++ expectedCloses ∧
            (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                ev ∈ expectedCloses →
                  ev.isClose = true ∧
                    ev.isOpen = false ∧
                      ev.isStep = false ∧
                        ev.isMergeLoci = false ∧ ev.isDiagnostic = false) ∧
              res.run.ledger = vr.run.ledger ∧
                res.run.nodeAcc = vr.run.nodeAcc ∧
                  res.run.intBufs = vr.run.intBufs ∧
                    res.run.pendingTokens = vr.run.pendingTokens ∧
                      List.map (fun x => x.q) res.run.outChannels =
                          List.map (fun x => x.q) vr.run.outChannels ∧
                        ∀ (m : Fin nM),
                          OGMR.physicalHeld cg res.run m = OGMR.physicalHeld cg vr.run m
```

```lean
theorem OGMR.engine_controlVolume_hold_and_close_unseal_exact :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg W Locus) (cid : OGMR.ChannelId) (dTau : Rat)
    (pre : List (OGMR.OutChState nM nC nCV Locus)) (ch : OGMR.OutChState nM nC nCV Locus)
    (suf : List (OGMR.OutChState nM nC nCV Locus)),
    OGMR.splitActiveOutCh cid vr.run.outChannels = some (pre, ch, suf) →
      have p := OGMR.mkSettleOutPre cg ch dTau;
      have streamInfo :=
        { channelId := ch.channelId, measureId := ch.measureId,
          conceptId := some ch.conceptId, params := ch.params, dTau := p.dt,
          budget := p.budget, flowWeight := p.wFlow, inLocus := ch.inLocus,
          outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag };
      have rep := (adp.outChannelStream vr.world streamInfo).snd;
      have q := OGMR.mkSettleOutPost ch p rep;
      have res := OGMR.vrSettleOutChAt adp vr cid dTau;
      (p.isPulse = false →
          p.dq = 0 →
            rep.shouldClose = false →
              0 < ch.q →
                res.run.outChannels = pre ++ q.chNext :: suf ∧
                  q.chNext.closed = false ∧
                    q.chNext.q = ch.q ∧
                      q.chNext.steppedThisTick = true ∧
                        res.run.intBufs = vr.run.intBufs ∧
                          res.run.pendingTokens = vr.run.pendingTokens ∧
                            res.run.unhandledChs = vr.run.unhandledChs ∧
                              res.run.nextChannelId = vr.run.nextChannelId ∧
                                res.run.ledger = vr.run.ledger ∧
                                  ∀ (se : List Nat) (dt' : Rat),
                                    OGMR.pickNextStage2Item cg res.run se dt' ≠
                                      some (OGMR.Stage2Choice.outCh cid)) ∧
        (p.isPulse = false →
          rep.shouldClose = true →
            res.run.outChannels = pre ++ q.chNext :: suf ∧
              q.chNext.closed = true ∧
                q.chNext.q = 0 ∧
                  q.chNext.steppedThisTick = false ∧
                    (∀ (se : List Nat) (dt' : Rat),
                        OGMR.pickNextStage2Item cg res.run se dt' ≠
                          some (OGMR.Stage2Choice.outCh cid)) ∧
                      (∀ (dt' : Rat), OGMR.vrSettleOutChAt adp res cid dt' = res) ∧
                        (p.dq = 0 →
                          q.dq' = 0 ∧
                            q.consumed = 0 ∧
                              q.out.mu_flow = 0 ∧
                                OGMR.sumList q.out.mu_matches + q.out.mu_rest = ch.q ∧
                                  ∀ (m : Fin nM),
                                    (res.run.ledger m).absorbed =
                                      (vr.run.ledger m).absorbed))
```

```lean
theorem OGMR.engine_settleOutChAt_exact_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus)
    (targetChId : OGMR.ChannelId) (dTau : Rat)
    (pre : List (OGMR.OutChState nM nC nCV Locus)) (ch : OGMR.OutChState nM nC nCV Locus)
    (suf : List (OGMR.OutChState nM nC nCV Locus)),
    OGMR.splitActiveOutCh targetChId vr.run.outChannels = some (pre, ch, suf) →
      have p := OGMR.mkSettleOutPre cg ch dTau;
      have stepEv :=
        if p.isPulse = true then
          OGMR.CallbackEvent.outChannelPulse
            { channelId := ch.channelId, measureId := ch.measureId,
              conceptId := some ch.conceptId, params := ch.params, budget := p.budget,
              flowWeight := p.wFlow, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
              sourceTag := vr.run.sourceTag }
        else
          OGMR.CallbackEvent.outChannelStream
            { channelId := ch.channelId, measureId := ch.measureId,
              conceptId := some ch.conceptId, params := ch.params, dTau := p.dt,
              budget := p.budget, flowWeight := p.wFlow, inLocus := ch.inLocus,
              outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag };
      have rep :=
        if p.isPulse = true then
          (adp.outChannelPulse vr.world.fst
              { channelId := ch.channelId, measureId := ch.measureId,
                conceptId := some ch.conceptId, params := ch.params, budget := p.budget,
                flowWeight := p.wFlow, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
                sourceTag := vr.run.sourceTag }).snd
        else
          (adp.outChannelStream vr.world.fst
              { channelId := ch.channelId, measureId := ch.measureId,
                conceptId := some ch.conceptId, params := ch.params, dTau := p.dt,
                budget := p.budget, flowWeight := p.wFlow, inLocus := ch.inLocus,
                outLocus := ch.effOutLocus, sourceTag := vr.run.sourceTag }).snd;
      have q := OGMR.mkSettleOutPost ch p rep;
      have emitLoc := rep.newOutLocus.getD ch.effOutLocus;
      have closeEvs :=
        if (p.isPulse || rep.shouldClose) = true then
          [OGMR.CallbackEvent.outChannelClose
              { channelId := ch.channelId, measureId := ch.measureId,
                conceptId := ch.conceptId,
                reason :=
                  if p.isPulse = true then OGMR.CloseReason.depleted
                  else OGMR.CloseReason.byWorld,
                params := ch.params, inLocus := ch.inLocus, outLocus := emitLoc,
                sourceTag := vr.run.sourceTag }]
        else [];
      have res := OGMR.vrSettleOutChAt (OGMR.traceAdapter adp) vr targetChId dTau;
      (∃ sUnh,
          res.world.snd =
              vr.world.snd ++ [stepEv] ++
                    OGMR.outStepDiagEvents ch.channelId p.budget rep ++
                  sUnh ++
                closeEvs ∧
            (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                ev ∈ OGMR.outStepDiagEvents ch.channelId p.budget rep →
                  ev.isDiagnostic = true) ∧
              ∀ (ev : OGMR.CallbackEvent nM nC Locus),
                ev ∈ sUnh → ev.isUnhEvent = true ∧ ev.isConceptStep = false) ∧
        res.run.outChannels = pre ++ q.chNext :: suf ∧
          q.chNext.inLocus = ch.inLocus ∧
            q.chNext.effOutLocus = emitLoc ∧
              q.chNext.closed = (p.isPulse || rep.shouldClose) ∧
                (res.run.ledger ch.measureId).absorbed =
                  (vr.run.ledger ch.measureId).absorbed + q.consumed
```

</details>

<a id="proof-lifecycle_firewall"></a>
#### 不可拒收终端耗散汇、状态守卫与越界钳制

**主 Lean 4 声明**：`OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| 终端耗散汇返回值无关性 | `OGMR.engine_unhandled_unrefusable_firewall` |
| 离散终端耗散单事件轨迹 | `OGMR.engine_emitUnhandled_discrete_exact_trace` |
| 持久耗散汇合并刷新 | `OGMR.engine_flushPersistentUnhandled_firewall_and_trace` |
| 漏出与丢弃的 `unhandled` 记账 | `OGMR.engine_unhandled_entry_ledger_exact` |
| 状态校验与终态拒绝 | `OGMR.engine_status_checks_exact` |
| 转换损耗的有效时长 | `OGMR.engine_conversion_terminal_trace` |
| 路由余量与微尘截断的有效时长 | `OGMR.engine_router_terminal_trace` |
| 受阻 `OUT` 输入与终端信道复用 | `OGMR.engine_blocked_feed_trace` |
| 受阻 `OUT` 优先于微尘截断 | `OGMR.engine_blocked_pending_trace` |
| 位置隔离（`inLocus ⊥ outLocus`） | `OGMR.engine_out_locus_fiber_isolation` |
| 命中增益归一化与比值不变 | `OGMR.engine_normalizeMatches_ratio_exact` |
| Stage 1 `IN` 供给钳制与流入记账 | `OGMR.engine_stepInChannel_supply_clamped` |
| `BANDWIDTH_CLAMPED` 触发条件 | `OGMR.engine_diag_bandwidthClamped_on_open` |
| `SUPPLIED_CLAMPED` 触发条件 | `OGMR.engine_diag_suppliedClamped_on_inStep` |
| `ACTIVATION_LIMIT_HIT` 触发条件 | `OGMR.engine_diag_activationLimitHit_iff` |
| `OUT` 步进两项钳制诊断条件 | `OGMR.engine_diag_outStep_consumed_and_matchGain_exact` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick</code> + 16 条性质定理）</summary>

```lean
theorem OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg W Locus),
    (OGMR.MetaTheorems.flushedUnhandledChannels vr.run).Nodup ∧
      (∀ (w0 : W) (initLocus : Locus) (tag runId : Nat),
          OGMR.UnhandledNonneg (OGMR.createRunCore cg w0 initLocus tag runId).run) ∧
        (OGMR.UnhandledNonneg (OGMR.vrFlushPersistentUnhandled adp vr).run ∧
            ∀ (u : OGMR.UnhandledChState nM Locus),
              u ∈ (OGMR.vrFlushPersistentUnhandled adp vr).run.unhandledChs →
                (!u.closed) = true → u.pendingAmt = 0) ∧
          ∀ (clex : OGMR.CompiledLexicon nM nC) (cfg : OGMR.RunConfig) (dTau : Rat),
            OGMR.UnhandledNonneg (OGMR.stepRunCore clex cg adp cfg vr dTau).run
```

```lean
theorem OGMR.engine_unhandled_unrefusable_firewall :
  ∀ {nM nC : Nat} {W1 W2 Locus : Type} (adp1 : OGMR.Adapter nM nC W1 Locus) (w1 : W1)
    (adp2 : OGMR.Adapter nM nC W2 Locus) (w2 : W2) (nextId : OGMR.ChannelId)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat)
    (locus : Locus) (persistKey : Option OGMR.UnhandledKey) (srcTag : optParam Nat 0),
    have r1 := OGMR.emitUnhandled adp1 w1 nextId chs m dTau amt locus persistKey srcTag;
    have r2 := OGMR.emitUnhandled adp2 w2 nextId chs m dTau amt locus persistKey srcTag;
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

```lean
theorem OGMR.engine_emitUnhandled_discrete_exact_trace :
  ∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (tr : List (OGMR.CallbackEvent nM nC Locus)) (nextId : OGMR.ChannelId)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat),
    0 < amt →
      ∀ (locus : Locus) (srcTag : Nat),
        have eu :=
          OGMR.emitUnhandled (OGMR.traceAdapter adp) (w, tr) nextId chs m dTau amt locus
            none srcTag;
        eu.fst.snd =
            tr ++
              [OGMR.CallbackEvent.outChannelPulse
                  { channelId := nextId, measureId := m, conceptId := none, budget := amt,
                    inLocus := locus, outLocus := locus, sourceTag := srcTag }] ∧
          eu.snd.fst = nextId + 1 ∧ eu.snd.snd = chs
```

```lean
theorem OGMR.engine_flushPersistentUnhandled_firewall_and_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W1 W2 Locus : Type}
    (adp1 : OGMR.Adapter nM nC W1 Locus) (vr1 : OGMR.VerifiedRun cg W1 Locus)
    (adp2 : OGMR.Adapter nM nC W2 Locus) (vr2 : OGMR.VerifiedRun cg W2 Locus),
    vr1.run = vr2.run →
      ∀ (adpT : OGMR.Adapter nM nC W1 Locus)
        (vrT : OGMR.VerifiedRun cg (W1 × List (OGMR.CallbackEvent nM nC Locus)) Locus),
        (OGMR.vrFlushPersistentUnhandled adp1 vr1).run =
            (OGMR.vrFlushPersistentUnhandled adp2 vr2).run ∧
          (OGMR.vrFlushPersistentUnhandled (OGMR.traceAdapter adpT) vrT).world.snd =
              vrT.world.snd ++
                OGMR.flushUnhandledStepEvents vrT.run.sourceTag vrT.run.unhandledChs ∧
            ∀ (ev : OGMR.CallbackEvent nM nC Locus),
              ev ∈ OGMR.flushUnhandledStepEvents vrT.run.sourceTag vrT.run.unhandledChs →
                ev.isStep = true ∧
                  ev.isOpen = false ∧ ev.isClose = false ∧ ev.isConceptStep = false
```

```lean
theorem OGMR.engine_unhandled_entry_ledger_exact :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    (∀ (v : Fin nCV) (delta dTau : Rat) (isCont : Bool),
        have d := OGMR.fclamp delta 0 (vr.run.nodeAcc v);
        0 < d →
          ((OGMR.vrLeakNode adp vr v delta dTau isCont).run.ledger
                (cg.nodes v).measure).unhandled =
            (vr.run.ledger (cg.nodes v).measure).unhandled + d) ∧
      ∀ (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
        (ht : vr.run.pendingTokens = t :: ts) (dTau : Rat)
        (pKey : Option OGMR.UnhandledKey),
        ((OGMR.vrDropHeadUnhandled adp vr t ts ht dTau pKey).run.ledger
              t.measureId).unhandled =
          (vr.run.ledger t.measureId).unhandled + t.amount
```

```lean
theorem OGMR.engine_status_checks_exact :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus),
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
          (vr.run.status ≠ OGMR.RunStatus.active →
            (∀ (dTau : Rat),
                0 ≤ dTau →
                  OGMR.stepRunChecked clex cg adp cfg vr dTau =
                    Except.error OGMR.ApiStatus.invalidState) ∧
              OGMR.cancelRunChecked cg adp vr = Except.error OGMR.ApiStatus.invalidState)
```

```lean
theorem OGMR.engine_conversion_terminal_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L)
    (t : OGMR.Token nM nCV L) (ts : List (OGMR.Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (e : OGMR.ConvEdge nM Rat)
    (hm : t.measureId = e.u) (avail : Rat),
    OGMR.TokenTerminalTrace adp vr
      (OGMR.vrConvertHeadHop (OGMR.traceAdapter adp) vr e avail ⋯) t avail
      (OGMR.fclamp e.loss 0 1 * t.amount)
      (OGMR.UnhandledKey.convLoss (↑t.targetNode) (↑e.u) (↑e.v) t.streamKey)
```

```lean
theorem OGMR.engine_router_terminal_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type}
    (adp : OGMR.Adapter nM nC W L)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L)
    (t : OGMR.Token nM nCV L) (ts : List (OGMR.Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (avail eps : Rat),
    have dust :=
      decide (t.zeroHops ≥ nCV) && decide (eps > 0) &&
        decide (t.amount < eps * t.refScale);
    have spill :=
      if dust = true then t.amount
      else (OGMR.allocateEdges (OGMR.coreOutEdges cg t.targetNode) t.amount).snd;
    OGMR.TokenTerminalTrace adp vr
      (OGMR.vrRouteHeadInternal (OGMR.traceAdapter adp) vr avail eps ⋯) t avail spill
      (OGMR.UnhandledKey.routerSpill (↑t.targetNode) t.streamKey)
```

```lean
theorem OGMR.engine_blocked_feed_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (adp : OGMR.Adapter nM nC W L)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L)
    (t : OGMR.Token nM nCV L) (ts : List (OGMR.Token nM nCV L))
    (ht : vr.run.pendingTokens = t :: ts) (cid : Fin nC) (ps : List Rat)
    (bw : OGMR.Bandwidth Rat) (tick : Rat),
    t.blockedAt t.targetNode = true →
      have res := OGMR.vrFeedHeadToOutCh (OGMR.traceAdapter adp) vr ⋯ cid ps bw tick;
      res = OGMR.vrDropBlockedOutHead (OGMR.traceAdapter adp) vr t ts ht tick ∧
        res.run.outChannels = vr.run.outChannels ∧
          res.run.pendingTokens = ts ∧
            OGMR.TokenTerminalTrace adp vr res t (OGMR.fmin t.remDt tick) t.amount
              (OGMR.UnhandledKey.restSpill (↑t.targetNode) t.streamKey)
```

```lean
theorem OGMR.engine_blocked_pending_trace :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W L : Type} [inst : DecidableEq L]
    (clex : OGMR.CompiledLexicon nM nC) (adp : OGMR.Adapter nM nC W L)
    (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC L)) L) (tick : Rat)
    (fuel : Nat) (defer : Option (List Nat)) (t : OGMR.Token nM nCV L)
    (ts : List (OGMR.Token nM nCV L))
    (ht : (OGMR.vrPromoteCascadeReady cg cfg defer tick vr).run.pendingTokens = t :: ts)
    (cid : Fin nC) (ps : List Rat) (bw : OGMR.Bandwidth Rat),
    cg.nodes t.targetNode = OGMR.CoreNode.worldOut t.measureId cid ps bw →
      (OGMR.coalesceHeadTokens cg t ts).fst.blockedAt t.targetNode = true →
        let vp := OGMR.vrPromoteCascadeReady cg cfg defer tick vr;
        have vc := OGMR.vrCoalesceWithHead cg vp t ts ht;
        have x := (OGMR.coalesceHeadTokens cg t ts).fst;
        have xs := (OGMR.coalesceHeadTokens cg t ts).snd;
        ∃ res,
          OGMR.vrResolvePendingStep clex (OGMR.traceAdapter adp) cfg vr tick fuel defer =
              Sum.inr (res, fuel) ∧
            res.run.outChannels = vc.run.outChannels ∧
              res.run.pendingTokens = xs ∧
                OGMR.TokenTerminalTrace adp vc res x (OGMR.fmin x.remDt tick) x.amount
                  (OGMR.UnhandledKey.restSpill (↑t.targetNode) x.streamKey)
```

```lean
theorem OGMR.engine_out_locus_fiber_isolation :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat) (cid : OGMR.ChannelId),
    (∀ (srcTag : Nat) (initLoc : Locus)
        (acc : W × List (OGMR.InChState nM nCV Locus) × OGMR.ChannelId)
        (p : OGMR.InEntryDef nM nCV),
        List.map OGMR.InChState.inLocus
            (OGMR.openAutoInStep adp srcTag initLoc acc p).snd.fst =
          List.map OGMR.InChState.inLocus acc.snd.fst ++ [initLoc]) ∧
      List.map OGMR.InChState.inLocus (OGMR.stepInChOne adp dt vr cid).run.inChannels =
          List.map OGMR.InChState.inLocus vr.run.inChannels ∧
        List.map OGMR.OutChState.inLocus
              (OGMR.vrSettleOutChAt adp vr cid dt).run.outChannels =
            List.map OGMR.OutChState.inLocus vr.run.outChannels ∧
          ∀ (w w' : W) (t : OGMR.Token nM nCV Locus) (tickDt : Rat)
            (cs cs' : List (OGMR.OutChState nM nC nCV Locus)) (hitId : OGMR.ChannelId),
            OGMR.refillOutCh adp w t tickDt cs = some (w', cs', hitId) →
              List.map OGMR.OutChState.outLocus cs' =
                  List.map OGMR.OutChState.outLocus cs ∧
                List.map OGMR.OutChState.hasCustomOutLocus cs' =
                    List.map OGMR.OutChState.hasCustomOutLocus cs ∧
                  List.map
                      (fun c =>
                        if c.hasCustomOutLocus = true then some c.effOutLocus else none)
                      cs' =
                    List.map
                      (fun c =>
                        if c.hasCustomOutLocus = true then some c.effOutLocus else none)
                      cs
```

```lean
theorem OGMR.engine_normalizeMatches_ratio_exact :
  ∀ {Locus : Type} (ms : List (OGMR.MatchReport Locus)),
    (OGMR.normalizeMatches ms).length = ms.length ∧
      (OGMR.sumList (List.map (fun r => OGMR.clampNonneg r.gain) ms) ≤ 1 →
          ∀ (i : Nat) (hi : i < ms.length),
            (OGMR.normalizeMatches ms)[i].gain = OGMR.clampNonneg ms[i].gain) ∧
        ∀ (i j : Nat) (hi : i < ms.length) (hj : j < ms.length),
          0 ≤ ms[i].gain →
            0 ≤ ms[j].gain →
              (OGMR.normalizeMatches ms)[i].gain * ms[j].gain =
                (OGMR.normalizeMatches ms)[j].gain * ms[i].gain
```

```lean
theorem OGMR.engine_stepInChannel_supply_clamped :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat),
    (∀ (cid : OGMR.ChannelId) (ch : OGMR.InChState nM nCV Locus),
        List.find? (fun c => decide (c.channelId = cid ∧ (!c.closed) = true))
              vr.run.inChannels =
            some ch →
          have dtPos := OGMR.clampNonneg dt;
          have budget :=
            if dtPos ≤ 0 then OGMR.Bandwidth.finite 0
            else
              match OGMR.clampBandwidth ch.bandwidth with
              | OGMR.Bandwidth.infinite => OGMR.Bandwidth.infinite
              | OGMR.Bandwidth.finite b => OGMR.Bandwidth.finite (b * dtPos);
          have stepInfo :=
            { channelId := ch.channelId, measureId := ch.measureId, dTau := dtPos,
              budget := budget, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
              sourceTag := vr.run.sourceTag };
          have rep := (adp.inChannelStep vr.world stepInfo).snd;
          have supplied :=
            match budget with
            | OGMR.Bandwidth.infinite => OGMR.clampNonneg rep.supply
            | OGMR.Bandwidth.finite cap => OGMR.fclamp rep.supply 0 cap;
          have res := OGMR.stepInChOne adp dt vr cid;
          0 ≤ supplied ∧
            (∀ (cap : Rat), budget = OGMR.Bandwidth.finite cap → supplied ≤ cap) ∧
              (dt ≤ 0 → budget = OGMR.Bandwidth.finite 0 ∧ supplied = 0) ∧
                (rep.supply ≤ 0 → supplied = 0) ∧
                  (supplied = 0 → res.run.pendingTokens = vr.run.pendingTokens) ∧
                    (0 < supplied →
                        ∃ tok,
                          res.run.pendingTokens = tok :: vr.run.pendingTokens ∧
                            tok.targetNode = ch.targetNode ∧
                              tok.measureId = ch.measureId ∧
                                tok.amount = supplied ∧
                                  tok.locus = rep.newOutLocus.getD ch.effOutLocus ∧
                                    tok.streamKey = OGMR.StreamKey.inCh ch.channelId ∧
                                      tok.isContinuous = true ∧
                                        tok.remDt = dtPos ∧ tok.spanDt = dtPos) ∧
                      ∀ (m : Fin nM),
                        (res.run.ledger m).inflow =
                          (vr.run.ledger m).inflow +
                            if m = ch.measureId then supplied else 0) ∧
      ∀ (m : Fin nM),
        (vr.run.ledger m).inflow ≤ ((OGMR.vrStepInChannels adp vr dt).run.ledger m).inflow
```

```lean
theorem OGMR.engine_diag_bandwidthClamped_on_open :
  ∀ {nM nC nCV : Nat} {W Locus : Type} [inst : DecidableEq Locus]
    (adp : OGMR.Adapter nM nC W Locus) (w : W),
    (∀ (srcTag : Nat) (initLoc : Locus) (chs : List (OGMR.InChState nM nCV Locus))
        (cid : OGMR.ChannelId) (entry : OGMR.InEntryDef nM nCV),
        have openInfo :=
          { channelId := cid, measureId := entry.measure,
            topologyBandwidth := entry.topoB, inLocus := initLoc, sourceTag := srcTag };
        have rep := (adp.inChannelOpen w openInfo).snd;
        have res :=
          OGMR.openAutoInStep (OGMR.diagRecorderAdapter adp) srcTag initLoc
            ((w, []), chs, cid) entry;
        (res.fst.snd =
            match rep.bandwidth with
            | OGMR.Bandwidth.infinite => []
            | OGMR.Bandwidth.finite b =>
              if b < 0 then
                [{ code := OGMR.DiagnosticCode.bandwidthClamped, channelId := cid,
                    reported := b }]
              else []) ∧
          (∀ (d : OGMR.Diagnostic),
              d ∈ res.fst.snd ↔
                ∃ b,
                  rep.bandwidth = OGMR.Bandwidth.finite b ∧
                    b < 0 ∧
                      d =
                        { code := OGMR.DiagnosticCode.bandwidthClamped, channelId := cid,
                          reported := b }) ∧
            ∃ ch,
              res.snd.fst = chs ++ [ch] ∧
                ch.bandwidth = OGMR.clampBandwidth rep.bandwidth ∧
                  ∀ (b : Rat),
                    rep.bandwidth = OGMR.Bandwidth.finite b →
                      b < 0 → ch.bandwidth = OGMR.Bandwidth.finite 0) ∧
      ∀ (cg : OGMR.CoreGraph nM nC nCV)
        (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus)
        (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
        (conceptId : Fin nC) (params : List Rat) (topoB : OGMR.Bandwidth Rat)
        (tickDt : Rat),
        vr.world = (w, []) →
          OGMR.refillOutCh adp w t tickDt vr.run.outChannels = none →
            have cid := vr.run.nextChannelId;
            have fk :=
              if t.isContinuous = true then OGMR.FlowKind.continuous
              else OGMR.FlowKind.pulse;
            have pLoc :=
              OGMR.resolvePoolLocus adp w t.locus none (OGMR.tokenWeightedLoci t);
            have openInfo :=
              { channelId := cid, flowKind := fk, measureId := t.measureId,
                conceptId := conceptId, params := params, topologyBandwidth := topoB,
                inLocus := pLoc.snd, sourceTag := vr.run.sourceTag };
            have rep := (adp.outChannelOpen pLoc.fst openInfo).snd;
            have res :=
              OGMR.vrFeedHeadToOutChWorldRun (OGMR.diagRecorderAdapter adp) vr t ts
                conceptId params topoB tickDt;
            (res.fst.snd =
                match rep.bandwidth with
                | OGMR.Bandwidth.infinite => []
                | OGMR.Bandwidth.finite b =>
                  if b < 0 then
                    [{ code := OGMR.DiagnosticCode.bandwidthClamped, channelId := cid,
                        reported := b }]
                  else []) ∧
              (∀ (d : OGMR.Diagnostic),
                  d ∈ res.fst.snd ↔
                    ∃ b,
                      rep.bandwidth = OGMR.Bandwidth.finite b ∧
                        b < 0 ∧
                          d =
                            { code := OGMR.DiagnosticCode.bandwidthClamped,
                              channelId := cid, reported := b }) ∧
                ∃ ch,
                  res.snd.outChannels = vr.run.outChannels ++ [ch] ∧
                    ch.bandwidth = OGMR.clampBandwidth rep.bandwidth ∧
                      ∀ (b : Rat),
                        rep.bandwidth = OGMR.Bandwidth.finite b →
                          b < 0 → ch.bandwidth = OGMR.Bandwidth.finite 0
```

```lean
theorem OGMR.engine_diag_suppliedClamped_on_inStep :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus)
    (ch : OGMR.InChState nM nCV Locus) (dTau : Rat),
    vr.world = (w, []) →
      vr.run.inChannels = [ch] →
        ch.closed = false →
          have dt := OGMR.clampNonneg dTau;
          have budget :=
            if dt ≤ 0 then OGMR.Bandwidth.finite 0
            else
              match OGMR.clampBandwidth ch.bandwidth with
              | OGMR.Bandwidth.infinite => OGMR.Bandwidth.infinite
              | OGMR.Bandwidth.finite b => OGMR.Bandwidth.finite (b * dt);
          have rep :=
            (adp.inChannelStep w
                { channelId := ch.channelId, measureId := ch.measureId, dTau := dt,
                  budget := budget, inLocus := ch.inLocus, outLocus := ch.effOutLocus,
                  sourceTag := vr.run.sourceTag }).snd;
          (OGMR.vrStepInChannels (OGMR.diagRecorderAdapter adp) vr dTau).world.snd =
            match budget with
            | OGMR.Bandwidth.infinite =>
              if rep.supply < 0 then
                [{ code := OGMR.DiagnosticCode.suppliedClamped, channelId := ch.channelId,
                    reported := rep.supply }]
              else []
            | OGMR.Bandwidth.finite cap =>
              if rep.supply < 0 ∨ rep.supply > cap then
                [{ code := OGMR.DiagnosticCode.suppliedClamped, channelId := ch.channelId,
                    reported := rep.supply, clamped := OGMR.fclamp rep.supply 0 cap }]
              else []
```

```lean
theorem OGMR.engine_diag_activationLimitHit_iff :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (se : List Nat) (dt : Rat)
    (ff : Nat) (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus),
    have res := OGMR.vrEmitMaxActDiag (OGMR.diagRecorderAdapter adp) cfg se dt ff vr;
    have lim := ↑cfg.maxActivationsPerStep;
    have hit := ff = 0 ∧ OGMR.hasUnfinishedWork cg vr.run se dt = true;
    (res.snd = true ↔ hit) ∧
      (res.fst.world.snd =
            vr.world.snd ++
              [{ code := OGMR.DiagnosticCode.activationLimitHit,
                  channelId := OGMR.ChannelId.none, reported := lim, clamped := lim }] ↔
          hit) ∧
        (res.snd = false → res.fst.world.snd = vr.world.snd)
```

```lean
theorem OGMR.engine_diag_outStep_consumed_and_matchGain_exact :
  ∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (isPulse : Bool) (cid : OGMR.ChannelId) (m0 : Fin nM) (cId : Fin nC)
    (params : List Rat) (dt budget wFlow : Rat) (inLoc outLoc : Locus) (srcTag : Nat),
    have rep :=
      if isPulse = true then
        (adp.outChannelPulse w
            { channelId := cid, measureId := m0, conceptId := some cId, params := params,
              budget := budget, flowWeight := wFlow, inLocus := inLoc, outLocus := outLoc,
              sourceTag := srcTag }).snd
      else
        (adp.outChannelStream w
            { channelId := cid, measureId := m0, conceptId := some cId, params := params,
              dTau := dt, budget := budget, flowWeight := wFlow, inLocus := inLoc,
              outLocus := outLoc, sourceTag := srcTag }).snd;
    have matchHasNeg := rep.matchList.any fun r => decide (r.gain < 0);
    have matchPosSum :=
      OGMR.sumList (List.map (fun r => OGMR.clampNonneg r.gain) rep.matchList);
    have dCons :=
      if (decide (rep.consumed < 0) || decide (rep.consumed > budget)) = true then
        [{ code := OGMR.DiagnosticCode.consumedClamped, channelId := cid,
            reported := rep.consumed, clamped := OGMR.fclamp rep.consumed 0 budget }]
      else [];
    have dMatch :=
      if (matchHasNeg || decide (matchPosSum > 1)) = true then
        [{ code := OGMR.DiagnosticCode.matchGainClamped, channelId := cid,
            reported := matchPosSum, clamped := OGMR.fclamp matchPosSum 0 1 }]
      else [];
    (OGMR.vrCallOutStep (OGMR.diagRecorderAdapter adp) (w, []) isPulse cid m0 cId params
            dt budget wFlow inLoc outLoc srcTag).fst.snd =
      dCons ++ dMatch
```

</details>

### 3.3 Tier 2 — 抽象接口（`interface.zh-CN.md`）

<a id="proof-iface_multirun"></a>
#### 多执行实例上下文与并发隔离

**主 Lean 4 声明**：`OGMR.ApiContract.MultiRunContext` (结构)

| 性质 | Lean 4 定理 |
|---|---|
| 创建与销毁不触发回调 | `OGMR.ApiContract.api_createRun_and_releaseRun_zero_callbacks` |
| 跨执行实例状态隔离与终态守卫 | `OGMR.ApiContract.api_stepRun_preserves_all_runInv_and_contextInv` |
| `Execution.GetState` 状态查询 | `OGMR.ApiContract.api_runGetState_exact` |
| 控制调用守卫优先级 | `OGMR.ApiContract.api_stepRun_cancelRun_guards_complete` |

<details>
<summary>Lean 4 签名（结构 <code>OGMR.ApiContract.MultiRunContext</code> + 4 条性质定理）</summary>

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

<a id="proof-iface_lexicon_builder"></a>
#### 多源词典构建、菱形导入与编译

**主 Lean 4 声明**：`OGMR.lexiconBuilder_import_and_build_sound` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| 构建器状态码优先级与校验委托 | `OGMR.builders_status_matrix_sound` |
| 构建器 `Clear` 重置与单调上下文 ID | `OGMR.builders_clear_preserves_inv` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.lexiconBuilder_import_and_build_sound</code> + 2 条性质定理）</summary>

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
                  (∀ (c : OGMR.RawConceptDef),
                      c ∈ b.concepts →
                        ∃ j,
                          res.cIds j = c.id ∧
                            (res.clex.lexicon.concepts j).name = c.name ∧
                              List.map res.mIds
                                    (res.clex.lexicon.concepts j).allowedMeasures =
                                  c.allowedMeasures ∧
                                (res.clex.lexicon.concepts j).params = c.params ∧
                                  (res.clex.lexicon.concepts j).valid = true) ∧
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
      (∀ (alloc : OGMR.ContextIdAlloc) (b : OGMR.LexiconBuilderState) (name : String)
          (allowedMeasureIds : List Nat) (params : List OGMR.ParamRange),
          alloc.contextId ≠ b.contextId ∨
              name.isEmpty = true ∨
                (allowedMeasureIds.any fun mid => decide (mid = 0)) = true ∨
                  allowedMeasureIds.eraseDups.length ≠ allowedMeasureIds.length ∨
                    params.all OGMR.ParamRange.valid = false ∨
                      OGMR.uniqueNonEmptyParamNames params = false →
            OGMR.lexiconBuilderAddConcept alloc b name allowedMeasureIds params =
              Except.error OGMR.ApiStatus.invalidArgument) ∧
        (∀ (alloc : OGMR.ContextIdAlloc) (b : OGMR.LexiconBuilderState) (name : String)
            (allowedMeasureIds : List Nat) (params : List OGMR.ParamRange),
            alloc.contextId = b.contextId →
              name.isEmpty = false →
                (allowedMeasureIds.any fun mid => decide (mid = 0)) = false →
                  allowedMeasureIds.eraseDups.length = allowedMeasureIds.length →
                    params.all OGMR.ParamRange.valid = true →
                      OGMR.uniqueNonEmptyParamNames params = true →
                        (allowedMeasureIds.all fun mid =>
                              b.measures.any fun m => decide (m.id = mid)) =
                            false →
                          OGMR.lexiconBuilderAddConcept alloc b name allowedMeasureIds
                              params =
                            Except.error OGMR.ApiStatus.notFound) ∧
          (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC)
              (desc : OGMR.RawNodeDesc nM nC),
              OGMR.validNodeBasic desc.threshold desc.leak = false →
                OGMR.patternBuilderAddNode pb desc =
                  Except.error OGMR.ApiStatus.invalidArgument) ∧
            (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC) (m : Fin nM)
                (leak : Rat),
                0 ≤ leak →
                  OGMR.patternBuilderAddNode pb { measureId := some m, leak := leak } =
                    Except.ok
                      ({ clex := pb.clex,
                          nodes := pb.nodes ++ [{ measure := m, leak := leak }],
                          edges := pb.edges },
                        pb.nodes.length + 1)) ∧
              (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC) (c : Fin nC)
                  (cm : Fin nM) (ps : List Rat) (th lk : Rat),
                  OGMR.validNodeBasic th lk = true →
                    ps.length = (pb.clex.lexicon.concepts c).params.length →
                      (pb.clex.lexicon.concepts c).allowedMeasures = [cm] →
                        OGMR.patternBuilderAddNode pb
                            { conceptId := some c, params := ps, threshold := th,
                              leak := lk } =
                          Except.ok
                            ({ clex := pb.clex,
                                nodes :=
                                  pb.nodes ++
                                    [{ measure := cm, threshold := th, leak := lk,
                                        conceptId := some c, params := ps }],
                                edges := pb.edges },
                              pb.nodes.length + 1)) ∧
                (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC) (c : Fin nC)
                    (ps : List Rat) (th lk : Rat),
                    (pb.clex.lexicon.concepts c).uniqueMeasure = none →
                      OGMR.patternBuilderAddNode pb
                          { conceptId := some c, params := ps, threshold := th,
                            leak := lk } =
                        Except.error OGMR.ApiStatus.invalidArgument) ∧
                  (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC) (c : Fin nC)
                      (m : Fin nM) (ps : List Rat) (th lk : Rat),
                      (pb.clex.lexicon.concepts c).acceptsMeasure m = false →
                        OGMR.patternBuilderAddNode pb
                            { measureId := some m, conceptId := some c, params := ps,
                              threshold := th, leak := lk } =
                          Except.error OGMR.ApiStatus.invalidArgument) ∧
                    (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC) (c : Fin nC)
                        (m : Fin nM) (ps : List Rat) (th lk : Rat),
                        OGMR.validNodeBasic th lk = true →
                          ps.length = (pb.clex.lexicon.concepts c).params.length →
                            (pb.clex.lexicon.concepts c).acceptsMeasure m = true →
                              OGMR.patternBuilderAddNode pb
                                  { measureId := some m, conceptId := some c,
                                    params := ps, threshold := th, leak := lk } =
                                Except.ok
                                  ({ clex := pb.clex,
                                      nodes :=
                                        pb.nodes ++
                                          [{ measure := m, threshold := th, leak := lk,
                                              conceptId := some c, params := ps }],
                                      edges := pb.edges },
                                    pb.nodes.length + 1)) ∧
                      (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC)
                          (ch : OGMR.RawChannelDesc),
                          ch.fromNodeId = 0 ∨
                              ch.toNodeId = 0 ∨
                                OGMR.validChannelWeight ch.weight = false ∨
                                  OGMR.validAuthoringBandwidth ch.bandwidth = false →
                            OGMR.patternBuilderAddChannel pb ch =
                              Except.error OGMR.ApiStatus.invalidArgument) ∧
                        (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC)
                            (ch : OGMR.RawChannelDesc),
                            ch.fromNodeId ≠ 0 →
                              ch.toNodeId ≠ 0 →
                                OGMR.validChannelWeight ch.weight = true →
                                  OGMR.validAuthoringBandwidth ch.bandwidth = true →
                                    ch.fromNodeId > pb.nodes.length ∨
                                        ch.toNodeId > pb.nodes.length →
                                      OGMR.patternBuilderAddChannel pb ch =
                                        Except.error OGMR.ApiStatus.notFound) ∧
                          (∀ {nM nC : Nat} (pb pb' : OGMR.PatternBuilderState nM nC)
                              (ch : OGMR.RawChannelDesc),
                              OGMR.patternBuilderAddChannel pb ch = Except.ok pb' →
                                pb'.edges =
                                    pb.edges ++
                                      [{ fromNodeId := ch.fromNodeId,
                                          exitKind := ch.exitKind,
                                          toNodeId := ch.toNodeId, weight := ch.weight,
                                          bandwidth :=
                                            OGMR.normalizeAuthoringBandwidth
                                              ch.bandwidth }] ∧
                                  OGMR.validInternalBandwidth
                                        (OGMR.normalizeAuthoringBandwidth ch.bandwidth) =
                                      true ∧
                                    (ch.bandwidth = OGMR.Bandwidth.finite 0 →
                                      OGMR.normalizeAuthoringBandwidth ch.bandwidth =
                                        OGMR.Bandwidth.infinite)) ∧
                            (∀ {nM1 nC1 nM2 nC2 nV : Nat}
                                (cb : OGMR.GraphBuilderState nM2 nC2) (srcCtx : Nat)
                                (pat : OGMR.Pattern nM1 nC1 nV)
                                (eM : Fin nM1 → Option (Fin nM2))
                                (eC : Fin nC1 → Option (Fin nC2)),
                                cb.contextId ≠ srcCtx →
                                  OGMR.graphBuilderAddInstance cb srcCtx pat eM eC =
                                    Except.error OGMR.ApiStatus.invalidArgument) ∧
                              (∀ {nM nC : Nat} (cb : OGMR.GraphBuilderState nM nC)
                                  (w : OGMR.GraphChannelDesc),
                                  w.fromInstanceId = 0 ∨
                                      w.fromNodeId = 0 ∨
                                        w.toInstanceId = 0 ∨
                                          w.toNodeId = 0 ∨
                                            OGMR.validChannelWeight w.weight = false ∨
                                              OGMR.validAuthoringBandwidth w.bandwidth =
                                                false →
                                    OGMR.graphBuilderAddChannel cb w =
                                      Except.error OGMR.ApiStatus.invalidArgument) ∧
                                (∀ {nM nC : Nat} (cb cb' : OGMR.GraphBuilderState nM nC)
                                    (w : OGMR.GraphChannelDesc),
                                    OGMR.graphBuilderAddChannel cb w = Except.ok cb' →
                                      cb'.wires =
                                          cb.wires ++
                                            [{ fromInstanceId := w.fromInstanceId,
                                                fromNodeId := w.fromNodeId,
                                                exitKind := w.exitKind,
                                                toInstanceId := w.toInstanceId,
                                                toNodeId := w.toNodeId,
                                                weight := w.weight,
                                                bandwidth :=
                                                  OGMR.normalizeAuthoringBandwidth
                                                    w.bandwidth }] ∧
                                        OGMR.validInternalBandwidth
                                              (OGMR.normalizeAuthoringBandwidth
                                                w.bandwidth) =
                                            true ∧
                                          (w.bandwidth = OGMR.Bandwidth.finite 0 →
                                            OGMR.normalizeAuthoringBandwidth w.bandwidth =
                                              OGMR.Bandwidth.infinite)) ∧
                                  ∀ {nM nC : Nat} (cb : OGMR.GraphBuilderState nM nC)
                                    (cg :
                                      OGMR.CoreGraph nM nC
                                        (2 * OGMR.compTotalNodes cb.instances)),
                                    OGMR.graphBuilderBuild cb = Except.ok cg →
                                      OGMR.CoreGraphValid cg ∧
                                        OGMR.CoreGraphWellTyped cb.clex cg
```

```lean
theorem OGMR.builders_clear_preserves_inv :
  (∀ (alloc : OGMR.ContextIdAlloc) (b : OGMR.LexiconBuilderState),
      have b' := OGMR.lexiconBuilderClear b;
      b'.contextId = b.contextId ∧
        b'.measures = [] ∧
          b'.concepts = [] ∧
            b'.converts = [] ∧
              OGMR.WellFormedBuilder b' ∧
                OGMR.lexiconBuilderClear b' = b' ∧
                  (alloc.contextId = b.contextId →
                    ∀ (name : String),
                      name.isEmpty = false →
                        OGMR.lexiconBuilderAddMeasure alloc b' name =
                            Except.ok
                              ({ contextId := alloc.contextId,
                                  nextMeasureId := alloc.nextMeasureId + 1,
                                  nextConceptId := alloc.nextConceptId },
                                { contextId := b.contextId,
                                  measures :=
                                    [{ id := alloc.nextMeasureId, name := name }] },
                                alloc.nextMeasureId) ∧
                          OGMR.lexiconBuilderAddConcept alloc b' name [] [] =
                            Except.ok
                              ({ contextId := alloc.contextId,
                                  nextMeasureId := alloc.nextMeasureId,
                                  nextConceptId := alloc.nextConceptId + 1 },
                                { contextId := b.contextId,
                                  concepts :=
                                    [{ id := alloc.nextConceptId, name := name }] },
                                alloc.nextConceptId))) ∧
    (∀ {nM nC : Nat} (pb : OGMR.PatternBuilderState nM nC),
        have pb' := OGMR.patternBuilderClear pb;
        pb'.clex = pb.clex ∧
          pb'.nodes = [] ∧
            pb'.edges = [] ∧
              OGMR.patternBuilderClear pb' = pb' ∧
                ∀ (m : Fin nM) (th lk : Rat),
                  0 ≤ th →
                    0 ≤ lk →
                      OGMR.patternBuilderAddNode pb'
                          { measureId := some m, threshold := th, leak := lk } =
                        Except.ok
                          ({ clex := pb.clex,
                              nodes := [{ measure := m, threshold := th, leak := lk }] },
                            1)) ∧
      ∀ {nM nC : Nat} (cb : OGMR.GraphBuilderState nM nC),
        have cb' := OGMR.graphBuilderClear cb;
        cb'.contextId = cb.contextId ∧
          cb'.clex = cb.clex ∧
            cb'.instances = [] ∧
              cb'.wires = [] ∧
                OGMR.graphBuilderClear cb' = cb' ∧
                  ∀ {nV : Nat} (pat : OGMR.Pattern nM nC nV),
                    ∃ cb1,
                      OGMR.graphBuilderAddInstance cb' cb.contextId pat some some =
                          Except.ok (cb1, 1) ∧
                        cb1.instances.length = 1
```

</details>

<a id="proof-iface_composition"></a>
#### 构建器、模块化组合与置换不变性

**主 Lean 4 声明**：`OGMR.authoring_builder_and_composition_sound` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| Pattern 与独立 Graph 编译 | `OGMR.patternBuilderBuild_sound` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.authoring_builder_and_composition_sound</code> + 1 条性质定理）</summary>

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
                  (schedule : List ((W → W) × Rat)),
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

<a id="proof-iface_extension"></a>
#### 扩展与语法糖降阶契约

**主 Lean 4 声明**：`OGMR.extension_lowering_soundness` (定理)

<details>
<summary>Lean 4 签名（定理 <code>OGMR.extension_lowering_soundness</code>）</summary>

```lean
theorem OGMR.extension_lowering_soundness :
  ∀ {nM nC nV : Nat} {Ext : Type} (clex : OGMR.CompiledLexicon nM nC)
    (lowerExt : Ext → Option (OGMR.FlowGraph nM nC nV)) {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × Rat)),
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

<a id="proof-iface_json_codec"></a>
#### 类型化 JSON 互换与精确往返

**主 Lean 4 声明**：`OGMR.JsonLexicon` (结构)

| 性质 | Lean 4 定理 |
|---|---|
| Pattern JSON 向可执行 Graph 降阶 | `OGMR.json_pattern_graph_lowering_sound` |
| 词典 JSON 精确往返 | `OGMR.lexicon_json_roundtrip_complete` |
| Pattern JSON 精确往返 | `OGMR.pattern_json_roundtrip_complete` |
| 模块化 Graph JSON 解析与展平 | `OGMR.json_graph_lowering_sound` |
| 构建器 JSON 原子替换与回滚 | `OGMR.json_builder_load_atomic_sound` |

<details>
<summary>Lean 4 签名（结构 <code>OGMR.JsonLexicon</code> + 5 条性质定理）</summary>

```lean
structure OGMR.JsonLexicon where
  measures : List String
  conversions : List OGMR.JsonConversion
  concepts : List OGMR.JsonConcept
```

```lean
theorem OGMR.json_pattern_graph_lowering_sound :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (j : OGMR.JsonPattern)
    (cg : OGMR.CoreGraph nM nC (2 * nV)),
    OGMR.lowerJsonPatternGraph clex j = Except.ok ⟨nV, cg⟩ →
      OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped clex cg
```

```lean
theorem OGMR.lexicon_json_roundtrip_complete :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC),
    ∃ clex',
      OGMR.lowerJsonLexicon (OGMR.exportJsonLexicon clex) = Except.ok ⟨nM, ⟨nC, clex'⟩⟩ ∧
        clex'.lexicon.measureNames = clex.lexicon.measureNames ∧
          clex'.lexicon.concepts = clex.lexicon.concepts ∧
            clex'.lexicon.converts = clex.lexicon.converts ∧ clex'.routes = clex.routes
```

```lean
theorem OGMR.pattern_json_roundtrip_complete :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV)
    (hv : OGMR.validatePattern clex g = true),
    OGMR.lowerJsonPattern clex (OGMR.exportJsonPattern clex g) = Except.ok ⟨nV, ⟨g, hv⟩⟩
```

```lean
theorem OGMR.json_graph_lowering_sound :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC)
    (extPats : List (String × OGMR.NamedCompiledPattern nM nC)) (jg : OGMR.JsonGraph)
    (cg : OGMR.CoreGraph nM nC (2 * nV)),
    OGMR.lowerJsonGraph clex extPats jg = Except.ok ⟨nV, cg⟩ →
      OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped clex cg
```

```lean
theorem OGMR.json_builder_load_atomic_sound :
  (∀ {S R : Type} (load : Except OGMR.JsonErrorCode (S × R)) (cur : S),
      (∀ (w : R) (s' : S),
          OGMR.atomicLoadStage load cur = (Except.ok w, s') → load = Except.ok (s', w)) ∧
        ∀ (e : OGMR.JsonErrorCode) (s' : S),
          OGMR.atomicLoadStage load cur = (Except.error e, s') → s' = cur) ∧
    (∀ (alloc : OGMR.ContextIdAlloc) (cur : OGMR.LexiconBuilderState)
        (j : OGMR.JsonLexicon),
        (∀ (alloc' : OGMR.ContextIdAlloc) (b' : OGMR.LexiconBuilderState),
            OGMR.lexiconBuilderLoadJsonStage alloc cur j = (Except.ok (), alloc', b') →
              b'.contextId = cur.contextId ∧
                OGMR.WellFormedBuilder b' ∧
                  alloc'.contextId = alloc.contextId ∧
                    alloc.nextMeasureId ≤ alloc'.nextMeasureId ∧
                      alloc.nextConceptId ≤ alloc'.nextConceptId ∧
                        ∃ nM nC lex clex,
                          OGMR.compileLexicon lex = some clex ∧
                            (alloc', b') =
                              OGMR.buildStagedLexicon cur.contextId alloc lex) ∧
          ∀ (e : OGMR.JsonErrorCode)
            (st' : OGMR.ContextIdAlloc × OGMR.LexiconBuilderState),
            OGMR.lexiconBuilderLoadJsonStage alloc cur j = (Except.error e, st') →
              st' = (alloc, cur)) ∧
      (∀ {nM nC : Nat} (cur : OGMR.PatternBuilderState nM nC) (j : OGMR.JsonPattern),
          (∀ (pb' : OGMR.PatternBuilderState nM nC),
              OGMR.patternBuilderLoadJsonStage cur j = (Except.ok (), pb') →
                pb'.clex = cur.clex ∧
                  ∃ nV g,
                    OGMR.validatePattern pb'.clex g = true ∧
                      pb' = OGMR.buildStagedPattern cur.clex g) ∧
            ∀ (e : OGMR.JsonErrorCode) (pb' : OGMR.PatternBuilderState nM nC),
              OGMR.patternBuilderLoadJsonStage cur j = (Except.error e, pb') →
                pb' = cur) ∧
        ∀ {nM nC : Nat} (cur : OGMR.GraphBuilderState nM nC)
          (extPats : List (String × OGMR.NamedCompiledPattern nM nC))
          (jg : OGMR.JsonGraph),
          (∀ (gb' : OGMR.GraphBuilderState nM nC),
              OGMR.graphBuilderLoadJsonStage cur extPats jg = (Except.ok (), gb') →
                gb'.contextId = cur.contextId ∧
                  gb'.clex = cur.clex ∧
                    ∃ cg,
                      OGMR.compileComposition gb'.clex
                            { instances := gb'.instances, wires := gb'.wires } =
                          some cg ∧
                        OGMR.graphBuilderBuild gb' = Except.ok cg ∧
                          OGMR.CoreGraphValid cg ∧ OGMR.CoreGraphWellTyped gb'.clex cg) ∧
            ∀ (e : OGMR.JsonErrorCode) (gb' : OGMR.GraphBuilderState nM nC),
              OGMR.graphBuilderLoadJsonStage cur extPats jg = (Except.error e, gb') →
                gb' = cur
```

</details>

<a id="proof-iface_reentrancy"></a>
#### 按执行实例非重入保护

**主 Lean 4 声明**：`OGMR.ApiContract.api_perRun_nonReentrancy_guard` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| 嵌套重入保护与作用域令牌过期 | `OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.ApiContract.api_perRun_nonReentrancy_guard</code> + 1 条性质定理）</summary>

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
                  Except.error OGMR.ApiStatus.reentrantCall) ∧
          (OGMR.ApiContract.withCallbackGuard ctx activeRunId body).activeCallbackRuns =
            ctx.activeCallbackRuns
```

```lean
theorem OGMR.ApiContract.api_guardedDispatch_reentrancy_and_scope_lifetime :
  ∀ {W Locus : Type} [inst : DecidableEq Locus]
    (ctx : OGMR.ApiContract.MultiRunContext W Locus),
    OGMR.ApiContract.ContextInv ctx →
      ∀ (runA runB : Nat) (outKind : OGMR.ApiContract.OutScopeKind)
        (conceptId : Option Nat),
        (∀ (onEnter : W → OGMR.ApiContract.OpenScopeToken Locus → W)
            (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
            (p2 : OGMR.ApiContract.CallbackProg W Locus)
            (f2 : OGMR.ApiContract.ScopeFrames Locus),
            have resOI := OGMR.ApiContract.dispatchOpenInFrame ctx runA onEnter body;
            have ctxG := OGMR.ApiContract.withCallbackGuard resOI.fst runB gBody;
            have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
            have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
            OGMR.ApiContract.ContextInv resOI.fst ∧
              OGMR.ApiContract.ContextInv ctxG ∧
                resOI.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                  resOI.fst.activeScopeIds = ctx.activeScopeIds ∧
                    resOI.fst.contextId = ctx.contextId ∧
                      ctx.nextScopeId < resOI.fst.nextScopeId ∧
                        resOI.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                          resOI.snd.snd.active = false ∧
                            (∀ (bw : OGMR.Bandwidth Rat),
                                OGMR.ApiContract.openScopeSetBandwidth resOI.snd.snd bw =
                                  Except.error OGMR.ApiStatus.invalidState) ∧
                              OGMR.ApiContract.openScopeClose resOI.snd.snd =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                (∀ (loc : Locus),
                                    OGMR.ApiContract.openScopeSetOutLocus resOI.snd.snd
                                        loc =
                                      Except.error OGMR.ApiStatus.invalidState) ∧
                                  ∀ (sid : Nat),
                                    ctx.nextScopeId ≤ sid →
                                      sid < resOI.fst.nextScopeId →
                                        OGMR.ApiContract.AllRetiredScopeOpsRejected
                                            resOI.fst sid ∧
                                          OGMR.ApiContract.AllRetiredScopeOpsRejected ctxG
                                              sid ∧
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                ctxEnter2 sid ∧
                                              OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                ctxExec2 sid) ∧
          (∀ (onEnter : W → Option (OGMR.ApiContract.OpenScopeToken Locus) → W)
              (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
              (p2 : OGMR.ApiContract.CallbackProg W Locus)
              (f2 : OGMR.ApiContract.ScopeFrames Locus),
              have resOO :=
                OGMR.ApiContract.dispatchOpenOutFrame ctx runA conceptId onEnter body;
              have ctxG := OGMR.ApiContract.withCallbackGuard resOO.fst runB gBody;
              have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
              have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
              OGMR.ApiContract.ContextInv resOO.fst ∧
                OGMR.ApiContract.ContextInv ctxG ∧
                  resOO.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                    resOO.fst.activeScopeIds = ctx.activeScopeIds ∧
                      resOO.fst.contextId = ctx.contextId ∧
                        ctx.nextScopeId < resOO.fst.nextScopeId ∧
                          resOO.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                            (conceptId = none →
                                resOO.snd.fst.bandwidth = OGMR.Bandwidth.infinite ∧
                                  resOO.snd.fst.newOutLocus = none ∧
                                    resOO.snd.fst.shouldClose = false ∧
                                      resOO.snd.snd = none) ∧
                              (∀ (tok : OGMR.ApiContract.OpenScopeToken Locus),
                                  resOO.snd.snd = some tok → tok.active = false) ∧
                                (∀ (bw : OGMR.Bandwidth Rat),
                                    OGMR.ApiContract.openScopeSetBandwidthOpt
                                        resOO.snd.snd bw =
                                      Except.error OGMR.ApiStatus.invalidState) ∧
                                  OGMR.ApiContract.openScopeCloseOpt resOO.snd.snd =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    (∀ (loc : Locus),
                                        OGMR.ApiContract.openScopeSetOutLocusOpt
                                            resOO.snd.snd loc =
                                          Except.error OGMR.ApiStatus.invalidState) ∧
                                      ∀ (sid : Nat),
                                        ctx.nextScopeId ≤ sid →
                                          sid < resOO.fst.nextScopeId →
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                resOO.fst sid ∧
                                              OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                  ctxG sid ∧
                                                OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxEnter2 sid ∧
                                                  OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxExec2 sid) ∧
            (∀ (onEnter : W → OGMR.ApiContract.InScopeToken Locus → W)
                (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
                (p2 : OGMR.ApiContract.CallbackProg W Locus)
                (f2 : OGMR.ApiContract.ScopeFrames Locus),
                have resIS := OGMR.ApiContract.dispatchInStepFrame ctx runA onEnter body;
                have ctxG := OGMR.ApiContract.withCallbackGuard resIS.fst runB gBody;
                have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
                have ctxExec2 := (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
                OGMR.ApiContract.ContextInv resIS.fst ∧
                  OGMR.ApiContract.ContextInv ctxG ∧
                    resIS.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                      resIS.fst.activeScopeIds = ctx.activeScopeIds ∧
                        resIS.fst.contextId = ctx.contextId ∧
                          ctx.nextScopeId < resIS.fst.nextScopeId ∧
                            resIS.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                              resIS.snd.snd.active = false ∧
                                (∀ (amt : Rat),
                                    OGMR.ApiContract.inScopeSupply resIS.snd.snd amt =
                                      Except.error OGMR.ApiStatus.invalidState) ∧
                                  OGMR.ApiContract.inScopeClose resIS.snd.snd =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    (∀ (loc : Locus),
                                        OGMR.ApiContract.inScopeSetOutLocus resIS.snd.snd
                                            loc =
                                          Except.error OGMR.ApiStatus.invalidState) ∧
                                      ∀ (sid : Nat),
                                        ctx.nextScopeId ≤ sid →
                                          sid < resIS.fst.nextScopeId →
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                resIS.fst sid ∧
                                              OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                  ctxG sid ∧
                                                OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxEnter2 sid ∧
                                                  OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxExec2 sid) ∧
              (∀ (onEnter : W → Option (OGMR.ApiContract.OutScopeToken Locus) → W)
                  (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
                  (p2 : OGMR.ApiContract.CallbackProg W Locus)
                  (f2 : OGMR.ApiContract.ScopeFrames Locus),
                  have resOS :=
                    OGMR.ApiContract.dispatchOutStepFrame ctx runA outKind conceptId
                      onEnter body;
                  have ctxG := OGMR.ApiContract.withCallbackGuard resOS.fst runB gBody;
                  have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
                  have ctxExec2 :=
                    (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
                  OGMR.ApiContract.ContextInv resOS.fst ∧
                    OGMR.ApiContract.ContextInv ctxG ∧
                      resOS.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                        resOS.fst.activeScopeIds = ctx.activeScopeIds ∧
                          resOS.fst.contextId = ctx.contextId ∧
                            ctx.nextScopeId < resOS.fst.nextScopeId ∧
                              resOS.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                                (conceptId = none →
                                    resOS.snd.fst.consumed = 0 ∧
                                      resOS.snd.fst.newOutLocus = none ∧
                                        resOS.snd.fst.matchList = [] ∧
                                          resOS.snd.fst.shouldClose = false ∧
                                            resOS.snd.snd = none) ∧
                                  (outKind = OGMR.ApiContract.OutScopeKind.outPulse →
                                      resOS.snd.fst.shouldClose = false) ∧
                                    (∀ (tok : OGMR.ApiContract.OutScopeToken Locus),
                                        resOS.snd.snd = some tok → tok.active = false) ∧
                                      (∀ (cons : Rat),
                                          OGMR.ApiContract.outScopeConsumeOpt
                                              resOS.snd.snd cons =
                                            Except.error OGMR.ApiStatus.invalidState) ∧
                                        OGMR.ApiContract.outScopeCloseOpt resOS.snd.snd =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          (∀ (loc : Locus),
                                              OGMR.ApiContract.outScopeSetOutLocusOpt
                                                    resOS.snd.snd loc =
                                                  Except.error
                                                    OGMR.ApiStatus.invalidState ∧
                                                ∀ (g : Rat),
                                                  OGMR.ApiContract.outScopeAddMatchOpt
                                                      resOS.snd.snd loc g =
                                                    Except.error
                                                      OGMR.ApiStatus.invalidState) ∧
                                            ∀ (sid : Nat),
                                              ctx.nextScopeId ≤ sid →
                                                sid < resOS.fst.nextScopeId →
                                                  OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                      resOS.fst sid ∧
                                                    OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                        ctxG sid ∧
                                                      OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                          ctxEnter2 sid ∧
                                                        OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                          ctxExec2 sid) ∧
                (∀ (onEnter : W → OGMR.ApiContract.LocusSinkToken Locus → W)
                    (body gBody : OGMR.ApiContract.CallbackProg W Locus) (w2 : W)
                    (p2 : OGMR.ApiContract.CallbackProg W Locus)
                    (f2 : OGMR.ApiContract.ScopeFrames Locus),
                    have resM :=
                      OGMR.ApiContract.dispatchMergeFrame ctx runA onEnter body;
                    have ctxG := OGMR.ApiContract.withCallbackGuard resM.fst runB gBody;
                    have ctxEnter2 := OGMR.ApiContract.enterScopeFrame ctxG w2 runB;
                    have ctxExec2 :=
                      (OGMR.ApiContract.execCallbackProg p2 ctxEnter2 f2).fst;
                    OGMR.ApiContract.ContextInv resM.fst ∧
                      OGMR.ApiContract.ContextInv ctxG ∧
                        resM.fst.activeCallbackRuns = ctx.activeCallbackRuns ∧
                          resM.fst.activeScopeIds = ctx.activeScopeIds ∧
                            resM.fst.contextId = ctx.contextId ∧
                              ctx.nextScopeId < resM.fst.nextScopeId ∧
                                resM.fst.nextScopeId ≤ ctxG.nextScopeId ∧
                                  resM.snd.snd.active = false ∧
                                    (∀ (loc : Locus),
                                        OGMR.ApiContract.locusSinkWrite resM.snd.snd loc =
                                          Except.error OGMR.ApiStatus.invalidState) ∧
                                      ∀ (sid : Nat),
                                        ctx.nextScopeId ≤ sid →
                                          sid < resM.fst.nextScopeId →
                                            OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                resM.fst sid ∧
                                              OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                  ctxG sid ∧
                                                OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxEnter2 sid ∧
                                                  OGMR.ApiContract.AllRetiredScopeOpsRejected
                                                    ctxExec2 sid) ∧
                  have ctxA :=
                    { contextId := ctx.contextId, world := ctx.world,
                      nextRunId := ctx.nextRunId, runs := ctx.runs,
                      activeCallbackRuns := runA :: ctx.activeCallbackRuns,
                      nextScopeId := ctx.nextScopeId,
                      activeScopeIds := ctx.activeScopeIds };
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

<a id="proof-iface_scoped_tokens"></a>
#### 作用域回调权限与信道角色限制

**主 Lean 4 声明**：`OGMR.ApiContract.scoped_callback_firewall_exact` (定理)

| 性质 | Lean 4 定理 |
|---|---|
| 跨上下文回调令牌隔离 | `OGMR.ApiContract.api_cross_context_token_isolation` |

<details>
<summary>Lean 4 签名（定理 <code>OGMR.ApiContract.scoped_callback_firewall_exact</code> + 1 条性质定理）</summary>

```lean
theorem OGMR.ApiContract.scoped_callback_firewall_exact :
  ∀ {Locus : Type},
    (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
        (it : OGMR.ApiContract.InScopeToken Locus)
        (ut : OGMR.ApiContract.OutScopeToken Locus)
        (lt : OGMR.ApiContract.LocusSinkToken Locus) (bw : OGMR.Bandwidth Rat)
        (loc : Locus) (amt cons g : Rat) (cmd : OGMR.ApiContract.ScopedActionCmd Locus),
        ot.active = false →
          it.active = false →
            ut.active = false →
              lt.active = false →
                OGMR.ApiContract.openScopeSetBandwidth ot bw =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  OGMR.ApiContract.openScopeSetOutLocus ot loc =
                      Except.error OGMR.ApiStatus.invalidState ∧
                    OGMR.ApiContract.openScopeClose ot =
                        Except.error OGMR.ApiStatus.invalidState ∧
                      OGMR.ApiContract.openScopeSetBandwidthOpt none bw =
                          Except.error OGMR.ApiStatus.invalidState ∧
                        OGMR.ApiContract.openScopeSetOutLocusOpt none loc =
                            Except.error OGMR.ApiStatus.invalidState ∧
                          OGMR.ApiContract.openScopeCloseOpt none =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            OGMR.ApiContract.inScopeSupply it amt =
                                Except.error OGMR.ApiStatus.invalidState ∧
                              OGMR.ApiContract.inScopeSetOutLocus it loc =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                OGMR.ApiContract.inScopeClose it =
                                    Except.error OGMR.ApiStatus.invalidState ∧
                                  OGMR.ApiContract.outScopeConsume ut cons =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    OGMR.ApiContract.outScopeAddMatch ut loc g =
                                        Except.error OGMR.ApiStatus.invalidState ∧
                                      OGMR.ApiContract.outScopeSetOutLocus ut loc =
                                          Except.error OGMR.ApiStatus.invalidState ∧
                                        OGMR.ApiContract.outScopeClose ut =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.outScopeConsumeOpt none cons =
                                              Except.error OGMR.ApiStatus.invalidState ∧
                                            OGMR.ApiContract.outScopeAddMatchOpt none loc
                                                  g =
                                                Except.error OGMR.ApiStatus.invalidState ∧
                                              OGMR.ApiContract.outScopeSetOutLocusOpt none
                                                    loc =
                                                  Except.error
                                                    OGMR.ApiStatus.invalidState ∧
                                                OGMR.ApiContract.outScopeCloseOpt none =
                                                    Except.error
                                                      OGMR.ApiStatus.invalidState ∧
                                                  OGMR.ApiContract.locusSinkWrite lt loc =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidState ∧
                                                    OGMR.ApiContract.applyScopedAction
                                                        none cmd =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidState) ∧
      (∀ (ctxId sid : Nat) (cmd : OGMR.ApiContract.ScopedActionCmd Locus),
          OGMR.ApiContract.mintFrameHandle ctxId sid
                (OGMR.ApiContract.AdapterCallbackFrame.outChannelOpen none) =
              none ∧
            OGMR.ApiContract.mintFrameHandle ctxId sid
                  (OGMR.ApiContract.AdapterCallbackFrame.outChannelPulse none) =
                none ∧
              OGMR.ApiContract.mintFrameHandle ctxId sid
                    (OGMR.ApiContract.AdapterCallbackFrame.outChannelStream none) =
                  none ∧
                OGMR.ApiContract.mintFrameHandle ctxId sid
                      OGMR.ApiContract.AdapterCallbackFrame.inChannelClose =
                    none ∧
                  OGMR.ApiContract.mintFrameHandle ctxId sid
                        OGMR.ApiContract.AdapterCallbackFrame.outChannelClose =
                      none ∧
                    OGMR.ApiContract.mintFrameHandle ctxId sid
                          OGMR.ApiContract.AdapterCallbackFrame.onDiagnostic =
                        none ∧
                      OGMR.ApiContract.applyScopedAction
                            (OGMR.ApiContract.mintFrameHandle ctxId sid
                              (OGMR.ApiContract.AdapterCallbackFrame.outChannelOpen none))
                            cmd =
                          Except.error OGMR.ApiStatus.invalidState ∧
                        OGMR.ApiContract.applyScopedAction
                              (OGMR.ApiContract.mintFrameHandle ctxId sid
                                (OGMR.ApiContract.AdapterCallbackFrame.outChannelPulse
                                  none))
                              cmd =
                            Except.error OGMR.ApiStatus.invalidState ∧
                          OGMR.ApiContract.applyScopedAction
                                (OGMR.ApiContract.mintFrameHandle ctxId sid
                                  (OGMR.ApiContract.AdapterCallbackFrame.outChannelStream
                                    none))
                                cmd =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            OGMR.ApiContract.applyScopedAction
                                  (OGMR.ApiContract.mintFrameHandle ctxId sid
                                    OGMR.ApiContract.AdapterCallbackFrame.inChannelClose)
                                  cmd =
                                Except.error OGMR.ApiStatus.invalidState ∧
                              OGMR.ApiContract.applyScopedAction
                                    (OGMR.ApiContract.mintFrameHandle ctxId sid
                                      OGMR.ApiContract.AdapterCallbackFrame.outChannelClose)
                                    cmd =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                OGMR.ApiContract.applyScopedAction
                                    (OGMR.ApiContract.mintFrameHandle ctxId sid
                                      OGMR.ApiContract.AdapterCallbackFrame.onDiagnostic)
                                    cmd =
                                  Except.error OGMR.ApiStatus.invalidState) ∧
        (∀ (ot : OGMR.ApiContract.OpenScopeToken Locus) (ctxId sid c : Nat)
            (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
            ot.active = true →
              OGMR.ApiContract.openScopeSetBandwidth ot bw =
                  Except.ok
                    { contextId := ot.contextId, active := ot.active, kind := ot.kind,
                      scopeId := ot.scopeId, bandwidth := bw, outLocus := ot.outLocus,
                      shouldClose := ot.shouldClose } ∧
                OGMR.ApiContract.openScopeSetOutLocus ot loc =
                    Except.ok
                      { contextId := ot.contextId, active := ot.active, kind := ot.kind,
                        scopeId := ot.scopeId, bandwidth := ot.bandwidth,
                        outLocus := some loc, shouldClose := ot.shouldClose } ∧
                  OGMR.ApiContract.openScopeClose ot =
                      Except.ok
                        { contextId := ot.contextId, active := ot.active, kind := ot.kind,
                          scopeId := ot.scopeId, bandwidth := ot.bandwidth,
                          outLocus := ot.outLocus, shouldClose := true } ∧
                    ∀ (fr : OGMR.ApiContract.AdapterCallbackFrame),
                      fr ∈
                          [OGMR.ApiContract.AdapterCallbackFrame.inChannelOpen,
                            OGMR.ApiContract.AdapterCallbackFrame.outChannelOpen
                              (some c)] →
                        have h := OGMR.ApiContract.mintFrameHandle ctxId sid fr;
                        have kind :=
                          match fr with
                          | OGMR.ApiContract.AdapterCallbackFrame.inChannelOpen =>
                            OGMR.ApiContract.OpenScopeKind.inChannelOpen
                          | x => OGMR.ApiContract.OpenScopeKind.outChannelOpen;
                        have base :=
                          { contextId := ctxId, active := true, kind := kind,
                            scopeId := sid };
                        OGMR.ApiContract.applyScopedAction h
                              (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth bw) =
                            Except.ok
                              (OGMR.ApiContract.ScopedHandle.openScope
                                { contextId := base.contextId, active := base.active,
                                  kind := base.kind, scopeId := base.scopeId,
                                  bandwidth := bw, outLocus := base.outLocus,
                                  shouldClose := base.shouldClose }) ∧
                          OGMR.ApiContract.applyScopedAction h
                                (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus loc) =
                              Except.ok
                                (OGMR.ApiContract.ScopedHandle.openScope
                                  { contextId := base.contextId, active := base.active,
                                    kind := base.kind, scopeId := base.scopeId,
                                    bandwidth := base.bandwidth, outLocus := some loc,
                                    shouldClose := base.shouldClose }) ∧
                            OGMR.ApiContract.applyScopedAction h
                                  OGMR.ApiContract.ScopedActionCmd.openClose =
                                Except.ok
                                  (OGMR.ApiContract.ScopedHandle.openScope
                                    { contextId := base.contextId, active := base.active,
                                      kind := base.kind, scopeId := base.scopeId,
                                      bandwidth := base.bandwidth,
                                      outLocus := base.outLocus, shouldClose := true }) ∧
                              OGMR.ApiContract.applyScopedAction h
                                    (OGMR.ApiContract.ScopedActionCmd.inSupply amt) =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                OGMR.ApiContract.applyScopedAction h
                                      (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus
                                        loc) =
                                    Except.error OGMR.ApiStatus.invalidState ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        OGMR.ApiContract.ScopedActionCmd.inClose =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    OGMR.ApiContract.applyScopedAction h
                                          (OGMR.ApiContract.ScopedActionCmd.outConsume
                                            cons) =
                                        Except.error OGMR.ApiStatus.invalidState ∧
                                      OGMR.ApiContract.applyScopedAction h
                                            (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                              loc g) =
                                          Except.error OGMR.ApiStatus.invalidState ∧
                                        OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                                loc) =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.applyScopedAction h
                                                OGMR.ApiContract.ScopedActionCmd.outClose =
                                              Except.error OGMR.ApiStatus.invalidState ∧
                                            OGMR.ApiContract.applyScopedAction h
                                                (OGMR.ApiContract.ScopedActionCmd.locusWrite
                                                  loc) =
                                              Except.error OGMR.ApiStatus.invalidState) ∧
          (∀ (it : OGMR.ApiContract.InScopeToken Locus) (ctxId sid : Nat)
              (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
              it.active = true →
                have h :=
                  OGMR.ApiContract.mintFrameHandle ctxId sid
                    OGMR.ApiContract.AdapterCallbackFrame.inChannelStep;
                have base := { contextId := ctxId, active := true, scopeId := sid };
                OGMR.ApiContract.inScopeSupply it amt =
                    Except.ok
                      { contextId := it.contextId, active := it.active,
                        scopeId := it.scopeId, supply := amt, outLocus := it.outLocus,
                        shouldClose := it.shouldClose } ∧
                  OGMR.ApiContract.inScopeSetOutLocus it loc =
                      Except.ok
                        { contextId := it.contextId, active := it.active,
                          scopeId := it.scopeId, supply := it.supply,
                          outLocus := some loc, shouldClose := it.shouldClose } ∧
                    OGMR.ApiContract.inScopeClose it =
                        Except.ok
                          { contextId := it.contextId, active := it.active,
                            scopeId := it.scopeId, supply := it.supply,
                            outLocus := it.outLocus, shouldClose := true } ∧
                      OGMR.ApiContract.applyScopedAction h
                            (OGMR.ApiContract.ScopedActionCmd.inSupply amt) =
                          Except.ok
                            (OGMR.ApiContract.ScopedHandle.inScope
                              { contextId := base.contextId, active := base.active,
                                scopeId := base.scopeId, supply := amt,
                                outLocus := base.outLocus,
                                shouldClose := base.shouldClose }) ∧
                        OGMR.ApiContract.applyScopedAction h
                              (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus loc) =
                            Except.ok
                              (OGMR.ApiContract.ScopedHandle.inScope
                                { contextId := base.contextId, active := base.active,
                                  scopeId := base.scopeId, supply := base.supply,
                                  outLocus := some loc,
                                  shouldClose := base.shouldClose }) ∧
                          OGMR.ApiContract.applyScopedAction h
                                OGMR.ApiContract.ScopedActionCmd.inClose =
                              Except.ok
                                (OGMR.ApiContract.ScopedHandle.inScope
                                  { contextId := base.contextId, active := base.active,
                                    scopeId := base.scopeId, supply := base.supply,
                                    outLocus := base.outLocus, shouldClose := true }) ∧
                            OGMR.ApiContract.applyScopedAction h
                                  (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth bw) =
                                Except.error OGMR.ApiStatus.invalidState ∧
                              OGMR.ApiContract.applyScopedAction h
                                    (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus
                                      loc) =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                OGMR.ApiContract.applyScopedAction h
                                      OGMR.ApiContract.ScopedActionCmd.openClose =
                                    Except.error OGMR.ApiStatus.invalidState ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        (OGMR.ApiContract.ScopedActionCmd.outConsume
                                          cons) =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    OGMR.ApiContract.applyScopedAction h
                                          (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                            loc g) =
                                        Except.error OGMR.ApiStatus.invalidState ∧
                                      OGMR.ApiContract.applyScopedAction h
                                            (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                              loc) =
                                          Except.error OGMR.ApiStatus.invalidState ∧
                                        OGMR.ApiContract.applyScopedAction h
                                              OGMR.ApiContract.ScopedActionCmd.outClose =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.locusWrite
                                                loc) =
                                            Except.error OGMR.ApiStatus.invalidState) ∧
            (∀ (ut : OGMR.ApiContract.OutScopeToken Locus) (ctxId sid c : Nat)
                (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
                ut.active = true →
                  ut.kind = OGMR.ApiContract.OutScopeKind.outPulse →
                    have h :=
                      OGMR.ApiContract.mintFrameHandle ctxId sid
                        (OGMR.ApiContract.AdapterCallbackFrame.outChannelPulse (some c));
                    have base :=
                      { contextId := ctxId, active := true,
                        kind := OGMR.ApiContract.OutScopeKind.outPulse, scopeId := sid };
                    OGMR.ApiContract.outScopeConsume ut cons =
                        Except.ok
                          { contextId := ut.contextId, active := ut.active,
                            kind := ut.kind, scopeId := ut.scopeId, consumed := cons,
                            outLocus := ut.outLocus, matchReports := ut.matchReports,
                            shouldClose := ut.shouldClose } ∧
                      OGMR.ApiContract.outScopeSetOutLocus ut loc =
                          Except.ok
                            { contextId := ut.contextId, active := ut.active,
                              kind := ut.kind, scopeId := ut.scopeId,
                              consumed := ut.consumed, outLocus := some loc,
                              matchReports := ut.matchReports,
                              shouldClose := ut.shouldClose } ∧
                        OGMR.ApiContract.outScopeClose ut = Except.ok ut ∧
                          (g < 0 →
                              OGMR.ApiContract.outScopeAddMatch ut loc g =
                                Except.error OGMR.ApiStatus.invalidArgument) ∧
                            (¬g < 0 →
                                OGMR.ApiContract.outScopeAddMatch ut loc g =
                                  Except.ok
                                    { contextId := ut.contextId, active := ut.active,
                                      kind := ut.kind, scopeId := ut.scopeId,
                                      consumed := ut.consumed, outLocus := ut.outLocus,
                                      matchReports :=
                                        ut.matchReports ++
                                          [{ hitLocus := loc, gain := g }],
                                      shouldClose := ut.shouldClose }) ∧
                              OGMR.ApiContract.applyScopedAction h
                                    (OGMR.ApiContract.ScopedActionCmd.outConsume cons) =
                                  Except.ok
                                    (OGMR.ApiContract.ScopedHandle.outScope
                                      { contextId := base.contextId,
                                        active := base.active, kind := base.kind,
                                        scopeId := base.scopeId, consumed := cons,
                                        outLocus := base.outLocus,
                                        matchReports := base.matchReports,
                                        shouldClose := base.shouldClose }) ∧
                                OGMR.ApiContract.applyScopedAction h
                                      (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                        loc) =
                                    Except.ok
                                      (OGMR.ApiContract.ScopedHandle.outScope
                                        { contextId := base.contextId,
                                          active := base.active, kind := base.kind,
                                          scopeId := base.scopeId,
                                          consumed := base.consumed, outLocus := some loc,
                                          matchReports := base.matchReports,
                                          shouldClose := base.shouldClose }) ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        OGMR.ApiContract.ScopedActionCmd.outClose =
                                      Except.ok
                                        (OGMR.ApiContract.ScopedHandle.outScope base) ∧
                                    (g < 0 →
                                        OGMR.ApiContract.applyScopedAction h
                                            (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                              loc g) =
                                          Except.error OGMR.ApiStatus.invalidArgument) ∧
                                      (¬g < 0 →
                                          OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                                loc g) =
                                            Except.ok
                                              (OGMR.ApiContract.ScopedHandle.outScope
                                                { contextId := base.contextId,
                                                  active := base.active,
                                                  kind := base.kind,
                                                  scopeId := base.scopeId,
                                                  consumed := base.consumed,
                                                  outLocus := base.outLocus,
                                                  matchReports :=
                                                    [{ hitLocus := loc, gain := g }],
                                                  shouldClose := base.shouldClose })) ∧
                                        OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth
                                                bw) =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.applyScopedAction h
                                                (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus
                                                  loc) =
                                              Except.error OGMR.ApiStatus.invalidState ∧
                                            OGMR.ApiContract.applyScopedAction h
                                                  OGMR.ApiContract.ScopedActionCmd.openClose =
                                                Except.error OGMR.ApiStatus.invalidState ∧
                                              OGMR.ApiContract.applyScopedAction h
                                                    (OGMR.ApiContract.ScopedActionCmd.inSupply
                                                      amt) =
                                                  Except.error
                                                    OGMR.ApiStatus.invalidState ∧
                                                OGMR.ApiContract.applyScopedAction h
                                                      (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus
                                                        loc) =
                                                    Except.error
                                                      OGMR.ApiStatus.invalidState ∧
                                                  OGMR.ApiContract.applyScopedAction h
                                                        OGMR.ApiContract.ScopedActionCmd.inClose =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidState ∧
                                                    OGMR.ApiContract.applyScopedAction h
                                                        (OGMR.ApiContract.ScopedActionCmd.locusWrite
                                                          loc) =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidState) ∧
              (∀ (ut : OGMR.ApiContract.OutScopeToken Locus) (ctxId sid c : Nat)
                  (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
                  ut.active = true →
                    ut.kind = OGMR.ApiContract.OutScopeKind.outStream →
                      have h :=
                        OGMR.ApiContract.mintFrameHandle ctxId sid
                          (OGMR.ApiContract.AdapterCallbackFrame.outChannelStream
                            (some c));
                      have base :=
                        { contextId := ctxId, active := true,
                          kind := OGMR.ApiContract.OutScopeKind.outStream,
                          scopeId := sid };
                      OGMR.ApiContract.outScopeConsume ut cons =
                          Except.ok
                            { contextId := ut.contextId, active := ut.active,
                              kind := ut.kind, scopeId := ut.scopeId, consumed := cons,
                              outLocus := ut.outLocus, matchReports := ut.matchReports,
                              shouldClose := ut.shouldClose } ∧
                        OGMR.ApiContract.outScopeSetOutLocus ut loc =
                            Except.ok
                              { contextId := ut.contextId, active := ut.active,
                                kind := ut.kind, scopeId := ut.scopeId,
                                consumed := ut.consumed, outLocus := some loc,
                                matchReports := ut.matchReports,
                                shouldClose := ut.shouldClose } ∧
                          OGMR.ApiContract.outScopeClose ut =
                              Except.ok
                                { contextId := ut.contextId, active := ut.active,
                                  kind := ut.kind, scopeId := ut.scopeId,
                                  consumed := ut.consumed, outLocus := ut.outLocus,
                                  matchReports := ut.matchReports, shouldClose := true } ∧
                            (g < 0 →
                                OGMR.ApiContract.outScopeAddMatch ut loc g =
                                  Except.error OGMR.ApiStatus.invalidArgument) ∧
                              (¬g < 0 →
                                  OGMR.ApiContract.outScopeAddMatch ut loc g =
                                    Except.ok
                                      { contextId := ut.contextId, active := ut.active,
                                        kind := ut.kind, scopeId := ut.scopeId,
                                        consumed := ut.consumed, outLocus := ut.outLocus,
                                        matchReports :=
                                          ut.matchReports ++
                                            [{ hitLocus := loc, gain := g }],
                                        shouldClose := ut.shouldClose }) ∧
                                OGMR.ApiContract.applyScopedAction h
                                      (OGMR.ApiContract.ScopedActionCmd.outConsume cons) =
                                    Except.ok
                                      (OGMR.ApiContract.ScopedHandle.outScope
                                        { contextId := base.contextId,
                                          active := base.active, kind := base.kind,
                                          scopeId := base.scopeId, consumed := cons,
                                          outLocus := base.outLocus,
                                          matchReports := base.matchReports,
                                          shouldClose := base.shouldClose }) ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                          loc) =
                                      Except.ok
                                        (OGMR.ApiContract.ScopedHandle.outScope
                                          { contextId := base.contextId,
                                            active := base.active, kind := base.kind,
                                            scopeId := base.scopeId,
                                            consumed := base.consumed,
                                            outLocus := some loc,
                                            matchReports := base.matchReports,
                                            shouldClose := base.shouldClose }) ∧
                                    OGMR.ApiContract.applyScopedAction h
                                          OGMR.ApiContract.ScopedActionCmd.outClose =
                                        Except.ok
                                          (OGMR.ApiContract.ScopedHandle.outScope
                                            { contextId := base.contextId,
                                              active := base.active, kind := base.kind,
                                              scopeId := base.scopeId,
                                              consumed := base.consumed,
                                              outLocus := base.outLocus,
                                              matchReports := base.matchReports,
                                              shouldClose := true }) ∧
                                      (g < 0 →
                                          OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                                loc g) =
                                            Except.error OGMR.ApiStatus.invalidArgument) ∧
                                        (¬g < 0 →
                                            OGMR.ApiContract.applyScopedAction h
                                                (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                                  loc g) =
                                              Except.ok
                                                (OGMR.ApiContract.ScopedHandle.outScope
                                                  { contextId := base.contextId,
                                                    active := base.active,
                                                    kind := base.kind,
                                                    scopeId := base.scopeId,
                                                    consumed := base.consumed,
                                                    outLocus := base.outLocus,
                                                    matchReports :=
                                                      [{ hitLocus := loc, gain := g }],
                                                    shouldClose := base.shouldClose })) ∧
                                          OGMR.ApiContract.applyScopedAction h
                                                (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth
                                                  bw) =
                                              Except.error OGMR.ApiStatus.invalidState ∧
                                            OGMR.ApiContract.applyScopedAction h
                                                  (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus
                                                    loc) =
                                                Except.error OGMR.ApiStatus.invalidState ∧
                                              OGMR.ApiContract.applyScopedAction h
                                                    OGMR.ApiContract.ScopedActionCmd.openClose =
                                                  Except.error
                                                    OGMR.ApiStatus.invalidState ∧
                                                OGMR.ApiContract.applyScopedAction h
                                                      (OGMR.ApiContract.ScopedActionCmd.inSupply
                                                        amt) =
                                                    Except.error
                                                      OGMR.ApiStatus.invalidState ∧
                                                  OGMR.ApiContract.applyScopedAction h
                                                        (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus
                                                          loc) =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidState ∧
                                                    OGMR.ApiContract.applyScopedAction h
                                                          OGMR.ApiContract.ScopedActionCmd.inClose =
                                                        Except.error
                                                          OGMR.ApiStatus.invalidState ∧
                                                      OGMR.ApiContract.applyScopedAction h
                                                          (OGMR.ApiContract.ScopedActionCmd.locusWrite
                                                            loc) =
                                                        Except.error
                                                          OGMR.ApiStatus.invalidState) ∧
                ∀ (lt : OGMR.ApiContract.LocusSinkToken Locus) (ctxId sid : Nat)
                  (bw : OGMR.Bandwidth Rat) (loc : Locus) (amt cons g : Rat),
                  lt.active = true →
                    have h :=
                      OGMR.ApiContract.mintFrameHandle ctxId sid
                        OGMR.ApiContract.AdapterCallbackFrame.mergeLoci;
                    have base := { contextId := ctxId, active := true, scopeId := sid };
                    OGMR.ApiContract.locusSinkWrite lt loc =
                        Except.ok
                          { contextId := lt.contextId, active := lt.active,
                            scopeId := lt.scopeId, written := some loc } ∧
                      OGMR.ApiContract.applyScopedAction h
                            (OGMR.ApiContract.ScopedActionCmd.locusWrite loc) =
                          Except.ok
                            (OGMR.ApiContract.ScopedHandle.locusSink
                              { contextId := base.contextId, active := base.active,
                                scopeId := base.scopeId, written := some loc }) ∧
                        OGMR.ApiContract.applyScopedAction h
                              (OGMR.ApiContract.ScopedActionCmd.openSetBandwidth bw) =
                            Except.error OGMR.ApiStatus.invalidState ∧
                          OGMR.ApiContract.applyScopedAction h
                                (OGMR.ApiContract.ScopedActionCmd.openSetOutLocus loc) =
                              Except.error OGMR.ApiStatus.invalidState ∧
                            OGMR.ApiContract.applyScopedAction h
                                  OGMR.ApiContract.ScopedActionCmd.openClose =
                                Except.error OGMR.ApiStatus.invalidState ∧
                              OGMR.ApiContract.applyScopedAction h
                                    (OGMR.ApiContract.ScopedActionCmd.inSupply amt) =
                                  Except.error OGMR.ApiStatus.invalidState ∧
                                OGMR.ApiContract.applyScopedAction h
                                      (OGMR.ApiContract.ScopedActionCmd.inSetOutLocus
                                        loc) =
                                    Except.error OGMR.ApiStatus.invalidState ∧
                                  OGMR.ApiContract.applyScopedAction h
                                        OGMR.ApiContract.ScopedActionCmd.inClose =
                                      Except.error OGMR.ApiStatus.invalidState ∧
                                    OGMR.ApiContract.applyScopedAction h
                                          (OGMR.ApiContract.ScopedActionCmd.outConsume
                                            cons) =
                                        Except.error OGMR.ApiStatus.invalidState ∧
                                      OGMR.ApiContract.applyScopedAction h
                                            (OGMR.ApiContract.ScopedActionCmd.outAddMatch
                                              loc g) =
                                          Except.error OGMR.ApiStatus.invalidState ∧
                                        OGMR.ApiContract.applyScopedAction h
                                              (OGMR.ApiContract.ScopedActionCmd.outSetOutLocus
                                                loc) =
                                            Except.error OGMR.ApiStatus.invalidState ∧
                                          OGMR.ApiContract.applyScopedAction h
                                              OGMR.ApiContract.ScopedActionCmd.outClose =
                                            Except.error OGMR.ApiStatus.invalidState
```

```lean
theorem OGMR.ApiContract.api_cross_context_token_isolation :
  ∀ {W Locus : Type} (a b : OGMR.ApiContract.MultiRunContext W Locus),
    a.contextId ≠ b.contextId →
      ∀ (ot : OGMR.ApiContract.OpenScopeToken Locus)
        (it : OGMR.ApiContract.InScopeToken Locus)
        (ut : OGMR.ApiContract.OutScopeToken Locus)
        (lt : OGMR.ApiContract.LocusSinkToken Locus)
        (sh : OGMR.ApiContract.ScopedHandle Locus)
        (cmd : OGMR.ApiContract.ScopedActionCmd Locus),
        ot.contextId = a.contextId →
          it.contextId = a.contextId →
            ut.contextId = a.contextId →
              lt.contextId = a.contextId →
                sh.contextId = a.contextId →
                  ot.active = true →
                    it.active = true →
                      ut.active = true →
                        lt.active = true →
                          sh.isActive = true →
                            ∀ (bw : OGMR.Bandwidth Rat) (loc : Locus)
                              (amt cons gain : Rat)
                              (fs : OGMR.ApiContract.ScopeFrames Locus),
                              OGMR.ApiContract.ctxOpenScopeSetBandwidth b ot bw =
                                  Except.error OGMR.ApiStatus.invalidArgument ∧
                                OGMR.ApiContract.ctxOpenScopeSetOutLocus b ot loc =
                                    Except.error OGMR.ApiStatus.invalidArgument ∧
                                  OGMR.ApiContract.ctxOpenScopeClose b ot =
                                      Except.error OGMR.ApiStatus.invalidArgument ∧
                                    OGMR.ApiContract.ctxInScopeSupply b it amt =
                                        Except.error OGMR.ApiStatus.invalidArgument ∧
                                      OGMR.ApiContract.ctxInScopeSetOutLocus b it loc =
                                          Except.error OGMR.ApiStatus.invalidArgument ∧
                                        OGMR.ApiContract.ctxInScopeClose b it =
                                            Except.error OGMR.ApiStatus.invalidArgument ∧
                                          OGMR.ApiContract.ctxOutScopeConsume b ut cons =
                                              Except.error
                                                OGMR.ApiStatus.invalidArgument ∧
                                            OGMR.ApiContract.ctxOutScopeAddMatch b ut loc
                                                  gain =
                                                Except.error
                                                  OGMR.ApiStatus.invalidArgument ∧
                                              OGMR.ApiContract.ctxOutScopeSetOutLocus b ut
                                                    loc =
                                                  Except.error
                                                    OGMR.ApiStatus.invalidArgument ∧
                                                OGMR.ApiContract.ctxOutScopeClose b ut =
                                                    Except.error
                                                      OGMR.ApiStatus.invalidArgument ∧
                                                  OGMR.ApiContract.ctxLocusSinkWrite b lt
                                                        loc =
                                                      Except.error
                                                        OGMR.ApiStatus.invalidArgument ∧
                                                    OGMR.ApiContract.ctxApplyScopedAction
                                                          b (some sh) cmd =
                                                        Except.error
                                                          OGMR.ApiStatus.invalidArgument ∧
                                                      OGMR.ApiContract.execCallbackProg
                                                            (OGMR.ApiContract.CallbackProg.callOpenSetBandwidth
                                                              (fun x => ot) fun x => bw)
                                                            b fs =
                                                          (b, fs) ∧
                                                        OGMR.ApiContract.execCallbackProg
                                                              (OGMR.ApiContract.CallbackProg.callOpenSetOutLocus
                                                                (fun x => ot) fun x =>
                                                                loc)
                                                              b fs =
                                                            (b, fs) ∧
                                                          OGMR.ApiContract.execCallbackProg
                                                                (OGMR.ApiContract.CallbackProg.callOpenClose
                                                                  fun x => ot)
                                                                b fs =
                                                              (b, fs) ∧
                                                            OGMR.ApiContract.execCallbackProg
                                                                  (OGMR.ApiContract.CallbackProg.callInSupply
                                                                    (fun x => it) fun x =>
                                                                    amt)
                                                                  b fs =
                                                                (b, fs) ∧
                                                              OGMR.ApiContract.execCallbackProg
                                                                    (OGMR.ApiContract.CallbackProg.callInSetOutLocus
                                                                      (fun x => it)
                                                                      fun x => loc)
                                                                    b fs =
                                                                  (b, fs) ∧
                                                                OGMR.ApiContract.execCallbackProg
                                                                      (OGMR.ApiContract.CallbackProg.callInClose
                                                                        fun x => it)
                                                                      b fs =
                                                                    (b, fs) ∧
                                                                  OGMR.ApiContract.execCallbackProg
                                                                        (OGMR.ApiContract.CallbackProg.callOutConsume
                                                                          (fun x => ut)
                                                                          fun x => cons)
                                                                        b fs =
                                                                      (b, fs) ∧
                                                                    OGMR.ApiContract.execCallbackProg
                                                                          (OGMR.ApiContract.CallbackProg.callOutAddMatch
                                                                            (fun x => ut)
                                                                            (fun x => loc)
                                                                            fun x => gain)
                                                                          b fs =
                                                                        (b, fs) ∧
                                                                      OGMR.ApiContract.execCallbackProg
                                                                            (OGMR.ApiContract.CallbackProg.callOutSetOutLocus
                                                                              (fun x =>
                                                                                ut)
                                                                              fun x =>
                                                                              loc)
                                                                            b fs =
                                                                          (b, fs) ∧
                                                                        OGMR.ApiContract.execCallbackProg
                                                                              (OGMR.ApiContract.CallbackProg.callOutClose
                                                                                fun x =>
                                                                                ut)
                                                                              b fs =
                                                                            (b, fs) ∧
                                                                          OGMR.ApiContract.execCallbackProg
                                                                                (OGMR.ApiContract.CallbackProg.callLocusWrite
                                                                                  (fun
                                                                                      x =>
                                                                                    lt)
                                                                                  fun x =>
                                                                                  loc)
                                                                                b fs =
                                                                              (b, fs) ∧
                                                                            ∀
                                                                              (ot0 :
                                                                                OGMR.ApiContract.OpenScopeToken
                                                                                  Locus)
                                                                              (it0 :
                                                                                OGMR.ApiContract.InScopeToken
                                                                                  Locus)
                                                                              (ut0 :
                                                                                OGMR.ApiContract.OutScopeToken
                                                                                  Locus)
                                                                              (lt0 :
                                                                                OGMR.ApiContract.LocusSinkToken
                                                                                  Locus)
                                                                              (sh0 :
                                                                                OGMR.ApiContract.ScopedHandle
                                                                                  Locus),
                                                                              ⋯
```

</details>

### 3.4 Tier 1 参考场景证明（`runtime.zh-CN.md` 第 5 节）

<a id="proof-ex1"></a>
#### 场景 1：多测度转换菱形与限流连续传感

**主 Lean 4 声明**：`OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact` (定理)

<details>
<summary>Lean 4 定理签名（定理 <code>OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact</code>）</summary>

```lean
theorem OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact :
  have resFull := OGMR.Examples.Ex1.runDiscrete;
  have resCap := OGMR.Examples.Ex1.runDiscrete (some 1000000);
  resFull.world = resCap.world ∧
    resFull.run.status = OGMR.RunStatus.finished ∧
      resCap.run.status = OGMR.RunStatus.finished ∧
        resFull.world.shockDmg = 56 ∧
          resFull.world.heatDmg = 14 ∧
            resFull.world.novaDmg = 3 ∧
              resFull.world.unhandledMana = 21 / 2 ∧
                resFull.world.unhandledFire = 3 ∧
                  resFull.world.unhandledIce = 1 ∧
                    (resFull.run.ledger OGMR.Examples.Ex1.mMana).inflow = 100 ∧
                      (resFull.run.ledger OGMR.Examples.Ex1.mMana).convIn = 5 ∧
                        (resFull.run.ledger OGMR.Examples.Ex1.mFire).convIn = 24 ∧
                          (resFull.run.ledger OGMR.Examples.Ex1.mIce).convIn = 60 ∧
                            resFull.held OGMR.Examples.Ex1.mMana = 0 ∧
                              resFull.held OGMR.Examples.Ex1.mFire = 0 ∧
                                resFull.held OGMR.Examples.Ex1.mIce = 0
```

</details>

<a id="proof-ex2"></a>
#### 场景 2：弹道载体、多目标穿透与脉冲/连续流对偶

**主 Lean 4 声明**：`OGMR.Examples.Ex2.ex2b_piercing_verified` (定理)

<details>
<summary>Lean 4 定理签名（定理 <code>OGMR.Examples.Ex2.ex2b_piercing_verified</code>）</summary>

```lean
theorem OGMR.Examples.Ex2.ex2b_piercing_verified :
  have res := OGMR.Examples.Ex2.run2B_pierce;
  res.run.status = OGMR.RunStatus.finished ∧
    res.world.ballClosed = 2 ∧
      res.world.lastCloseDist = 40 ∧
        res.world.healTotal = 8 ∧
          res.world.propConsumed = 12 ∧
            res.world.enemy1Dmg = 36 ∧
              res.world.enemy2Dmg = 44 ∧
                res.world.healTotal + res.world.propConsumed + res.world.enemy1Dmg +
                    res.world.enemy2Dmg =
                  100
```

</details>

<a id="proof-ex3"></a>
#### 场景 3：控制体持仓托管（零带宽密封）与延迟结算

**主 Lean 4 声明**：`OGMR.Examples.Ex3.ex3_all_three_scenarios_verified` (定理)

<details>
<summary>Lean 4 定理签名（定理 <code>OGMR.Examples.Ex3.ex3_all_three_scenarios_verified</code>）</summary>

```lean
theorem OGMR.Examples.Ex3.ex3_all_three_scenarios_verified :
  OGMR.Examples.Ex3.runFunded.world.mergeCalls = 1 ∧
    OGMR.Examples.Ex3.runFunded.run.status = OGMR.RunStatus.active ∧
      OGMR.Examples.Ex3.runFunded.held OGMR.Examples.Ex3.mGold = 100 ∧
        OGMR.Examples.Ex3.runFunded.world.paidC = 0 ∧
          OGMR.Examples.Ex3.runFunded.world.refundA = 0 ∧
            OGMR.Examples.Ex3.runFunded.world.refundB = 0 ∧
              OGMR.Examples.Ex3.runDeal.run.status = OGMR.RunStatus.finished ∧
                OGMR.Examples.Ex3.runDeal.world.paidC = 100 ∧
                  OGMR.Examples.Ex3.runDeal.world.refundA = 0 ∧
                    OGMR.Examples.Ex3.runDeal.world.refundB = 0 ∧
                      OGMR.Examples.Ex3.runCancel.run.status = OGMR.RunStatus.finished ∧
                        OGMR.Examples.Ex3.runCancel.world.paidC = 0 ∧
                          OGMR.Examples.Ex3.runCancel.world.refundA = 60 ∧
                            OGMR.Examples.Ex3.runCancel.world.refundB = 40 ∧
                              OGMR.Examples.Ex3.runCrowdfundFail.run.status =
                                  OGMR.RunStatus.finished ∧
                                OGMR.Examples.Ex3.runCrowdfundFail.world.refundA = 60 ∧
                                  OGMR.Examples.Ex3.runCrowdfundFail.world.paidC = 0
```

</details>

<a id="proof-ex4"></a>
#### 场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）

**主 Lean 4 声明**：`OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified` (定理)

<details>
<summary>Lean 4 定理签名（定理 <code>OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified</code>）</summary>

```lean
theorem OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified :
  OGMR.Examples.Ex4.runEx4_t7.world.seenInTopoB = some (OGMR.Bandwidth.finite 10) ∧
    OGMR.Examples.Ex4.runEx4_t7.world.seenLaserTopoB = some (OGMR.Bandwidth.finite 10) ∧
      Option.map (fun c => (c.topoB, c.closed))
            OGMR.Examples.Ex4.runEx4_t4.run.inChannels.head? =
          some (OGMR.Bandwidth.finite 10, true) ∧
        OGMR.Examples.Ex4.runEx4_t4.run.status = OGMR.RunStatus.active ∧
          OGMR.Examples.Ex4.runEx4_t7.world.laserOpens = 1 ∧
            OGMR.Examples.Ex4.runEx4_t7.world.laserEmitted = 30 ∧
              (OGMR.Examples.Ex4.runEx4_t7.run.ledger OGMR.Examples.Ex4.mFire).inflow =
                  45 ∧
                (OGMR.Examples.Ex4.runEx4_t7.run.ledger
                      OGMR.Examples.Ex4.mFire).absorbed =
                  30
```

</details>

<a id="proof-ex5"></a>
#### 场景 5：收缩反馈回声环与死态刷出

**主 Lean 4 声明**：`OGMR.Examples.Ex5.ex5_echo_feedback_verified` (定理)

<details>
<summary>Lean 4 定理签名（定理 <code>OGMR.Examples.Ex5.ex5_echo_feedback_verified</code>）</summary>

```lean
theorem OGMR.Examples.Ex5.ex5_echo_feedback_verified :
  OGMR.Examples.Ex5.runEx5.run.status = OGMR.RunStatus.finished ∧
    OGMR.Examples.Ex5.runEx5.world.pulses = [50, 5, 5, 5, 5, 5, 5, 5, 5, 5] ∧
      OGMR.Examples.Ex5.runEx5.world.flushed = 5 ∧
        (OGMR.Examples.Ex5.runEx5.run.ledger OGMR.Examples.Ex5.mMana).absorbed = 95 ∧
          (OGMR.Examples.Ex5.runEx5.run.ledger OGMR.Examples.Ex5.mMana).unhandled = 5 ∧
            OGMR.Examples.Ex5.runEx5.held OGMR.Examples.Ex5.mMana = 0
```

</details>

<a id="proof-ex6"></a>
#### 场景 6：可逆维持护盾、破碎反噬与取消回滚

**主 Lean 4 声明**：`OGMR.Examples.Ex6.ex6_reversible_modulation_verified` (定理)

<details>
<summary>Lean 4 定理签名（定理 <code>OGMR.Examples.Ex6.ex6_reversible_modulation_verified</code>）</summary>

```lean
theorem OGMR.Examples.Ex6.ex6_reversible_modulation_verified :
  OGMR.Examples.Ex6.runEx6_t2.world.shieldActive = true ∧
    OGMR.Examples.Ex6.runEx6_t2.world.upkeepPaid = 20 ∧
      OGMR.Examples.Ex6.runEx6_naturalExpiry.run.status = OGMR.RunStatus.finished ∧
        OGMR.Examples.Ex6.runEx6_naturalExpiry.world.shieldActive = false ∧
          OGMR.Examples.Ex6.runEx6_naturalExpiry.world.upkeepPaid = 50 ∧
            OGMR.Examples.Ex6.runEx6_naturalExpiry.world.bossRecoilDmg = 0 ∧
              OGMR.Examples.Ex6.runEx6_naturalExpiry.world.closeReasons =
                  [OGMR.CloseReason.depleted] ∧
                OGMR.Examples.Ex6.runEx6_shattered.run.status = OGMR.RunStatus.finished ∧
                  OGMR.Examples.Ex6.runEx6_shattered.world.shieldActive = false ∧
                    OGMR.Examples.Ex6.runEx6_shattered.world.upkeepPaid = 20 ∧
                      OGMR.Examples.Ex6.runEx6_shattered.world.bossRecoilDmg = 30 ∧
                        OGMR.Examples.Ex6.runEx6_shattered.world.closeReasons =
                            [OGMR.CloseReason.byWorld] ∧
                          OGMR.Examples.Ex6.runEx6_shattered_dt1.run.status =
                              OGMR.RunStatus.finished ∧
                            OGMR.Examples.Ex6.runEx6_shattered_dt1.world.shieldActive =
                                false ∧
                              OGMR.Examples.Ex6.runEx6_shattered_dt1.world.upkeepPaid =
                                  20 ∧
                                OGMR.Examples.Ex6.runEx6_shattered_dt1.world.bossRecoilDmg =
                                    30 ∧
                                  OGMR.Examples.Ex6.runEx6_shattered_dt1.world.closeReasons =
                                      [OGMR.CloseReason.byWorld] ∧
                                    OGMR.Examples.Ex6.runEx6_cancelled.run.status =
                                        OGMR.RunStatus.cancelled ∧
                                      OGMR.Examples.Ex6.runEx6_cancelled.world.shieldActive =
                                          false ∧
                                        OGMR.Examples.Ex6.runEx6_cancelled.world.upkeepPaid =
                                            20 ∧
                                          OGMR.Examples.Ex6.runEx6_cancelled.world.bossRecoilDmg =
                                              0 ∧
                                            OGMR.Examples.Ex6.runEx6_cancelled.world.closeReasons =
                                              [OGMR.CloseReason.cancelled]
```

</details>

<a id="proof-ex7"></a>
#### 场景 7：双源符合门、稳态漏出抑制与时间窗激活

**主 Lean 4 声明**：`OGMR.Examples.Ex7.ex7_coincidence_summon_verified` (定理)

<details>
<summary>Lean 4 定理签名（定理 <code>OGMR.Examples.Ex7.ex7_coincidence_summon_verified</code>）</summary>

```lean
theorem OGMR.Examples.Ex7.ex7_coincidence_summon_verified :
  OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonCount = 1 ∧
    OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonEnergy = 90 ∧
      OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonTags = ["spirit", "lifespan"] ∧
        OGMR.Examples.Ex7.runStaggerOutsideWindow.world.summonCount = 0
```

</details>

---

## 4. 表格与 C11 API 证明追溯矩阵

列出全部规范表格与 84 个导出 C11 函数的 Lean 4 定理及受审验证方式。

<a id="backing-runtime"></a>
### 4.1 Tier 1 运行时表格（零 TCB）

| 规范条目 | Lean 4 定理 |
|---|---|
| `IN` 供给信道（`conceptId = none`，恒为 `CONTINUOUS`） | `engine_openAutoInStep_exact_trace`, `engine_stepInChOne_exact_trace`, `engine_stepInChannel_supply_clamped` |
| `OUT(concept)` 控制体信道（`conceptId = some c`） | `engine_streamKey_reuse_and_matchSlot_isolation`, `engine_controlVolume_hold_and_close_unseal_exact`, `engine_out_locus_fiber_isolation`, `engine_normalizeMatches_ratio_exact` |
| 终端 `OUT(NONE)` 耗散汇（`conceptId = none`） | `engine_unhandled_unrefusable_firewall`, `engine_emitUnhandled_discrete_exact_trace`, `engine_flushPersistentUnhandled_firewall_and_trace` |
| 保守传输管（$B \in (0, +\infty]$） | `bridge_skorokhod_refill_then_slice_exact`, `bridge_skorokhod_nonconstant_inflow_bound`, `validateGraph_zeroLatencyCycles_contractive`, `engine_stepOneIntBuf_exact_law` |
| 边界注入通量 $J_{\text{in}}(t)$ | `autoIn_canonical_order_iso_equivariant`, `engine_openAutoInStep_exact_trace`, `engine_stepInChOne_exact_trace`, `engine_stepInChannel_supply_clamped` |
| 控制体三出口边界算子（$\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$） | `controlVolume_conservation`, `bridge_collision_close_discretization_bound`, `engine_controlVolume_hold_and_close_unseal_exact`, `engine_stepRunCore_finite_bandwidth_compliance`, `engine_out_locus_fiber_isolation` |
| 开放系统耗散通量 $\Phi_{\text{diss}}(t)$ | `persistent_unhandled_at_most_one_step_per_tick`, `engine_flushPersistentUnhandled_firewall_and_trace`, `engine_stepRunCore_finished_exact_conservation` |
| 连续 LIF 累积器（$\text{decay}(\gamma t)$ 与首次跨阈 $\tau_0$） | `bridge_pade03_local_error_and_damping`, `bisectLifCrossing_bounds_and_zero_leak_exact`, `engine_lif_trickle_protection_exact`, `engine_final_decay_dust`, `relative_quantumEpsilon_scale_invariant` |
| 多级连续系统同步耦合 | `stage2_causal_rank_strict_order`, `two_stage_skorokhod_semigroup`, `engine_diag_activationLimitHit_iff`, `engine_dt_zero_preserves_channels` |

<a id="backing-examples"></a>
### 4.2 参考场景与通用定理对照

| 参考场景 | Lean 4 定理 |
|---|---|
| **转换菱形与限流传感** | `compileApsp_canonical_optimal_and_invariant`, `theorem1_capacity_continuity_and_lipschitz`, `engine_dt_zero_preserves_channels` |
| **弹道载体、穿透与脉冲/流对偶** | `controlVolume_conservation`, `engine_out_locus_fiber_isolation`, `engine_streamKey_reuse_and_matchSlot_isolation` |
| **密封控制体托管** | `controlVolume_hold_sealing`, `engine_controlVolume_hold_and_close_unseal_exact`, `engine_stage3_keepAlive_and_flush` |
| **蓄能激光与步内跨阈** | `lowerGraph_topoBandwidth_and_clamped_params`, `bisectLifCrossing_bounds_and_zero_leak_exact`, `engine_stage3_keepAlive_and_flush` |
| **收缩反馈回声环** | `validateGraph_zeroLatencyCycles_contractive`, `engine_stepOneIntBuf_exact_law`, `engine_stepRunCore_finished_exact_conservation` |
| **可逆护盾、破碎与回滚** | `engine_cancelRun_exact_trace`, `controlVolume_close_unsealing`, `engine_controlVolume_hold_and_close_unseal_exact` |
| **双源符合门与稳态漏出抑制** | `continuous_lif_properties`, `bridge_pade03_local_error_and_damping`, `engine_lif_trickle_protection_exact` |

<a id="backing-interface"></a>
### 4.3 Tier 2 接口表格与投影准则

| 规范条目 | Lean 4 定理 | 受审验证方式 |
|---|---|---|
| `Context` | `api_createRun_preserves_contextInv` | 宿主一致性测试套件 |
| `Lexicon` | `validateLexicon_sound`, `compileApsp_canonical_optimal_and_invariant`, `lexicon_json_roundtrip_complete` | 宿主一致性测试套件 |
| `Pattern` | `patternBuilderBuild_sound`, `pattern_json_roundtrip_complete` | 宿主一致性测试套件 |
| `Graph` | `lowerGraph_wellTyped` | 宿主一致性测试套件 |
| `Adapter` | `api_createRun_and_releaseRun_zero_callbacks`, `api_stepRun_preserves_all_runInv_and_contextInv` | 宿主一致性测试套件 |
| `Execution` | `channelId_allocSeq_valid_and_distinct`, `api_createRun_and_releaseRun_zero_callbacks`, `api_perRun_nonReentrancy_guard` | 宿主一致性测试套件 |
| `OpenScope / InScope / OutScope / LocusSink` | `scoped_callback_firewall_exact`, `api_cross_context_token_isolation`, `api_guardedDispatch_reentrancy_and_scope_lifetime` | 宿主一致性测试套件 |
| `Lexicon / Pattern / Graph / Adapter Builders` | `builders_status_matrix_sound`, `lexiconBuilder_import_and_build_sound`, `json_pattern_graph_lowering_sound`, `json_graph_lowering_sound`, `json_builder_load_atomic_sound` | 宿主一致性测试套件 |
| `OK` | `engine_status_checks_exact` | — |
| `INVALID_ARGUMENT` | `builders_status_matrix_sound`, `api_stepRun_cancelRun_guards_complete`, `api_cross_context_token_isolation` | 宿主一致性测试套件 |
| `INVALID_STATE` | `scoped_callback_firewall_exact`, `api_stepRun_and_cancelRun_terminal_rejected` | — |
| `VALIDATION_FAILED` | `lexiconBuilder_import_and_build_sound`, `patternBuilderBuild_sound`, `builders_status_matrix_sound`, `json_pattern_graph_lowering_sound`, `json_graph_lowering_sound` | — |
| `ALREADY_EXISTS` | `lexiconBuilderImport_collision_iff`, `lexiconBuilder_import_and_build_sound` | — |
| `REENTRANT_CALL` | `api_perRun_nonReentrancy_guard`, `api_guardedDispatch_reentrancy_and_scope_lifetime` | 宿主一致性测试套件 |
| `NOT_FOUND` | `builders_status_matrix_sound` | — |
| `OUT_OF_MEMORY` | — | 宿主一致性测试套件 |
| `OpenScope.SetBandwidth` | `scoped_callback_firewall_exact`, `engine_diag_bandwidthClamped_on_open` | — |
| `OpenScope.SetOutLocus` | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | — |
| `OpenScope.Close` | `scoped_callback_firewall_exact`, `engine_openAutoInStep_exact_trace` | — |
| `InScope.Supply` | `scoped_callback_firewall_exact`, `engine_stepInChannel_supply_clamped` | — |
| `InScope.SetOutLocus` | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | — |
| `InScope.Close` | `scoped_callback_firewall_exact`, `engine_stepInChOne_exact_trace` | — |
| `OutScope.Consume` | `scoped_callback_firewall_exact`, `controlVolume_conservation` | — |
| `OutScope.AddMatch` | `scoped_callback_firewall_exact` | 宿主一致性测试套件 |
| `OutScope.SetOutLocus` | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | — |
| `OutScope.Close` | `scoped_callback_firewall_exact`, `api_outChannelPulse_close_noop`, `engine_controlVolume_hold_and_close_unseal_exact` | — |
| `LocusSink.Write` | `scoped_callback_firewall_exact`, `api_guardedDispatch_reentrancy_and_scope_lifetime` | — |
| `BANDWIDTH_CLAMPED` | `engine_diag_bandwidthClamped_on_open` | 宿主一致性测试套件 |
| `SUPPLIED_CLAMPED` | `engine_diag_suppliedClamped_on_inStep`, `engine_stepInChannel_supply_clamped` | 宿主一致性测试套件 |
| `CONSUMED_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`, `controlVolume_adversarial_safety` | 宿主一致性测试套件 |
| `MATCH_GAIN_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`, `engine_normalizeMatches_ratio_exact` | — |
| `ACTIVATION_LIMIT_HIT` | `engine_diag_activationLimitHit_iff`, `engine_stage3_keepAlive_and_flush` | — |
| 保留核心最小接口语义 | `channelId_allocSeq_valid_and_distinct`, `api_createRun_and_releaseRun_zero_callbacks`, `api_perRun_nonReentrancy_guard` | — |
| 保持图正交性 | `authoring_builder_and_composition_sound`, `engine_out_locus_fiber_isolation` | 宿主一致性测试套件 |
| 规范 JSON 互换与原子加载 | `json_pattern_graph_lowering_sound`, `json_graph_lowering_sound`, `json_builder_load_atomic_sound`, `lexicon_json_roundtrip_complete`, `pattern_json_roundtrip_complete` | 宿主一致性测试套件 |
| 扩展先证后加 | `extension_lowering_soundness` | — |

<a id="backing-capi"></a>
### 4.4 Tier 3 C11 钳制表与导出函数追溯

| 规范条目 | Lean 4 定理 | 受审验证方式 |
|---|---|---|
| `ogmrChannelOpenContextSetBandwidth` (scope) | `scoped_callback_firewall_exact`, `engine_diag_bandwidthClamped_on_open` | — |
| `ogmrChannelOpenContextSetOutLocus` (scope) | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | — |
| `ogmrChannelOpenContextClose` (scope) | `scoped_callback_firewall_exact`, `engine_openAutoInStep_exact_trace` | — |
| `ogmrInChannelContextSupply` (scope) | `scoped_callback_firewall_exact`, `engine_stepInChannel_supply_clamped` | — |
| `ogmrInChannelContextSetOutLocus` (scope) | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | — |
| `ogmrInChannelContextClose` (scope) | `scoped_callback_firewall_exact`, `engine_stepInChOne_exact_trace` | — |
| `ogmrOutChannelContextConsume` (scope) | `scoped_callback_firewall_exact`, `controlVolume_conservation` | — |
| `ogmrOutChannelContextAddMatch` (scope) | `scoped_callback_firewall_exact` | 宿主一致性测试套件 |
| `ogmrOutChannelContextSetOutLocus` (scope) | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | — |
| `ogmrOutChannelContextClose` (scope) | `scoped_callback_firewall_exact`, `api_outChannelPulse_close_noop`, `engine_controlVolume_hold_and_close_unseal_exact` | — |
| `ogmrLocusSinkWrite` (scope) | `scoped_callback_firewall_exact`, `api_guardedDispatch_reentrancy_and_scope_lifetime` | — |
| `OGMR_DIAGNOSTIC_CODE_BANDWIDTH_CLAMPED` | `engine_diag_bandwidthClamped_on_open` | 宿主一致性测试套件 |
| `OGMR_DIAGNOSTIC_CODE_SUPPLIED_CLAMPED` | `engine_diag_suppliedClamped_on_inStep`, `engine_stepInChannel_supply_clamped` | 宿主一致性测试套件 |
| `OGMR_DIAGNOSTIC_CODE_CONSUMED_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`, `controlVolume_adversarial_safety` | 宿主一致性测试套件 |
| `OGMR_DIAGNOSTIC_CODE_MATCH_GAIN_CLAMPED` | `engine_diag_outStep_consumed_and_matchGain_exact`, `engine_normalizeMatches_ratio_exact` | — |
| `OGMR_DIAGNOSTIC_CODE_ACTIVATION_LIMIT_HIT` | `engine_diag_activationLimitHit_iff`, `engine_stage3_keepAlive_and_flush` | — |

#### 导出 C11 函数 (84)

| 函数 | Lean 4 定理 | 受审验证方式 |
|---|---|---|
| `ogmrContextCreate` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrContextAddRef` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrContextRelease` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconBuilderCreate` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconBuilderImport` | `lexiconBuilder_import_and_build_sound`, `lexiconBuilderImport_collision_iff` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconBuilderAddMeasure` | `validateLexicon_sound`, `lexiconBuilder_import_and_build_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconBuilderAddConversion` | `builders_status_matrix_sound`, `validConvEdgeParams_iff` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconBuilderAddConcept` | `builders_status_matrix_sound`, `validateLexicon_sound`, `clamp_contains` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconBuilderLoadJson` | `json_builder_load_atomic_sound`, `lexicon_json_roundtrip_complete`, `builders_clear_preserves_inv`, `lexiconBuilder_import_and_build_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconBuilderClear` | `builders_clear_preserves_inv` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconBuilderBuild` | `lexiconBuilder_import_and_build_sound`, `theorem2_no_arbitrage_iff`, `compileApsp_canonical_optimal_and_invariant` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconBuilderRelease` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconAddRef` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconRelease` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconFindMeasure` | `validateLexicon_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconFindConcept` | `validateLexicon_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconGetMeasureCount` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconGetMeasureAt` | `lexiconBuilderBuild_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconGetMeasureInfo` | `lexiconBuilderBuild_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconGetConceptCount` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconGetConceptAt` | `lexiconBuilderBuild_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconGetConceptInfo` | `lexiconBuilderBuild_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconGetConversionCount` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconGetConversionAt` | `lexiconBuilderBuild_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconGetConversionRoute` | `compileApsp_canonical_optimal_and_invariant`, `compileApsp_self_identity` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLexiconDumpJson` | `lexicon_json_roundtrip_complete` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternBuilderCreate` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternBuilderAddNode` | `builders_status_matrix_sound`, `validatePattern_node_contracts_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternBuilderAddChannel` | `builders_status_matrix_sound`, `validatePattern_rejects_nonpos_bandwidth` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternBuilderLoadJson` | `json_pattern_graph_lowering_sound`, `json_builder_load_atomic_sound`, `pattern_json_roundtrip_complete` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternBuilderClear` | `builders_clear_preserves_inv` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternBuilderBuild` | `patternBuilderBuild_sound`, `authoring_builder_and_composition_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternBuilderBuildGraph` | `patternBuilderBuild_sound`, `lowerGraph_wellTyped`, `validateGraph_zeroLatencyCycles_contractive` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternBuilderRelease` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternAddRef` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternRelease` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternGetNodeCount` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternGetNodeAt` | `patternBuilderBuild_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternGetNodeInfo` | `patternBuilderBuild_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternGetChannelCount` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternGetChannelAt` | `patternBuilderBuild_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrPatternDumpJson` | `pattern_json_roundtrip_complete` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphBuilderCreate` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphBuilderAddInstance` | `builders_status_matrix_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphBuilderAddChannel` | `builders_status_matrix_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphBuilderLoadJson` | `json_graph_lowering_sound`, `json_builder_load_atomic_sound`, `authoring_builder_and_composition_sound`, `builders_status_matrix_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphBuilderClear` | `builders_clear_preserves_inv` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphBuilderBuild` | `authoring_builder_and_composition_sound`, `builders_status_matrix_sound` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphBuilderRelease` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphAddRef` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphRelease` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphGetEntryCount` | `lowerGraph_wellTyped` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrGraphGetEntryAt` | `lowerGraph_topoBandwidth_and_clamped_params`, `autoIn_canonical_order_iso_equivariant` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderCreate` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderSetInChannelOpen` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderSetInChannelStep` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderSetInChannelClose` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderSetOutChannelOpen` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderSetOutChannelPulse` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderSetOutChannelStream` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderSetOutChannelClose` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderSetMergeLoci` | `maxWeightLocus_mem_and_max` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderSetDiagnostic` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderClear` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderBuild` | `api_createRun_and_releaseRun_zero_callbacks` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterBuilderRelease` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterAddRef` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrAdapterRelease` | — | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrChannelOpenContextSetBandwidth` | `scoped_callback_firewall_exact`, `engine_diag_bandwidthClamped_on_open` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrChannelOpenContextSetOutLocus` | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrChannelOpenContextClose` | `scoped_callback_firewall_exact`, `engine_openAutoInStep_exact_trace` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrInChannelContextSupply` | `scoped_callback_firewall_exact`, `engine_stepInChannel_supply_clamped`, `engine_diag_suppliedClamped_on_inStep` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrInChannelContextSetOutLocus` | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrInChannelContextClose` | `scoped_callback_firewall_exact`, `engine_stepInChOne_exact_trace` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrOutChannelContextConsume` | `scoped_callback_firewall_exact`, `controlVolume_conservation`, `controlVolume_adversarial_safety`, `engine_diag_outStep_consumed_and_matchGain_exact` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrOutChannelContextAddMatch` | `scoped_callback_firewall_exact`, `engine_normalizeMatches_ratio_exact`, `engine_diag_outStep_consumed_and_matchGain_exact` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrOutChannelContextSetOutLocus` | `scoped_callback_firewall_exact`, `engine_out_locus_fiber_isolation`, `api_guardedDispatch_reentrancy_and_scope_lifetime` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrOutChannelContextClose` | `scoped_callback_firewall_exact`, `api_outChannelPulse_close_noop`, `controlVolume_close_unsealing`, `engine_controlVolume_hold_and_close_unseal_exact` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrLocusSinkWrite` | `scoped_callback_firewall_exact`, `maxWeightLocus_mem_and_max`, `maxWeightLocus_first_tie_break` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrExecutionCreate` | `api_createRun_and_releaseRun_zero_callbacks`, `engine_createRunCore_zero_callbacks`, `channelId_allocSeq_valid_and_distinct` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrExecutionStep` | `engine_stepRun_preserves_inv`, `api_stepRun_preserves_all_runInv_and_contextInv`, `api_perRun_nonReentrancy_guard`, `api_stepRun_cancelRun_guards_complete` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrExecutionCancel` | `engine_cancelRun_exact_trace`, `api_perRun_nonReentrancy_guard`, `api_stepRun_cancelRun_guards_complete` | C11 ABI 静态校验, 宿主一致性测试套件 |
| `ogmrExecutionGetState` | `api_runGetState_exact` | C11 ABI 静态校验 |
| `ogmrExecutionRelease` | `api_createRun_and_releaseRun_zero_callbacks`, `api_perRun_nonReentrancy_guard` | C11 ABI 静态校验, 宿主一致性测试套件 |

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v1.0.0`）从 Lean 4 形式化源码自动生成。*
