# OGMR 核心协议与数学规范（v0.9.0）

> 开放图测度运行时（Open Graph Measure Runtime）——协议代数、边界耦合与概念世界模型权威规范

OGMR 是一种**开放系统连续与离散混合测度流运行时**，用于将与世界无关的守恒流图代数与任意外部物理、魔法、经济或仿真世界解耦。规范分为四个层次清晰的部分：**第一部分**仅刻画纯核心引擎内部代数与动力学；**第二部分**定义核心与外部世界之间的边界耦合、三出口方程与确定性步进运行时；**第三部分**给出纯概念层的世界—适配器数学模型；**第四部分**提供经机器验证的端到端参考场景及 JSON 交换约定。

具体 C11 函数签名、内存管理、结构体 64 位二进制布局以及 **API 层面适配器回调约束**，请参阅配套规范 [c-api.zh-CN.md](c-api.zh-CN.md)。

## 目录

- [形式化验证摘要](#形式化验证摘要)
- [架构边界总览](#架构边界总览)
- [第一部分：纯核心引擎代数与内部动力学](#第一部分纯核心引擎代数与内部动力学)
  - [1.1 词典代数与规范全源转换路由](#11-词典代数与规范全源转换路由)
  - [1.2 纯表面流图、Core IR 降阶与结构不变式](#12-纯表面流图core-ir-降阶与结构不变式)
  - [1.3 连续内部动力学与因果波推进序](#13-连续内部动力学与因果波推进序)
- [第二部分：核心与世界边界耦合及运行时语义](#第二部分核心与世界边界耦合及运行时语义)
  - [2.1 边界推导、拓扑瓶颈带宽与流标识连续性](#21-边界推导拓扑瓶颈带宽与流标识连续性)
  - [2.2 统一三出口方程与对抗性安全防火墙](#22-统一三出口方程与对抗性安全防火墙)
  - [2.3 开放系统守恒账本与确定性运行时生命周期](#23-开放系统守恒账本与确定性运行时生命周期)
- [第三部分：概念世界与适配器模型](#第三部分概念世界与适配器模型)
  - [3.1 概念适配器契约、凸位置空间与耦合连续性](#31-概念适配器契约凸位置空间与耦合连续性)
- [第四部分：参考场景与 JSON 交换约定](#第四部分参考场景与-json-交换约定)
  - [4.1 经形式化验证的端到端参考场景](#41-经形式化验证的端到端参考场景)
  - [4.2 JSON 交换模式与一致性测试套件](#42-json-交换模式与一致性测试套件)

## 形式化验证摘要

| 验证维度 | 内核反射实测结果 |
|---|---|
| 规范声明条目（`@[ogmr_spec]`） | `53`（含 `39` 条定理） |
| 已证明用户定理（公开 / 全部） | `435` / `550` |
| 基础公理集合 | `propext`, `Classical.choice`, `Quot.sound` |
| JSON Schema 与一致性测试向量 | 4 份 Draft 2020-12 Schema，63 组一致性向量（词典 15 + 图 19 + 运行时 29） |
| C11 二进制 ABI 校验 | 38 个导出函数签名、7 个 32 位枚举与 16 个 64 位结构体布局经 `_Static_assert` 静态验证 |

## 架构边界总览

规范严格区分三类关注点：**纯核心内部动力学**（与任何外部世界无关）、**核心 ↔ 世界边界耦合**（单向测度通道、统一三出口方程与全局开放系统守恒账本），以及**纯概念世界—适配器模型**（凸位置空间、量纲一致性与连续世界半群演化）。

```mermaid
flowchart LR
  subgraph Core["第一部分：纯核心引擎内部"]
    Lex["词典代数与全源最优路由"]
    IR["表面流图 -> Core IR 降阶"]
    Dyn["Skorokhod 管道与 LIF 动力学"]
    Lex --> IR --> Dyn
  end
  subgraph Coupling["第二部分：核心 <-> 世界边界耦合"]
    Bnd["自动 IN 推导与拓扑带宽"]
    Exit["统一三出口方程与对抗防火墙"]
    Run["开放系统账本与 Stage 0..3 运行时"]
    Bnd --> Exit --> Run
  end
  subgraph World["第三部分：概念世界与适配器模型"]
    Adp["图正交概念适配器"]
    Loc["凸 Locus 空间与重心合并"]
    Cont["连续世界半群耦合"]
    Adp --- Loc --- Cont
  end
  Core <--> Coupling <--> World
```

> **与 C11 API 规范的分界**：本文档聚焦协议不变量、数学动力学与概念世界模型，不绑定特定宿主编程语言；所有 C11 句柄生命周期、回调栈帧作用域拒绝码、非重入状态码与 IEEE-754 浮点消毒规则均规范于 [c-api.zh-CN.md](c-api.zh-CN.md)。

---

## 第一部分：纯核心引擎代数与内部动力学

本部分完整刻画 OGMR 内核不依赖任何外部世界或适配器语义的纯数学对象：封闭测度词典、纯有向流图到 Core IR 的降阶规则，以及有限带宽管道与漏积分发放（LIF）节点的连续半群动力学。

### 1.1 词典代数与规范全源转换路由

词典定义了运行时允许出现的所有标量测度、概念签名及其间的有向耗散转换网络，并在构建期静态排除一切套利增殖环。

#### 参数区间与钳制语义

概念参数的值域为闭非空实数区间 $[\text{lo}, \text{hi}] \subseteq [-\infty, +\infty]$，允许单侧或双侧无界端点（在 C11 `OgmrRange` 中使用 `-INFINITY` / `+INFINITY`，在 JSON 中通过省略字段或 `null` 表示）。当图节点传入有限参数值时，核心在图编译阶段将每个参数值确定性地钳制至对应概念已校验的 `ParamRange` 内。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.ParamRange</code>)</summary>

```lean
structure OGMR.ParamRange where
  lo : Option Rat
  hi : Option Rat
```

</details>

#### 测度、概念与有向转换边

词典（`Lexicon`）定义封闭的标量**测度（Measure）**集合（每个测度在测度命名空间内拥有唯一的非空 UTF-8 名称）、**概念（Concept）**集合（每个概念在独立的概念命名空间内拥有唯一的非空 UTF-8 名称、可选绑定测度及有序参数区间列表），以及有向**转换边（Conversion）** $(u \to v,\; \text{rate} > 0,\; 0 \le \text{loss} < 1)$。

当单跳转换将 $\mu$ 单位测度 $u$ 转换为 $v$ 时：
- $(1 - \text{loss}) \cdot \mu$ 通过 `convOut(u)` 流出测度 $u$；
- $\text{loss} \cdot \mu$ 作为未处理耗散直接计入 `unhandled(u)`；
- $\text{rate} \cdot \mu$ 通过 `convIn(v)` 流入测度 $v$。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.Lexicon</code>)</summary>

```lean
structure OGMR.Lexicon (nM : Nat) (nC : Nat) where
  measureNames : Fin nM → String
  converts : List (OGMR.ConvEdge nM Rat)
  concepts : Fin nC → OGMR.ConceptDef nM
```

</details>

#### 多源词典导入与符号解析

跨领域词典组合通过将同一 `OgmrContext` 下的已有词典导入合并词典构建器，再补充桥接转换边来完成：

- **菱形导入幂等**：通过多条依赖路径重复导入同一词典（因而携带相同上下文唯一 ID）为严格幂等合并；
- **命名冲突原子拒绝**：同一命名空间（测度或概念）内若出现不同 ID 占用相同名称，导入原子失败并返回 `ALREADY_EXISTS`，构建器保持原状不变；
- **唯一名称精确解析**：由于每个命名空间内名称严格唯一，精确 UTF-8 符号查询（`ogmrLexiconFindMeasure` / `ogmrLexiconFindConcept`）可唯一解析任意已注册符号。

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

#### 全局无套利充要等价定理

**全局无套利充要定理**：词典转换图存在严格正的单位一致测度估值 $V : M \to \mathbb{R}_{>0}$，使得每条有向转换边 $e = (u \to v)$（满足 $\text{rate}(e) > 0$ 且 $0 \le \text{loss}(e) < 1$）均满足 $V(v) \cdot \text{rate}(e) \le (1 - \text{loss}(e)) \cdot V(u)$，**当且仅当**任意有向环 $c$ 均满足：

$$\prod_{e \in c} \frac{\text{rate}(e)}{1 - \text{loss}(e)} \le 1$$

由于每个因子满足 $1 - \text{loss}(e) \in (0, 1]$，上述条件必然蕴含 $\prod_{e \in c} \text{rate}(e) \le \prod_{e \in c} (1 - \text{loss}(e)) \le 1$，从根本上杜绝任何循环转换凭空增殖测度。核心在词典构建期通过全局 Bellman-Ford 松弛严格判定该条件。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem2_no_arbitrage_iff</code>)</summary>

```lean
theorem OGMR.theorem2_no_arbitrage_iff :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {n : Nat}
    (edges : List (OGMR.ConvEdge n α)),
    (∀ (e : OGMR.ConvEdge n α), e ∈ edges → OGMR.ValidEdge e) →
      ((∃ val, OGMR.IsValidValuation edges val) ↔
        ∀ {s : Fin n} (c : OGMR.Walk edges s s),
          OGMR.LinearOrderedField.le (OGMR.walkGain c) OGMR.LinearOrderedField.one)
```

</details>

#### 多跳转换李雅普诺夫单调性

沿任意合法多跳测度转换路径 $p : s \leadsto t$，沿途累计耗散的估值总和与终点输出测度估值之和永不超过起点输入估值：

$$\text{waste}_V(p, \mu) + V(t) \cdot \mu_{\text{out}} \le V(s) \cdot \mu$$

因此，测度转换网络构成词典上的严格李雅普诺夫（Lyapunov）单调耗散泛函。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem2_multihop_lyapunov_monotone</code>)</summary>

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

#### 规范四元字典序全源最优转换路由

词典通过全局无套利校验后，核心为所有可达的有序测度对 $(u, v)$ 预计算唯一规范的最优转换路由，在全部有向路径上按如下四元字典序最大化目标：

1. **最大化累计转换率** $\prod_e \text{rate}(e)$（主序）；
2. **最小化累计耗散损耗**——等价于最大化累计保留率 $\prod_e (1 - \text{loss}(e))$；
3. **最小化跳数** $|w|$；
4. **字典序最小的测度 ID 顶点序列**（当上述三项完全相等时，保证结果严格独立于导入与注册顺序）。

同测度自路由 $(m, m)$ 恒为零跳恒等路径（`rateProd = 1`、`retentionProd = 1`、`hops = 0`）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.compileApsp_complete_and_optimal</code>)</summary>

```lean
theorem OGMR.compileApsp_complete_and_optimal :
  ∀ {nM : Nat} (edges : List (OGMR.ConvEdge nM Rat)),
    OGMR.validateConversions edges = true →
      ∀ (u v : Fin nM),
        ((OGMR.compileApsp edges u v).isSome = true ↔ Nonempty (OGMR.Walk edges u v)) ∧
          ∀ (w : OGMR.Walk edges u v),
            ∃ rt,
              OGMR.compileApsp edges u v = some rt ∧
                OGMR.routeBetter (OGMR.routeOfWalk w) rt = false
```

</details>

### 1.2 纯表面流图、Core IR 降阶与结构不变式

作者层使用极简纯图 $G = (V, E)$ 描述流拓扑；编译器在运行前将其无损降阶为仅含三种正交节点的 Core IR，并通过谱校验消除所有非压缩零延迟环。

#### 纯 $G = (V, E)$ 图表面模型与出口约束

表面流图采用纯粹的有向多重图 $G = (V, E)$，不包含任何显式端口（Port）声明、虚拟 `WORLD` 哨兵边或边界带宽字段。

- 每个节点携带 `(measure, threshold Θ ≥ 0, leak γ ≥ 0, conceptId?, params[])`；
- 每条内部信道 `(fromNode, toNode, exit?, weight ∈ [0, 1], B ∈ (0, +∞])` 严格连接 $V$ 内两个节点，且带宽严格为正（$B > 0$）；
- **出口约束（Exit Discipline）**：无概念内部节点（`conceptId = none`）的出边必须标记为 `exit = none`；绑定概念的外部动作节点（`conceptId = some c`）的出边划分为三个互斥出口：`flow`（静态预分流）、`match_`（目标接触/命中耦合）与 `rest`（余量补集）。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.FlowGraph</code>)</summary>

```lean
structure OGMR.FlowGraph (nM : Nat) (nC : Nat) (nV : Nat) where
  nodes : Fin nV → OGMR.NodeDef nM nC
  edges : List (OGMR.EdgeDef nV)
```

</details>

#### 代数纯净核心中间表示（Core IR）与确定性降阶

编译阶段将每张通过静态校验的表面 `FlowGraph` 确定性降阶为仅含三种正交变体的核心中间表示 `CoreGraph`，在执行前彻底消除表面语法糖：

1. **`.router (measure)`**：无状态零阈值内部路由器（$\Theta = 0$，无概念）；
2. **`.lif (measure, threshold, leak)`**：有状态漏积分发放（LIF）标量累积器（$\Theta > 0, \gamma \ge 0$）；
3. **`.worldOut (measure, conceptId, params, topoB)`**：零阈值世界动作输出节点，携带已钳制参数与核心推导的拓扑瓶颈带宽。

任何同时配置阈值累积（$\Theta > 0$）与世界概念（`conceptId = some c`）的表面节点，均会被确定性展开为两个相连的 Core IR 节点：`.lif →(weight = 1, B = +∞) .worldOut`。

<details>
<summary>形式化 Lean 4 声明 (归纳类型 <code>OGMR.CoreNode</code>)</summary>

```lean
inductive OGMR.CoreNode (nM : Nat) (nC : Nat) : Type where
  | router : Fin nM → OGMR.CoreNode nM nC
  | lif : Fin nM → Rat → Rat → OGMR.CoreNode nM nC
  | worldOut : Fin nM → Fin nC → List Rat → OGMR.Bandwidth Rat → OGMR.CoreNode nM nC
```

</details>

#### 静态校验与良类型降阶完备性

静态图校验保证在创建任何运行时实例前，降阶得到的 `CoreGraph` 满足以下全部结构与类型不变式：

1. 每条内部边具有严格正带宽 $B \in (0, +\infty]$、非负权重，且两端点测度之间存在词典全源可达的转换路由；
2. 每个节点的出边权重和满足次马尔可夫约束（$\le 1$；世界动作节点按 `FLOW` / `MATCH` / `REST` 三个出口分别 $\le 1$）；
3. 每个世界动作节点与所引用概念的绑定测度一致，且参数数量严格匹配并已钳制在概念的 `[lo, hi]` 区间内；
4. 每张可执行图至少包含一个自动 `IN` 入口，且所有内部边具有严格唯一的 `edgeId`。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.lowerGraph_wellTyped</code>)</summary>

```lean
theorem OGMR.lowerGraph_wellTyped :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      OGMR.CoreGraphWellTyped clex (OGMR.lowerGraph clex g)
```

</details>

#### 零延迟子图严格压缩保证

考虑由所有离开内部节点（或世界动作节点 `FLOW` 出口）且满足 $B = +\infty, w > 0$ 的边构成的零延迟子图 $G_0$。静态校验通过强连通分量谱分析强制要求：$G_0$ 中的**每一个**非空有向环均为严格压缩环（环上边权重与测度转换率之乘积严格 $< 1$）。因此，无损无穷带宽死循环在编译期即被拒绝，而所有合法的零延迟反馈环均以几何级数收敛至零。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.validateGraph_zeroLatencyCycles_contractive</code>)</summary>

```lean
theorem OGMR.validateGraph_zeroLatencyCycles_contractive :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g : OGMR.FlowGraph nM nC nV),
    OGMR.validateGraph clex g = true →
      ∀ {u : Fin nV} (c : OGMR.ZeroWalk clex g u u),
        1 ≤ OGMR.zeroWalkLen c → OGMR.zeroWalkGain c < 1
```

</details>

#### 模块化模式与组合的无损展平透明性

可复用的模块化子图（`Pattern`，允许零个自动 `IN` 入口）与多实例组合（`Composition`）在编译期无损展平为一张纯 Core IR 图，运行期零额外开销、零来源标识（`instanceId`/`nodeId`）泄露。将任意独立 `Pattern` 包装为单实例无连线 `Composition` 后，所得 Core IR 与任意世界、适配器、配置及调度下的运行轨迹完全恒等。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.composition_single_instance_runtime_equiv</code>)</summary>

```lean
theorem OGMR.MetaTheorems.composition_single_instance_runtime_equiv :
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

#### 平行边线性叠加等价性

对任意满足 $w_1, w_2 \ge 0$ 且 $w_1 + w_2 \le 1$ 的平行内部边，在内部边分配与 `FLOW` 预分流中，按 $(w_1, w_2)$ 拆分流出的总量 $(w_1 + w_2)\Delta q$ 与剩余量 $(1 - (w_1 + w_2))\Delta q$ 与单条合并边 $w_1 + w_2$ 完全相等。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.parallel_edge_superposition_equiv</code>)</summary>

```lean
theorem OGMR.MetaTheorems.parallel_edge_superposition_equiv :
  ∀ {nCV : Nat} (e1 e2 eMerged : OGMR.CoreEdge nCV) (w1 w2 dq : Rat),
    0 ≤ w1 →
      0 ≤ w2 →
        w1 + w2 ≤ 1 →
          e1.weight = w1 →
            e2.weight = w2 →
              eMerged.weight = w1 + w2 →
                List.foldl (fun acc p => acc + p.snd) 0
                      (OGMR.allocateEdges [e1, e2] dq).fst =
                    List.foldl (fun acc p => acc + p.snd) 0
                      (OGMR.allocateEdges [eMerged] dq).fst ∧
                  (OGMR.allocateEdges [e1, e2] dq).snd =
                      (OGMR.allocateEdges [eMerged] dq).snd ∧
                    List.foldl (fun acc p => acc + p.snd) 0
                        (OGMR.allocateFlow [e1, e2] dq) =
                      List.foldl (fun acc p => acc + p.snd) 0
                        (OGMR.allocateFlow [eMerged] dq)
```

</details>

### 1.3 连续内部动力学与因果波推进序

内部有限带宽边与带阈值累积节点共享统一的连续时间数学基础，确保步长细化下的半群一致性与无振荡数值稳定性。

#### Skorokhod 有限带宽队列半群不变性

对任意持续供给的有限带宽 Skorokhod 管道（任意初始缓冲 $Q_0 \ge 0$、常定流入速率 $I \ge 0$、有限带宽 $b \ge 0$，同时涵盖饱和态 $I \ge b$ 与排空态 $I < b$），执行**先注水后切片（Refill-Then-Slice）**（$Q_{\text{in}} = Q + I\Delta\tau$，$\Delta q = \min(Q_{\text{in}}, b\Delta\tau)$，$q' = Q_{\text{in}} - \Delta q$）时，将任意时间步细分为 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 所得累计输出（$\Delta q_1 + \Delta q_2 = \Delta q_T$）与最终缓冲（$q_2 = q_T$）与整步执行完全恒等。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Continuity.theorem_open_queue_semigroup_invariance</code>)</summary>

```lean
theorem OGMR.Continuity.theorem_open_queue_semigroup_invariance :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q0 I b dt₁ dt₂ : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
              have Q1in :=
                OGMR.LinearOrderedField.add Q0 (OGMR.LinearOrderedField.mul I dt₁);
              have dq1 := OGMR.sliceQty Q1in dt₁ (OGMR.Bandwidth.finite b);
              have q1 := OGMR.LinearOrderedField.sub Q1in dq1;
              have Q2in :=
                OGMR.LinearOrderedField.add q1 (OGMR.LinearOrderedField.mul I dt₂);
              have dq2 := OGMR.sliceQty Q2in dt₂ (OGMR.Bandwidth.finite b);
              have q2 := OGMR.LinearOrderedField.sub Q2in dq2;
              have QTin :=
                OGMR.LinearOrderedField.add Q0
                  (OGMR.LinearOrderedField.mul I (OGMR.LinearOrderedField.add dt₁ dt₂));
              have dqTot :=
                OGMR.sliceQty QTin (OGMR.LinearOrderedField.add dt₁ dt₂)
                  (OGMR.Bandwidth.finite b);
              have qTot := OGMR.LinearOrderedField.sub QTin dqTot;
              OGMR.LinearOrderedField.add dq1 dq2 = dqTot ∧ q2 = qTot
```

</details>

#### 多级串联管道半群不变性

两条有限带宽 Skorokhod 管道 $Q_1(b_1) \to Q_2(b_2)$ 在常定流入 $I$ 下级联时，在任意步长细分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 下满足严格的二级半群不变性：两子步后的累计下游输出以及两级最终缓冲状态与整步 $\Delta\tau_1 + \Delta\tau_2$ 执行完全相等。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.two_stage_skorokhod_semigroup</code>)</summary>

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

</details>

#### 连续漏积分发放（LIF）动力学与步内跨阈切分

带有阈值 $\Theta > 0$ 与漏率 $\gamma \ge 0$ 的次阈值累积节点遵循连续漏积分发放（LIF）常微分方程：

$$\frac{dA}{d\tau} = I - \gamma A, \qquad A(\Delta\tau) = \alpha(\gamma\Delta\tau)\,A(0) + \beta(\gamma\Delta\tau)\,I\,\Delta\tau$$

其中 $\alpha(x) = e^{-x}$、$\beta(x) = \frac{1 - \alpha(x)}{x}$（且 $\alpha(0) = \beta(0) = 1$）。对任意满足乘法半群律 $\alpha_1 \cdot \alpha_2 = \alpha_{1+2}$ 的衰减因子，状态更新与积分漏出在任意步长拆分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 下严格不变。在 `EXACT_SUBSTEP` 模式下，当连续流入使 $A(\tau)$ 于步内时刻 $\tau_0 \in [0, \Delta\tau]$ 跨过 $\Theta$ 时，引擎在 $\tau_0$ 处切分区间，以精确余时 $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$ 向下游发射离散量子 $\Theta$，并保证两段子区间严格守恒。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Continuity.theorem_lif_semigroup_invariance</code>)</summary>

```lean
theorem OGMR.Continuity.theorem_lif_semigroup_invariance :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (gamma I A0 dt₁ dt₂ a1 a2 : α),
    gamma ≠ OGMR.LinearOrderedField.zero →
      have A1 := OGMR.Continuity.lifNext gamma I A0 a1;
      have A2 := OGMR.Continuity.lifNext gamma I A1 a2;
      have L1 := OGMR.Continuity.lifLeak gamma I A0 dt₁ a1;
      have L2 := OGMR.Continuity.lifLeak gamma I A1 dt₂ a2;
      have AT := OGMR.Continuity.lifNext gamma I A0 (OGMR.LinearOrderedField.mul a1 a2);
      have LT :=
        OGMR.Continuity.lifLeak gamma I A0 (OGMR.LinearOrderedField.add dt₁ dt₂)
          (OGMR.LinearOrderedField.mul a1 a2);
      A2 = AT ∧ OGMR.LinearOrderedField.add L1 L2 = LT
```

</details>

#### 单调 L-稳定 Padé [0/3] 衰减核

核心默认的精确有理数 LIF 衰减核采用 $e^{-x}$ 的 `[0/3]` Padé 逼近：

$$\alpha(x) = \frac{1}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}, \qquad \beta(x) = \frac{1 - \alpha(x)}{x} = \frac{1 + \frac{x}{2} + \frac{x^2}{6}}{1 + x + \frac{x^2}{2} + \frac{x^3}{6}}$$

对任意 $x = \gamma\Delta\tau > 0$，$\alpha(x)$ 与 $\beta(x)$ 均严格位于 $(0, 1)$ 内且随 $x$ 严格单调递减，满足 L-稳定上界 $\alpha(x) < \frac{1}{1+x} \to 0$（$x \to +\infty$），完全消除振荡与负值反弹。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.pade03_l_stable</code>)</summary>

```lean
theorem OGMR.pade03_l_stable :
  ∀ {x : Rat}, 0 < x → OGMR.pade03Alpha x < 1 / (1 + x)
```

</details>

#### 凝聚 DAG 因果波推进序

在 Stage 2 中，就绪的内部有限带宽缓冲（`IntBuf`）与开放输出信道（`OutCh`）严格按**凝聚 DAG 因果秩**顺序推进：

$$\text{rank}(\text{OutCh}(u)) = 2\,r(u) \;<\; \text{rank}(\text{IntBuf}(u \to v)) = 2\,r(u) + 1 \;<\; \text{rank}(\text{OutCh}(v)) = 2\,r(v)$$

跨越任意跨强连通分量边 $(u \to v)$ 时，上游阶段总在同一时间拍内先向下游注水，下游再执行切片，从而在保持强连通反馈环双缓冲语义的同时实现跨多拍的严格切步不变性。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.stage2_causal_rank_strict_order</code>)</summary>

```lean
theorem OGMR.MetaTheorems.stage2_causal_rank_strict_order :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) (ce1 ce2 : OGMR.CoreEdge nCV),
    OGMR.coreTopoRank cg ce1.fromNode < OGMR.coreTopoRank cg ce1.toNode →
      ce2.fromNode = ce1.toNode →
        OGMR.coreNodeStage2Rank cg ce1.fromNode < OGMR.coreEdgeStage2Rank cg ce1 ∧
          OGMR.coreEdgeStage2Rank cg ce1 < OGMR.coreNodeStage2Rank cg ce1.toNode ∧
            OGMR.coreEdgeStage2Rank cg ce1 < OGMR.coreEdgeStage2Rank cg ce2
```

</details>

---

## 第二部分：核心与世界边界耦合及运行时语义

本部分定义纯核心图如何通过单向测度边界信道与外部世界交换测度，包括自动入口推导、流连续性、统一三出口方程、对抗输入防火墙、开放系统全局守恒账本以及确定性四阶段步进流水线。

### 2.1 边界推导、拓扑瓶颈带宽与流标识连续性

边界信道无需手工端口声明：自动 `IN` 入口与传递式拓扑带宽均由图结构确定性导出，而代数 `StreamKey` 保证连续流跨拍复用同一活跃信道。

#### 自动入口推导与图同构等变开启序

编译可执行图时，每个无概念且总内部入度为 $0$ 的节点自动成为一个 `IN` 输入边界信道。为保证首拍开启顺序确定且与节点/边的编写顺序无关，核心仅依据图拓扑、测度、概念、权重与带宽为各自动 `IN` 节点计算规范拓扑签名并排序。对任意入口签名互异的图同构 $\pi : G_1 \cong G_2$，自动 `IN` 开启序列严格等变（$\text{entries}(G_2) = \pi(\text{entries}(G_1))$），且开启的入口测度序列完全相同。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant</code>)</summary>

```lean
theorem OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant :
  ∀ {nM nC nV : Nat} (clex : OGMR.CompiledLexicon nM nC) (g1 g2 : OGMR.FlowGraph nM nC nV)
    (π : Fin nV → Fin nV),
    OGMR.FlowGraphIso g1 g2 π →
      (List.map (OGMR.topoSig clex g1 nV) (OGMR.autoInNodes g1)).Nodup →
        OGMR.canonicalAutoInNodes clex g2 = List.map π (OGMR.canonicalAutoInNodes clex g1)
```

</details>

#### 传递式单位一致拓扑瓶颈带宽

核心跨无状态路由器推导只读、传递式且单位一致的拓扑瓶颈带宽 `topologyBandwidth` $\in (0, +\infty]$，并在 `openChannel` 回调中作为参考提示提供给适配器（适配器拥有最终裁量权，可返回任意有效带宽 $B_{\text{eff}} \in [0, +\infty]$）：

- **自动 `IN` 入口节点**：对所有活跃出边计算 $B_e / w_e$ 的最小值（递归穿透无状态路由器，并按规范 APSP 转换率 $R^*$ 跨测度换算）；
- **外部动作 `OUT` 节点**：取传递供给上限与传递 `FLOW` 排泄上限之最小值，其中供给上限将各入边带宽通过 $R^*(m_u \to m_v)$ 换算为本节点测度单位后求和（无上游限流时为 $+\infty$）。

<details>
<summary>形式化 Lean 4 声明 (定义 <code>OGMR.topoInBandwidth</code>)</summary>

```lean
def OGMR.topoInBandwidth :
  {nM nC nV : Nat} →
    OGMR.CompiledLexicon nM nC → OGMR.FlowGraph nM nC nV → Fin nV → OGMR.Bandwidth Rat
```

</details>

#### 结构等价重构下的拓扑带宽不变性

不改变有效传输能力的图结构重构严格保持核心推导的 `topologyBandwidth` 不变：

- 在入口与动作节点之间插入无状态 `.router` 节点（串联带宽 $b_1$ 与 $b_2$），其入口与出口拓扑瓶颈带宽均恒等于单条直连边 $\min(b_1, b_2)$；
- 将带阈值的动作语法糖节点 `Node(Θ > 0, γ, concept c)` 显式展开为 `Lif(Θ > 0, γ) →(B = +∞) WorldOut(c)` 后，入口与出口拓扑瓶颈带宽完全恒等。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.stateless_router_splice_topoB_invariant</code>)</summary>

```lean
theorem OGMR.MetaTheorems.stateless_router_splice_topoB_invariant :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC) (m : Fin nM) (c : Fin nC)
    (ps : List Rat) (b1 b2 : OGMR.Bandwidth Rat),
    OGMR.topoInBandwidth clex (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
        OGMR.topoInBandwidth clex
          (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2)) ⟨0, ⋯⟩ ∧
      OGMR.topoOutBandwidth clex (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2)
            ⟨2, ⋯⟩ =
          OGMR.topoOutBandwidth clex
            (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2)) ⟨1, ⋯⟩ ∧
        OGMR.topoInBandwidth clex (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2)
            ⟨0, ⋯⟩ =
          OGMR.bwMin b1 b2
```

</details>

#### 连续流代数标识与单信道持久复用

每条连续测度流均携带代数流标识 `StreamKey`，精确区分其因果来源：开放入口信道（`inCh`）、内部有限带宽管道（`intEdge`）、外部输出 `FLOW` 流（`outFlow`）、离散 LIF 脉冲（`lifPulse`）以及同拍多命中槽位（`matchSlot`）。

共享同一 `(nodeId, measureId, streamKey)` 的连续令牌在多拍间自动续充同一活跃 `OUT` 信道，杜绝反复开关抖动（即使上游 `IntBuf` 在某拍排空并于后续脉冲重新注入）；同拍内触发的多个不同 `MATCH` 目标则通过 `matchSlot` 自动隔离为互不干扰的下游信道。

<details>
<summary>形式化 Lean 4 声明 (归纳类型 <code>OGMR.StreamKey</code>)</summary>

```lean
inductive OGMR.StreamKey : Type where
  | inCh : Nat → OGMR.StreamKey
  | intEdge : Nat → OGMR.StreamKey
  | outFlow : Nat → OGMR.StreamKey
  | lifPulse : Nat → OGMR.StreamKey
  | matchSlot : OGMR.StreamKey → Nat → OGMR.StreamKey
```

</details>

### 2.2 统一三出口方程与对抗性安全防火墙

每个开放边界信道在单拍内通过同一套闭式代数方程完成 `FLOW`、`absorbed`、`MATCH`、`REST` 与密封余量 $q_{\text{after}}$ 的守恒切分，并对任意越界外部输入提供无条件安全隔离。

#### 统一三出口方程与密封缓冲律

对任意缓冲存量 $Q \ge 0$、时间步长 $\Delta\tau \ge 0$、静态预分流比例 $W_{\text{flow}} \in [0, 1]$、实际消耗 $c \in [0, (1 - W_{\text{flow}})\Delta q]$、归一化命中增益 $g_k \ge 0$（$\sum_k g_k \le 1$）、有效带宽 $B \in [0, +\infty]$ 及关闭标志 $\text{closing} \in \{\text{false}, \text{true}\}$，单拍边界信道结算遵循统一三出口方程：

$$\Delta q = \begin{cases} \min(Q, B \cdot \Delta\tau) & B < +\infty \\ Q & B = +\infty \end{cases}, \qquad q_{\text{after}} = Q - \Delta q$$
$$\mu_{\text{flow}} = W_{\text{flow}} \cdot \Delta q, \qquad \text{budget} = (1 - W_{\text{flow}}) \cdot \Delta q, \qquad r_{\text{slice}} = \text{budget} - c$$
$$P = \begin{cases} r_{\text{slice}} & \text{当 } \neg\text{closing}\; (q_{\text{after}} \text{ 严格密封}) \\ r_{\text{slice}} + q_{\text{after}} & \text{当 } \text{closing}\; (q_{\text{next}} = 0) \end{cases}$$
$$\mu_{\text{match}, k} = g_k \cdot P, \qquad \mu_{\text{rest}} = \left(1 - \sum_k g_k\right) \cdot P, \qquad q_{\text{next}} = \begin{cases} q_{\text{after}} & \text{当 } \neg\text{closing} \\ 0 & \text{当 } \text{closing} \end{cases}$$

信道保持开放期间，余量缓冲 $q_{\text{after}}$ 对适配器及全部下游出口严格密封；仅当信道关闭时，$q_{\text{after}}$ 才并入出口分配池 $P$。

<details>
<summary>形式化 Lean 4 声明 (定义 <code>OGMR.channelStep</code>)</summary>

```lean
def OGMR.channelStep :
  {α : Type} →
    [F : OGMR.LinearOrderedField α] →
      α → α → α → α → List α → OGMR.Bandwidth α → Bool → OGMR.ChannelStepOut α
```

</details>

#### 单步精确守恒与未连边耗散路由

无论处于开放步还是关闭步，统一三出口方程均严格满足单步精确守恒：

$$\mu_{\text{flow}} + c + \sum_k \mu_{\text{match}, k} + \mu_{\text{rest}} + q_{\text{next}} = Q$$

此外，`MATCH` 或 `REST` 出口上任意未被连边权重覆盖的次马尔可夫余量（$1 - W_{\text{match}}$ 或 $1 - W_{\text{rest}}$）直接进入终端未处理耗散信道，绝不篡改 `FLOW` 分配，亦不存在双重花费。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem1_conservation</code>)</summary>

```lean
theorem OGMR.theorem1_conservation :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt w_flow consumed : α) (gains : List α)
    (B : OGMR.Bandwidth α) (closing : Bool),
    have out := OGMR.channelStep Q dt w_flow consumed gains B closing;
    OGMR.LinearOrderedField.add
        (OGMR.LinearOrderedField.add
          (OGMR.LinearOrderedField.add (OGMR.LinearOrderedField.add out.mu_flow consumed)
            (OGMR.sumList out.mu_matches))
          out.mu_rest)
        out.q_next =
      Q
```

</details>

#### 有限带宽到无穷带宽的连续极限与 Lipschitz 稳定性

有限带宽与无穷带宽构成连续统一的代数族，二者之间不存在语义割裂：只要有限带宽满足 $b \cdot \Delta\tau \ge Q$，有限带宽 $b$ 下的 `channelStep` 输出与 $B = +\infty$ **完全恒等**。在更小带宽下，切片量 $\Delta q(b)$ 随 $b$ 单调非降且满足 Lipschitz 连续性 $|\Delta q(b_2) - \Delta q(b_1)| \le |b_2 - b_1| \cdot \Delta\tau$。同时，开放期无条件密封 $q_{\text{after}}$ 消除了基于 $q_{\text{after}} = 0$ 分支所必然引发的阈值跳变不连续性。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem1_exact_limit_at_large_B</code>)</summary>

```lean
theorem OGMR.theorem1_exact_limit_at_large_B :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt w_flow consumed : α) (gains : List α)
    (b : α) (closing : Bool),
    OGMR.LinearOrderedField.le Q (OGMR.LinearOrderedField.mul b dt) →
      OGMR.channelStep Q dt w_flow consumed gains (OGMR.Bandwidth.finite b) closing =
        OGMR.channelStep Q dt w_flow consumed gains OGMR.Bandwidth.infinite closing
```

</details>

#### 对抗性输入安全防火墙与比例增益归一化

即便任意或对抗性适配器返回越界带宽、负值或超额消耗，或单步累计命中增益之和超过 $1$，核心执行的无条件消毒（钳制 $b \ge 0$、$\Delta\tau \ge 0$、$W_{\text{flow}} \in [0, 1]$、$c \in [0, \text{budget}]$，并在 $\sum_k \max(0, g_k) > 1$ 时按比例归一化增益同时保持两两比值不变）仍可绝对保证：

1. 全部输出分量严格非负（$\mu_{\text{flow}}, c', \mu_{\text{match}, k}, \mu_{\text{rest}}, q_{\text{next}} \ge 0$）；
2. 精确守恒恒成立；
3. 开放步总流出量严格受限于 $\max(0, b) \cdot \max(0, \Delta\tau)$ 且 $q_{\text{next}} = q_{\text{after}}$。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem1_adversarial_open_safety</code>)</summary>

```lean
theorem OGMR.theorem1_adversarial_open_safety :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] (Q dt rawWFlow rawConsumed b : α)
    (rawGains : List α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q →
      have res :=
        OGMR.sanitizedChannelStep Q dt rawWFlow rawConsumed rawGains
          (OGMR.Bandwidth.finite b) false;
      have out := res.fst;
      have c' := res.snd;
      have cap :=
        OGMR.LinearOrderedField.mul (OGMR.fclampNonneg b) (OGMR.fclampNonneg dt);
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_flow ∧
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero c' ∧
          (∀ (m : α),
              m ∈ out.mu_matches →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero m) ∧
            OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.mu_rest ∧
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero out.q_next ∧
                OGMR.LinearOrderedField.le
                    (OGMR.LinearOrderedField.add
                      (OGMR.LinearOrderedField.add
                        (OGMR.LinearOrderedField.add out.mu_flow c')
                        (OGMR.sumList out.mu_matches))
                      out.mu_rest)
                    cap ∧
                  OGMR.LinearOrderedField.add
                        (OGMR.LinearOrderedField.add
                          (OGMR.LinearOrderedField.add
                            (OGMR.LinearOrderedField.add out.mu_flow c')
                            (OGMR.sumList out.mu_matches))
                          out.mu_rest)
                        out.q_next =
                      Q ∧
                    out.q_next = out.q_after
```

</details>

#### 碰撞关闭步的 $O(\Delta\tau)$ 离散收敛界

当有限带宽信道在飞行途中因外部碰撞事件关闭（`closing = true`，$g = 1$）时，释放至碰撞分配池 $P = r_{\text{slice}} + q_{\text{after}}$ 超出瞬时剩余缓冲 $q_{\text{after}}$ 的离散误差严格满足：

$$0 \le P - q_{\text{after}} \le (1 - W_{\text{flow}}) \cdot b \cdot \Delta\tau$$

保证随 $\Delta\tau \to 0$ 以 $O(\Delta\tau)$ 速率严格收敛至连续碰撞极限。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Continuity.theorem_collision_step_discretization_bound</code>)</summary>

```lean
theorem OGMR.Continuity.theorem_collision_step_discretization_bound :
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

### 2.3 开放系统守恒账本与确定性运行时生命周期

运行时以实时导出的物理持仓 `held` 锚定全系统开放账本，并通过 Stage 0..3 确定性推进全部流入、级联、因果波、持久耗散汇与终止闭合。

#### 开放系统全局守恒账本

运行时为已编译词典中的每种测度 $m$ 维护五个累计非负的边界与转换列（`inflow`、`convIn`、`convOut`、`absorbed`、`unhandled`）。瞬时持仓 `held` **绝不**作为独立可变计数器重复存储，而是直接由节点累积器、内部有限带宽缓冲、开放外部输出缓冲及在途令牌中的物理存量实时求和导出：

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

该守恒等式在每一次原子状态迁移（流入、单跳转换、漏出、路由、世界结算与终止）后均严格保持。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.MeasureLedger</code>)</summary>

```lean
structure OGMR.MeasureLedger (α : Type) where
  inflow : α
  convIn : α
  convOut : α
  absorbed : α
  unhandled : α
```

</details>

#### 四阶段确定性步进流水线与归纳不变式

每次步进将活跃 Run 确定性地推进四个阶段：

- **Stage 0（开启、重置与唤醒）**：首拍按规范拓扑序开启全部自动 `IN` 信道；重置本拍标志位；以 $\Delta\tau = 0, \text{budget} = 0$ 结算所有被唤醒的 `IN`/`OUT` 信道并解算直接级联；
- **Stage 1（流入与同步级联）**：步进全部开放 `IN` 信道（强制 $0 \le \text{supplied} \le B_{\text{eff}} \cdot \Delta\tau$），在 `FIXED` 模式下执行次阈值 LIF 衰减，并推进零延迟转换、路由与阈值发放；
- **Stage 2（凝聚 DAG 因果波与持久耗散刷出）**：按凝聚 DAG 因果秩顺序推进就绪 `IntBuf` 与开放 `OUT` 信道（每项每拍至多一次），在 `EXACT_SUBSTEP` 模式下补齐节点剩余衰减，并统一刷出合并后的持久 `OUT(NONE)` 耗散信道；
- **Stage 3（排空关闭与终止判定）**：关闭已自然排空的边界信道；若无开放信道、缓冲存量、就绪 LIF 节点或持续衰减累积器，则将不可达的非漏出死态存量刷入 `OUT(NONE)` 并转入 `FINISHED`。

每一个原语与阶段均归纳保持统一强不变式 `RunInv`：开放系统账本守恒（以物理 `held` 导出）、全量非负性、`ClosedOutZeroQ` 以及 1-based 单调无碰撞信道槽位不变式（`ChannelIdInv`）。

<details>
<summary>形式化 Lean 4 声明 (定义 <code>OGMR.RunInv</code>)</summary>

```lean
def OGMR.RunInv :
  {nM nC nCV : Nat} →
    {Locus : Type} → OGMR.CoreGraph nM nC nCV → OGMR.RunState nM nC nCV Locus → Prop
```

</details>

#### 正常终止、死态刷出与零持仓精确闭合

只要活跃 Run 自然转入终止态（`status = .finished`），**所有**边界信道（`IN`、`OUT(concept)` 与 `OUT(NONE)`）均已关闭，全部物理缓冲与节点累积器严格归零（`held = 0`），且每种测度 $m$ 的开放系统账本均零残差闭合：

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.engine_stepRunCore_finished_exact_conservation</code>)</summary>

```lean
theorem OGMR.engine_stepRunCore_finished_exact_conservation :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig)
    (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat),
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

</details>

#### 立即取消与可逆调制干净回滚

显式取消活跃 Run 会立即转入 `CANCELLED`，并携各信道当前实时 `locus` 向**每一个**尚未关闭的 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道派发 `closeChannel(CANCELLED)`。取消过程执行零次 `stepChannel` 回调、触发零次下游级联，确保成对可逆世界调制安全回滚，同时保持冻结存量的精确守恒。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.engine_cancelRun_all_closed</code>)</summary>

```lean
theorem OGMR.engine_cancelRun_all_closed :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    vr.run.status = OGMR.RunStatus.active →
      (OGMR.cancelRunCore cg adp vr).run.status = OGMR.RunStatus.cancelled ∧
        OGMR.AllBoundaryClosed (OGMR.cancelRunCore cg adp vr).run
```

</details>

#### 开启即关闭与零带宽入口即时收口

两条即时关闭边界规则用于消除多余回调并根除僵尸运行态：

1. **`OUT(concept)` 开启即关闭**：若适配器在 `openChannel` 期间主动关闭信道（例如目标无效或完全免疫），核心完全跳过 `stepChannel`（零 `FLOW`、零吸收），将到达的测度 $Q$ 直接转交 `REST` 出口（未连边则走耗散），并立即派发 `closeChannel(BY_WORLD)`；
2. **零带宽 `IN` 入口即时关闭**：若 `openChannel` 对自动 `IN` 入口返回 $B_{\text{eff}} = 0$（包含负值或 `NaN` 钳制后的 `0`），核心立即以 `BY_WORLD` 关闭该 `IN` 信道，避免零容量源头使 Run 永久卡死在 `ACTIVE`（若返回 $B_{\text{eff}} = +\infty$ 且未主动关闭，则保持该入口为持续供给流）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.engine_openClose_skips_concept_step</code>)</summary>

```lean
theorem OGMR.engine_openClose_skips_concept_step :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts) (conceptId : Fin nC)
    (params : List Rat) (topoB : OGMR.Bandwidth Rat) (tickDt : Rat),
    have res := OGMR.vrFeedHeadToOutCh adp vr htok conceptId params topoB tickDt;
    have resNoStep :=
      OGMR.vrFeedHeadToOutCh (OGMR.adapterNoConceptStep adp) vr htok conceptId params
        topoB tickDt;
    res.world = resNoStep.world ∧
      res.run = resNoStep.run ∧
        ∀ (m : Fin nM), (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed
```

</details>

#### 不可拒绝终端耗散汇与单拍单步合并

连续未处理耗散（如 LIF 衰减漏出、连续转换损耗或未连边连续 `MATCH`/`REST` 溢出）按流来源共享持久终端 `OUT(NONE)` 信道。同一时间拍内到达同一持久耗散汇的多次分块通过 `mergeLoci` 合并，并于 Stage 2 末**每信道每拍至多触发一次 `stepChannel`**，不遗留未刷出积压，且适配器无权拒绝或拖延交付。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick</code>)</summary>

```lean
theorem OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    (OGMR.MetaTheorems.flushedUnhandledChannels vr.run).Nodup ∧
      ∀ (u : OGMR.UnhandledChState nM Locus),
        u ∈ (OGMR.vrFlushPersistentUnhandled adp vr).run.unhandledChs →
          (!u.closed) = true → u.pendingAmt ≤ 0
```

</details>

#### 多测度单位缩放齐次性与尺度不变微尘终止

核心全部数值算子对任意正单位缩放 $m \mapsto \lambda m$（$\lambda > 0$）均满足正一次齐次性：`sliceQty`、`channelStep`、`allocateEdges` 与 `allocateFlow` 均随 $\lambda$ 线性缩放。同时，微尘终止阈值采用纯无量纲相对比率（`quantumEpsilon` $\varepsilon \ge 0$）：

- **零延迟压缩环**：当 $\text{amount} < \varepsilon \cdot \text{refScale}$ 时刷出微尘；
- **次阈值 LIF 衰减尾迹**（仅当无可达上游活跃源时）：当 $\text{rem} < \varepsilon \cdot \Theta_v$ 时刷出尾迹。

因不等式两侧同乘 $\lambda$，微尘终止判定在不同物理量级（如焦耳与微焦耳）间严格保持尺度不变。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant</code>)</summary>

```lean
theorem OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant :
  ∀ (lam a refScale qEps : Rat),
    0 < lam → (lam * a < qEps * (lam * refScale) ↔ a < qEps * refScale)
```

</details>

---

## 第三部分：概念世界与适配器模型

本部分从纯数学与概念视角定义目标世界 $W$、凸上下文空间 `Locus` 以及概念适配器的语义职责。本部分讨论的是**概念层适配器**；关于 C11 回调指针、栈帧作用域令牌与错误码约束，请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。

### 3.1 概念适配器契约、凸位置空间与耦合连续性

概念适配器仅凭边界信道携带的局部语义信息驱动世界变化，与图内部拓扑完全正交；良态适配器配合连续世界半群演化即可获得全系统步长切分不变性。

#### 概念世界—适配器边界与图正交性

概念适配器将纯粹的 OGMR 核心耦合至任意目标世界 $W$ 与上下文空间 `Locus`（$x$）。核心绝不向适配器暴露图拓扑、模式实例 ID 或节点 ID；一切世界行为仅由 `(direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)` 决定。

- **不可逆转移**：永久性世界效应（如能量消耗、伤害、冲量）在 `stepChannel` 中按吸收测度成比例生效；
- **成对可逆调制**：持续性状态效应（如护盾、增益、力场）在 `openChannel` / `stepChannel` 中施加，并在必然送达的 `closeChannel` 回调中干净撤销（无论原因为 `DEPLETED`、`BY_WORLD` 还是 `CANCELLED`）；
- **不可拒绝终端耗散**：`conceptId = none`（`OUT(NONE)`）的信道代表返还环境的未处理测度（放热、余波、溢出、退款）；适配器可依 `locus` 观测并具象化其效应，但不可拒绝或截留交付。

<details>
<summary>形式化 Lean 4 声明 (结构 <code>OGMR.Adapter</code>)</summary>

```lean
structure OGMR.Adapter (nM : Nat) (nC : Nat) (W : Type) (Locus : Type) where
  openChannel : W → OGMR.ChannelOpenInfo nM nC Locus → W × OGMR.OpenReply Locus
  stepChannel : W → OGMR.ChannelStepInfo nM nC Locus → W × OGMR.StepReply Locus
  closeChannel : W → OGMR.ChannelCloseInfo nM nC Locus → W
  mergeLoci : W → List (Locus × Rat) → W × Locus
  onDiagnostic : W → OGMR.Diagnostic → W
```

</details>

#### 凸上下文空间（Locus）与重心合并律

当多条测度流汇聚至同一共享标量池（带阈值 `.lif` 累积器、有限带宽内部管道或活跃连续 `OUT` 信道）时，核心携原始正标量测度权重 $\{(x_i, w_i)\}_{i=1}^N$ 调用适配器的 $N$ 元重心算子 `mergeLoci`。

良态适配器应满足两条凸空间公理：
1. **置换对称性（`SymmetricMergeLoci`）**：合并结果与输入分支的排列顺序无关；
2. **正一次齐次性（`ScaleInvariantMergeLoci`）**：所有权重同乘任意 $\lambda > 0$ 时合并后的 `Locus` 保持不变。

当未提供自定义 `mergeLoci` 回调时，核心采用权重最大分支作为规范回退（`maxWeightLocus`，同权按确定顺序打破平局），该回退自身已证明严格满足正缩放不变性。

<details>
<summary>形式化 Lean 4 声明 (定义 <code>OGMR.SymmetricMergeLoci</code>)</summary>

```lean
def OGMR.SymmetricMergeLoci :
  {nM nC : Nat} → {W Locus : Type} → OGMR.Adapter nM nC W Locus → Prop
```

</details>

#### 未绑定测度概念的量纲一致性契约

未绑定特定测度的概念（`measure = none`）可挂载在携带任意用户自定义测度及单位的图节点上。为在单位缩放（$m \mapsto \lambda m$，$\lambda > 0$）下维持物理一致性，实现未绑定概念的适配器**必须**将其视为**无量纲 / 正一次齐次算子**：

- `openChannel` 返回的有效带宽只能为 $0$、$+\infty$，或与 `topologyBandwidth` 成线性比例（随 $\lambda$ 线性缩放）；
- `stepChannel` 返回的消耗只能为 $0$，或与 `budget` 成比例（随 $\lambda$ 线性缩放）；
- `matchList` 增益及位置/关闭决策在 $\lambda$ 缩放下保持不变。

<details>
<summary>形式化 Lean 4 声明 (定义 <code>OGMR.DimensionallySoundUnbound</code>)</summary>

```lean
def OGMR.DimensionallySoundUnbound :
  {nM nC : Nat} →
    {W Locus : Type} → (Fin nC → Option (Fin nM)) → OGMR.Adapter nM nC W Locus → Prop
```

</details>

#### 耦合连续世界半群不变性

当任意连续目标世界 $W$ 按二元半群流 $\text{step}_W(\Delta\tau_1 + \Delta\tau_2, c_1 + c_2, w) = \text{step}_W(\Delta\tau_2, c_2, \text{step}_W(\Delta\tau_1, c_1, w))$ 演化，并与带有稳态消耗比例 $c_{\text{ratio}} \in [0, 1]$ 及任意归一化命中增益的开放密封缓冲信道耦合时，任意步长切分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 均满足：

1. 最终世界状态完全一致（$w_2 = w_T$），最终信道缓冲完全一致（$q_2 = q_T$）；
2. 累计 `FLOW`、已消耗量、逐目标 `MATCH` 向量与 `REST` 完全一致；
3. 每个子步均严格遵守带宽上限（$\le b \cdot \Delta\tau_i$）与开放系统精确守恒。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Continuity.theorem_coupled_continuous_system_invariance</code>)</summary>

```lean
theorem OGMR.Continuity.theorem_coupled_continuous_system_invariance :
  ∀ {α : Type} [F : OGMR.LinearOrderedField α] {W : Type}
    (adp : OGMR.Continuity.ContinuousWorldAdapter W α) (w0 : W)
    (Q0 I b w_flow dt₁ dt₂ : α),
    OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero Q0 →
      OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero I →
        OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero b →
          OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero w_flow →
            OGMR.LinearOrderedField.le w_flow OGMR.LinearOrderedField.one →
              OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₁ →
                OGMR.LinearOrderedField.le OGMR.LinearOrderedField.zero dt₂ →
                  have r1 :=
                    OGMR.Continuity.coupledContinuousStep adp I b w_flow dt₁ (w0, Q0);
                  have r2 :=
                    OGMR.Continuity.coupledContinuousStep adp I b w_flow dt₂
                      (r1.fst, r1.snd.fst.q_next);
                  have rT :=
                    OGMR.Continuity.coupledContinuousStep adp I b w_flow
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

</details>

#### 核心与世界契约联合可满足性见证

通过构造性实例证明全部静态词典与图规则（`validateLexicon`、`validateGraph`、`CoreGraphValid`、`CoreGraphWellTyped`）、动态运行不变式（`RunInv`、`ChannelIdInv`）以及概念世界—适配器契约（`SymmetricMergeLoci`、`ScaleInvariantMergeLoci`、`DimensionallySoundUnbound`）可同时满足，从根本上排除条件空真或相互矛盾的规范条款。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.contract_joint_satisfiability_witnesses</code>)</summary>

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
                  OGMR.DimensionallySoundUnbound
                    (fun c => (clex.lexicon.concepts c).measure) adp
```

</details>

---

## 第四部分：参考场景与 JSON 交换约定

本部分汇总七组经 Lean 4 机器证明覆盖核心机制的端到端场景，以及与协议完全对齐的 JSON Schema 与一致性测试向量说明。

### 4.1 经形式化验证的端到端参考场景

以下七组场景在 Lean 4 内核中构造了完整词典、流图、概念适配器与多步调度，并通过无公理残余定理验证了全部数值输出、信道开关次数与零残差守恒闭合。

#### 场景 1：多测度转换菱形与限流连续传感

**拓扑与机制**：三测度魔法词典（`mana`、`fire`、`ice`）经由全源最优转换路径 `fire → mana → ice` 驱动世界传感节点，其 `FLOW`、`MATCH`、`REST` 分别连接电击、炽热与冰霜新星动作。

**已验证性质**：
- $B = +\infty$ 离散执行与大有限带宽 $B = 10^6$ 的世界结果**完全一致**（`shock = 56`、`heat = 14`、`nova = 3`、`unhandled = (21/2 mana, 3 fire, 1 ice)`，`held = 0`）；
- 连续流（$B_{\text{in}} = 10$）跨拍保持单一持久信道，无反复开关抖动；
- 限流连续流（$B_{\text{sensor}} = 4 < I = 10$）在 $1\times 1.0$、$2\times 0.5$、$4\times 0.25$ 及穿插 $\Delta\tau = 0$ 调度下产出完全恒等的世界状态与 `held = 6`。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact</code>)</summary>

```lean
theorem OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact :
  have resInf := OGMR.Examples.Ex1.runDiscrete OGMR.Bandwidth.infinite;
  have resBig := OGMR.Examples.Ex1.runDiscrete (OGMR.Bandwidth.finite 1000000);
  resInf.world = resBig.world ∧
    resInf.run.status = OGMR.RunStatus.finished ∧
      resBig.run.status = OGMR.RunStatus.finished ∧
        resInf.world.shockDmg = 56 ∧
          resInf.world.heatDmg = 14 ∧
            resInf.world.novaDmg = 3 ∧
              resInf.world.unhandledMana = 21 / 2 ∧
                resInf.world.unhandledFire = 3 ∧
                  resInf.world.unhandledIce = 1 ∧
                    (resInf.run.ledger OGMR.Examples.Ex1.mMana).inflow = 100 ∧
                      (resInf.run.ledger OGMR.Examples.Ex1.mMana).convIn = 5 ∧
                        (resInf.run.ledger OGMR.Examples.Ex1.mFire).convIn = 24 ∧
                          (resInf.run.ledger OGMR.Examples.Ex1.mIce).convIn = 60 ∧
                            resInf.held OGMR.Examples.Ex1.mMana = 0 ∧
                              resInf.held OGMR.Examples.Ex1.mFire = 0 ∧
                                resInf.held OGMR.Examples.Ex1.mIce = 0
```

</details>

#### 场景 2：弹道载体、多目标穿透、自环与引爆

**拓扑与机制**：火球弹道载体通过有限带宽推进信道（`propel`）建模，其 `FLOW` 出口维持持续治疗光环，`MATCH` 出口将撞击能量传递至穿透目标，`REST` 出口触发余量自爆或自环续飞。

**已验证性质**：
- **裸弹道火球**：推进消耗 `9`、持久 `OUT(NONE)` 尾迹火花 `4`、撞墙释放 `87`（$9 + 4 + 87 = 100$，正常 `FINISHED`）；
- **多目标穿透（显式链与单节点自环）**：维持 `heal = 8`、`propel = 12`，对目标 1 与目标 2 分别造成 `36` 与 `44` 伤害（$8 + 12 + 36 + 44 = 100$）；
- **最大射程与部分阈值引爆**：飞行期间严格密封余量缓冲，关闭时完整释放剩余能量。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Examples.Ex2.ex2b_piercing_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex2.ex2b_piercing_verified :
  have res := OGMR.Examples.Ex2.run2B_pierce;
  res.run.status = OGMR.RunStatus.finished ∧
    res.world.ballClosed = 2 ∧
      res.world.healTotal = 8 ∧
        res.world.propConsumed = 12 ∧
          res.world.enemy1Dmg = 36 ∧
            res.world.enemy2Dmg = 44 ∧
              res.world.healTotal + res.world.propConsumed + res.world.enemy1Dmg +
                  res.world.enemy2Dmg =
                100
```

</details>

#### 场景 3：零带宽休眠托管（$B_{\text{eff}} = 0$）与无载荷唤醒

**拓扑与机制**：两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\Theta = 100$），随后进入有效带宽 $B_{\text{eff}} = 0$ 的休眠托管动作节点。因 $B_{\text{eff}} = 0$，等待期间执行**零次** `stepChannel` 轮询，仅通过无载荷 `ogmrChannelWake` 信号唤醒。

**已验证性质**：
- 两路出资经单次 `mergeLoci` 合并位置权重（`mergeCalls = 1`、休眠期 `escrowStepCalls = 0`）；
- **成交结算**：唤醒并匹配后将全部 `100` 支付给收款方 C（`FINISHED`）；
- **取消退还**：唤醒并关闭后按 `(60, 40)` 原路退还出资方 A 与 B；
- **筹款不足失败**：入口关闭后未达阈值的死态余额 `60` 自动刷回出资方 A。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Examples.Ex3.ex3_all_three_scenarios_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex3.ex3_all_three_scenarios_verified :
  OGMR.Examples.Ex3.runFunded.world.mergeCalls = 1 ∧
    OGMR.Examples.Ex3.runFunded.world.escrowStepCalls = 0 ∧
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

#### 场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）

**拓扑与机制**：极简二节点图（`N_Charge` 具 $\Theta = 30, \gamma = 0.1$，经有限带宽内部管道 $B = 10$ 连至 `N_Laser`）演示自动边界推导、传递式 `topologyBandwidth`、跨空管续流与步内跨阈。

**已验证性质**：
- 核心为入口 `IN` 与 `N_Laser` 均推导出 `topologyBandwidth = 10`，而适配器自主裁定 $B_{\text{in}} = 15$；
- 第 4 拍施法者被沉默关闭 `IN` 后，Run 仍保持 `ACTIVE` 直至内部管道排空全部 `30` 单位能量（`laserOpens = 1`，跨拍空管续注零抖动）；
- `EXACT_SUBSTEP` 模式下，步内跨阈时刻 $\tau_0 \in (0, 1)$ 将精确余时 `remDt = 1 - τ₀` 向下游传播（$0 < \text{emitted} < 10$），与 `FIXED` 模式（`emitted = 10`）形成精确对比并保持严格账本守恒。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified :
  OGMR.Examples.Ex4.runEx4_t7.world.seenInTopoB = some (OGMR.Bandwidth.finite 10) ∧
    OGMR.Examples.Ex4.runEx4_t7.world.seenLaserTopoB = some (OGMR.Bandwidth.finite 10) ∧
      Option.map (fun c => (c.effB, c.closed))
            OGMR.Examples.Ex4.runEx4_t4.run.inChannels.head? =
          some (OGMR.Bandwidth.finite 15, true) ∧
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

#### 场景 5：压缩反馈回声环与死态刷出

**拓扑与机制**：压缩反馈环将动作节点的 `REST` 出口经有限带宽内部管道回馈至带阈值累积器（$\Theta = 5$），由初始 `100` 魔力脉冲激发逐级衰减的回声序列。

**已验证性质**：
- 确定性输出脉冲序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；
- 当末次脉冲后剩余的次阈值存量（`5` 单位）既无法再触发又无活跃上游源时，Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）并干净终止（`FINISHED`）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Examples.Ex5.ex5_echo_feedback_verified</code>)</summary>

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

#### 场景 6：可逆维持护盾、破碎反噬与取消回滚

**拓扑与机制**：可逆魔法护盾（`shield`）从 `50` 魔力缓冲中以 `10/s` 速率持续支付维持费，其 `REST` 出口连接反噬冲击节点。

**已验证性质**：
- **自然耗尽**：支付全部 `50` 维持费，以 `DEPLETED` 关闭并撤销护盾状态，触发 `0` 反噬伤害；
- **经 `ogmrChannelWake` 外部击碎**：在 $t = 2$ 唤醒关闭（无论 $\Delta\tau = 0$ 还是 $\Delta\tau = 1$）均支付 `20` 维持费，以 `BY_WORLD` 关闭撤销护盾，并将密封余量 `30` 导向 `bossRecoilDmg = 30`；
- **显式 `ogmrRunCancel`**：立即以 `CANCELLED` 关闭撤销护盾，且不触发任何反噬（零 `stepChannel`、零级联）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Examples.Ex6.ex6_reversible_modulation_verified</code>)</summary>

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

#### 场景 7：双源符合门、防刷漏出与时间窗激活

**拓扑与机制**：两条独立测度来源（`spirit` 与 `lifespan`）转换汇聚至共享漏积分符合门（$\Theta = 90, \gamma = 0.5$）并驱动召唤节点。

**已验证性质**：
- **单源防刷**：仅反复灌注 `spirit` 时，其稳态极限 $I / \gamma$ 严格低于 $\Theta$，永不误触发（`summonCount = 0`）；
- **双源符合时间窗**：两路在时间窗内错峰到达（$\Delta t = 0.5\text{ s}$）可跨阈触发召唤（`energy = 90`，合并溯源 `["spirit", "lifespan"]`），而间隔过宽（$\Delta t = 5\text{ s}$）则衰减至阈值以下（`summonCount = 0`）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.Examples.Ex7.ex7_coincidence_summon_verified</code>)</summary>

```lean
theorem OGMR.Examples.Ex7.ex7_coincidence_summon_verified :
  OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonCount = 1 ∧
    OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonEnergy = 90 ∧
      OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonTags = ["spirit", "lifespan"] ∧
        OGMR.Examples.Ex7.runStaggerOutsideWindow.world.summonCount = 0
```

</details>

### 4.2 JSON 交换模式与一致性测试套件

OGMR 提供四份 Draft 2020-12 JSON Schema（位于 `spec/schemas/`）及三组共 **63 条**规范一致性测试向量（位于 `spec/vectors/`），用于独立校验跨语言实现：

| 工件路径 | Schema `$id` / 覆盖范围 | 规模与用途 |
|---|---|---|
| `spec/schemas/lexicon.schema.json` | `urn:ogmr:schema:lexicon:0.9.0` | 测度、概念（含参数区间）与有向转换边交换格式 |
| `spec/schemas/pattern.schema.json` | `urn:ogmr:schema:pattern:0.9.0` | 可复用纯子图 $G = (V, E)$ 交换格式（允许 0 个自动 `IN` 入口） |
| `spec/schemas/composition.schema.json` | `urn:ogmr:schema:composition:0.9.0` | 多实例模式组合与跨实例连线交换格式 |
| `spec/schemas/vectors.schema.json` | `urn:ogmr:schema:vectors:0.9.0` | 一致性向量套件自身的结构校验 Schema |
| `spec/vectors/lexicon.json` | 词典静态校验与全源最优路由 | 15 条向量（6 正例 + 9 反例） |
| `spec/vectors/graph.json` | 模式、组合、降阶、拓扑带宽与谱校验 | 19 条向量（7 正例 + 12 反例） |
| `spec/vectors/runtime.json` | 三出口方程、LIF 衰减、因果波、唤醒与取消 | 29 条向量 |

**JSON 数值编码约定**：
- `ParamRange` 中省略 `lo`/`hi` 或显式置为 `null` 分别表示 $-\infty$ 与 $+\infty$；
- 内部信道或组合连线中 `bandwidth: null` 表示无穷带宽 $B = +\infty$，有限值必须严格满足 $B > 0$；
- 所有 JSON 数值字段均要求有限十进制数（不允许 `NaN` 或非标准字面量）。

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`）直接反射已编译的 Lean 4 内核环境与 `OGMR.AbiSpec` 自动生成。*
