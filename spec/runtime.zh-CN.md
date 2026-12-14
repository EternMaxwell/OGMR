# OGMR 运行时语义与世界协作指南（v0.9.0）

> Tier 1（面向使用者与世界/适配器作者）——离散步进模型、信道角色分类、连续-离散对照与验证场景

本文档面向**世界设计者、适配器开发者与运行时使用者**，说明如何将 [theory.zh-CN.md](theory.zh-CN.md) 中的连续数学核心落地到离散帧步进引擎中，以及宿主世界如何通过概念适配器安全、正交地与内核协作。

如需了解跨语言抽象接口与扩展准入规则，请参阅 [interface.zh-CN.md](interface.zh-CN.md)；C11 头文件绑定请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。

## 目录

- [1. 运行时心智模型与连续—离散对照](#1-运行时心智模型与连续离散对照)
- [2. Core IR 降阶、自动边界推导与拓扑带宽](#2-core-ir-降阶自动边界推导与拓扑带宽)
- [3. 操作信道角色与世界—适配器协作模型](#3-操作信道角色与世界适配器协作模型)
- [4. 确定性四阶段步进流水线与账本生命周期](#4-确定性四阶段步进流水线与账本生命周期)
- [5. 常见世界建模范式与七组验证场景](#5-常见世界建模范式与七组验证场景)

---

## 1. 运行时心智模型与连续—离散对照

真实仿真与游戏世界按离散时间步 $\Delta\tau$ 推进，且外部事件（命中、击碎、取消）发生在有限帧边界上。为便于使用者理解并清晰标明与连续理想的偏移，运行时将理论层的两个数学原语展开为清晰的信道角色与四阶段确定性流水线。

```text
        ┌── 宿主世界 W
        │
        │  Stage 1: IN 供给（0 <= amt <= B_eff * dTau）
        ▼
  ┌ ··▶ ├── Core IR（.router / .lif / .worldOut）
  ·     │
  ·     ├── Stage 2 末合并（每拍至多 1 次）· OUT(NONE)
  ·     │     └──▶ 不可拒绝耗散汇（放热 / 火花 / 溢出 / 退款）
  ·     │
  ·     └── Stage 2: 因果秩波 · OUT(concept)
  ·           └──▶ 世界动作 / 可逆调制（open / step / match / close）
  ·                 │
  └·················┘  1-bit Wake（下拍 Stage 0 以 dTau = 0 结算）
```

### 1.1 连续核心理论与离散运行时对照表

| Tier 0 连续理论原语 | Tier 1 离散运行时实现 | 精确一致性与离散偏移 |
|---|---|---|
| 内部保守传输管（$B \in (0, +\infty]$） | 零延迟边（$B = +\infty$）在 Stage 1 同步解算；有限带宽内部管道（`IntBuf`，$B < +\infty$）在 Stage 2 按因果秩推进。 | 常定流入下与连续解完全恒等（`Refill-Then-Slice`）；变速率流入满足 $(I_{\max} - I_{\min})\Delta\tau$ 误差界；零延迟环要求严格压缩（$< 1$）。 |
| 开放系统边界注入通量 $J_{\text{in}}(t)$ | 由无概念且总内部入度为 $0$ 的节点自动推导 `IN` 供给信道，首拍按图同构等变的规范拓扑序开启。 | 适配器每拍供给有限测度 $\le B_{\text{eff}}\Delta\tau$；返回 $B_{\text{eff}} = 0$ 时立即以 `BY_WORLD` 关闭，根除僵尸运行态。 |
| 开放系统三出口边界算子（$\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$） | `OUT(concept)` 世界动作信道，携带 `(measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`；开放期密封 $q_{\text{after}}$，支持 $B_{\text{eff}} = 0$ 休眠唤醒。 | 每拍精确守恒；开放期无条件密封消除阈值跳变不连续性；飞行途中碰撞关闭以 $O(\Delta\tau)$ 收敛至连续极限。 |
| 开放系统守恒补集 / 耗散通量 $\Phi_{\text{diss}}(t)$ | 不可拒绝终端 `OUT(NONE)` 耗散汇（`conceptId = none`），按流来源在 Stage 2 末合并（每信道每拍至多 1 次 `stepChannel`）。 | 保证 `FINISHED` 时严格零持仓闭合（`held = 0`）；适配器依 `locus` 观测并具象化放热/余波/退款，但不可拒绝或拖延。 |
| 连续 LIF 累积器（$\text{decay}(\gamma t)$ 与首次跨阈 $\tau_0$） | Core IR `.lif` 节点采用精确有理数 Padé `[0/3]` 衰减核，支持 `FIXED` 与 `EXACT_SUBSTEP` 两种步内跨阈模式及相对 `quantumEpsilon` 微尘刷出。 | Padé `[0/3]` 严格 L-稳定且全局截断误差 $\le (\gamma\Delta\tau)^4 / 24$；`EXACT_SUBSTEP` 对 $\gamma \le 0$ 精确解析求解跨阈，对 $\Delta\tau > 0$、$\text{amt} > 0$、$\gamma > 0$ 且 $\text{evalAt}(0) < \Theta \le \text{evalAt}(\Delta\tau)$ 在所配置 `DecayModel` 上产出 32 步有理数求值器端点夹逼区间（宽度 $\Delta\tau / 2^{32}$），向下游传播 $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$；微尘刷出尺度不变。 |
| 多级连续系统同步耦合演化 | Stage 2 凝聚 DAG 因果秩波推进（`OutCh(u) < IntBuf(u→v) < OutCh(v)`），强连通反馈环采用双缓冲并受 `maxActivationsPerStep` 上限保护。 | 常定流入二级串联管道严格满足半群不变性，跨强连通分量边严格按凝聚 DAG 最小键调度；含环反馈在 `maxActivationsPerStep` 守卫下确定性推进。 |

---

## 2. Core IR 降阶、自动边界推导与拓扑带宽

编译期将表面纯图无损降阶为三变体 Core IR，自动识别入口与动作边界，并推导传递式单位一致拓扑瓶颈带宽供适配器参考。

### 三变体 Core IR 与确定性降阶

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

### 静态校验与良类型降阶完备性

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

### 自动入口推导与图同构等变开启序

编译可执行图时，每个无概念且总内部入度为 $0$ 的节点自动成为一个 `IN` 输入边界信道。核心仅依据图拓扑、测度、概念、权重与带宽为各自动 `IN` 节点计算规范拓扑签名并排序（签名完全相同的入口保持稳定插入顺序）。对任意自动 `IN` 入口拓扑签名**互异**（`((autoInNodes g1).map (topoSig clex g1 nV)).Nodup`）的图同构 $\pi : G_1 \cong G_2$：

1. `canonicalAutoInNodes` 严格 $\pi$-等变（`canonicalAutoInNodes clex g2 = (canonicalAutoInNodes clex g1).map π`）；
2. 降阶后的 `(lowerGraph clex g).inEntries` 携带**完全相同**的入口测度序列；
3. 对任意由 `createRunCore` 创建的新建活跃 Run（`inEntriesOpened = false`），Stage 0（`vrEnsureInEntriesOpened`）严格按 `inEntries` 顺序开启 `inChannels`，使 `g1` 与 `g2` 首拍开启的测度序列完全恒等。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant</code>)</summary>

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

</details>

### 传递式单位一致拓扑瓶颈带宽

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

### 结构等价重构下的拓扑带宽不变性

核心推导的拓扑瓶颈带宽满足以下局部容量恒等式与结构降阶不变性：

1. **任意图过滤局部路由器容量恒等式**：在任意 `CoreGraph` 边列表上，对任意非入口无状态 `.router` 节点 $r$，若其过滤后的正权重入边与出边分别为单元素 `[e1]`（$u \to r$，$w = 1$）与 `[e2]`（$r \to v$，$w = 1$）且三节点同测度，则在同一边列表上计入一跳递归步数后，`bwMin e1.bandwidth (coreDrainCap ... (k + 1) r)` 等于 `bwMin (bwMin e1.bandwidth e2.bandwidth) downV`，且 `bwMin e2.bandwidth (coreSupplyCap ... (k + 1) r)` 等于 `bwMin (bwMin e1.bandwidth e2.bandwidth) (coreSupplyCap ... k u)`；
2. **任意图阈值+概念语法糖降阶**：在任意规模 `FlowGraph` 中，降阶合并表面节点 `Node(Θ > 0, γ, concept c)` 恒将其展开为 `vLif` 处的 `.lif` 与 `vOut` 处的 `.worldOut`，且 `cg.edges` 中指向 `vOut` 的过滤入边列表精确等于单元素 `[{ edgeId := eid, fromNode := vLif, toNode := vOut, exit := none, weight := 1, bandwidth := .infinite }]`；
3. **规范参数化图族端到端 `topoInBandwidth` / `topoOutBandwidth` 不变性**：三节点路由器串联管道（`routerSplicedGraph` 与带宽为 $\min(b_1, b_2)$ 的 `directBridgeGraph`）及合并语法糖图（`m1eSugarGraph` 与显式展开图 `m1eExplicitGraph`）均产出完全相等的入口与出口拓扑瓶颈带宽。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.stateless_router_splice_topoB_invariant</code>)</summary>

```lean
theorem OGMR.MetaTheorems.stateless_router_splice_topoB_invariant :
  ∀ {nM nC : Nat} (clex : OGMR.CompiledLexicon nM nC),
    (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
        (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
        (edges : List (OGMR.CoreEdge nCV)) (u r v : Fin nCV) (e1 e2 : OGMR.CoreEdge nCV)
        (k : Nat),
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
                          List.filter (fun ce => decide (ce.toNode = r ∧ 0 < ce.weight))
                                edges =
                              [e1] →
                            have downV :=
                              if isRouter v = true then
                                OGMR.coreDrainCap clex slotMeasure isRouter isWorldOutSlot
                                  edges k v
                              else OGMR.Bandwidth.infinite;
                            OGMR.bwMin e1.bandwidth
                                  (OGMR.coreDrainCap clex slotMeasure isRouter
                                    isWorldOutSlot edges (k + 1) r) =
                                OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth) downV ∧
                              OGMR.bwMin e2.bandwidth
                                  (OGMR.coreSupplyCap clex slotMeasure isRouter
                                    isEntrySlot edges (k + 1) r) =
                                OGMR.bwMin (OGMR.bwMin e1.bandwidth e2.bandwidth)
                                  (OGMR.coreSupplyCap clex slotMeasure isRouter
                                    isEntrySlot edges k u)) ∧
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
            OGMR.topoInBandwidth clex (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2)
                  ⟨0, ⋯⟩ =
                OGMR.topoInBandwidth clex
                  (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2)) ⟨0, ⋯⟩ ∧
              OGMR.topoOutBandwidth clex
                    (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨2, ⋯⟩ =
                  OGMR.topoOutBandwidth clex
                    (OGMR.MetaTheorems.directBridgeGraph m c ps (OGMR.bwMin b1 b2))
                    ⟨1, ⋯⟩ ∧
                OGMR.topoInBandwidth clex
                    (OGMR.MetaTheorems.routerSplicedGraph m c ps b1 b2) ⟨0, ⋯⟩ =
                  OGMR.bwMin b1 b2) ∧
          ∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (theta gamma : Rat),
            0 < theta →
              ∀ (bIn : OGMR.Bandwidth Rat),
                OGMR.topoInBandwidth clex
                      (OGMR.MetaTheorems.m1eSugarGraph m c ps theta gamma bIn) ⟨0, ⋯⟩ =
                    OGMR.topoInBandwidth clex
                      (OGMR.MetaTheorems.m1eExplicitGraph m c ps theta gamma bIn) ⟨0, ⋯⟩ ∧
                  OGMR.topoOutBandwidth clex
                      (OGMR.MetaTheorems.m1eSugarGraph m c ps theta gamma bIn) ⟨1, ⋯⟩ =
                    OGMR.topoOutBandwidth clex
                      (OGMR.MetaTheorems.m1eExplicitGraph m c ps theta gamma bIn) ⟨2, ⋯⟩
```

</details>

### 任意出边列表中的平行边线性叠加等价性

在**任意**出边列表 `pre ++ [e1, e2] ++ suf` 中，将两条非负平行边 `e1, e2`（权重 $w_1, w_2 \ge 0$）合并为权重 $w_1 + w_2$ 的单条边 `eMerged` 后，无论总权重处于次马尔可夫区（$\sum w \le 1$）还是归一化区（$\sum w > 1$），总分配量、精确余量、`FLOW` 分配总量、前后全部兄弟边（`pre` 与 `suf`）各自的分配量均完全不变，且 `eMerged` 所得份额严格等于两平行边份额之和（`d1 + d2`）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.parallel_edge_superposition_equiv</code>)</summary>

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

---

## 3. 操作信道角色与世界—适配器协作模型

面向使用者时，所有边界交互清晰划分为三类角色：`IN` 供给信道、`OUT(concept)` 动作信道与 `OUT(NONE)` 不可拒绝耗散汇。适配器完全不感知图拓扑，仅凭信道局部元数据驱动世界状态演化。

### 3.1 三类边界信道操作角色总览

| 信道角色 | 生命周期与职责 | 适配器权限边界 |
|---|---|---|
| `IN` 供给信道（`conceptId = none`） | 首拍按规范拓扑序自动开启，持续向流图注入外部测度直至关闭。 | 自主裁定 $B_{\text{eff}} \in [0, +\infty]$（$0$ 立即关闭）；供给 $[0, B_{\text{eff}}\Delta\tau]$；可更新 `locus` 或关闭。 |
| `OUT(concept)` 世界动作信道（`conceptId = some c`） | 测度抵达世界动作节点时开启，借助 `StreamKey` 跨拍持久复用；承载不可逆转移、成对可逆调制或 $B_{\text{eff}} = 0$ 休眠托管。 | 裁定 $B_{\text{eff}} \in [0, +\infty]$；消耗 $[0, \text{budget}]$；报告 $0..N$ 条无量纲 `match` 增益；可更新 `locus`、关闭（解封 $q_{\text{after}}$）或经 1-bit 信号唤醒。 |
| 终端 `OUT(NONE)` 耗散汇（`conceptId = none`） | 承接次马尔可夫余量、转换损耗、LIF 漏出、未连边 `MATCH`/`REST` 溢出与死态刷出；每拍每汇至多合并步进 1 次。 | 只读观测与环境具象化（放热、火花、溢出、退款）；**不可**设定带宽、拒绝、添加命中、修改位置、唤醒或关闭。 |

### 连续流代数标识与单信道持久复用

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
  | matchSlot : Nat → OGMR.StreamKey → Nat → OGMR.StreamKey
```

</details>

### 世界—适配器边界与图正交性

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

### 凸上下文空间（Locus）与重心合并律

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

### 未绑定测度概念的量纲一致性契约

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

### 耦合连续世界半群不变性

当任意连续目标世界 $W$ 按二元半群流 $\text{step}_W(\Delta\tau_1 + \Delta\tau_2, c_1 + c_2, w) = \text{step}_W(\Delta\tau_2, c_2, \text{step}_W(\Delta\tau_1, c_1, w))$ 演化，并与带有稳态消耗比例 $c_{\text{ratio}} \in [0, 1]$ 及任意归一化命中增益的开放密封缓冲信道耦合时，任意步长切分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 均满足：

1. 最终世界状态完全一致（$w_2 = w_T$），最终信道缓冲完全一致（$q_2 = q_T$）；
2. 累计 `FLOW`、已消耗量、逐目标 `MATCH` 向量与 `REST` 完全一致；
3. 每个子步均严格遵守带宽上限（$\le b \cdot \Delta\tau_i$）与开放系统精确守恒。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.theorem_coupled_continuous_system_invariance</code>)</summary>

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

</details>

### 核心与世界契约联合可满足性见证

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

## 4. 确定性四阶段步进流水线与账本生命周期

每次步进通过 Stage 0..3 确定性推进全部唤醒、流入、同步级联、凝聚 DAG 因果波、持久耗散合并与排空终止，全程保持衍生持仓账本零残差守恒。

### 衍生持仓开放系统守恒账本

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

### 四阶段确定性步进流水线与归纳不变式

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

### 端到端可执行引擎全局热力学李雅普诺夫界

对**任意**已编译词典 `clex`、**任意**降阶 Core IR 图 `cg`、**任意**目标世界 $W$、**任意**（哪怕对抗性）适配器 `adp`、**任意**运行配置 `cfg` 以及**任意**有限多拍调度序列（进而对任意前缀同样成立），词典的严格正 Bellman-Ford 估值 $V : M \to \mathbb{Q}_{>0}$ 在执行结果状态上针对实时导出的物理持仓 `held` 强制满足全局热力学李雅普诺夫不等式：

$$\sum_{m \in M} V(m)\,\Big(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m)\Big) \;\le\; \sum_{m \in M} V(m)\,\text{inflow}(m)$$

直接将 Tier 0 的 `OGMR.Theory.continuous_global_lyapunov_bound` 完整实例化至可执行运行时引擎。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.engine_runStepsCore_global_lyapunov_bound</code>)</summary>

```lean
theorem OGMR.engine_runStepsCore_global_lyapunov_bound :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (w0 : W)
    (initLocus : Locus) (sourceTag runId : Nat)
    (sched : List ((W → W) × List OGMR.ChannelHandle × Rat)),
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

</details>

### 多级串联管道半群不变性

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

### 凝聚 DAG 因果波推进序与全局最小键调度

在 Stage 2 中，就绪的内部有限带宽缓冲（`IntBuf`）与开放输出信道（`OutCh`）严格按**凝聚 DAG 因果秩**推进：

1. **跨强连通分量严格增序**：跨越任意 `CoreGraph` 的任意正权重跨强连通分量边 $(u \to v)$（`coreReach cg v u = false`），`coreTopoRank` 严格递增（$r(u) < r(v)$），故
   $$\text{rank}(\text{OutCh}(u)) = 2\,r(u) \;<\; \text{rank}(\text{IntBuf}(u \to v)) = 2\,r(u) + 1 \;<\; \text{rank}(\text{OutCh}(v)) = 2\,r(v)$$
   且从 $v$ 出发的任意下游边严格排在 $\text{IntBuf}(u \to v)$ 之后；
2. **可执行调度器全局最小键选择**：每当 `pickNextStage2Item` 返回 `some chosen` 时，`chosen` 必属于 `stage2Candidates` 且不存在任何拥有更小 `(rank, priority)` 键的就绪候选，确保就绪上游项严格先于就绪下游项被调度。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.stage2_causal_rank_strict_order</code>)</summary>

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
        (chosen : OGMR.Stage2Choice),
        OGMR.pickNextStage2Item cg r steppedEdges = some chosen →
          ∃ kChosen,
            (kChosen, chosen) ∈ OGMR.MetaTheorems.stage2Candidates cg r steppedEdges ∧
              ∀ (kOther : Nat × Nat) (other : OGMR.Stage2Choice),
                (kOther, other) ∈ OGMR.MetaTheorems.stage2Candidates cg r steppedEdges →
                  OGMR.stage2KeyLt kOther kChosen = false
```

</details>

### 步内 LIF 跨阈精度与二分夹逼契约

`StepMode.exactSubstep` 下的步内跨阈求解器 `bisectLifCrossing` 满足三条精确契约：

1. **全局区间安全**：对**任意**输入参数，所求跨阈时刻恒满足 $0 \le \tau_0 \le \max(0, \Delta\tau)$；
2. **零漏率（$\gamma \le 0$）精确有理数求解**：只要 $\Delta\tau > 0$、$\text{amt} > 0$、$\gamma \le 0$ 且 $a_0 \le \Theta \le a_0 + \text{amt}$，$\tau_0$ 精确满足线性跨阈方程 $a_0 + \text{amt} \cdot (\tau_0 / \Delta\tau) = \Theta$；
3. **漏出节点（$\gamma > 0$）32 步有理数求值器端点夹逼**：对**任意** `DecayModel` 求值器（`bisectLifEval`），只要 $\Delta\tau > 0$、$\text{amt} > 0$、$\gamma > 0$ 且 $\text{evalAt}(0) < \Theta \le \text{evalAt}(\Delta\tau)$，$\tau_0$ 必为有效求值器端点夹逼区间 $[\text{lo}, \tau_0] \subseteq [0, \Delta\tau]$ 的上端点，区间宽度精确等于 $\tau_0 - \text{lo} = \Delta\tau / 2^{32}$，且满足 $\text{evalAt}(\text{lo}) < \Theta \le \text{evalAt}(\tau_0)$（刻画所配置离散 `DecayModel` 的端点夹逼，而非连续首次跨阈或解析 $e^{-\gamma t}$ 精确性）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.bisectLifCrossing_bounds_and_zero_leak_exact</code>)</summary>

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

</details>

### 正常终止、死态刷出与零持仓精确闭合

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

### 立即取消与可逆调制干净回滚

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

### 开启即关闭与零带宽入口即时收口

两条即时关闭边界规则消除多余回调并根除僵尸运行态：

1. **`OUT(concept)` 开启即关闭**：若适配器在 `openChannel` 期间主动关闭新建 `OUT(concept)` 信道，核心将该信道标记为关闭（`closed = true`、`q = 0`、`steppedThisTick = true`、`streamKey = none`），保持 `(ledger m).absorbed` 不变，并严格跳过 Stage 2 `stepChannel`（`pickNextStage2Item ≠ some (.outCh cid)` 且 `vrSettleOutChAt` 为严格空操作）；
2. **零带宽 `IN` 入口即时收口**：任意自动 `IN` 入口若收到有效带宽 $B_{\text{eff}} = 0$（含负值钳制），均立即关闭（`closed = true`）；若全部自动 `IN` 入口的 $B_{\text{eff}} = 0$，首拍 `stepRunCore` 即干净转入 `FINISHED`，满足 `AllBoundaryClosed` 且账本零变动。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.engine_immediateClose_and_zeroBwIn_sound</code>)</summary>

```lean
theorem OGMR.engine_immediateClose_and_zeroBwIn_sound :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig),
    (∀ (vr : OGMR.VerifiedRun cg W Locus) (t : OGMR.Token nM nCV Locus)
        (ts : List (OGMR.Token nM nCV Locus)) (htok : vr.run.pendingTokens = t :: ts)
        (conceptId : Fin nC) (params : List Rat) (topoB : OGMR.Bandwidth Rat)
        (tickDt : Rat),
        OGMR.refillOutCh adp vr.world t tickDt vr.run.outChannels = none →
          (have cid := vr.run.nextChannelId;
            have pLoc :=
              OGMR.resolvePoolLocus adp vr.world t.locus none (OGMR.tokenWeightedLoci t);
            have openInfo :=
              { channel := OGMR.mkCh vr.run.runId cid,
                direction := OGMR.ChannelDirection.out, measureId := t.measureId,
                conceptId := some conceptId, params := params, topologyBandwidth := topoB,
                locus := pLoc.snd, sourceTag := vr.run.sourceTag };
            (adp.openChannel pLoc.fst openInfo).snd.shouldClose = true) →
            have res := OGMR.vrFeedHeadToOutCh adp vr ⋯ conceptId params topoB tickDt;
            have cid := vr.run.nextChannelId;
            (∃ closedCh,
                closedCh ∈ res.run.outChannels ∧
                  closedCh.channelId = cid ∧
                    closedCh.closed = true ∧
                      closedCh.q = 0 ∧
                        closedCh.steppedThisTick = true ∧ closedCh.streamKey = none) ∧
              (∀ (se : List Nat),
                  OGMR.pickNextStage2Item cg res.run se ≠
                    some (OGMR.Stage2Choice.outCh cid)) ∧
                (∀ (dTau : Rat) (fc wz : Bool) (crd : Rat),
                    OGMR.vrSettleOutChAt adp res cid dTau fc wz crd = res) ∧
                  ∀ (m : Fin nM),
                    (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed) ∧
      (∀ (vr : OGMR.VerifiedRun cg W Locus),
          vr.run.inEntriesOpened = false →
            ∀ (c : OGMR.InChState nM nCV Locus),
              c ∈ (OGMR.vrEnsureInEntriesOpened adp vr).run.inChannels →
                c.effB = OGMR.Bandwidth.finite 0 → c.closed = true) ∧
        ∀ (w0 : W) (initLocus : Locus) (sourceTag runId : Nat) (dTau : Rat),
          (∀ (w : W) (info : OGMR.ChannelOpenInfo nM nC Locus),
              info.direction = OGMR.ChannelDirection.inp →
                OGMR.clampBandwidth (adp.openChannel w info).snd.effectiveB =
                  OGMR.Bandwidth.finite 0) →
            have res :=
              OGMR.stepRunCore clex cg adp cfg
                (OGMR.createRunCore cg w0 initLocus sourceTag runId) dTau;
            res.run.status = OGMR.RunStatus.finished ∧
              OGMR.AllBoundaryClosed res.run ∧
                ∀ (m : Fin nM), res.run.ledger m = OGMR.zeroLedger
```

</details>

### 不可拒绝终端耗散汇与单拍单步合并

连续未处理耗散（如 LIF 衰减漏出、连续转换损耗或未连边连续 `MATCH`/`REST` 溢出）按流来源共享持久终端 `OUT(NONE)` 信道。在 Stage 2 末，`vrFlushPersistentUnhandled` 对每个不同的开放且待刷出量为正的持久耗散信道**每拍至多触发一次 `stepChannel`**（`(flushedUnhandledChannels vr.run).Nodup`）。在非负不变式 `UnhandledNonneg vr.run` 成立的前提下（该不变式在 `createRunCore` 初始成立并由 `stepRunCore` 跨拍归纳保持），`vrFlushPersistentUnhandled` 保持 `UnhandledNonneg` 并在忽略适配器 `stepChannel` 返回值的情况下将每个开放持久信道的待刷出量精确清零（`u.pendingAmt = 0`）。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick</code>)</summary>

```lean
theorem OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus),
    (OGMR.MetaTheorems.flushedUnhandledChannels vr.run).Nodup ∧
      (∀ (w0 : W) (initLocus : Locus) (tag runId : Nat),
          OGMR.UnhandledNonneg (OGMR.createRunCore cg w0 initLocus tag runId).run) ∧
        (OGMR.UnhandledNonneg vr.run →
            OGMR.UnhandledNonneg (OGMR.vrFlushPersistentUnhandled adp vr).run ∧
              ∀ (u : OGMR.UnhandledChState nM Locus),
                u ∈ (OGMR.vrFlushPersistentUnhandled adp vr).run.unhandledChs →
                  (!u.closed) = true → u.pendingAmt = 0) ∧
          ∀ (clex : OGMR.CompiledLexicon nM nC) (cfg : OGMR.RunConfig) (dTau : Rat),
            OGMR.UnhandledNonneg vr.run →
              OGMR.UnhandledNonneg (OGMR.stepRunCore clex cg adp cfg vr dTau).run
```

</details>

### 全引擎单位缩放齐次性与尺度不变微尘终止

在任意统一正有理数单位缩放因子 $\lambda > 0$（$m \mapsto \lambda m$）下，核心的相对微尘阈值、分配/边界算子（`allocateEdges`、`allocateFlow`、`channelStep`）、规范缩放适配器桥（`scaleAdapter_pair`）以及可执行运行时算子（`cancelRunCore`、`stepRunCore` 与多拍 `runStepsCore`）均严格满足正一次齐次性：

1. **尺度不变相对微尘终止**：无量纲 `quantumEpsilon` 阈值（零延迟环 $\text{amount} < \varepsilon \cdot \text{refScale}$ 与次阈值 LIF 尾迹 $\text{rem} < \varepsilon \cdot \Theta_v$）在两侧同乘 $\lambda > 0$ 下严格不变；
2. **核心分配与边界算子一次齐次**：`allocateEdges`、`allocateFlow` 与 `channelStep` 均按 $\lambda$ 线性缩放；
3. **通用单位缩放适配器桥**：任意满足 `ScaleInvariantMergeLoci` 的适配器与其规范缩放副本 `scaleAdapter λ adp` 恒构成合法 `AdapterScalePair`；
4. **全引擎齐次交换性（`cancelRunCore`、`stepRunCore`、`runStepsCore`）**：对任意已编译词典、`CoreGraph`、`RunConfig`（涵盖 `FIXED` 与 `EXACT_SUBSTEP`）、`AdapterScalePair adp1 adp2 λ`、相等初始世界（`vr2.world = vr1.world`）、$\lambda$-缩放初始运行态（`vr2.run = scaleRunState λ vr1.run`）以及任意公共步长 $\Delta\tau$ 或多拍 `(worldUpdate, wakeList, dTau)` 调度，在 `scaleCoreGraph λ cg` 上执行 `cancelRunCore`、`stepRunCore` 与 `runStepsCore` 产出**完全恒等**的最终世界 `World` 与**完全恒等**的 $\lambda$-缩放 `RunState`。

<details>
<summary>形式化 Lean 4 声明 (定理 <code>OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant</code>)</summary>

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
          (∀ (Q dt w_flow consumed : Rat) (gains : List Rat) (B : OGMR.Bandwidth Rat)
              (closing : Bool),
              have out := OGMR.channelStep Q dt w_flow consumed gains B closing;
              have outS :=
                OGMR.channelStep (lam * Q) dt w_flow (lam * consumed) gains
                  (OGMR.Bandwidth.scale lam B) closing;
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
                (adp1 adp2 : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig),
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
                            ∀ (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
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

---

## 5. 常见世界建模范式与七组验证场景

以下七组端到端世界场景覆盖了多测度转换、弹道载体与穿透、休眠托管、蓄能激光、压缩反馈回声、可逆护盾与双源符合门，全部已在 Lean 4 内核中机器证毕。

### 5.1 七大世界建模范式速查表

| 建模范式 | 核心图与信道机制 | 已验证运行结论 |
|---|---|---|
| **转换菱形与限流传感** | 全源最优 `fire → mana → ice`、持久 `StreamKey`、限流 $B < I$ | $B = +\infty$ 与 $B = 10^6$ 完全一致；$1\times 1, 2\times 0.5, 4\times 0.25$ 及 $\Delta\tau = 0$ 切步恒等。 |
| **弹道载体、穿透与引爆** | 有限带宽飞行信道（`FLOW` 光环、`MATCH` 穿透、`REST` 引爆/自环） | 裸弹道、多目标穿透、最大射程与部分阈值引爆全量 100 精确守恒。 |
| **休眠托管与无载荷唤醒** | 共享 LIF 池（$\Theta = 100$）→ 休眠 $B_{\text{eff}} = 0$ 托管 + 1-bit `Wake` | 等待期零轮询；成交（`100`）、取消退款 `(60, 40)`、筹款不足死态刷出（`60`）全验证。 |
| **蓄能激光与步内跨阈** | `.lif`（$\Theta = 30, \gamma = 0.1$）→ `IntBuf(B = 10)` → `OUT`（`FIXED` vs `EXACT_SUBSTEP`） | 自动推导 `topologyBandwidth = 10`；`IN` 关闭后继续排空；跨空管零开关抖动（`opens = 1`）。 |
| **压缩反馈回声环** | 分流路由器 `N_A`（$w = 1/2$ 至 `N_Pulse`，$w = 1/2, B = 20$ 至 LIF `N_B`（$\Theta = 10, \gamma = 0$）并回馈至 `N_A`） | 确定性回声序列 `[50, 5, ..., 5]`（`absorbed = 95`），Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）。 |
| **可逆护盾、破碎与回滚** | 持续维持费（`10/s`）+ `REST` 破碎反噬 vs `Cancel` 回滚 | 自然耗尽 `DEPLETED`（`0` 反噬）、`Wake` 击碎（`30` 反噬）、`Cancel` 零级联干净回滚（`0` 反噬）。 |
| **双源符合门与防刷漏出** | 双源（`spirit` + `lifespan`）→ 共享漏积分门（$\Theta = 90, \gamma = 0.5$） | 单源稳态 $I/\gamma < \Theta$ 永不误触发；错峰 $\Delta t = 0.5$ 触发（`90`），$\Delta t = 5$ 漏出归零。 |

### 场景 1：多测度转换菱形与限流连续传感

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

### 场景 2：弹道载体、多目标穿透、自环与引爆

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

### 场景 3：零带宽休眠托管（$B_{\text{eff}} = 0$）与无载荷唤醒

**拓扑与机制**：两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\Theta = 100$），随后进入有效带宽 $B_{\text{eff}} = 0$ 的休眠托管动作节点。因 $B_{\text{eff}} = 0$，等待期间执行**零次** `stepChannel` 轮询，仅通过无载荷 `Wake` 信号唤醒。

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

### 场景 4：蓄能激光（`FIXED` 与 `EXACT_SUBSTEP` 对比）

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

### 场景 5：压缩反馈回声环与死态刷出

**拓扑与机制**：自动入口路由器 `N_In` 向压缩反馈分流节点 `N_A` 注入初始 `100` 魔力脉冲；`N_A` 将一半测度（$w = 1/2, B = +\infty$）送往脉冲动作节点 `N_Pulse`（`concept = pulse`），另一半（$w = 1/2, B = 20$）经有限带宽内部管道送入零漏率 LIF 累积器 `N_B`（$\Theta = 10, \gamma = 0$），再由 `N_B`（$w = 1, B = +\infty$）回馈至 `N_A`，激发逐级衰减的回声序列。

**已验证性质**：
- 确定性输出脉冲序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；
- 末次发放后剩余的次阈值存量（`5` 单位，低于 $\Theta = 10$）既无法再触发又无活跃上游源，Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）并干净终止（`FINISHED`）。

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

### 场景 6：可逆维持护盾、破碎反噬与取消回滚

**拓扑与机制**：可逆魔法护盾（`shield`）从 `50` 魔力缓冲中以 `10/s` 速率持续支付维持费，其 `REST` 出口连接反噬冲击节点。

**已验证性质**：
- **自然耗尽**：支付全部 `50` 维持费，以 `DEPLETED` 关闭并撤销护盾状态，触发 `0` 反噬伤害；
- **经 `Wake` 外部击碎**：在 $t = 2$ 唤醒关闭（无论 $\Delta\tau = 0$ 还是 $\Delta\tau = 1$）均支付 `20` 维持费，以 `BY_WORLD` 关闭撤销护盾，并将密封余量 `30` 导向 `bossRecoilDmg = 30`；
- **显式 `Cancel`**：立即以 `CANCELLED` 关闭撤销护盾，且不触发任何反噬（零 `stepChannel`、零级联）。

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

### 场景 7：双源符合门、防刷漏出与时间窗激活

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

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`）直接反射已编译的 Lean 4 四层内核环境自动生成（基础公理集合：`propext`, `Classical.choice`, `Quot.sound`）。*
