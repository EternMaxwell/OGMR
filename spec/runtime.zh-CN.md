# OGMR 运行时语义与世界协作指南（v0.9）

> Tier 1（高度稳定 · 纯内核证明）——离散步进模型、信道角色分类、示例无关通用定理与参考场景

本文档面向**世界设计者、适配器开发者与运行时使用者**，说明如何将 [theory.zh-CN.md](theory.zh-CN.md) 中的连续数学核心落地到离散帧步进引擎中，以及宿主世界如何通过概念适配器安全、正交地与内核协作。内核在各自前提下验证 `@[ogmr_prop]` 形式命题；文字说明规范，定理覆盖范围以实际命题为准。第 5 节提供七组说明性参考场景。

如需了解跨语言抽象接口与扩展准入规则，请参阅 [interface.zh-CN.md](interface.zh-CN.md)；具体原生二进制 ABI 绑定请参阅 [c-api.zh-CN.md](c-api.zh-CN.md)。

## 目录

- [1. 运行时心智模型与连续—离散对照](#1-运行时心智模型与连续离散对照)
- [2. 表面流图校验、Core IR 降阶与拓扑带宽](#2-表面流图校验core-ir-降阶与拓扑带宽)
- [3. 操作信道角色与世界—适配器协作模型](#3-操作信道角色与世界适配器协作模型)
- [4. 确定性四阶段步进流水线与账本生命周期](#4-确定性四阶段步进流水线与账本生命周期)
- [5. 说明性世界建模参考场景（非规范示例）](#5-说明性世界建模参考场景非规范示例)

---

## 1. 运行时心智模型与连续—离散对照

本节概述 Tier 0 连续数学原语向离散步进流水线与边界信道角色的对应关系。

```text
        ┌── 宿主世界 W
        │
        │  Stage 1: IN 供给（0 <= amt <= B_eff * dTau）
        ▼
  ┌ ··▶ ├── Core IR（.router / .lif / .worldOut）
  ·     │
  ·     ├── Stage 2 末（内核按拍合并）· OUT(NONE)
  ·     │     └──▶ 不可拒绝耗散汇（放热 / 火花 / 溢出 / 退款）
  ·     │
  ·     └── Stage 2: 因果秩波 · OUT(concept)
  ·           └──▶ 世界动作 / 可逆调制（open / step / match / close）
  ·                 │
  └·················┘  1-bit Wake（下拍 Stage 0 以 dTau = 0 结算）
```

### 1.1 连续核心理论与离散运行时对照表

| Tier 0 连续理论原语 | Tier 1 离散运行时实现 | 精确一致性与离散偏移 | 形式化支撑 |
|---|---|---|---|
| 内部保守传输管（$B \in (0, +\infty]$） | 零延迟边（$B = +\infty$）在 Stage 1 同步解算；有限带宽内部管道（`IntBuf`，$B < +\infty$）在 Stage 2 按因果秩推进。 | 常定流入下与连续解完全恒等（`Refill-Then-Slice`）；变速率流入满足 $(I_{\max} - I_{\min})\Delta\tau$ 误差界；零延迟环要求严格压缩（$< 1$）。 | `bridge_skorokhod_refill_then_slice_exact`; `bridge_skorokhod_nonconstant_inflow_bound`; `validateGraph_zeroLatencyCycles_contractive`; `engine_stepOneIntBuf_exact_law` |
| 开放系统边界注入通量 $J_{\text{in}}(t)$ | 由无概念且总内部入度为 $0$ 的节点自动推导 `IN` 供给信道，首拍按规范拓扑序开启（当各入口拓扑签名互异时满足图同构等变性；相同签名按节点索引稳定打破平局）。 | 适配器每拍供给有限测度 $\le B_{\text{eff}}\Delta\tau$；返回 $B_{\text{eff}} = 0$ 时立即以 `BY_WORLD` 关闭，根除僵尸运行态。 | `autoIn_canonical_order_iso_equivariant`; `engine_openAutoInStep_exact_trace`; `engine_immediateClose_and_zeroBwIn_sound`; `engine_stepInChannel_supply_cap_clamped` |
| 开放系统三出口边界算子（$\mu_{\text{flow}}, c, \mu_{\text{match}}, \mu_{\text{rest}}$） | `OUT(concept)` 世界动作信道，携带 `(measureId, conceptId, params, topologyBandwidth, locus, sourceTag)`；开放期密封 $q_{\text{after}}$，支持 $B_{\text{eff}} = 0$ 休眠唤醒。 | 每拍精确守恒；开放期密封消除跳变不连续性；在有限带宽、消耗有界（$0 \le c \le (1 - W_{\text{flow}})\,\text{sliceQty}$）且单次单位增益碰撞（$g = 1$）的关闭步中，超额释放量满足 $0 \le P - q_{\text{after}} \le (1 - W_{\text{flow}}) B\Delta\tau$（$O(\Delta\tau)$ 单步边界误差界）；提前排空在精确时刻 $Q / B$ 结算。 | `theorem1_conservation`; `bridge_collision_close_discretization_bound`; `engine_out_early_depletion_exact_time`; `engine_dormant_zero_bw_out_and_wake` |
| 开放系统守恒补集 / 耗散通量 $\Phi_{\text{diss}}(t)$ | 不可拒绝终端 `OUT(NONE)` 耗散汇（`conceptId = none`），按流来源在 Stage 2 末合并（每信道每拍至多 1 次 `stepChannel`）。 | 保证 `FINISHED` 时严格零持仓闭合（`held = 0`）；适配器依 `locus` 观测并具象化放热/余波/退款，但不可拒绝或拖延。 | `persistent_unhandled_at_most_one_step_per_tick`; `engine_flushPersistentUnhandled_firewall_and_trace`; `engine_stepRunCore_finished_exact_conservation` |
| 连续 LIF 累积器（$\text{decay}(\gamma t)$ 与首次跨阈 $\tau_0$） | Core IR `.lif` 节点按 `DecayModel` 参数化（浮点实现采用解析指数核 $e^{-\gamma\Delta\tau}$，Lean 4 采用精确有理数 Padé `[0/3]` `defaultDecayModel`），支持 `FIXED` 与 `EXACT_SUBSTEP` 两种步内跨阈模式及相对 `quantumEpsilon` 微尘刷出。 | Padé `[0/3]` 在正实轴上保持正值并单调趋于零，局部单步截断误差 $\le (\gamma\Delta\tau)^4 / 24$；`EXACT_SUBSTEP` 对 $\gamma \le 0$ 精确解析求解跨阈，对 $\Delta\tau > 0$、$\text{amt} > 0$、$\gamma > 0$ 且 $\text{evalAt}(0) < \Theta \le \text{evalAt}(\Delta\tau)$ 在所配置 `DecayModel` 上产出 32 步有理数求值器端点夹逼区间（宽度 $\Delta\tau / 2^{32}$），向下游传播 $\Delta\tau_{\text{rem}} = \Delta\tau - \tau_0$；微尘刷出尺度不变。 | `bridge_pade03_local_error_and_damping`; `bisectLifCrossing_bounds_and_zero_leak_exact`; `engine_lif_trickle_protection_exact`; `engine_final_decay_dust`; `relative_quantumEpsilon_scale_invariant` |
| 多级连续系统同步耦合演化 | Stage 2 凝聚 DAG 因果秩波推进（`OutCh(u) < IntBuf(u→v) < OutCh(v)`），对有限带宽内部边与有限带宽 `OUT(concept)` 信道采用每拍至多步进一次调度（已步进有限边或信道上的后续到达缓冲至下一拍；压缩零延迟反馈环上的无限带宽 `OUT(concept)` 信道在 `quantumEpsilon` 与 `maxActivationsPerStep` 守卫下同步迭代）。 | 常定流入二级串联管道严格满足半群不变性，跨强连通分量边严格按凝聚 DAG 最小键调度；含环反馈在每条有限带宽边与有限带宽 `OUT(concept)` 信道常规 Stage-2 派发每拍至多步进一次（除任意 Stage-0 唤醒外）及 `maxActivationsPerStep` 守卫下确定性推进。 | `stage2_causal_rank_strict_order`; `two_stage_skorokhod_semigroup`; `engine_diag_activationLimitHit_iff` |

---

## 2. 表面流图校验、Core IR 降阶与拓扑带宽

本节列出表面流图定义、静态校验谓词、三变体 Core IR 降阶、规范自动入口排序与传递式拓扑带宽定理。

### 表面流图 $G = (V, E)$ 与静态校验

表面流图采用无显式端口、无虚拟 `WORLD` 哨兵边、无边界容量字段的纯有向多重图 $G = (V, E)$：

- 每个节点携带 `(measure, threshold Θ, leak γ, conceptId?, params[])`；
- 每条内部传输边 `(fromNode, toNode, exit?, weight, B)` 严格连接 $V$ 内两个内部节点；
- **出口约束**：无概念内部节点的出边标记 `exit = none`；绑定概念的外部动作节点将出边划分为三个互斥出口：`flow`（静态预分流）、`match_`（接触耦合）与 `rest`（余量补集）。

**已验证性质（Lean 4 定理）**

- **拒绝非正内部带宽** (`OGMR.validatePattern_rejects_nonpos_bandwidth`)：任何包含非正有限内部带宽边（$b \le 0$）的表面流图均会被 `validatePattern` 与 `validateGraph` 普遍拒绝，从编译期根除内部僵尸死锁。
- **严格参数个数与绑定概念测度一致性** (`OGMR.validatePattern_node_contracts_sound`)：凡通过 `validatePattern` 的表面流图，每个节点均满足 $\Theta \ge 0$、$\gamma \ge 0$、无概念节点参数为空、带概念节点参数个数与词典声明严格一致，且绑定测度的概念与其节点测度精确吻合。
- **零延迟子图严格压缩保证** (`OGMR.validateGraph_zeroLatencyCycles_contractive`)：考虑由所有离开内部节点（或动作节点 `FLOW` 出口）且满足 $B = +\infty, w > 0$ 的边构成的零延迟子图 $G_0$：

1. **逐环严格压缩**：只要 `validateGraph clex g = true`，$G_0$ 中每一条非空有向闭合路径均满足 `zeroWalkGain c < 1`，编译期彻底拒绝无损无穷带宽死循环；
2. **无环完备性与路径长度上界**：只要 $G_0$ 为有向无环图，规则 4 无条件放行且所有有向路径长度严格 $< |V|$。

<details>
<summary>形式化 Lean 4 规范（结构 <code>OGMR.FlowGraph</code> + 3 条已证明性质定理）</summary>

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
                    ∀ (cm : Fin nM),
                      (clex.lexicon.concepts c).measure = some cm →
                        (g.nodes v).measure = cm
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

### 三变体 Core IR 与确定性降阶

编译阶段将每张通过静态校验的表面 `FlowGraph` 确定性降阶为仅含三种正交变体的核心中间表示 `CoreGraph`，在执行前彻底消除表面语法糖：

1. **`.router (measure)`**：无状态零阈值内部路由器（$\Theta = 0$，无概念）；
2. **`.lif (measure, threshold, leak)`**：有状态漏积分发放（LIF）标量累积器（$\Theta > 0, \gamma \ge 0$）；
3. **`.worldOut (measure, conceptId, params, topoB)`**：零阈值世界动作输出节点，携带已钳制参数与核心推导的拓扑瓶颈带宽。

任何同时配置阈值累积（$\Theta > 0$）与世界概念（`conceptId = some c`）的表面节点，均被降阶为两个相连的 Core IR 节点：`.lif →(weight = 1, B = +∞) .worldOut`。

起点、终点和出口均相同的 `B = +∞` 并行边在首条边的位置合并权重，并保留其 ID。有限带宽管道各自保留独立的 ID 和缓冲区。

**已验证性质（Lean 4 定理）**

- **良类型降阶、唯一边 ID 与次马尔可夫权重** (`OGMR.lowerGraph_wellTyped`)：静态图校验保证降阶得到的 `CoreGraph` 具备完整结构与类型健全性：所有内部边均具严格正带宽 $B \in (0, +\infty]$、非负权重、唯一 `edgeId` 及全源可达转换路由；各节点（按出口）出边权重和 $\le 1$；所有动作节点参数个数严格匹配且钳制在 `[lo, hi]` 区间内；至少包含一个自动 `IN` 入口。
- **零阈值节点确定性降阶为无状态路由器** (`OGMR.lowerGraph_zero_threshold_is_router`)：任何满足 $\Theta = 0$ 的无概念节点（无论 $\gamma = 0$ 还是 $\gamma > 0$）均确定性降阶为 `.router (g.nodes v).measure`。
- **图同构等变的自动 `IN` 入口开启序** (`OGMR.MetaTheorems.autoIn_canonical_order_iso_equivariant`)：每个无概念且总内部入度为 $0$ 的节点自动成为 `IN` 入口并按拓扑签名规范排序。对任意自动 `IN` 签名互异的图同构 $\pi : G_1 \cong G_2$，`canonicalAutoInNodes` 严格 $\pi$-等变，降阶入口测度序列及首拍 Stage 0 实际开启的 `inChannels` 测度序列完全恒等。
- **无穷带宽边并行细分下的精确降阶等价性** (`OGMR.lowerGraph_parallel_inf_merge`)：将一条无穷带宽边替换为任意非空、相邻且权重之和相同的并行边序列，内部边列表和下一个可用 ID 均完全不变。若表面图的自动 `IN` 入口顺序不变，整个 Core IR 也完全相同。此时任意适配器观察到的执行过程和回调轨迹均相同，包括传给 `mergeLoci` 的加权列表。

<details>
<summary>形式化 Lean 4 规范（归纳类型 <code>OGMR.CoreNode</code> + 4 条已证明性质定理）</summary>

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

### 传递式单位一致拓扑瓶颈带宽

核心跨无状态路由器推导只读、传递式且单位一致的拓扑瓶颈带宽 `topologyBandwidth` 并在 `openChannel` 中提示给适配器（适配器拥有返回任意 $B_{\text{eff}} \in [0, +\infty]$ 的最终裁量权）：

- **自动 `IN` 入口**：$\in [0, +\infty]$，跨无状态路由器与 APSP 转换率 $R^*$ 求取精确最大不动点活跃出边 $B_e / w_e$ 之最小值；
- **外部动作 `OUT` 节点**：$\in [0, +\infty]$，取传递供给上限（每条活跃入边先取 $\min(B_e,w_e S(u))$，再经 $R^*$ 换算求和，其中 $S(u)$ 为上游节点的供给上限）与传递 `FLOW` 排泄上限之最小值（死态无源纯路由器环精确保持不动点 $0$）。

**已验证性质（Lean 4 定理）**

- **推导拓扑带宽非负/正性与参数钳制保证** (`OGMR.lowerGraph_topoBandwidth_and_clamped_params`)：任意通过静态校验的 `FlowGraph` 降阶后，全部自动 `IN` 入口的 `topologyBandwidth` 均严格为正（$> 0$ 或 $+\infty$），全部 `.worldOut` 节点的 `topologyBandwidth` 均非负（$\ge 0$ 或 $+\infty$），且全部 `.worldOut` 参数满足精确个数并落于对应概念的 `ParamRange` 内。
- **精确不动点健全性与无状态路由器串联不变性** (`OGMR.MetaTheorems.stateless_router_splice_topoB_invariant`)：在任意边权重 $\le 1$ 且内部带宽为正的图上，`coreDrainCapExact` 无条件收敛至精确最大不动点且严格为正；`coreSupplyCapExact` 在活跃路由器满足供给不动点方程时于全部槽位成立，且在满足 `activeRoutersAcyclic` 与快速路径收敛前提时达到精确最大不动点；在任意图上串联单入单出无状态路由器满足零步偏精确不动点局部容量恒等式，降阶 `Node(Θ > 0, γ, c)` 生成精确单边桥接，且无环、有限/无穷带宽有环收缩自环及死态无源环图族均严格验证。
- **平行边线性叠加等价性** (`OGMR.MetaTheorems.parallel_edge_superposition_equiv`)：在任意出边列表 `pre ++ [e1, e2] ++ suf` 中将两条非负平行边合并为权重 $w_1 + w_2$ 的单边，无论处于次马尔可夫区还是归一化区，总分配量、余量、`FLOW` 总量及全部兄弟边份额均保持恒等，合并边份额精确等于 `d1 + d2`。

<details>
<summary>形式化 Lean 4 规范（定义 <code>OGMR.topoInBandwidth</code> + 3 条已证明性质定理）</summary>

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
                            (OGMR.MetaTheorems.m1eSugarGraph m c ps theta gamma bIn)
                            ⟨0, ⋯⟩ =
                          OGMR.topoInBandwidth clex
                            (OGMR.MetaTheorems.m1eExplicitGraph m c ps theta gamma bIn)
                            ⟨0, ⋯⟩ ∧
                        OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.m1eSugarGraph m c ps theta gamma bIn)
                            ⟨1, ⋯⟩ =
                          OGMR.topoOutBandwidth clex
                            (OGMR.MetaTheorems.m1eExplicitGraph m c ps theta gamma bIn)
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

---

## 3. 操作信道角色与世界—适配器协作模型

本节概述三类边界信道操作角色（`IN`、`OUT(concept)` 与终端 `OUT(NONE)`）并列出下方世界—适配器形式化定理。

### 3.1 三类边界信道操作角色总览

| 信道角色 | 生命周期与职责 | 适配器权限边界 | 形式化支撑 |
|---|---|---|---|
| `IN` 供给信道（`conceptId = none`） | 首拍按规范拓扑序自动开启，持续向流图注入外部测度直至关闭。 | 自主裁定 $B_{\text{eff}} \in [0, +\infty]$（$0$ 立即关闭）；供给 $[0, B_{\text{eff}}\Delta\tau]$；可更新 `locus`、唤醒或关闭。 | `engine_openAutoInStep_exact_trace`; `engine_stepInChannel_supply_cap_clamped`; `engine_wakeIn_exact_trace_and_clamp` |
| `OUT(concept)` 世界动作信道（`conceptId = some c`） | 测度抵达世界动作节点时开启，借助 `StreamKey` 跨拍持久复用；承载不可逆转移、成对可逆调制或 $B_{\text{eff}} = 0$ 休眠托管。 | 裁定 $B_{\text{eff}} \in [0, +\infty]$；消耗 $[0, \text{budget}]$；报告 $0..N$ 条无量纲 `match` 增益；可更新 `locus`、关闭（解封 $q_{\text{after}}$）或经 1-bit 信号唤醒。 | `engine_streamKey_reuse_and_matchSlot_isolation`; `engine_out_openShouldClose_exact_trace_and_rest`; `engine_dormant_zero_bw_out_and_wake`; `engine_normalizeMatches_ratio_exact` |
| 终端 `OUT(NONE)` 耗散汇（`conceptId = none`） | 承接次马尔可夫余量、转换损耗、LIF 漏出、未连边 `MATCH`/`REST` 溢出与死态刷出；每拍每汇至多合并步进 1 次。 | 只读观测与环境具象化（放热、火花、溢出、退款）；**不可**设定带宽、拒绝、添加命中、修改位置、唤醒或关闭。 | `engine_unhandled_unrefusable_firewall`; `engine_emitUnhandled_discrete_exact_trace`; `engine_flushPersistentUnhandled_firewall_and_trace`; `isOpenWakeTarget_false_of_closed_or_unhandled` |

### 一等内存池归属信道身份与连续流持久化

边界信道的一等不透明身份分配于所属 `Run` 内存池中（`(contextId, runId, slotId)`，`none` 表示空）。连续输出信道额外携带稳定代数流标识 `StreamKey` `(targetNode, parentChannelId, matchSlot)`，使同一连续流在跨拍传输中持续复用既有活跃信道。

**已验证性质（Lean 4 定理）**

- **跨 Run 信道句柄严格不相交** (`OGMR.channelHandle_disjoint_across_runs`)：归属不同并发 Run（`c1.getRun ≠ c2.getRun`）的信道句柄即便局部槽位号 `slotId` 相同也绝不碰撞。
- **连续流 `StreamKey` 复用与 `matchSlot` 槽位隔离** (`OGMR.engine_streamKey_reuse_and_matchSlot_isolation`)：命中开放输出信道 `(nodeId, measureId, streamKey)` 的连续令牌零 `openChannel` 回调直接续充原信道并置位 `fedThisTick = true`；已关闭或键不匹配的信道绝不会被劫持；不同命中索引 $i \ne j$ 产生严格互异的 `StreamKey.matchSlot` 与 `UnhandledKey.matchSpill`。

<details>
<summary>形式化 Lean 4 规范（结构 <code>OGMR.ChannelHandle</code> + 2 条已证明性质定理）</summary>

```lean
structure OGMR.ChannelHandle where
  contextId : Nat
  runId : Nat
  slotId : Nat
```

```lean
theorem OGMR.channelHandle_disjoint_across_runs :
  ∀ (c1 c2 : OGMR.ChannelHandle), c1.getRun ≠ c2.getRun → c1 ≠ c2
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
                              c'.fedThisTick = true ∧ c'.closed = false) ∧
      (∀ (w : W) (t : OGMR.Token nM nCV Locus) (tickDt : Rat)
          (c : OGMR.OutChState nM nC nCV Locus)
          (cs : List (OGMR.OutChState nM nC nCV Locus)),
          c.closed = true ∨ c.streamKey ≠ some t.streamKey →
            OGMR.refillOutCh adp w t tickDt (c :: cs) =
              Option.map (fun p => (p.fst, c :: p.snd.fst, p.snd.snd))
                (OGMR.refillOutCh adp w t tickDt cs)) ∧
        ∀ (cid v i j : Nat) (sk : OGMR.StreamKey),
          i ≠ j →
            OGMR.StreamKey.matchSlot cid sk i ≠ OGMR.StreamKey.matchSlot cid sk j ∧
              OGMR.UnhandledKey.matchSpill v i sk ≠ OGMR.UnhandledKey.matchSpill v j sk
```

</details>

### 概念世界—适配器边界与图正交性

概念适配器将纯粹的 OGMR 内核耦合至任意目标世界 $W$ 与上下文空间 `Locus`（$x$）。一切世界交互严格由 `(direction, measureId, conceptId, params, topologyBandwidth, locus, sourceTag)` 决定，完全独立于图拓扑、模式实例 ID 或节点 ID：

- **不可逆转移**：永久性世界效应在 `stepChannel` 中按吸收测度成比例生效；
- **成对可逆调制**：持续性状态效应在 `openChannel` / `stepChannel` 中施加并在 `closeChannel`（`DEPLETED`、`BY_WORLD` 或 `CANCELLED`）中撤销；
- **不可拒绝终端耗散**：`conceptId = none`（`OUT(NONE)`）代表返还环境的未处理测度。

**已验证性质（Lean 4 定理）**

- **耦合连续世界半群不变性** (`OGMR.theorem_coupled_continuous_system_invariance`)：任意满足二元半群流的世界状态空间 $W$ 与带有稳态消耗比例 $c_{\text{ratio}} \in [0, 1]$ 及任意归一化命中增益的开放密封缓冲信道耦合时，任意步长切分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 产生完全一致的最终世界状态、最终缓冲及累计 `FLOW`/`consumed`/`MATCH`/`REST`，并严格遵守逐子步带宽上限与精确守恒。
- **核心与世界契约联合可满足性见证** (`OGMR.MetaTheorems.contract_joint_satisfiability_witnesses`)：构造性见证证明全部静态词典与图校验规则、动态运行不变式（`RunInv`、`ChannelIdInv`）以及世界—适配器契约（`SymmetricMergeLoci`、`ScaleInvariantMergeLoci`、`DimensionallySoundUnbound`）同时可满足，排除条件空真或相互矛盾。

<details>
<summary>形式化 Lean 4 规范（结构 <code>OGMR.Adapter</code> + 2 条已证明性质定理）</summary>

```lean
structure OGMR.Adapter (nM : Nat) (nC : Nat) (W : Type) (Locus : Type) where
  openChannel : W → OGMR.ChannelOpenInfo nM nC Locus → W × OGMR.OpenReply Locus
  stepChannel : W → OGMR.ChannelStepInfo nM nC Locus → W × OGMR.StepReply Locus
  closeChannel : W → OGMR.ChannelCloseInfo nM nC Locus → W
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
          OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.createRun clex g () () 0 1).run ∧
            OGMR.ChannelIdInv (OGMR.createRun clex g () () 0 1).run ∧
              OGMR.SymmetricMergeLoci adp ∧
                OGMR.ScaleInvariantMergeLoci adp ∧
                  OGMR.DimensionallySoundUnbound
                    (fun c => (clex.lexicon.concepts c).measure) adp
```

</details>

### 凸上下文空间（Locus）与 $N$ 元重心合并律

多条测度流汇聚至共享标量池时，核心携原始正权重列表 $\{(x_i, w_i)\}_{i=1}^N$ 调用 `mergeLoci`。良态适配器满足置换对称性（`SymmetricMergeLoci`）与正一次齐次性（`ScaleInvariantMergeLoci`）；未提供自定义回调时核心使用默认最大权重选择器 `maxWeightLocus`。

**已验证性质（Lean 4 定理）**

- **默认最大权重位置极大性** (`OGMR.maxWeightLocus_mem_and_max`)：对任意非空加权位置列表，`maxWeightLocus` 所选元素必属于输入列表且其权重达到全表最大值。
- **确定性首现打破平局律** (`OGMR.maxWeightLocus_first_tie_break`)：当首项 `(loc0, w0)` 权重达到全表最大（$\forall p \in ps,\; p.2 \le w_0$）时，`maxWeightLocus` 确定性地优先选择首次出现的 `loc0`。
- **$N$ 元 `mergeLoci` 精确调用次数（0 次 vs 1 次）** (`OGMR.engine_resolvePoolLocus_exact_trace`)：`addToIntBuf` 接受未使用的适配器参数，只暂存原始加权位置，不调用回调。内部管道零排放时不合并。仅在正排放（`dq > 0`）时，`stepOneIntBufList` 与 `resolvePoolLocus` 遵循相同规则。正权重条目为 0 或 1 时不调用回调，至少 2 项时携带完整正权重列表调用恰好 1 次 `mergeLoci`。

<details>
<summary>形式化 Lean 4 规范（定义 <code>OGMR.SymmetricMergeLoci</code> + 3 条已证明性质定理）</summary>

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

### 未绑定测度概念的量纲一致性

未绑定特定测度的概念（`measure = none`）在任意正单位缩放 $m \mapsto \lambda m$（$\lambda > 0$）下须满足正一次齐次性：`openChannel` 返回的有限带宽与 `stepChannel` 返回的消耗量随 $\lambda$ 线性缩放，而 `matchList` 增益与关闭决策保持不变。

**已验证性质（Lean 4 定理）**

- **缩放不变合并与未绑定概念的构造性见证** (`OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant`)：构造性见证表明采用默认 `maxWeightLocus` 的 `dimensionlessUnboundAdapter` 对任意未绑定概念签名与有理直通比例 $k$ 同时满足 `ScaleInvariantMergeLoci` 与 `DimensionallySoundUnbound`。
- **全引擎正一次齐次性与尺度不变微尘终止** (`OGMR.MetaTheorems.relative_quantumEpsilon_scale_invariant`)：对任意正有理单位缩放因子 $\lambda > 0$，无量纲 `quantumEpsilon` 微尘阈值判定严格不变，核心分配与边界算子线性缩放，任意 `ScaleInvariantMergeLoci` 适配器可构成规范缩放桥 `AdapterScalePair`，且全引擎 `cancelRunCore`、`stepRunCore` 与多拍 `runStepsCore` 在 `FIXED` 与 `EXACT_SUBSTEP` 两种模式下均产出完全恒等的最终世界与精确 $\lambda$-缩放的运行态。

<details>
<summary>形式化 Lean 4 规范（定义 <code>OGMR.DimensionallySoundUnbound</code> + 2 条已证明性质定理）</summary>

```lean
def OGMR.DimensionallySoundUnbound :
  {nM nC : Nat} →
    {W Locus : Type} → (Fin nC → Option (Fin nM)) → OGMR.Adapter nM nC W Locus → Prop
```

```lean
theorem OGMR.MetaTheorems.maxWeightLocus_and_unbound_scale_invariant :
  ∀ {nM nC : Nat} {Locus : Type} (concepts : Fin nC → Option (Fin nM)) (fallback : Locus)
    (k : Rat),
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

## 4. 确定性四阶段步进流水线与账本生命周期

本节给出离散运行时的账本结构、确定性四阶段步进流水线定义（`stepRunCore`）及其在任意调度下经内核验证的生命周期、因果波、终止、取消与防火墙定理。

### 开放系统守恒账本与归纳运行不变式

运行时为词典中每种测度 $m$ 维护五个累计非负列（`inflow`、`convIn`、`convOut`、`absorbed`、`unhandled`）。瞬时持仓 `held` 绝不重复存储，而是直接由节点累积器、内部管道缓冲、开放输出缓冲与在途令牌实时求和导出：

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

**已验证性质（Lean 4 定理）**

- **跨拍归纳保持 `RunInv` 不变式** (`OGMR.engine_stepRun_preserves_inv`)：每一次 `stepRun` 步进均归纳保持统一强不变式 `RunInv`：针对实时导出物理 `held` 的逐测度账本精确守恒、全量非负性（含 `UnhandledNonneg`）、`ClosedOutZeroQ` 与 1-based 有界无碰撞 `ChannelIdInv`。
- **端到端全局热力学李雅普诺夫界** (`OGMR.engine_runStepsCore_global_lyapunov_bound`)：对任意已编译词典、Core IR 图、世界 $W$、任意（含对抗性）适配器、配置与有限多拍调度，词典的严格正 Bellman-Ford 估值 $V$ 针对实时物理 `held` 强制满足全局热力学李雅普诺夫界 $\sum_m V(m)(\text{absorbed}(m) + \text{held}(m) + \text{unhandled}(m)) \le \sum_m V(m)\,\text{inflow}(m)$。
- **累计账本计数器单调非降律** (`OGMR.ledger_primitives_monotone`)：全部四类原子账本变更原语（`ledgerInflow`、`ledgerUnhandled`、`ledgerWorldSettle`、`ledgerConvertHop`）在非负增量下均严格保持五项累计计数器单调非降。
- **零回调 Run 创建与初始状态** (`OGMR.engine_createRunCore_zero_callbacks`)：`createRunCore` 绝不触发任何适配器回调（`world = w0`），将状态初始化为 `.active`、`inEntriesOpened = false`、`nextChannelId = 1`，记录 `runId` 与 `sourceTag`，并将全部测度账本清零。
- **首拍自动 `IN` 开启幂等性（零重复开启）** (`OGMR.engine_autoIn_reopen_zero_callbacks`)：首拍自动 `IN` 入口开启完毕（`inEntriesOpened = true`）后，后续所有拍次调用 `vrEnsureInEntriesOpened` 均为严格空操作，产生零次适配器回调。
- **自动 `IN` 规范开启回调轨迹与零带宽即时关闭** (`OGMR.engine_openAutoInStep_exact_trace`)：`openAutoInStep` 对每条自动入口精确发出 1 次规范 `openChannel`，当且仅当返回负有限带宽时发出 `BANDWIDTH_CLAMPED`，当且仅当请求关闭或有效带宽钳制为 $0$ 时立即发出 `closeChannel(BY_WORLD)`，且产生零次 `stepChannel` 回调。

<details>
<summary>形式化 Lean 4 规范（结构 <code>OGMR.MeasureLedger</code> + 6 条已证明性质定理）</summary>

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
  ∀ {nM nC nCV : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus)
    (ctxId rId srcTag : Nat) (initLoc : Locus) (w : W)
    (tr : List (OGMR.CallbackEvent nM nC Locus))
    (chs : List (OGMR.InChState nM nCV Locus)) (cid : Nat) (p : OGMR.InEntryDef nM nCV),
    have openInfo :=
      { channel := OGMR.mkCh ctxId rId cid, direction := OGMR.ChannelDirection.inp,
        measureId := p.measure, conceptId := none, params := [],
        topologyBandwidth := p.topoB, locus := initLoc, sourceTag := srcTag };
    have rep := (adp.openChannel w openInfo).snd;
    have diagEvs :=
      match rep.effectiveB with
      | OGMR.Bandwidth.finite b =>
        if b < 0 then
          [OGMR.CallbackEvent.diag
              { code := OGMR.DiagnosticCode.bandwidthClamped,
                channel := some (OGMR.mkCh ctxId rId cid), reported := b }]
        else []
      | OGMR.Bandwidth.infinite => [];
    have closed0 :=
      rep.shouldClose ||
        decide (OGMR.clampBandwidth rep.effectiveB = OGMR.Bandwidth.finite 0);
    have closeEvs :=
      if closed0 = true then
        [OGMR.CallbackEvent.closeCh
            { channel := OGMR.mkCh ctxId rId cid, direction := OGMR.ChannelDirection.inp,
              measureId := p.measure, conceptId := none,
              reason := OGMR.CloseReason.byWorld, locus := rep.newLocus.getD initLoc,
              sourceTag := srcTag }]
      else [];
    have res :=
      OGMR.openAutoInStep (OGMR.traceAdapter adp) ctxId rId srcTag initLoc
        ((w, tr), chs, cid) p;
    res.fst.snd = tr ++ ([OGMR.CallbackEvent.openCh openInfo] ++ diagEvs ++ closeEvs) ∧
      (∀ (ev : OGMR.CallbackEvent nM nC Locus),
          ev ∈ [OGMR.CallbackEvent.openCh openInfo] ++ diagEvs ++ closeEvs →
            ev.isStep = false) ∧
        res.snd.snd = cid + 1
```

</details>

### 确定性四阶段步进流水线

本节说明 `OGMR.stepRunCore`（定义于 `formal/OGMR/Runtime/Engine/Step.lean`）的可执行操作参考语义；经内核证明的通用性质见下方**已验证性质**及后续 Stage-2、终止、取消与防火墙分节。

每拍依次处理唤醒（`stepRunStage0`）、流入（`stepRunStage1`）、级联与信道传输（`stepRunStage2`）、排空信道关闭与终止。跨拍令牌的剩余时长以新拍时长为上限，活动时长以剩余时长为上限。已达阈值的 LIF 节点在待处理令牌消耗激活额度之前发放脉冲。

在 `EXACT_SUBSTEP` 下，连续令牌的活动区间为 `[tickDt - remDt, tickDt - remDt + spanDt]`，脉冲时长为零。剩余时长最大的可调度事件最早发生。事件包括未达阈值的脉冲、跨阈以及输入开始或结束的边界。同一时刻优先处理严格上游没有待处理令牌的节点，再优先处理直接事件。

管道补充时保存原始加权位置。仅当排放量为正（`dq > 0`）且至少两项权重为正时，调用一次 `mergeLoci`。OUT 中继为 FLOW 保留各段排放区间。MATCH 和 REST 在信道未关闭或流信道无积压关闭时保留相同的区间。若有限带宽中继在拍初有连续流余额 `Q > 0`、带宽 `b > 0` 且本拍无新到达量，则排放区间为 `[0, min(tickDt, Q/b)]`。若流提前排空，三个出口均从拍初开始排放。有限带宽的中继在关闭时若需刷出剩余积压量或脉冲，则 MATCH 和 REST 以最后一段排放的终点为时间戳。连续 MATCH 和 REST 即使在关闭时溢出，终端 `dTau` 仍取各段活动排放时长之和，排除间隔。关闭时的剩余时间窗用于调度下游令牌。

若 `openChannel` 在开启 OUT 时立即拒绝，适配器会在任何溢出之前收到 `closeChannel`，且概念信道不会步进。REST 保留按可用时间窗截取的来流区间。未分配的正连续余量按节点、流来源和度量开启或复用同一持久 `OUT(NONE)` 信道。拍末刷出时使用截取后的活动时长，多次补充取最大值。路由脉冲的时长为零，其正终端余量立即依次触发 `openCh`、`stepCh`（`dTau = avail0`）和 `closeCh(.depleted)`。

零耗时拒绝会标记动作节点。若结算耗时和消耗量均为零且 MATCH 有正输出，则 FLOW、MATCH 和 REST 的每个正份额均保留已有访问记录，并将动作节点分别与三个位置配对后去重。这三个位置依次为 `openChannel` 替换前的传入位置、步进前的信道位置和步进后的最终位置。空信道重新补充时更新传入位置。返回已标记的节点或已访问的节点与位置组合时，令牌溢出至 `OUT(NONE)`。不同节点或新位置仍可继续推进。新鲜令牌与返回令牌分别累积，同时到达的流共用跨阈时刻。返回令牌的记录取并集。正的新鲜累积量允许重试，节点排空时清空记录。补充正的新鲜量也允许再次尝试。

有效衰减时长为正时，若 `upstreamLiveFor` 成立，`decayVisit` 对有正累积量且未达阈值的漏出型 LIF 仅扣除模型给出的 `rawDelta`。若上游已枯竭、相对微尘阈值为正且余量低于该阈值，则清空全部累积量。

**已验证性质（Lean 4 定理）**

- **任意多拍调度下跨步保持 `RunInv`** (`OGMR.engine_runSteps_preserves_inv`)：经 `runSteps` 执行任意有限多拍调度（含外部世界变更与穿插信道唤醒）均归纳保持完整运行不变式 `RunInv`。
- **唤醒、步进与取消全生命周期保持 `ChannelIdInv`** (`OGMR.engine_lifecycle_preserves_channelIdInv`)：全部三类核心运行时生命周期转移（`wakeChannelCore`、`stepRunCore` 与 `cancelRunCore`）均无条件保持 1-based 有界无碰撞信道标识符不变式 `ChannelIdInv`（已分配信道 ID 均满足 `1 ≤ id < nextChannelId` 且两两互异）。

<details>
<summary>形式化 Lean 4 规范（定义 <code>OGMR.stepRunCore</code> + 2 条已证明性质定理）</summary>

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
    (schedule : List ((W → W) × List OGMR.ChannelHandle × Rat)),
    OGMR.RunInv (OGMR.lowerGraph clex g) (OGMR.runSteps clex g adp cfg vr schedule).run
```

```lean
theorem OGMR.engine_lifecycle_preserves_channelIdInv :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig) (vr : OGMR.VerifiedRun cg W Locus) (dTau : Rat)
    (ch : OGMR.ChannelHandle),
    OGMR.ChannelIdInv (OGMR.wakeChannelCore vr ch).run ∧
      OGMR.ChannelIdInv (OGMR.stepRunCore clex cg adp cfg vr dTau).run ∧
        OGMR.ChannelIdInv (OGMR.cancelRunCore cg adp vr).run
```

</details>

### 因果波推进序、内部队列与步内子步精度

在 Stage 2 中，就绪内部缓冲（`IntBuf`）与开放输出信道（`OutCh`）严格按凝聚 DAG 因果秩推进：

1. **跨强连通分量严格增序**：跨任意正权重跨 SCC 边 $(u \to v)$，因果秩满足 $2\,r(u) < 2\,r(u) + 1 < 2\,r(v)$；
2. **全局最小键可执行调度**：`pickNextStage2Item` 每次选出的候选必属于 `stage2Candidates` 且无任何更小 `(rank, priority)` 键的就绪项。

*主定理：`OGMR.MetaTheorems.stage2_causal_rank_strict_order`*

**已验证性质（Lean 4 定理）**

- **多级串联管道半群不变性** (`OGMR.MetaTheorems.two_stage_skorokhod_semigroup`)：两条有限带宽 Skorokhod 管道 $Q_1(b_1) \to Q_2(b_2)$ 在常定流入下级联时，对任意时间细分 $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$ 产出完全恒等的累计下游输出与两级最终缓冲状态。
- **Stage 2 内部队列精确切片律** (`OGMR.engine_stepOneIntBuf_exact_law`)：Stage 2 按到达边界和连续流终点分段积分。积压在区间内排空时分成两段输出，等速相邻段可合并。非零输出只归并一次位置池，扣除实际输出总量，然后清空本拍到达列表和时间窗。下一拍仅向非空积压队列授予整拍时间窗。
- **步内 LIF 跨阈精度与 32 步端点夹逼** (`OGMR.bisectLifCrossing_bounds_and_zero_leak_exact`)：`bisectLifCrossing` 在全部输入下满足 $0 \le \tau_0 \le \max(0, \Delta\tau)$；当 $\gamma \le 0$、$\Delta\tau > 0$、$\text{amt} > 0$ 且 $a_0 \le \theta \le a_0 + \text{amt}$ 时，精确解析求解线性跨阈方程；对 $\gamma > 0$ 且满足区间跨阈条件时在所配置 `DecayModel` 上产出宽度精确为 $\Delta\tau / 2^{32}$ 的合法求值器端点夹逼区间。
- **精确子步队头令牌切分律** (`OGMR.engine_splitHeadToken_exact`)：以任意 $0 \le \text{amt}_1 \le t.\text{amount}$ 切分队头令牌时，首段精确携带 `amount = amt1` 与 `remDt = tau0`，连续首段的 `spanDt = tau0`，连续尾段仅保留尚未消耗的活动时长，脉冲时长为零。全量消耗时不产生零额尾令牌，否则精确保持 `t1.amount + t2.amount = t.amount` 与 `t2.remDt = remDt2`。
- **平行边同节点令牌精确合并律** (`OGMR.engine_coalesceHeadTokens_exact`)：合并兼容的平行边队头令牌时，严格保留目标节点、测度与连续性标志，将全部匹配令牌数额精确求和，并取队头与全部匹配令牌的 `remDt` 与 `spanDt` 各自的最大值。连续 LIF 输入仅在起止时刻均相同，且访问记录同为空或同为非空时合并。
- **世界输出令牌合并时的循环判定与参考尺度** (`OGMR.engine_worldOut_coalesce_dust`)：在 `.worldOut` 节点，只有对 `zeroHops ≥ nCV` 的判定结果相同的令牌才能合并。满足 `zeroHops < nCV` 的队头令牌在合并后仍不受循环微量截断规则的影响。合并后的 `refScale` 取队头与所有匹配令牌的参考尺度最大值。因此，将一份流量拆分到携带相同参考尺度的多条平行边上，参考尺度保持不变。
- **提前排空精确耗时（$Q / B$）、回调轨迹与剩余关闭时间窗** (`OGMR.engine_out_early_depletion_exact_time`)：在执行层 `vrSettleOutChAt` 上直接证明：当离散脉冲的有限带宽 `OUT(concept)` 信道（$b > 0$）于拍内提前排空（$0 < Q < b \cdot \Delta\tau$）且 `streamKey = none` 时，（1）精确活动耗时 $\Delta\tau_{\text{actual}} = Q / b \in (0, \Delta\tau)$ 严格排空信道（$\Delta q = Q$、$q_{\text{after}} = 0$），并产生严格为正的关闭剩余时间窗 $\Delta\tau_{\text{close}} = \Delta\tau - Q / b > 0$；（2）可观测回调轨迹包含以精确 `dTau = Q / b` 与 `budget = (1 - W_flow) * Q` 调用的 `stepChannel` 以及对应的 `closeChannel`（`BY_WORLD` 或 `DEPLETED`）；（3）`outChannels` 中的该信道精确更新为 `q = 0, locus = finalLoc, closed = true, steppedThisTick = true, woken = false`；（4）`res.run.pendingTokens` 按精确位置分解为 `restToks ++ matchToks ++ flowToks ++ vr.run.pendingTokens`，其中每条 `FLOW` 令牌指向 `.flow` 出口并携带 `remDt = dt`、`spanDt = dtActual` 与 `ch.flowStreamKey`，每条 `MATCH` 令牌指向 `.match_` 出口并携带 `remDt = dtClose` 与 `StreamKey.matchSlot ch.channelId ch.flowStreamKey k`，每条 `REST` 令牌指向 `.rest` 出口并携带 `remDt = dtClose` 与 `ch.flowStreamKey`。
- **连续 OUT 流的跨拍余额提前排空** (`OGMR.engine_out_stream_carry_early_depletion`)：若连续流没有新到达量且 $0 < Q < b \cdot dt$，有限带宽中继在单一区间 $[0, Q/b]$ 内排空全部余额，归一化排放量为一。活动时长和服务时长均为 $Q/b$，排放结束时剩余时间为 $dt - Q/b$。流完全排空时，FLOW、MATCH 和 REST 采用相同的排放区间。
- **零时间步（$\Delta\tau \le 0$）多信道保活与零有限排泄** (`OGMR.engine_dt_zero_preserves_channels`)：当 $\Delta\tau \le 0$ 时：（1）只要 `canFeedMore = true`，Stage 3 关闭零条 `OUT` 信道；（2）只要 `anyActiveSource = true`，`closeUnhandledStep` 关闭零条 `OUT(NONE)` 信道；（3）对**任意**所有开放 `IN` 信道均具有限带宽的多信道 Run，执行 `vrStepInChannels` 产生零次回调、零流入，完整保留全部信道的开闭状态与位置，并清除开放信道的 `woken` 标志。
- **激活截断后的零时长续步** (`OGMR.engine_zero_step_no_internal_transfer`)：对任意活跃 Run（包括上一拍达到激活上限的 Run），零时长续步的完整 Stage 2 因果波不会步进任何内部管道，每条有限带宽管道的切片容量均为零。瞬时路由仍可向队列注入测度。

<details>
<summary>形式化 Lean 4 证明（主定理 <code>OGMR.MetaTheorems.stage2_causal_rank_strict_order</code> + 10 条附属性质定理）</summary>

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
            (kChosen, chosen) ∈ OGMR.stage2Candidates cg r steppedEdges ∧
              ∀ (kOther : Nat × Nat) (other : OGMR.Stage2Choice),
                (kOther, other) ∈ OGMR.stage2Candidates cg r steppedEdges →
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
theorem OGMR.engine_out_early_depletion_exact_time :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus)
    (targetChId : Nat) (pre : List (OGMR.OutChState nM nC nCV Locus))
    (ch : OGMR.OutChState nM nC nCV Locus) (suf : List (OGMR.OutChState nM nC nCV Locus))
    (b dTau : Rat) (forceCloseIfEmpty : Bool),
    OGMR.splitActiveOutCh targetChId vr.run.outChannels = some (pre, ch, suf) →
      ch.effB = OGMR.Bandwidth.finite b →
        0 < b →
          0 < ch.q →
            ch.q < b * OGMR.clampNonneg dTau →
              ch.streamKey = none →
                have dt := OGMR.clampNonneg dTau;
                have dtActual := ch.q / b;
                have dq := OGMR.sliceQty ch.q dtActual (OGMR.Bandwidth.finite b);
                have dtClose := OGMR.clampNonneg (dt - dtActual);
                have W_flow :=
                  OGMR.fclamp
                    (OGMR.cleanWeightSum
                      (OGMR.coreExitEdges cg ch.nodeId OGMR.ExitKind.flow))
                    0 1;
                have stepInfo :=
                  { channel := OGMR.mkCh vr.run.contextId vr.run.runId ch.channelId,
                    direction := OGMR.ChannelDirection.out, measureId := ch.measureId,
                    conceptId := some ch.conceptId, params := ch.params, dTau := dtActual,
                    budget := OGMR.Bandwidth.finite ((1 - W_flow) * ch.q),
                    locus := ch.locus, sourceTag := vr.run.sourceTag };
                have stepRep := (adp.stepChannel vr.world.fst stepInfo).snd;
                have finalLoc := stepRep.newLocus.getD ch.locus;
                have closeInfo :=
                  { channel := OGMR.mkCh vr.run.contextId vr.run.runId ch.channelId,
                    direction := OGMR.ChannelDirection.out, measureId := ch.measureId,
                    conceptId := some ch.conceptId,
                    reason :=
                      if stepRep.shouldClose = true then OGMR.CloseReason.byWorld
                      else OGMR.CloseReason.depleted,
                    params := ch.params, locus := finalLoc,
                    sourceTag := vr.run.sourceTag };
                have res :=
                  OGMR.vrSettleOutChAt (OGMR.traceAdapter adp) vr targetChId dTau
                    forceCloseIfEmpty;
                0 < dtActual ∧
                  dtActual < dt ∧
                    dq = ch.q ∧
                      ch.q - dq = 0 ∧
                        dtClose = dt - dtActual ∧
                          0 < dtClose ∧
                            (∃ sufTr,
                                res.world.snd = vr.world.snd ++ sufTr ∧
                                  OGMR.CallbackEvent.stepCh stepInfo ∈ sufTr ∧
                                    OGMR.CallbackEvent.closeCh closeInfo ∈ sufTr) ∧
                              res.run.outChannels =
                                  pre ++
                                    { channelId := ch.channelId, nodeId := ch.nodeId,
                                        measureId := ch.measureId,
                                        conceptId := ch.conceptId, params := ch.params,
                                        effB := ch.effB, q := 0, refScale := ch.refScale,
                                        openLocus := ch.openLocus, locus := finalLoc,
                                        streamKey := ch.streamKey,
                                        flowStreamKey := ch.flowStreamKey,
                                        fedThisTick := ch.fedThisTick,
                                        steppedThisTick := true, closed := true,
                                        availDt := ch.availDt,
                                        activeSpan := ch.activeSpan,
                                        zeroHops := ch.zeroHops } ::
                                      suf ∧
                                ∃ restToks matchToks flowToks,
                                  res.run.pendingTokens =
                                      restToks ++ matchToks ++ flowToks ++
                                        vr.run.pendingTokens ∧
                                    (∀ (t : OGMR.Token nM nCV Locus),
                                        t ∈ flowToks →
                                          t.remDt = dt ∧
                                            t.spanDt = dtActual ∧
                                              t.streamKey = ch.flowStreamKey ∧
                                                ∃ e,
                                                  e ∈
                                                      OGMR.coreExitEdges cg ch.nodeId
                                                        OGMR.ExitKind.flow ∧
                                                    t.targetNode = e.toNode) ∧
                                      (∀ (t : OGMR.Token nM nCV Locus),
                                          t ∈ matchToks →
                                            t.remDt = dtClose ∧
                                              (∃ k,
                                                  t.streamKey =
                                                    OGMR.StreamKey.matchSlot ch.channelId
                                                      ch.flowStreamKey k) ∧
                                                ∃ e,
                                                  e ∈
                                                      OGMR.coreExitEdges cg ch.nodeId
                                                        OGMR.ExitKind.match_ ∧
                                                    t.targetNode = e.toNode) ∧
                                        ∀ (t : OGMR.Token nM nCV Locus),
                                          t ∈ restToks →
                                            t.remDt = dtClose ∧
                                              t.streamKey = ch.flowStreamKey ∧
                                                ∃ e,
                                                  e ∈
                                                      OGMR.coreExitEdges cg ch.nodeId
                                                        OGMR.ExitKind.rest ∧
                                                    t.targetNode = e.toNode
```

```lean
theorem OGMR.engine_out_stream_carry_early_depletion :
  ∀ {nM nC nCV : Nat} {L : Type} (ch : OGMR.OutChState nM nC nCV L) (sk : OGMR.StreamKey)
    (b dt : Rat),
    ch.streamKey = some sk →
      ch.arrivals = [] →
        0 < b →
          0 < ch.q →
            ch.q < b * dt →
              have pieces := OGMR.outSupport ch dt (OGMR.Bandwidth.finite b);
              have active := OGMR.activeDuration pieces dt;
              have service :=
                OGMR.serviceDuration pieces (OGMR.Bandwidth.finite b) ch.q active;
              pieces = [{ remDt := dt, spanDt := ch.q / b, amount := 1 }] ∧
                active = ch.q / b ∧
                  service = ch.q / b ∧
                    OGMR.sliceQty ch.q service (OGMR.Bandwidth.finite b) = ch.q ∧
                      OGMR.lastEndRem pieces dt = dt - ch.q / b
```

```lean
theorem OGMR.engine_dt_zero_preserves_channels :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat),
    dt ≤ 0 →
      (∀ (outChs : List (OGMR.OutChState nM nC nCV Locus)) (truncatedUpstream : Bool),
          List.filterMap
              (fun c =>
                if
                    (!c.closed) = true ∧
                      c.q = 0 ∧
                        (!true ||
                            decide (dt > 0) && !c.fedThisTick && !truncatedUpstream) =
                          true then
                  some c.channelId
                else none)
              outChs =
            []) ∧
        (∀ (ctxId runId sourceTag : Nat) (truncated1 : Bool) (w : W)
            (acc : List (OGMR.UnhandledChState nM Locus))
            (u : OGMR.UnhandledChState nM Locus),
            OGMR.closeUnhandledStep adp ctxId runId sourceTag true (decide (dt > 0))
                truncated1 (w, acc) u =
              (w, acc ++ [u])) ∧
          ((∀ (c : OGMR.InChState nM nCV Locus),
              c ∈ vr.run.inChannels →
                c.closed = false → ∃ b, c.effB = OGMR.Bandwidth.finite b) →
            have vrT := { world := (vr.world, []), run := vr.run, inv := ⋯ };
            (OGMR.vrStepInChannels (OGMR.traceAdapter adp) vrT dt).world =
                (vr.world, []) ∧
              (OGMR.vrStepInChannels (OGMR.traceAdapter adp) vrT dt).run.ledger =
                  vr.run.ledger ∧
                (OGMR.vrStepInChannels (OGMR.traceAdapter adp) vrT dt).run.inChannels =
                  List.map
                    (fun c =>
                      if (!c.closed) = true then
                        { channelId := c.channelId, targetNode := c.targetNode,
                          measureId := c.measureId, effB := c.effB, locus := c.locus,
                          closed := c.closed }
                      else c)
                    vr.run.inChannels)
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
      have st := OGMR.vrEmitMaxActDiag adp cfg [] after.snd flushed;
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

### 正常终止、保活、慢流保护与微尘截断

只要活跃 Run 自然转入终止态（`status = .finished`），**所有**边界信道（`IN`、`OUT(concept)` 与 `OUT(NONE)`）均已关闭，全部物理缓冲与节点累积器严格归零（`held = 0`），且每种测度 $m$ 的开放系统账本均零残差闭合：

$$\text{inflow}(m) + \text{convIn}(m) = \text{absorbed}(m) + \text{unhandled}(m) + \text{convOut}(m)$$

*主定理：`OGMR.engine_stepRunCore_finished_exact_conservation`*

**已验证性质（Lean 4 定理）**

- **Stage 3 保活（激活上限截断安全）与死态刷出** (`OGMR.engine_stage3_keepAlive_and_flush`)：只要任意保活条件成立（包括因 `ACTIVATION_LIMIT_HIT` 燃料耗尽而残留的 `pendingTokens` 或就绪 LIF 节点），`vrCheckTerminationAndFlush` 为严格空操作；仅当全部保活条件均为假时，将所有残留非漏出死态累积器刷入 `OUT(NONE)` 并干净终止（`AllBoundaryClosed`、`physicalHeld = 0`、`∀ v, nodeAcc v = 0`）。
- **活跃上游下的次微尘 LIF 慢流保护** (`OGMR.engine_lif_trickle_protection_exact`)：对有正累积量且未达阈值的漏出型 LIF，若有效衰减时长为正且 `upstreamLiveFor` 成立，`decayVisit` 仅扣除模型给出的 `rawDelta`，即使余量低于相对微尘阈值也保留慢流。若上游已枯竭、相对微尘阈值为正且余量低于该阈值，则扣除全部 `curA`。两种情况均更新节点衰减时钟。
- **已用尽衰减时间时的微尘刷出** (`OGMR.engine_final_decay_dust`)：正时长精确子步结束时，若漏出系数为正、上游已枯竭、节点累积量为正且低于阈值及正的相对微尘界，即使该节点已用尽整拍衰减时间，最终衰减遍历仍将其清零。
- **压缩环微尘截断与无环 DAG 微小切片保护** (`OGMR.engine_quantumEpsilon_cycle_vs_dag`)：当零延迟跳数 `t.zeroHops < nCV` 时，无论 `t.amount` 多小均绝不触发 `quantumEpsilon` 截断（完整保护无环 DAG 上的微小切片）；仅当 `t.zeroHops ≥ nCV` 且 `t.amount < qEps * t.refScale` 时方将该微尘令牌干净刷入 `OUT(NONE)` 并出队。
- **发放节点自身的新鲜累积量** (`OGMR.engine_clean_firing_progress`)：若发放节点自身的新鲜累积量为正，每次正量发放都会严格减少该节点的新鲜累积量，即使它小于本次发放量。
- **跨阈桥接保留零进展拒绝记录** (`OGMR.engine_bridge_rejection_history`)：新鲜累积量耗尽后，跨单位权重、无限带宽桥发射的正脉冲完整继承节点的拒绝记录。节点排空时清空记录。
- **拒绝记录的并集** (`OGMR.engine_mergeRejections_mem_iff`)：合并两份正的被拒量后，记录恰好包含任一分支的所有访问项，即使两份记录互不相交。
- **被拒输入保持新鲜累积量为零** (`OGMR.engine_accumulate_rejected_clean_zero`)：若 LIF 节点的新鲜累积量为零，累积被拒令牌后该量仍为零。
- **LIF 发放时的全局新鲜量** (`OGMR.engine_fire_totalCleanCharge`)：逐度量汇总所有节点的新鲜累积量与待处理队列中有新鲜额度且拒绝记录为空的令牌量，发放不会增加该总量。混合发放使所属度量的总量严格减少。只要新鲜累积量不足以覆盖本次发放，所有新发出的令牌均无新鲜额度。
- **路由时的全局新鲜量** (`OGMR.engine_route_totalCleanCharge`)：即使触发微尘截断、沿多条边分流或转入有限带宽管道，路由也不会增加任何度量的全局新鲜量。
- **LIF 积分时的全局新鲜量** (`OGMR.engine_accumulate_totalCleanCharge`)：LIF 积分不会增加任何度量的全局新鲜量。没有新鲜额度的令牌即使拒绝记录为空，也不会改变任何节点的新鲜累积量。

<details>
<summary>形式化 Lean 4 证明（主定理 <code>OGMR.engine_stepRunCore_finished_exact_conservation</code> + 11 条附属性质定理）</summary>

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

### 立即取消、休眠持仓、唤醒与开启即拒绝

显式取消任意活跃 Run 会立即转入 `CANCELLED` 并关闭全部边界信道（`AllBoundaryClosed`），对每个此前开放的 `IN`、`OUT(concept)` 与 `OUT(NONE)` 信道按其实时 `locus` 与已钳制参数**精确派发一次** `closeChannel(CANCELLED)`，产生**零次** `openChannel`、`stepChannel`、`mergeLoci` 或 `onDiagnostic` 回调，并完整冻结 `ledger`、`nodeAcc`、`intBufs`、`pendingTokens`、输出缓冲与 `physicalHeld`。

*主定理：`OGMR.engine_cancelRun_exact_trace`*

**已验证性质（Lean 4 定理）**

- **`OUT` 开启即拒绝与零带宽 `IN` 即时关闭** (`OGMR.engine_immediateClose_and_zeroBwIn_sound`)：`OUT(concept)` 在 `openChannel` 中主动关闭时标记关闭、不增加吸收量且严格跳过 Stage 2 `stepChannel`；每个返回 $B_{\text{eff}} = 0$（含负值钳制）的自动 `IN` 入口立即关闭，若全部自动 `IN` 均为零带宽则首拍即零活动干净终止为 `FINISHED`。
- **`OUT` 开启即关闭的精确开关轨迹与 `REST` 路由** (`OGMR.engine_out_openShouldClose_exact_trace_and_rest`)：新建 `OUT(concept)` 信道在 `openChannel` 返回 `shouldClose = true` 时，可观测轨迹严格按 `[可选开前 mergeLoci（sPre）] → openCh → [可选诊断（零步进、零开关）] → closeCh(BY_WORLD) → [精确终端 OUT(NONE) 轨迹]` 顺序派发，`REST` 路由零回调（`sRest = []`）且零次概念 `stepChannel` 回调，未分配余量非正时终端轨迹为空。正的离散脉冲余量立即触发 `openCh`、`stepCh`（`dTau = avail0`）和 `closeCh(.depleted)`。正的连续余量按节点、流来源和度量开启或复用同一持久终端信道，仅在已有正待刷出量时合并位置。拍末步进沿用该信道 ID，活动时长取 `min(t.effSpan, avail0)`，多次补充取最大值。概念信道关闭且 `q = 0, streamKey = none`，吸收量不变，未分配 `REST` 余量精确计入 `ledger.unhandled`。
- **零带宽休眠 `OUT` 排除出 Stage 2 波推进** (`OGMR.engine_dormant_zero_bw_out_and_wake`)：任何有效带宽为 $B_{\text{eff}} = 0$ 的休眠 `OUT` 信道被严格排除在 Stage 2 `stage2Candidates` 之外（绝不被动步进）；且当无开放 `OUT` 信道处于唤醒态时，`vrWakeOutChannels` 为零回调空操作。
- **Stage 0 零预算 `IN` 唤醒轨迹与供给钳制** (`OGMR.engine_wakeIn_exact_trace_and_clamp`)：Stage 0 `vrWakeInChannels` 仅以严格 `dTau = 0, budget = .finite 0` 步进开放的被唤醒 `IN` 信道，当且仅当返回非零数额时发出 `SUPPLIED_CLAMPED`，当且仅当请求关闭时发出 `closeChannel(BY_WORLD)`，清除 `woken` 标志且不改变任何账本与内部缓冲。

<details>
<summary>形式化 Lean 4 证明（主定理 <code>OGMR.engine_cancelRun_exact_trace</code> + 4 条附属性质定理）</summary>

```lean
theorem OGMR.engine_cancelRun_exact_trace :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus),
    vr.run.status = OGMR.RunStatus.active →
      have res := OGMR.cancelRunCore cg (OGMR.traceAdapter adp) vr;
      have expectedCloses :=
        OGMR.cancelInCloseEvents vr.run.contextId vr.run.runId vr.run.sourceTag
              vr.run.inChannels ++
            OGMR.cancelOutCloseEvents vr.run.contextId vr.run.runId vr.run.sourceTag
              vr.run.outChannels ++
          OGMR.cancelUnhCloseEvents vr.run.contextId vr.run.runId vr.run.sourceTag
            vr.run.unhandledChs;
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
theorem OGMR.engine_immediateClose_and_zeroBwIn_sound :
  ∀ {nM nC nCV : Nat} (clex : OGMR.CompiledLexicon nM nC) (cg : OGMR.CoreGraph nM nC nCV)
    {W Locus : Type} [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (cfg : OGMR.RunConfig),
    (∀ (vr : OGMR.VerifiedRun cg W Locus) (t : OGMR.Token nM nCV Locus)
        (ts : List (OGMR.Token nM nCV Locus)) (htok : vr.run.pendingTokens = t :: ts)
        (conceptId : Fin nC) (params : List Rat) (topoB : OGMR.Bandwidth Rat)
        (tickDt : Rat),
        t.blockedAt t.targetNode = false →
          OGMR.refillOutCh adp vr.world t tickDt vr.run.outChannels = none →
            (have cid := vr.run.nextChannelId;
              have pLoc :=
                OGMR.resolvePoolLocus adp vr.world t.locus none
                  (OGMR.tokenWeightedLoci t);
              have openInfo :=
                { channel := OGMR.mkCh vr.run.contextId vr.run.runId cid,
                  direction := OGMR.ChannelDirection.out, measureId := t.measureId,
                  conceptId := some conceptId, params := params,
                  topologyBandwidth := topoB, locus := pLoc.snd,
                  sourceTag := vr.run.sourceTag };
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

```lean
theorem OGMR.engine_out_openShouldClose_exact_trace_and_rest :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus)
    (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus))
    (ht : vr.run.pendingTokens = t :: ts) (conceptId : Fin nC) (params : List Rat)
    (topoB : OGMR.Bandwidth Rat) (tickDt : Rat),
    t.blockedAt t.targetNode = false →
      OGMR.refillOutCh (OGMR.traceAdapter adp) vr.world t tickDt vr.run.outChannels =
          none →
        (have pLoc :=
            OGMR.resolvePoolLocus (OGMR.traceAdapter adp) vr.world t.locus none
              (OGMR.tokenWeightedLoci t);
          have openInfo :=
            { channel := OGMR.mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId,
              direction := OGMR.ChannelDirection.out, measureId := t.measureId,
              conceptId := some conceptId, params := params, topologyBandwidth := topoB,
              locus := pLoc.snd, sourceTag := vr.run.sourceTag };
          (adp.openChannel pLoc.fst.fst openInfo).snd.shouldClose = true) →
          have res :=
            OGMR.vrFeedHeadToOutCh (OGMR.traceAdapter adp) vr ⋯ conceptId params topoB
              tickDt;
          have pLoc :=
            OGMR.resolvePoolLocus (OGMR.traceAdapter adp) vr.world t.locus none
              (OGMR.tokenWeightedLoci t);
          have cid := vr.run.nextChannelId;
          have openInfo :=
            { channel := OGMR.mkCh vr.run.contextId vr.run.runId cid,
              direction := OGMR.ChannelDirection.out, measureId := t.measureId,
              conceptId := some conceptId, params := params, topologyBandwidth := topoB,
              locus := pLoc.snd, sourceTag := vr.run.sourceTag };
          have rep := (adp.openChannel pLoc.fst.fst openInfo).snd;
          have loc1 := rep.newLocus.getD pLoc.snd;
          have closeInfo :=
            { channel := OGMR.mkCh vr.run.contextId vr.run.runId cid,
              direction := OGMR.ChannelDirection.out, measureId := t.measureId,
              conceptId := some conceptId, reason := OGMR.CloseReason.byWorld,
              params := params, locus := loc1, sourceTag := vr.run.sourceTag };
          have rem :=
            (OGMR.allocateEdges (OGMR.coreExitEdges cg t.targetNode OGMR.ExitKind.rest)
                t.amount).snd;
          have avail0 := OGMR.clampNonneg (OGMR.fmin t.remDt tickDt);
          have restSpan :=
            if t.isContinuous = true then OGMR.fmin t.effSpan avail0 else 0;
          have fsk :=
            if t.isContinuous = true then t.streamKey else OGMR.StreamKey.outFlow cid;
          (∃ sPre sDiag sRest sUnh,
              res.world.snd =
                  vr.world.snd ++ sPre ++ [OGMR.CallbackEvent.openCh openInfo] ++ sDiag ++
                        [OGMR.CallbackEvent.closeCh closeInfo] ++
                      sRest ++
                    sUnh ∧
                (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                    ev ∈ sPre → ev.isMergeLoci = true) ∧
                  (∀ (ev : OGMR.CallbackEvent nM nC Locus),
                      ev ∈ sDiag → ev.isDiagnostic = true) ∧
                    sRest = [] ∧
                      OGMR.RejectedRestTrace vr.run.unhandledChs (cid + 1)
                        vr.run.contextId vr.run.runId vr.run.sourceTag t.measureId loc1
                        rem avail0 restSpan t.isContinuous
                        (OGMR.UnhandledKey.restSpill (↑t.targetNode) fsk) sUnh
                        res.run.nextChannelId res.run.unhandledChs) ∧
            (∀ (m : Fin nM), (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed) ∧
              (res.run.ledger t.measureId).unhandled =
                  (vr.run.ledger t.measureId).unhandled + rem ∧
                ∃ closedCh,
                  closedCh ∈ res.run.outChannels ∧
                    closedCh.channelId = cid ∧
                      closedCh.closed = true ∧ closedCh.q = 0 ∧ closedCh.streamKey = none
```

```lean
theorem OGMR.engine_dormant_zero_bw_out_and_wake :
  ∀ {nM nC nCV : Nat} (cg : OGMR.CoreGraph nM nC nCV) {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus),
    (∀ (r : OGMR.RunState nM nC nCV Locus) (se : List Nat) (cid : Nat),
        (∀ (c : OGMR.OutChState nM nC nCV Locus),
            c ∈ r.outChannels → c.channelId = cid → c.effB = OGMR.Bandwidth.finite 0) →
          ∀ (rk prio : Nat),
            ¬((rk, prio), OGMR.Stage2Choice.outCh cid) ∈ OGMR.stage2Candidates cg r se) ∧
      ∀ (vr : OGMR.VerifiedRun cg W Locus) (dt : Rat),
        (∀ (c : OGMR.OutChState nM nC nCV Locus),
            c ∈ vr.run.outChannels → c.closed = true ∨ c.woken = false) →
          OGMR.vrWakeOutChannels adp vr dt = vr
```

```lean
theorem OGMR.engine_wakeIn_exact_trace_and_clamp :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus)
    (vr : OGMR.VerifiedRun cg (W × List (OGMR.CallbackEvent nM nC Locus)) Locus),
    have res := OGMR.vrWakeInChannels (OGMR.traceAdapter adp) vr;
    res.run.ledger = vr.run.ledger ∧
      res.run.nodeAcc = vr.run.nodeAcc ∧
        res.run.intBufs = vr.run.intBufs ∧
          res.run.outChannels = vr.run.outChannels ∧
            res.run.pendingTokens = vr.run.pendingTokens ∧
              res.run.unhandledChs = vr.run.unhandledChs ∧
                ∃ suf,
                  res.world.snd = vr.world.snd ++ suf ∧
                    ∀ (ev : OGMR.CallbackEvent nM nC Locus),
                      ev ∈ suf →
                        match ev with
                        | OGMR.CallbackEvent.stepCh info =>
                          info.direction = OGMR.ChannelDirection.inp ∧
                            info.conceptId = none ∧
                              info.dTau = 0 ∧ info.budget = OGMR.Bandwidth.finite 0
                        | OGMR.CallbackEvent.diag d =>
                          d.code = OGMR.DiagnosticCode.suppliedClamped ∧ d.clamped = 0
                        | OGMR.CallbackEvent.closeCh info =>
                          info.direction = OGMR.ChannelDirection.inp ∧
                            info.conceptId = none ∧ info.reason = OGMR.CloseReason.byWorld
                        | x => False
```

</details>

### 不可拒绝终端耗散汇、状态守卫与对抗钳制

连续未处理耗散按流来源共享持久终端 `OUT(NONE)` 信道。这包括开启 OUT 时立即拒绝后未分配的连续 REST 余量。补充时复用仍开放的信道 ID，活动时长按可用时间窗截取。若被拒绝的是离散脉冲，则正的 REST 余量立即依次触发 `openCh`、按可用时间窗步进的 `stepCh` 和 `closeCh(.depleted)`。在 Stage 2 末，`vrFlushPersistentUnhandled` 对每个不同的开放且待刷出量为正的持久耗散信道**每拍至多触发一次 `stepChannel`**（`(flushedUnhandledChannels vr.run).Nodup`），跨拍保持非负不变式，并在忽略适配器返回值的前提下将待刷出量精确清零（`u.pendingAmt = 0`）。

*主定理：`OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick`*

**已验证性质（Lean 4 定理）**

- **不可拒绝 `emitUnhandled` 返回值无关性** (`OGMR.engine_unhandled_unrefusable_firewall`)：无论任意两个适配器在 `emitUnhandled` 期间返回何种带宽、数额、位置变更、命中报告或关闭请求，核心的信道槽位计数与 `unhandledChs` 状态（ID、键、测度、关闭态、待刷出额）均严格恒等不变。
- **离散终端耗散三事件精确轨迹** (`OGMR.engine_emitUnhandled_discrete_exact_trace`)：当 `persistKey = none` 且 `amt > 0` 时，`emitUnhandled` 严格按序发出 `[openCh(OUT(NONE), B=∞), stepCh(OUT(NONE), budget=.finite amt), closeCh(OUT(NONE), DEPLETED)]` 三条回调，单调递增 `nextChannelId` 且不污染持久耗散列表。
- **持久耗散汇单拍合并防火墙与精确轨迹** (`OGMR.engine_flushPersistentUnhandled_firewall_and_trace`)：无论任意两个适配器返回何种 `StepReply`，`vrFlushPersistentUnhandled` 产出完全恒等的 `RunState`；且在 `traceAdapter` 下精确为每条开放活跃持久耗散汇发出 1 次 `stepChannel`，发出零次 `openChannel`、`closeChannel`、`mergeLoci` 或 `onDiagnostic`。
- **漏出与丢弃路径的精确 `unhandled` 账本记账** (`OGMR.engine_unhandled_entry_ledger_exact`)：`vrLeakNode`（正 LIF 衰减漏出 $d > 0$）与 `vrDropHeadUnhandled`（未处理/微尘截断丢弃）均精确将 `(ledger m).unhandled` 递增对应耗散额。
- **运行时状态校验与终态拒绝** (`OGMR.engine_status_checks_exact`)：运行时入口在变更状态或触发回调前执行精确判别：负 $\Delta\tau$、空句柄、0 槽位或同一上下文中其他 Run 的句柄返回 `INVALID_ARGUMENT`；来自其他上下文的非零槽位句柄返回 `INVALID_STATE`，即使 Run 编号和槽位编号均相同；控制函数优先检查 `REENTRANT_CALL` 和 `INVALID_ARGUMENT`，非重入且参数合法时对终态（`FINISHED` / `CANCELLED`）Run 无副作用返回 `INVALID_STATE`；上下文和 Run 匹配且槽位非零时，活跃 Run 上的 `Wake` 成功当且仅当 `isOpenWakeTarget` 成立。
- **转换损耗的有效时长** (`OGMR.engine_conversion_terminal_trace`)：每一跳分别报告本跳的转换损耗。对连续输入，持久耗散汇记录有效时长与可用窗口的较小值。刷出回调使用该时长与同一汇已有待处理时长的最大值。
- **路由余量与微尘截断的有效时长** (`OGMR.engine_router_terminal_trace`)：路由器将分配余量或触发微尘截断时的全部令牌量送往同一流键对应的耗散汇。连续输入仅以裁剪后的有效时长参与计算刷出时报告的最大待处理时长。
- **受阻 OUT 输入与终端通道复用** (`OGMR.engine_blocked_feed_trace`)：受阻输入移除队首令牌，不触发概念回调。正量连续回流打开或复用 REST 耗散汇并按有效时长裁剪。正量离散脉冲立即触发终端打开、步进和关闭，步进时长为钳制后的可用窗口。
- **受阻 OUT 调度优先于微尘截断** (`OGMR.engine_blocked_pending_trace`)：令牌提升并合并后，调度受阻 OUT 队首令牌与直接送入的终端轨迹一致。受阻处理优先于微尘截断，移除队首令牌且不打开或步进概念通道。
- **已关闭与终端耗散信道的唤醒排除律** (`OGMR.isOpenWakeTarget_false_of_closed_or_unhandled`)：在 `ChannelIdInv` 下，任意已关闭 `IN` 信道、任意已关闭 `OUT(concept)` 信道及任意终端 `OUT(NONE)` 信道（无论开闭）均满足 `isOpenWakeTarget r cid = false`，确保被 `Channel.Wake` 严格拒绝。
- **命中增益按比例归一化与两两比值不变性** (`OGMR.engine_normalizeMatches_ratio_exact`)：`normalizeMatches` 保持列表长度不变，在非负增益和 $\le 1$ 时原样保留全部非负增益，且在总和 $> 1$ 触发按比例缩放时对任意非负对严格保持两两比值（$g_i' \cdot g_j = g_j' \cdot g_i$）。
- **Stage 1 多信道 `IN` 供给带宽上限钳制** (`OGMR.engine_stepInChannel_supply_cap_clamped`)：在任意（含对抗性）适配器下，对**任意**测度 $m$ 的全部开放 `IN` 信道均具非负有限带宽的多信道 Run 执行 `vrStepInChannels`，其 `(ledger m).inflow` 增量严格钳制于 $[0,\; \sum_{c \in \text{open}_m} b_c \cdot \max(0, \Delta\tau)]$ 内。
- **`OUT` 开启时 `BANDWIDTH_CLAMPED` 精确触发条件** (`OGMR.engine_diag_bandwidthClamped_on_outOpen`)：`OUT(concept)` 开启时发出 `BANDWIDTH_CLAMPED`（`clamped = 0`）当且仅当 `openChannel` 返回负有限带宽（`b < 0`）。
- **`IN` 步进时 `SUPPLIED_CLAMPED` 精确触发条件** (`OGMR.engine_diag_suppliedClamped_on_inStep`)：Stage 1 步进开放 `IN` 信道时发出 `SUPPLIED_CLAMPED` 当且仅当无穷带宽下返回负值，或有限正预算 $b \cdot \Delta\tau > 0$ 下返回值 $< 0$ 或 $> b \cdot \Delta\tau$。
- **`IN` 唤醒时 `SUPPLIED_CLAMPED` 精确触发条件** (`OGMR.engine_diag_suppliedClamped_on_inWake`)：Stage 0 以零预算唤醒开放 `IN` 信道时，发出 `SUPPLIED_CLAMPED`（`clamped = 0`）当且仅当 `stepChannel` 返回非零数额（`rep.amount ≠ 0`）。
- **`ACTIVATION_LIMIT_HIT` 精确触发条件** (`OGMR.engine_diag_activationLimitHit_iff`)：`vrEmitMaxActDiag` 发出 `ACTIVATION_LIMIT_HIT`（`channel = none`、`reported = clamped = maxActivationsPerStep`）当且仅当单步激活燃料归零且仍有未完成就绪工作。
- **`CONSUMED_CLAMPED` 与 `MATCH_GAIN_CLAMPED` 精确触发条件** (`OGMR.engine_diag_outStep_consumed_and_matchGain_exact`)：在任意活跃 `OUT(concept)` 步进（`vrCallOutStep`）中，`CONSUMED_CLAMPED` 精确于消耗越出 $[0, \text{budget}]$ 时触发，`MATCH_GAIN_CLAMPED` 精确于存在负增益或非负增益之和超过 $1$ 时触发。

<details>
<summary>形式化 Lean 4 证明（主定理 <code>OGMR.MetaTheorems.persistent_unhandled_at_most_one_step_per_tick</code> + 17 条附属性质定理）</summary>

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
    (adp2 : OGMR.Adapter nM nC W2 Locus) (w2 : W2) (nextId : Nat)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat)
    (locus : Locus) (persistKey : Option OGMR.UnhandledKey)
    (srcTag ctxId : optParam Nat 0) (runId : optParam Nat 1),
    have r1 :=
      OGMR.emitUnhandled adp1 w1 nextId chs m dTau amt locus persistKey srcTag ctxId
        runId;
    have r2 :=
      OGMR.emitUnhandled adp2 w2 nextId chs m dTau amt locus persistKey srcTag ctxId
        runId;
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
    (tr : List (OGMR.CallbackEvent nM nC Locus)) (nextId : Nat)
    (chs : List (OGMR.UnhandledChState nM Locus)) (m : Fin nM) (dTau amt : Rat),
    0 < amt →
      ∀ (locus : Locus) (srcTag ctxId runId : Nat),
        have ch := OGMR.mkCh ctxId runId nextId;
        have eu :=
          OGMR.emitUnhandled (OGMR.traceAdapter adp) (w, tr) nextId chs m dTau amt locus
            none srcTag ctxId runId;
        eu.fst.snd =
            tr ++
              [OGMR.CallbackEvent.openCh
                  { channel := ch, direction := OGMR.ChannelDirection.out, measureId := m,
                    conceptId := none, params := [],
                    topologyBandwidth := OGMR.Bandwidth.infinite, locus := locus,
                    sourceTag := srcTag },
                OGMR.CallbackEvent.stepCh
                  { channel := ch, direction := OGMR.ChannelDirection.out, measureId := m,
                    conceptId := none, dTau := dTau, budget := OGMR.Bandwidth.finite amt,
                    locus := locus, sourceTag := srcTag },
                OGMR.CallbackEvent.closeCh
                  { channel := ch, direction := OGMR.ChannelDirection.out, measureId := m,
                    conceptId := none, reason := OGMR.CloseReason.depleted,
                    locus := locus, sourceTag := srcTag }] ∧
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
                OGMR.flushUnhandledStepEvents vrT.run.contextId vrT.run.runId
                  vrT.run.sourceTag vrT.run.unhandledChs ∧
            ∀ (ev : OGMR.CallbackEvent nM nC Locus),
              ev ∈
                  OGMR.flushUnhandledStepEvents vrT.run.contextId vrT.run.runId
                    vrT.run.sourceTag vrT.run.unhandledChs →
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
                OGMR.cancelRunChecked cg adp vr =
                    Except.error OGMR.ApiStatus.invalidState ∧
                  ∀ (ch : OGMR.ChannelHandle),
                    ch.slotId ≠ 0 →
                      ch.runId = vr.run.runId →
                        OGMR.wakeChannelChecked vr (some ch) =
                          Except.error OGMR.ApiStatus.invalidState) ∧
            OGMR.wakeChannelChecked vr none =
                Except.error OGMR.ApiStatus.invalidArgument ∧
              (∀ (ch : OGMR.ChannelHandle),
                  ch.slotId = 0 ∨
                      ch.contextId = vr.run.contextId ∧ ch.runId ≠ vr.run.runId →
                    OGMR.wakeChannelChecked vr (some ch) =
                      Except.error OGMR.ApiStatus.invalidArgument) ∧
                (vr.run.status = OGMR.RunStatus.active →
                  ∀ (ch : OGMR.ChannelHandle),
                    ch.slotId ≠ 0 →
                      ch.contextId = vr.run.contextId →
                        ch.runId = vr.run.runId →
                          OGMR.wakeChannelChecked vr (some ch) =
                            if OGMR.isOpenWakeTarget vr.run ch.slotId = true then
                              Except.ok (OGMR.wakeChannelCore vr ch)
                            else Except.error OGMR.ApiStatus.invalidState)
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
theorem OGMR.isOpenWakeTarget_false_of_closed_or_unhandled :
  ∀ {nM nC nCV : Nat} {Locus : Type} (r : OGMR.RunState nM nC nCV Locus),
    OGMR.ChannelIdInv r →
      (∀ (c : OGMR.InChState nM nCV Locus),
          c ∈ r.inChannels →
            c.closed = true → OGMR.isOpenWakeTarget r c.channelId = false) ∧
        (∀ (c : OGMR.OutChState nM nC nCV Locus),
            c ∈ r.outChannels →
              c.closed = true → OGMR.isOpenWakeTarget r c.channelId = false) ∧
          ∀ (u : OGMR.UnhandledChState nM Locus),
            u ∈ r.unhandledChs → OGMR.isOpenWakeTarget r u.channelId = false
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
theorem OGMR.engine_stepInChannel_supply_cap_clamped :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (vr : OGMR.VerifiedRun cg W Locus) (m : Fin nM)
    (dTau : Rat),
    (∀ (c : OGMR.InChState nM nCV Locus),
        c ∈ vr.run.inChannels →
          c.closed = false →
            c.measureId = m → ∃ b, c.effB = OGMR.Bandwidth.finite b ∧ 0 ≤ b) →
      have res := OGMR.vrStepInChannels adp vr dTau;
      have delta := (res.run.ledger m).inflow - (vr.run.ledger m).inflow;
      0 ≤ delta ∧ delta ≤ OGMR.openFiniteInCapSum vr.run.inChannels m dTau
```

```lean
theorem OGMR.engine_diag_bandwidthClamped_on_outOpen :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    [inst : DecidableEq Locus] (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus)
    (t : OGMR.Token nM nCV Locus) (ts : List (OGMR.Token nM nCV Locus)),
    vr.world = (w, []) →
      ∀ (conceptId : Fin nC) (params : List Rat) (topoB : OGMR.Bandwidth Rat)
        (tickDt : Rat),
        OGMR.refillOutCh (OGMR.diagRecorderAdapter adp) vr.world t tickDt
              vr.run.outChannels =
            none →
          (have pLoc :=
              OGMR.resolvePoolLocus adp w t.locus none (OGMR.tokenWeightedLoci t);
            have openInfo :=
              { channel := OGMR.mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId,
                direction := OGMR.ChannelDirection.out, measureId := t.measureId,
                conceptId := some conceptId, params := params, topologyBandwidth := topoB,
                locus := pLoc.snd, sourceTag := vr.run.sourceTag };
            (adp.openChannel pLoc.fst openInfo).snd.shouldClose = false) →
            have pLoc :=
              OGMR.resolvePoolLocus adp w t.locus none (OGMR.tokenWeightedLoci t);
            have chHandle := OGMR.mkCh vr.run.contextId vr.run.runId vr.run.nextChannelId;
            have openInfo :=
              { channel := chHandle, direction := OGMR.ChannelDirection.out,
                measureId := t.measureId, conceptId := some conceptId, params := params,
                topologyBandwidth := topoB, locus := pLoc.snd,
                sourceTag := vr.run.sourceTag };
            have rep := (adp.openChannel pLoc.fst openInfo).snd;
            have diags :=
              (OGMR.vrFeedHeadToOutChWorldRun (OGMR.diagRecorderAdapter adp) vr t ts
                    conceptId params topoB tickDt).fst.snd;
            diags =
              match rep.effectiveB with
              | OGMR.Bandwidth.finite b =>
                if b < 0 then
                  [{ code := OGMR.DiagnosticCode.bandwidthClamped,
                      channel := some chHandle, reported := b }]
                else []
              | OGMR.Bandwidth.infinite => []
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
          have chHandle := OGMR.mkCh vr.run.contextId vr.run.runId ch.channelId;
          have dt := OGMR.clampNonneg dTau;
          (OGMR.vrStepInChannels (OGMR.diagRecorderAdapter adp) vr dTau).world.snd =
            match ch.effB with
            | OGMR.Bandwidth.infinite =>
              have rep :=
                (adp.stepChannel w
                    { channel := chHandle, direction := OGMR.ChannelDirection.inp,
                      measureId := ch.measureId, conceptId := none, dTau := dt,
                      budget := OGMR.Bandwidth.infinite, locus := ch.locus,
                      sourceTag := vr.run.sourceTag }).snd;
              if rep.amount < 0 then
                [{ code := OGMR.DiagnosticCode.suppliedClamped, channel := some chHandle,
                    reported := rep.amount }]
              else []
            | OGMR.Bandwidth.finite b =>
              have cap := b * dt;
              if cap > 0 then
                have rep :=
                  (adp.stepChannel w
                      { channel := chHandle, direction := OGMR.ChannelDirection.inp,
                        measureId := ch.measureId, conceptId := none, dTau := dt,
                        budget := OGMR.Bandwidth.finite cap, locus := ch.locus,
                        sourceTag := vr.run.sourceTag }).snd;
                if rep.amount < 0 ∨ rep.amount > cap then
                  [{ code := OGMR.DiagnosticCode.suppliedClamped,
                      channel := some chHandle, reported := rep.amount,
                      clamped := OGMR.fclamp rep.amount 0 cap }]
                else []
              else []
```

```lean
theorem OGMR.engine_diag_suppliedClamped_on_inWake :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus)
    (ch : OGMR.InChState nM nCV Locus),
    vr.world = (w, []) →
      vr.run.inChannels = [ch] →
        ch.closed = false →
          ch.woken = true →
            have chHandle := OGMR.mkCh vr.run.contextId vr.run.runId ch.channelId;
            have rep :=
              (adp.stepChannel w
                  { channel := chHandle, direction := OGMR.ChannelDirection.inp,
                    measureId := ch.measureId, conceptId := none, dTau := 0,
                    budget := OGMR.Bandwidth.finite 0, locus := ch.locus,
                    sourceTag := vr.run.sourceTag }).snd;
            (OGMR.vrWakeInChannels (OGMR.diagRecorderAdapter adp) vr).world.snd =
              if rep.amount ≠ 0 then
                [{ code := OGMR.DiagnosticCode.suppliedClamped, channel := some chHandle,
                    reported := rep.amount }]
              else []
```

```lean
theorem OGMR.engine_diag_activationLimitHit_iff :
  ∀ {nM nC nCV : Nat} {cg : OGMR.CoreGraph nM nC nCV} {W Locus : Type}
    (adp : OGMR.Adapter nM nC W Locus) (cfg : OGMR.RunConfig) (se : List Nat) (ff : Nat)
    (vr : OGMR.VerifiedRun cg (W × List OGMR.Diagnostic) Locus),
    have res := OGMR.vrEmitMaxActDiag (OGMR.diagRecorderAdapter adp) cfg se ff vr;
    have lim := ↑cfg.maxActivationsPerStep;
    have hit := ff = 0 ∧ OGMR.hasUnfinishedWork cg vr.run se = true;
    (res.snd = true ↔ hit) ∧
      (res.fst.world.snd =
            vr.world.snd ++
              [{ code := OGMR.DiagnosticCode.activationLimitHit, reported := lim,
                  clamped := lim }] ↔
          hit) ∧
        (res.snd = false → res.fst.world.snd = vr.world.snd)
```

```lean
theorem OGMR.engine_diag_outStep_consumed_and_matchGain_exact :
  ∀ {nM nC : Nat} {W Locus : Type} (adp : OGMR.Adapter nM nC W Locus) (w : W)
    (isWakeAtZero : Bool) (ctxId runId cid : Nat) (m0 : Fin nM) (cId : Fin nC)
    (params : List Rat) (dtActual dq budget : Rat) (loc : Locus) (srcTag : Nat),
    isWakeAtZero = true ∨ dq > 0 →
      have chHandle := OGMR.mkCh ctxId runId cid;
      have stepInfo :=
        { channel := chHandle, direction := OGMR.ChannelDirection.out, measureId := m0,
          conceptId := some cId, params := params, dTau := dtActual,
          budget := OGMR.Bandwidth.finite budget, locus := loc, sourceTag := srcTag };
      have rep := (adp.stepChannel w stepInfo).snd;
      have matchHasNeg := rep.matchList.any fun r => decide (r.gain < 0);
      have matchPosSum :=
        OGMR.sumList (List.map (fun r => OGMR.clampNonneg r.gain) rep.matchList);
      have dCons :=
        if (decide (rep.amount < 0) || decide (rep.amount > budget)) = true then
          [{ code := OGMR.DiagnosticCode.consumedClamped, channel := some chHandle,
              reported := rep.amount, clamped := OGMR.fclamp rep.amount 0 budget }]
        else [];
      have dMatch :=
        if (matchHasNeg || decide (matchPosSum > 1)) = true then
          [{ code := OGMR.DiagnosticCode.matchGainClamped, channel := some chHandle,
              reported := matchPosSum, clamped := OGMR.fclamp matchPosSum 0 1 }]
        else [];
      (OGMR.vrCallOutStep (OGMR.diagRecorderAdapter adp) (w, []) isWakeAtZero ctxId runId
              cid m0 cId params dtActual dq budget loc srcTag).fst.snd =
        dCons ++ dMatch
```

</details>

---

## 5. 说明性世界建模参考场景（非规范示例）

以下七组端到端世界场景演示 OGMR 在典型游戏与仿真模式中的组合用法，所有场景本身也在 Lean 4 内核中机器验证通过。

> **非规范说明性示例**：本节七组场景仅作为世界建模教学参考，不承担任何规范条文的唯一验证职责。第 5.1 节中的具体场景数值结果均由下方对应的 `Examples.lean` 示例定理直接证明，而最右列引用第 1–4 节中与之相关的通用 Tier 0–1 定理（由 `SpecGen` 校验其模块归属、层级上限与公理纯净度）。

### 5.1 七大参考场景与相关通用定理速查表

| 参考场景 | 核心图与信道机制 | 示例运行结果（`Examples.lean` 已证） | 所演示的相关通用定理 |
|---|---|---|---|
| **转换菱形与限流传感** | 全源最优 `fire → mana → ice`、持久 `StreamKey`、限流 $B < I$ | $B = +\infty$ 与 $B = 10^6$ 完全一致；$1\times 1, 2\times 0.5, 4\times 0.25$ 及 $\Delta\tau = 0$ 切步恒等。 | `compileApsp_canonical_optimal_and_invariant`, `theorem1_capacity_continuity_and_lipschitz`, `engine_dt_zero_preserves_channels` |
| **弹道载体、穿透与引爆** | 有限带宽飞行信道（`FLOW` 光环、`MATCH` 穿透、`REST` 引爆/自环） | 裸弹道、多目标穿透、最大射程与部分阈值引爆全量 100 精确守恒。 | `theorem1_conservation`, `engine_out_early_depletion_exact_time`, `engine_streamKey_reuse_and_matchSlot_isolation` |
| **休眠托管与无载荷唤醒** | 共享 LIF 池（$\Theta = 100$）→ 休眠 $B_{\text{eff}} = 0$ 托管 + 1-bit `Wake` | 等待期零轮询；成交（`100`）、取消退款 `(60, 40)`、筹款不足死态刷出（`60`）全验证。 | `engine_dormant_zero_bw_out_and_wake`, `engine_stage3_keepAlive_and_flush`, `engine_wakeIn_exact_trace_and_clamp` |
| **蓄能激光与步内跨阈** | `.lif`（$\Theta = 30, \gamma = 0.1$）→ `IntBuf(B = 10)` → `OUT`（`FIXED` vs `EXACT_SUBSTEP`） | 自动推导 `topologyBandwidth = 10`；`IN` 关闭后继续排空；跨空管零开关抖动（`opens = 1`）。 | `lowerGraph_topoBandwidth_and_clamped_params`, `bisectLifCrossing_bounds_and_zero_leak_exact`, `engine_stage3_keepAlive_and_flush` |
| **压缩反馈回声环** | 分流路由器 `N_A`（$w = 1/2$ 至 `N_Pulse`，$w = 1/2, B = 20$ 至 LIF `N_B`（$\Theta = 10, \gamma = 0$）并回馈至 `N_A`） | 确定性回声序列 `[50, 5, ..., 5]`（`absorbed = 95`），Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）。 | `validateGraph_zeroLatencyCycles_contractive`, `engine_stepOneIntBuf_exact_law`, `engine_stepRunCore_finished_exact_conservation` |
| **可逆护盾、破碎与回滚** | 持续维持费（`10/s`）+ `REST` 破碎反噬 vs `Cancel` 回滚 | 自然耗尽 `DEPLETED`（`0` 反噬）、`Wake` 击碎（`30` 反噬）、`Cancel` 回滚（`status = cancelled`、`shieldActive = false`、`upkeep = 20`、`0` 反噬、`reason = cancelled`）。 | `engine_cancelRun_exact_trace`, `engine_out_openShouldClose_exact_trace_and_rest` |
| **双源符合门与防刷漏出** | 双源（`spirit` + `lifespan`）→ 共享漏积分门（$\Theta = 90, \gamma = 0.5$） | 离散递推界阻止单源连发（`0`，呼应连续稳态 $I/\gamma < \Theta$ 直觉）；错峰 $\Delta t = 0.5$ 触发（`90`），$\Delta t = 5$ 漏出归零。 | `continuous_lif_properties`, `bridge_pade03_local_error_and_damping`, `engine_lif_trickle_protection_exact` |

### 场景 1：多测度转换菱形与限流连续传感

**拓扑与机制**：三测度魔法词典（`mana`、`fire`、`ice`）经由全源最优转换路径 `fire → mana → ice` 驱动世界传感节点，其中 `sensor` 的 `MATCH` 出口连接 `shock`、`REST` 出口连接 `heat`，而 `heat` 的 `REST` 出口连接 `nova`。

**示例运行结果**：
- $B = +\infty$ 离散执行与大有限带宽 $B = 10^6$ 的世界结果**完全一致**（`shock = 56`、`heat = 14`、`nova = 3`、`unhandled = (21/2 mana, 3 fire, 1 ice)`，`held = 0`，见下方代表定理）；
- 伴随定理 `Ex1.ex1_continuous_2a1_verified`：连续流（$B_{\text{in}} = 10$）跨拍保持单一持久信道，无反复开关抖动；
- 伴随定理 `Ex1.ex1_throttled_sensor_p1_substep_invariant` 与 `Ex1.ex1_dt_zero_preserves_continuous_channels`：限流连续流（$B_{\text{sensor}} = 4 < I = 10$）在 $1\times 1.0$、$2\times 0.5$、$4\times 0.25$ 及穿插 $\Delta\tau = 0$ 调度下产出完全恒等的世界状态与 `held = 6`。

<details>
<summary>说明性 Lean 4 示例定理（定理 <code>OGMR.Examples.Ex1.ex1_inf_equals_bigB_and_exact</code>）</summary>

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

**示例运行结果**：
- **多目标穿透**（见下方代表定理，单节点自环见伴随定理 `Ex2.ex2c_selfloop_piercing_verified`）：维持 `heal = 8`、`propel = 12`，对目标 1 与目标 2 分别造成 `36` 与 `44` 伤害（$8 + 12 + 36 + 44 = 100$）；
- **裸弹道火球**（伴随定理 `Ex2.ex2a_bare_fireball_verified`）：推进消耗 `9`、持久 `OUT(NONE)` 尾迹火花 `4`、撞墙释放 `87`（$9 + 4 + 87 = 100$，正常 `FINISHED`）；
- **最大射程与部分阈值引爆**（伴随定理 `Ex2.ex2b_maxrange_verified`、`Ex2.ex2b_partial_threshold_verified`）：飞行期间严格密封余量缓冲，关闭时完整释放剩余能量。

<details>
<summary>说明性 Lean 4 示例定理（定理 <code>OGMR.Examples.Ex2.ex2b_piercing_verified</code>）</summary>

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

**拓扑与机制**：两个独立出资方 `IN` 入口汇聚至共享阈值托管池（$\Theta = 100$），随后进入有效带宽 $B_{\text{eff}} = 0$ 的休眠托管动作节点。等待期间执行**零次** `stepChannel` 轮询，仅通过无载荷 `Wake` 信号唤醒。

**示例运行结果**：
- 两路出资经单次 `mergeLoci` 合并位置权重（`mergeCalls = 1`、休眠期 `escrowStepCalls = 0`）；
- **成交结算**：唤醒并匹配后将全部 `100` 支付给收款方 C（`FINISHED`）；
- **取消退还**：唤醒并关闭后按 `(60, 40)` 原路退还出资方 A 与 B；
- **筹款不足失败**：入口关闭后未达阈值的死态余额 `60` 自动刷回出资方 A。

<details>
<summary>说明性 Lean 4 示例定理（定理 <code>OGMR.Examples.Ex3.ex3_all_three_scenarios_verified</code>）</summary>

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

**示例运行结果**：
- 核心为入口 `IN` 与 `N_Laser` 均推导出 `topologyBandwidth = 10`，而适配器自主裁定 $B_{\text{in}} = 15$（见下方代表定理）；
- 第 4 拍关闭 `IN` 后，Run 仍保持 `ACTIVE` 直至内部管道排空全部 `30` 单位能量（`laserOpens = 1`，跨拍空管续注零抖动）；
- 伴随定理 `Ex4.ex4_n2_substep_fires_early_and_conserves`：`EXACT_SUBSTEP` 模式下，步内跨阈时刻 $\tau_0 \in (0, 1)$ 将精确余时 `remDt = 1 - τ₀` 向下游传播（$0 < \text{emitted} < 10$），与 `FIXED` 模式（`emitted = 10`）形成精确对比并保持严格账本守恒。

<details>
<summary>说明性 Lean 4 示例定理（定理 <code>OGMR.Examples.Ex4.ex4_charge_laser_keepalive_verified</code>）</summary>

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

**拓扑与机制**：自动入口路由器 `N_In` 向压缩反馈分流节点 `N_A` 注入初始 `100` 魔力脉冲；`N_A` 将一半测度送往脉冲动作节点 `N_Pulse`，另一半经有限带宽内部管道（$B = 20$）送入零漏率 LIF 累积器 `N_B`（$\Theta = 10, \gamma = 0$）并回馈至 `N_A`，激发逐级衰减的回声序列。

**示例运行结果**：
- 确定性输出脉冲序列 `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]`（`absorbed = 95`）；
- 末次发放后剩余的次阈值存量（`5` 单位）在无活跃上游后由 Stage 3 自动刷出死态余量（`unhandled = 5`、`held = 0`）并干净终止（`FINISHED`）。

<details>
<summary>说明性 Lean 4 示例定理（定理 <code>OGMR.Examples.Ex5.ex5_echo_feedback_verified</code>）</summary>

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

**示例运行结果**：
- **自然耗尽**：支付全部 `50` 维持费，以 `DEPLETED` 关闭并撤销护盾状态，触发 `0` 反噬伤害；
- **经 `Wake` 外部击碎**：在 $t = 2$ 唤醒关闭（无论 $\Delta\tau = 0$ 还是 $\Delta\tau = 1$）均支付 `20` 维持费，以 `BY_WORLD` 关闭撤销护盾，并将密封余量 `30` 导向 `bossRecoilDmg = 30`；
- **显式 `Cancel`**：立即以 `CANCELLED` 关闭撤销护盾，且不触发任何反噬（零 `stepChannel`、零级联）。

<details>
<summary>说明性 Lean 4 示例定理（定理 <code>OGMR.Examples.Ex6.ex6_reversible_modulation_verified</code>）</summary>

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

**示例运行结果**：
- **双源符合时间窗**（见下方代表定理）：两路在时间窗内错峰到达（$\Delta t = 0.5\text{ s}$）可跨阈触发召唤（`energy = 90`，合并溯源 `["spirit", "lifespan"]`），而间隔过宽（$\Delta t = 5\text{ s}$）则衰减至阈值以下（`summonCount = 0`）；
- **单源防刷**（伴随定理 `Ex7.ex7_coincidence_join_verified`、`Ex7.ex7_single_source_cheat_impossible`）：可执行离散递推上界（对任意 `k : Nat` 恒满足 `pulseIterate ≤ 59 < 90`，与连续稳态直觉 $I / \gamma < \Theta$ 一致）确保仅反复灌注 `spirit` 永不跨阈误触发（`summonCount = 0`）。

<details>
<summary>说明性 Lean 4 示例定理（定理 <code>OGMR.Examples.Ex7.ex7_coincidence_summon_verified</code>）</summary>

```lean
theorem OGMR.Examples.Ex7.ex7_coincidence_summon_verified :
  OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonCount = 1 ∧
    OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonEnergy = 90 ∧
      OGMR.Examples.Ex7.runStaggerWithinWindow.world.summonTags = ["spirit", "lifespan"] ∧
        OGMR.Examples.Ex7.runStaggerOutsideWindow.world.summonCount = 0
```

</details>

---

*本文档由 `formal/SpecGen.lean`（`ogmr_spec_gen`，形式化套件 `v0.9.0`）直接反射已编译的 Lean 4 四层内核环境自动生成（基础公理集合：`propext`, `Classical.choice`, `Quot.sound`）。*
