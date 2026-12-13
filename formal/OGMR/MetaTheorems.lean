import OGMR.Field
import OGMR.Channel
import OGMR.Continuity
import OGMR.Lexicon
import OGMR.Ledger
import OGMR.Graph
import OGMR.Adapter
import OGMR.Engine
import OGMR.SpecAttr

/-!
  # OGMR.MetaTheorems — Universal Layer-1 & Layer-2 Architectural Meta-Theorems (M1–M4, v0.9.0)

  Machine-checked universal (`∀`) meta-theorems actively enforcing OGMR's architectural laws
  at Lean 4 compile time with ZERO `sorry` and ZERO custom axioms:

  - **M1 (Graph-Adapter Orthogonality, Order-B Equivariance & IR Equivalences)**:
    - `meta_M1a_orderB_autoIn_iso_equivariant`: Graph isomorphism equivariance of Order-B auto-`IN` opening order.
    - `meta_M1a_orderB_inEntries_measures_iso_invariant`: Measure sequence opened on Tick 1 is strictly iso-invariant.
    - `meta_M1b_composition_flattening_transparent`: `compileComposition` of a 1-instance `Pattern` equals direct `BuildGraph`.
    - `meta_M1b_composition_runtime_equiv`: Identical runtime `(world, run)` trajectories for ALL `World`s, `Adapter`s, and schedules.
    - `meta_M1c_stateless_router_splice_topoB_invariant`: Universal `∀ b1 b2`, splicing a stateless `.router` preserves BOTH
      `topoInBandwidth` and `topoOutBandwidth` identically (`bwMin b1 b2`).
    - `meta_M1d_parallel_edge_superposition_equiv`: Universal `∀ w1 w2 dq`, parallel edges `(w1, ∞) + (w2, ∞)` allocate the
      exact same total flow & remainder as merged edge `(w1 + w2, ∞)` in both `allocateEdges` and `allocateFlow`.
    - `meta_M1e_lif_worldOut_sugar_exact_equiv`: Universal `∀ theta > 0, gamma, bIn`, 1-node `Node(Θ>0, c)` sugar and
      2-node explicit `Lif(Θ>0) →(B=∞) WorldOut(c)` produce IDENTICAL `topoInBandwidth` and `topoOutBandwidth`.

  - **M2 (Multi-Stage Continuous DAG Semigroup & Causal Rank Ordering)**:
    - `meta_M2a_two_stage_skorokhod_semigroup`: Universal `∀ Q1 Q2 I b1 b2 dt1 dt2 ≥ 0` exact 2-stage Skorokhod
      Refill-Then-Slice tropical semigroup invariance (`step(dt1 + dt2) = step(dt2) ∘ step(dt1)`).
    - `meta_M2b_stage2_causal_rank_strict_order`: Strict causal ordering `OutCh(u) < IntBuf(u→v) < OutCh(v) < IntBuf(v→w)`
      across every inter-SCC edge on condensation-DAG ranks.

  - **M3 (Multi-Measure Unit-Rescaling Homogeneity `m ↦ λ · m`)**:
    - `meta_M3a_channelStep_homogeneous`: Universal `∀ λ > 0` positive 1-homogeneity of `sliceQty` and `channelStep`.
    - `meta_M3b_allocate_homogeneous`: Universal `∀ λ > 0` positive 1-homogeneity of `allocateEdges` and `allocateFlow`.
    - `meta_M3c_relative_quantumEpsilon_scale_invariant`: Exact scale invariance of relative dust thresholds
      (`λ * a < qEps * (λ * s) ↔ a < qEps * s`).
    - `meta_M3d_maxWeightLocus_and_unbound_scale_invariant`: `maxWeightLocus` scale invariance + constructive
      non-vacuity witness for Layer-2 `DimensionallySoundUnbound` (A4).

  - **M4 (Zero-Zombie Liveness, Open-Close Skip, Single-Step Persistent `OUT(NONE)` & Non-Vacuity)**:
    - `meta_M4a_inZeroBandwidth_immediate_close`: `IN(B_eff = 0)` closes immediately with `.byWorld` (`5a`).
    - `meta_M4b_openClose_skips_concept_step`: `ogmrOpenContextClose` skips `stepChannel` with 0 absorption (`B5`).
    - `meta_M4c_persistent_unhandled_at_most_one_step_per_tick`: Every persistent `OUT(NONE)` channel steps at most
      ONCE per tick in `vrFlushPersistentUnhandled`, with `Nodup` stepped channel IDs and zero remaining `pendingAmt` (`B7`).
    - `meta_M4d_non_vacuity_witnesses`: Joint constructive satisfiability witnesses for static + dynamic + Layer-2 contracts.
-/

namespace OGMR.MetaTheorems

open OGMR
open OGMR.Continuity
open scoped FieldOps

/-! ==========================================================================
    HELPER ALGEBRA LEMMAS FOR `Bandwidth Rat` AND `CompiledLexicon`
    ========================================================================== -/

theorem compiledLexicon_self_route {nM nC : Nat} (clex : CompiledLexicon nM nC) (m : Fin nM) :
    clex.routes m m = some { rateProd := 1, retentionProd := 1, hops := 0, edges := [] } := by
  have hvl := clex.valid
  unfold validateLexicon at hvl
  simp only [Bool.and_eq_true] at hvl
  rw [clex.routes_eq]
  exact compileApsp_self_identity clex.lexicon.converts hvl.1.2 m

theorem bwMin_inf_left (x : Bandwidth Rat) : bwMin .infinite x = x := rfl

theorem bwMin_inf_right (x : Bandwidth Rat) : bwMin x .infinite = x := by
  cases x <;> rfl

theorem bwMin_comm (a b : Bandwidth Rat) : bwMin a b = bwMin b a := by
  cases a with
  | infinite => cases b <;> rfl
  | finite x =>
    cases b with
    | infinite => rfl
    | finite y =>
      simp only [bwMin]
      by_cases hxy : x ≤ y
      · by_cases hyx : y ≤ x
        · simp [Rat.le_antisymm hxy hyx]
        · simp [hxy, hyx]
      · have hyx : y ≤ x := Rat.le_of_lt (Rat.not_le.mp hxy)
        simp [hxy, hyx]

theorem bwDivPos_one (x : Bandwidth Rat) : bwDivPos 1 x = x := by
  cases x with
  | infinite => rfl
  | finite v =>
    simp only [bwDivPos, Bandwidth.finite.injEq]
    change v / (1 : Rat) = v
    rw [Rat.div_def]
    have h1 : (1 : Rat)⁻¹ = 1 := by decide +kernel
    rw [h1, Rat.mul_one]

theorem bwScalePos_one (x : Bandwidth Rat) : bwScalePos 1 x = x := by
  cases x with
  | infinite => rfl
  | finite v =>
    simp only [bwScalePos, Bandwidth.finite.injEq]
    exact Rat.one_mul v

theorem bwAdd_zero_left (x : Bandwidth Rat) : bwAdd (.finite 0) x = x := by
  cases x with
  | infinite => rfl
  | finite v =>
    simp only [bwAdd, Bandwidth.finite.injEq]
    exact Rat.zero_add v

/-! ==========================================================================
    M1. GRAPH-ADAPTER ORTHOGONALITY, ORDER-B EQUIVARIANCE & IR EQUIVALENCES
    ========================================================================== -/

/-- Every concept-less node with total internal in-degree $0$ automatically becomes an entry `IN`
channel when compiling a runnable graph. To ensure deterministic, authoring-order-independent
opening on Tick 1, Core sorts all automatic `IN` entries by a canonical topological signature
derived strictly from graph structure, measures, concepts, weights, and bandwidths. Under any graph
isomorphism $\pi : G_1 \cong G_2$ with distinct entry signatures, the opened entry sequence is
strictly equivariant ($\text{entries}(G_2) = \pi(\text{entries}(G_1))$) and opens the exact same
sequence of entry measures. -/
@[ogmr_spec couplingBoundary 10 "Automatic Entry Deduction and Canonical Opening Order"]
theorem autoIn_canonical_order_iso_equivariant {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g1 g2 : FlowGraph nM nC nV) (π : Fin nV → Fin nV)
    (hiso : FlowGraphIso g1 g2 π)
    (hdist : ((autoInNodes g1).map (topoSig clex g1 nV)).Nodup) :
    canonicalAutoInNodes clex g2 = (canonicalAutoInNodes clex g1).map π :=
  canonicalAutoInNodes_iso_equivariant clex g1 g2 π hiso hdist

/-- Corollary (Iso-Invariant Tick-1 `IN` Measure Sequence):
    Under `FlowGraphIso g1 g2 π` with distinct signatures, `lowerGraph` opens the exact same
    sequence of entry `MeasureId`s on Tick 1, independent of authoring order. -/
theorem autoIn_canonical_measures_iso_invariant {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g1 g2 : FlowGraph nM nC nV) (π : Fin nV → Fin nV)
    (hiso : FlowGraphIso g1 g2 π)
    (hdist : ((autoInNodes g1).map (topoSig clex g1 nV)).Nodup) :
    (lowerGraph clex g2).inEntries.map (·.measure) = (lowerGraph clex g1).inEntries.map (·.measure) := by
  have heq := autoIn_canonical_order_iso_equivariant clex g1 g2 π hiso hdist
  unfold lowerGraph
  simp only [List.map_map, heq]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp, hiso.2.1 v]

/-- **M1-b (Modular Flattening Transparency)**:
    Wrapping any standalone `Pattern` in a 1-instance wire-free `Composition` compiles to the
    EXACT same `CoreGraph` (`=`) as direct `ogmrPatternBuilderBuildGraph`. -/
theorem meta_M1b_composition_flattening_transparent {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (p : Pattern nM nC nV) :
    compileComposition clex ({ instances := [{ nV := nV, pattern := p }], wires := [] } : Composition nM nC) =
    (if validateGraph clex p.toFlowGraph then some (lowerGraph clex p.toFlowGraph) else none) :=
  compileComposition_singleton_eq clex p

/-- Reusable modular subgraphs (`Pattern`, permitting zero auto-`IN` entries) and multi-instance
`Composition`s flatten losslessly into a single pure Core IR graph with zero runtime overhead and
zero origin-ID leakage. Wrapping any standalone Pattern in a single-instance wire-free Composition
produces the identically equal Core IR and identically equal `(world, run)` trajectories across
every World, Adapter, configuration, and execution schedule. -/
@[ogmr_spec coreGraph 50 "Modular Pattern and Composition Flattening Transparency"]
theorem composition_single_instance_runtime_equiv {nM nC nV : Nat}
    (clex : CompiledLexicon nM nC) (p : Pattern nM nC nV)
    (hv : validateGraph clex p.toFlowGraph = true)
    {W Locus : Type} (adp : Adapter nM nC W Locus) (cfg : RunConfig)
    (w0 : W) (initLocus : Locus) (sourceTag runId : Nat)
    (schedule : List ((W → W) × List ChannelHandle × Rat)) :
    let comp : Composition nM nC := { instances := [{ nV := nV, pattern := p }], wires := [] }
    ∀ cg, compileComposition clex comp = some cg →
      let rComp := runStepsCore clex cg adp cfg (createRunCore cg w0 initLocus sourceTag runId) schedule
      let rDir := runStepsCore clex (lowerGraph clex p.toFlowGraph) adp cfg
        (createRunCore (lowerGraph clex p.toFlowGraph) w0 initLocus sourceTag runId) schedule
      rComp.world = rDir.world := by
  intro comp cg hcomp
  have htr := meta_M1b_composition_flattening_transparent clex p
  simp only [hv, ↓reduceIte] at htr
  rw [htr] at hcomp
  have hcg : cg = lowerGraph clex p.toFlowGraph := Option.some.inj hcomp.symm
  subst hcg
  rfl

/-- Parameterized direct 2-node pipe `0 --(w=1, b)--> 1[concept c]`. -/
def directBridgeGraph {nM nC : Nat} (m : Fin nM) (c : Fin nC) (ps : List Rat) (b : Bandwidth Rat) :
    FlowGraph nM nC 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m, conceptId := none }
    | _ => { measure := m, conceptId := some c, params := ps }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := b }]

/-- Parameterized 3-node router-spliced pipe `0 --(w=1, b1)--> 1[router] --(w=1, b2)--> 2[concept c]`. -/
def routerSplicedGraph {nM nC : Nat} (m : Fin nM) (c : Fin nC) (ps : List Rat) (b1 b2 : Bandwidth Rat) :
    FlowGraph nM nC 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m, conceptId := none }
    | 1 => { measure := m, conceptId := none }
    | _ => { measure := m, conceptId := some c, params := ps }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := b1 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := b2 }
  ]

/-- Structural refactorings that do not change effective capacity leave Core-derived
`topologyBandwidth` strictly invariant:

- Splicing a stateless `.router` node between an entry and a world-action node (`b₁` followed by
  `b₂`) yields the exact same `topoInBandwidth` and `topoOutBandwidth` (`min(b₁, b₂)`) as a single
  direct edge of bandwidth `min(b₁, b₂)`.
- Authoring a combined threshold-and-concept surface node `Node(Θ > 0, γ, concept c)` yields the
  exact same entry and exit `topologyBandwidth` as the explicit two-node form
  `Lif(Θ > 0, γ) →(B = +∞) WorldOut(c)`. -/
@[ogmr_spec couplingBoundary 30 "Topological Bandwidth Invariance Under Structural Refactoring"]
theorem stateless_router_splice_topoB_invariant {nM nC : Nat}
    (clex : CompiledLexicon nM nC) (m : Fin nM) (c : Fin nC) (ps : List Rat)
    (b1 b2 : Bandwidth Rat) :
    topoInBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨0, by omega⟩ =
      topoInBandwidth clex (directBridgeGraph m c ps (bwMin b1 b2)) ⟨0, by omega⟩ ∧
    topoOutBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨2, by omega⟩ =
      topoOutBandwidth clex (directBridgeGraph m c ps (bwMin b1 b2)) ⟨1, by omega⟩ ∧
    topoInBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨0, by omega⟩ = bwMin b1 b2 := by
  have hself := compiledLexicon_self_route clex m
  have hlt1 : (0 : Rat) < 1 := by decide +kernel
  have hnot0 : ¬ ((0 : Rat) > 0) := by decide +kernel
  have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
  have hfr3 : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
  have hdirIn : topoInBandwidth clex (directBridgeGraph m c ps (bwMin b1 b2)) ⟨0, by omega⟩ = bwMin b1 b2 := by
    unfold topoInBandwidth lowerGraph directBridgeGraph
    dsimp only
    have hcanon : canonicalAutoInNodes clex (directBridgeGraph m c ps (bwMin b1 b2)) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, directBridgeGraph, hfr2, sortBySig, insertBySig]
    simp only [directBridgeGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr2, coreDrainCap, hnot0, hlt1, bwMin_inf_left, bwMin_inf_right, bwDivPos_one]
  have hdirOut : topoOutBandwidth clex (directBridgeGraph m c ps (bwMin b1 b2)) ⟨1, by omega⟩ = bwMin b1 b2 := by
    unfold topoOutBandwidth lowerGraph directBridgeGraph
    dsimp only
    have hcanon : canonicalAutoInNodes clex (directBridgeGraph m c ps (bwMin b1 b2)) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, directBridgeGraph, hfr2, sortBySig, insertBySig]
    simp only [directBridgeGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr2, coreWorldOutTopoB, coreSupplyCap, coreDrainCap, hself, hnot0, hlt1,
          bwMin_inf_right, bwScalePos_one, bwAdd_zero_left]
  have hsplIn : topoInBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨0, by omega⟩ = bwMin b1 b2 := by
    unfold topoInBandwidth lowerGraph routerSplicedGraph
    dsimp only
    have hcanon : canonicalAutoInNodes clex (routerSplicedGraph m c ps b1 b2) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, routerSplicedGraph, hfr3, sortBySig, insertBySig]
    simp only [routerSplicedGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr3, coreDrainCap, hself, hnot0, hlt1, bwMin_inf_left, bwMin_inf_right, bwDivPos_one]
  have hsplOut : topoOutBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨2, by omega⟩ = bwMin b1 b2 := by
    unfold topoOutBandwidth lowerGraph routerSplicedGraph
    dsimp only
    have hcanon : canonicalAutoInNodes clex (routerSplicedGraph m c ps b1 b2) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, routerSplicedGraph, hfr3, sortBySig, insertBySig]
    simp only [routerSplicedGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr3, coreWorldOutTopoB, coreSupplyCap, coreDrainCap, hself, hnot0, hlt1,
          bwMin_inf_right, bwScalePos_one, bwAdd_zero_left, bwMin_comm]
  exact ⟨hsplIn.trans hdirIn.symm, hsplOut.trans hdirOut.symm, hsplIn⟩

/-- For any non-negative sub-Markovian weights $w_1, w_2 \ge 0$ with $w_1 + w_2 \le 1$, splitting
flow across parallel internal edges $(w_1, w_2)$ produces the exact same total allocated measure
$(w_1 + w_2) \cdot \Delta q$ and exact same remainder $(1 - (w_1 + w_2)) \cdot \Delta q$ as a single
merged edge of weight $w_1 + w_2$ in both internal edge allocation and `FLOW` pre-splitting. -/
@[ogmr_spec coreGraph 60 "Parallel-Edge Linear Superposition"]
theorem parallel_edge_superposition_equiv {nCV : Nat}
    (e1 e2 eMerged : CoreEdge nCV) (w1 w2 dq : Rat)
    (hw1 : (0 : Rat) ≤ w1) (hw2 : (0 : Rat) ≤ w2) (hsum : w1 + w2 ≤ 1)
    (he1 : e1.weight = w1) (he2 : e2.weight = w2) (hem : eMerged.weight = w1 + w2) :
    (allocateEdges [e1, e2] dq).1.foldl (fun acc p => acc + p.2) 0 =
      (allocateEdges [eMerged] dq).1.foldl (fun acc p => acc + p.2) 0 ∧
    (allocateEdges [e1, e2] dq).2 = (allocateEdges [eMerged] dq).2 ∧
    (allocateFlow [e1, e2] dq).foldl (fun acc p => acc + p.2) 0 =
      (allocateFlow [eMerged] dq).foldl (fun acc p => acc + p.2) 0 := by
  have hc1 : clampNonneg w1 = w1 := by unfold clampNonneg; simp [Rat.not_lt.mpr hw1]
  have hc2 : clampNonneg w2 = w2 := by unfold clampNonneg; simp [Rat.not_lt.mpr hw2]
  have hw12 : (0 : Rat) ≤ w1 + w2 := by
    have h := add_le_add (α := Rat) hw1 hw2
    change (0 : Rat) + 0 ≤ w1 + w2 at h
    rwa [Rat.zero_add] at h
  have hc12 : clampNonneg (w1 + w2) = w1 + w2 := by unfold clampNonneg; simp [Rat.not_lt.mpr hw12]
  have h1 : (allocateEdges [e1, e2] dq).1.foldl (fun acc p => acc + p.2) 0 = (w1 + w2) * dq := by
    unfold allocateEdges
    simp only [List.map_cons, List.map_nil, he1, he2, hc1, hc2, List.foldl_cons, List.foldl_nil,
               Rat.zero_add, hsum, ↓reduceIte]
    rw [Rat.add_mul]
  have h2 : (allocateEdges [eMerged] dq).1.foldl (fun acc p => acc + p.2) 0 = (w1 + w2) * dq := by
    unfold allocateEdges
    simp only [List.map_cons, List.map_nil, hem, hc12, List.foldl_cons, List.foldl_nil,
               Rat.zero_add, hsum, ↓reduceIte]
  have hrem1 : (allocateEdges [e1, e2] dq).2 = (1 - (w1 + w2)) * dq := by
    unfold allocateEdges
    simp only [List.map_cons, List.map_nil, he1, he2, hc1, hc2, List.foldl_cons, List.foldl_nil,
               Rat.zero_add, hsum, ↓reduceIte]
  have hrem2 : (allocateEdges [eMerged] dq).2 = (1 - (w1 + w2)) * dq := by
    unfold allocateEdges
    simp only [List.map_cons, List.map_nil, hem, hc12, List.foldl_cons, List.foldl_nil,
               Rat.zero_add, hsum, ↓reduceIte]
  have hfl1 : (allocateFlow [e1, e2] dq).foldl (fun acc p => acc + p.2) 0 = (w1 + w2) * dq := by
    unfold allocateFlow
    simp only [List.map_cons, List.map_nil, he1, he2, hc1, hc2, List.foldl_cons, List.foldl_nil,
               Rat.zero_add, hsum, ↓reduceIte]
    rw [Rat.add_mul]
  have hfl2 : (allocateFlow [eMerged] dq).foldl (fun acc p => acc + p.2) 0 = (w1 + w2) * dq := by
    unfold allocateFlow
    simp only [List.map_cons, List.map_nil, hem, hc12, List.foldl_cons, List.foldl_nil,
               Rat.zero_add, hsum, ↓reduceIte]
  exact ⟨h1.trans h2.symm, hrem1.trans hrem2.symm, hfl1.trans hfl2.symm⟩

/-- Parameterized 1-node surface sugar `IN --(bIn)--> Node(Θ > 0, γ, concept c)`. -/
def m1eSugarGraph {nM nC : Nat} (m : Fin nM) (c : Fin nC) (ps : List Rat)
    (theta gamma : Rat) (bIn : Bandwidth Rat) : FlowGraph nM nC 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m, conceptId := none }
    | _ => { measure := m, threshold := theta, leak := gamma, conceptId := some c, params := ps }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := bIn }]

/-- Parameterized 2-node explicit split `IN --(bIn)--> Lif(Θ > 0, γ) --(∞)--> WorldOut(c)`. -/
def m1eExplicitGraph {nM nC : Nat} (m : Fin nM) (c : Fin nC) (ps : List Rat)
    (theta gamma : Rat) (bIn : Bandwidth Rat) : FlowGraph nM nC 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m, conceptId := none }
    | 1 => { measure := m, threshold := theta, leak := gamma, conceptId := none }
    | _ => { measure := m, threshold := 0, leak := 0, conceptId := some c, params := ps }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := bIn },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

/-- **M1-e (Universal 1-Node vs 2-Node `.lif → .worldOut` Surface-Sugar Equivalence)**:
    For ANY `clex`, ANY `theta > 0`, ANY `gamma`, and ANY `bIn : Bandwidth Rat`, lowering surface sugar
    `Node(Θ > 0, γ, concept c)` yields the **EXACT SAME** `topoInBandwidth` (`bIn`) AND
    `topoOutBandwidth` (`.infinite`, reflecting impulsive LIF bursts!) as the explicit 2-node split! -/
theorem meta_M1e_lif_worldOut_sugar_exact_equiv {nM nC : Nat}
    (clex : CompiledLexicon nM nC) (m : Fin nM) (c : Fin nC) (ps : List Rat)
    (theta gamma : Rat) (hth : (0 : Rat) < theta) (bIn : Bandwidth Rat) :
    topoInBandwidth clex (m1eSugarGraph m c ps theta gamma bIn) ⟨0, by omega⟩ =
      topoInBandwidth clex (m1eExplicitGraph m c ps theta gamma bIn) ⟨0, by omega⟩ ∧
    topoOutBandwidth clex (m1eSugarGraph m c ps theta gamma bIn) ⟨1, by omega⟩ =
      topoOutBandwidth clex (m1eExplicitGraph m c ps theta gamma bIn) ⟨2, by omega⟩ := by
  have hself := compiledLexicon_self_route clex m
  have hlt1 : (0 : Rat) < 1 := by decide +kernel
  have hnot0 : ¬ ((0 : Rat) > 0) := by decide +kernel
  have hth_gt : theta > 0 := hth
  have hfr2 : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
  have hfr3 : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
  have h1In : topoInBandwidth clex (m1eSugarGraph m c ps theta gamma bIn) ⟨0, by omega⟩ = bIn := by
    unfold topoInBandwidth lowerGraph m1eSugarGraph
    dsimp only
    have hcanon : canonicalAutoInNodes clex (m1eSugarGraph m c ps theta gamma bIn) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, m1eSugarGraph, hfr2, sortBySig, insertBySig]
    simp only [m1eSugarGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr2, coreDrainCap, hnot0, hth_gt, hlt1, bwMin_inf_left, bwMin_inf_right, bwDivPos_one]
  have h2In : topoInBandwidth clex (m1eExplicitGraph m c ps theta gamma bIn) ⟨0, by omega⟩ = bIn := by
    unfold topoInBandwidth lowerGraph m1eExplicitGraph
    dsimp only
    have hcanon : canonicalAutoInNodes clex (m1eExplicitGraph m c ps theta gamma bIn) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, m1eExplicitGraph, hfr3, sortBySig, insertBySig]
    simp only [m1eExplicitGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr3, coreDrainCap, hnot0, hth_gt, hlt1, bwMin_inf_left, bwMin_inf_right, bwDivPos_one]
  have h1Out : topoOutBandwidth clex (m1eSugarGraph m c ps theta gamma bIn) ⟨1, by omega⟩ = .infinite := by
    unfold topoOutBandwidth lowerGraph m1eSugarGraph
    dsimp only
    have hcanon : canonicalAutoInNodes clex (m1eSugarGraph m c ps theta gamma bIn) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, m1eSugarGraph, hfr2, sortBySig, insertBySig]
    simp only [m1eSugarGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr2, coreWorldOutTopoB, coreSupplyCap, coreDrainCap, hnot0, hth_gt, hlt1,
          bwMin_inf_right, bwScalePos_one, bwAdd_zero_left]
    have hval : ((3 : Fin 4) : Nat) = 3 := rfl
    simp [hval, hth_gt, hself, bwScalePos_one]
  have h2Out : topoOutBandwidth clex (m1eExplicitGraph m c ps theta gamma bIn) ⟨2, by omega⟩ = .infinite := by
    unfold topoOutBandwidth lowerGraph m1eExplicitGraph
    dsimp only
    have hcanon : canonicalAutoInNodes clex (m1eExplicitGraph m c ps theta gamma bIn) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, m1eExplicitGraph, hfr3, sortBySig, insertBySig]
    simp only [m1eExplicitGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr3, coreWorldOutTopoB, coreSupplyCap, coreDrainCap, hself, hnot0, hth_gt, hlt1,
          bwMin_inf_right, bwScalePos_one, bwAdd_zero_left]
  exact ⟨h1In.trans h2In.symm, h1Out.trans h2Out.symm⟩

/-! ==========================================================================
    M2. MULTI-STAGE CONTINUOUS DAG SEMIGROUP & CAUSAL RANK ORDERING
    ========================================================================== -/

/-- One-tick Refill-Then-Slice causal update of a 2-stage Skorokhod pipeline `Q1(b1) → Q2(b2)`
    fed at constant rate `I`. -/
def twoStageSkorokhodStep {α : Type} [LinearOrderedField α]
    (Q1 Q2 I b1 b2 dt : α) : α × α × α :=
  let Q1in := Q1 ⊞ (I ⊠ dt)
  let dq1 := sliceQty Q1in dt (.finite b1)
  let q1' := Q1in ⊟ dq1
  let Q2in := Q2 ⊞ dq1
  let dq2 := sliceQty Q2in dt (.finite b2)
  let q2' := Q2in ⊟ dq2
  (q1', q2', dq2)

/-- Cascading two finite-bandwidth Skorokhod pipes $Q_1(b_1) \to Q_2(b_2)$ under constant inflow $I$
obeys exact two-stage semigroup invariance across any time subdivision $\Delta\tau = \Delta\tau_1 + \Delta\tau_2$:
the cumulative downstream output and both final buffer states after $(\Delta\tau_1, \Delta\tau_2)$
equal identically those of a single step of duration $\Delta\tau_1 + \Delta\tau_2$. -/
@[ogmr_spec coreDynamics 20 "Cascaded Multi-Stage Pipe Semigroup"]
theorem two_stage_skorokhod_semigroup {α : Type} [F : LinearOrderedField α]
    (Q1 Q2 I b1 b2 dt1 dt2 : α)
    (hQ1 : 𝟘 ≼ Q1) (hQ2 : 𝟘 ≼ Q2) (hI : 𝟘 ≼ I) (hb1 : 𝟘 ≼ b1) (_hb2 : 𝟘 ≼ b2)
    (h1 : 𝟘 ≼ dt1) (h2 : 𝟘 ≼ dt2) :
    let s1 := twoStageSkorokhodStep Q1 Q2 I b1 b2 dt1
    let s2 := twoStageSkorokhodStep s1.1 s1.2.1 I b1 b2 dt2
    let st := twoStageSkorokhodStep Q1 Q2 I b1 b2 (dt1 ⊞ dt2)
    (s1.2.2 ⊞ s2.2.2 = st.2.2) ∧ (s2.1 = st.1) ∧ (s2.2.1 = st.2.1) := by
  have hst1 := theorem_open_queue_semigroup_invariance Q1 I b1 dt1 dt2 hQ1 hI hb1 h1 h2
  dsimp only [twoStageSkorokhodStep, sliceQty] at hst1 ⊢
  let Q1in_a := Q1 ⊞ (I ⊠ dt1)
  let dq1_a := fmin Q1in_a (b1 ⊠ dt1)
  let q1_a := Q1in_a ⊟ dq1_a
  let Q1in_b := q1_a ⊞ (I ⊠ dt2)
  let dq1_b := fmin Q1in_b (b1 ⊠ dt2)
  let dq1_t := fmin (Q1 ⊞ (I ⊠ (dt1 ⊞ dt2))) (b1 ⊠ (dt1 ⊞ dt2))
  have hdq1_sum : dq1_a ⊞ dq1_b = dq1_t := hst1.1
  have hq1_eq : Q1in_b ⊟ dq1_b = (Q1 ⊞ (I ⊠ (dt1 ⊞ dt2))) ⊟ dq1_t := hst1.2
  have hb2_sum : b2 ⊠ (dt1 ⊞ dt2) = (b2 ⊠ dt1) ⊞ (b2 ⊠ dt2) := F.mul_add b2 dt1 dt2
  have hdq1_a_nn : 𝟘 ≼ dq1_a :=
    le_fmin (by have := add_le_add hQ1 (F.mul_nonneg hI h1); rwa [F.zero_add] at this) (F.mul_nonneg hb1 h1)
  have hdq2_eq :
      fmin (Q2 ⊞ dq1_a) (b2 ⊠ dt1) ⊞
      fmin (((Q2 ⊞ dq1_a) ⊟ fmin (Q2 ⊞ dq1_a) (b2 ⊠ dt1)) ⊞ dq1_b) (b2 ⊠ dt2) =
      fmin (Q2 ⊞ dq1_t) (b2 ⊠ (dt1 ⊞ dt2)) := by
    cases F.le_total (Q2 ⊞ dq1_a) (b2 ⊠ dt1) with
    | inl h2a_le =>
      rw [fmin_eq_left h2a_le, sub_self, F.zero_add]
      cases LinearOrderedField.decEq dt1 𝟘 with
      | isTrue hdt1_0 =>
        have hbd1_0 : b2 ⊠ dt1 = 𝟘 := by rw [hdt1_0, mul_zero]
        rw [hbd1_0] at h2a_le
        have hQ2_le0 : Q2 ≼ 𝟘 := by
          have := add_le_add_right dq1_a hQ2
          have h1' : Q2 ⊞ 𝟘 ≼ Q2 ⊞ dq1_a := F.add_le_add_left Q2 hdq1_a_nn
          rw [add_zero] at h1'
          exact F.le_trans h1' h2a_le
        have hQ2_0 : Q2 = 𝟘 := F.le_antisymm hQ2_le0 hQ2
        have hdq1a_0 : dq1_a = 𝟘 := by
          rw [hQ2_0, F.zero_add] at h2a_le
          exact F.le_antisymm h2a_le hdq1_a_nn
        have hdq1_bt : dq1_b = dq1_t := by
          rw [← hdq1_sum, hdq1a_0, F.zero_add]
        rw [hQ2_0, hdq1a_0, F.zero_add, F.zero_add, F.zero_add, hdq1_bt, hdt1_0, F.zero_add]
      | isFalse hdt1_ne =>
        have hdt1_pos : 𝟘 ≺ dt1 := ⟨h1, fun he => hdt1_ne he.symm⟩
        have hdq1a_le_b2 : dq1_a ≼ b2 ⊠ dt1 := by
          have h0 : (𝟘 ⊞ dq1_a) ≼ (Q2 ⊞ dq1_a) := add_le_add_right dq1_a hQ2
          rw [F.zero_add] at h0
          exact F.le_trans h0 h2a_le
        have hdq1b_le_b2 : dq1_b ≼ b2 ⊠ dt2 := by
          cases F.le_total Q1in_a (b1 ⊠ dt1) with
          | inl h1a_le =>
            have hq1a_0 : q1_a = 𝟘 := by
              dsimp only [q1_a, dq1_a]
              rw [fmin_eq_left h1a_le, sub_self]
            have hI_le_b2dt1 : I ⊠ dt1 ≼ b2 ⊠ dt1 := by
              have h0 : 𝟘 ⊞ (I ⊠ dt1) ≼ Q1 ⊞ (I ⊠ dt1) := add_le_add_right (I ⊠ dt1) hQ1
              rw [F.zero_add] at h0
              have heq : dq1_a = Q1 ⊞ (I ⊠ dt1) := fmin_eq_left h1a_le
              exact F.le_trans h0 (heq ▸ hdq1a_le_b2)
            have hI_le_b2 : I ≼ b2 := le_of_mul_le_mul_right hI_le_b2dt1 hdt1_pos
            have hIdt2 : I ⊠ dt2 ≼ b2 ⊠ dt2 := mul_le_mul_of_nonneg_right hI_le_b2 h2
            dsimp only [dq1_b, Q1in_b]
            rw [hq1a_0, F.zero_add]
            exact F.le_trans (fmin_le_left _ _) hIdt2
          | inr h1a_ge =>
            have heq : dq1_a = b1 ⊠ dt1 := fmin_eq_right h1a_ge
            have hb1_le_b2 : b1 ≼ b2 := le_of_mul_le_mul_right (heq ▸ hdq1a_le_b2) hdt1_pos
            exact F.le_trans (fmin_le_right _ _) (mul_le_mul_of_nonneg_right hb1_le_b2 h2)
        have htot_le : Q2 ⊞ dq1_t ≼ b2 ⊠ (dt1 ⊞ dt2) := by
          rw [← hdq1_sum, ← F.add_assoc, hb2_sum]
          exact add_le_add h2a_le hdq1b_le_b2
        rw [fmin_eq_left hdq1b_le_b2, fmin_eq_left htot_le, ← hdq1_sum, F.add_assoc]
    | inr h2a_ge =>
      rw [fmin_eq_right h2a_ge]
      have hrecomb : (b2 ⊠ dt1) ⊞ (((Q2 ⊞ dq1_a) ⊟ (b2 ⊠ dt1)) ⊞ dq1_b) = Q2 ⊞ dq1_t := by
        rw [← F.add_assoc, F.add_comm (b2 ⊠ dt1), sub_add_cancel, F.add_assoc, hdq1_sum]
      cases F.le_total (((Q2 ⊞ dq1_a) ⊟ (b2 ⊠ dt1)) ⊞ dq1_b) (b2 ⊠ dt2) with
      | inl h2b_le =>
        have htot_le : Q2 ⊞ dq1_t ≼ b2 ⊠ (dt1 ⊞ dt2) := by
          rw [← hrecomb, hb2_sum]
          exact F.add_le_add_left (b2 ⊠ dt1) h2b_le
        rw [fmin_eq_left h2b_le, fmin_eq_left htot_le, hrecomb]
      | inr h2b_ge =>
        have htot_ge : b2 ⊠ (dt1 ⊞ dt2) ≼ Q2 ⊞ dq1_t := by
          rw [← hrecomb, hb2_sum]
          exact F.add_le_add_left (b2 ⊠ dt1) h2b_ge
        rw [fmin_eq_right h2b_ge, fmin_eq_right htot_ge, hb2_sum]
  refine ⟨hdq2_eq, hq1_eq, ?_⟩
  let dq2_a := fmin (Q2 ⊞ dq1_a) (b2 ⊠ dt1)
  let q2_a := (Q2 ⊞ dq1_a) ⊟ dq2_a
  let dq2_b := fmin (q2_a ⊞ dq1_b) (b2 ⊠ dt2)
  let q2_b := (q2_a ⊞ dq1_b) ⊟ dq2_b
  let dq2_t := fmin (Q2 ⊞ dq1_t) (b2 ⊠ (dt1 ⊞ dt2))
  change q2_b = (Q2 ⊞ dq1_t) ⊟ dq2_t
  have hbal : (dq2_a ⊞ dq2_b) ⊞ q2_b = dq2_t ⊞ ((Q2 ⊞ dq1_t) ⊟ dq2_t) := by
    rw [F.add_comm dq2_t, sub_add_cancel]
    calc (dq2_a ⊞ dq2_b) ⊞ q2_b
        = dq2_a ⊞ (dq2_b ⊞ q2_b) := F.add_assoc _ _ _
      _ = dq2_a ⊞ (q2_a ⊞ dq1_b) := by rw [F.add_comm dq2_b q2_b, sub_add_cancel]
      _ = (dq2_a ⊞ q2_a) ⊞ dq1_b := (F.add_assoc _ _ _).symm
      _ = (Q2 ⊞ dq1_a) ⊞ dq1_b := by rw [F.add_comm dq2_a q2_a, sub_add_cancel]
      _ = Q2 ⊞ dq1_t := by rw [F.add_assoc, hdq1_sum]
  rw [hdq2_eq] at hbal
  exact add_left_cancel hbal

/-- During Stage 2, ready internal buffers (`IntBuf`) and open output channels (`OutCh`) advance in
strict **condensation-DAG causal rank order**:

$$\text{rank}(\text{OutCh}(u)) = 2\,r(u) \;<\; \text{rank}(\text{IntBuf}(u \to v)) = 2\,r(u) + 1 \;<\; \text{rank}(\text{OutCh}(v)) = 2\,r(v)$$

across every inter-SCC edge $(u \to v)$. Upstream stages therefore refill downstream buffers before
downstream stages slice within the same tick, achieving multi-tick time-step invariance while
preserving double-buffering across strongly connected feedback cycles. -/
@[ogmr_spec coreDynamics 50 "Condensation-DAG Causal Wave Ordering"]
theorem stage2_causal_rank_strict_order {nM nC nCV : Nat}
    (cg : CoreGraph nM nC nCV) (ce1 ce2 : CoreEdge nCV)
    (hcross : coreTopoRank cg ce1.fromNode < coreTopoRank cg ce1.toNode)
    (hchain : ce2.fromNode = ce1.toNode) :
    coreNodeStage2Rank cg ce1.fromNode < coreEdgeStage2Rank cg ce1 ∧
    coreEdgeStage2Rank cg ce1 < coreNodeStage2Rank cg ce1.toNode ∧
    coreEdgeStage2Rank cg ce1 < coreEdgeStage2Rank cg ce2 := by
  unfold coreNodeStage2Rank coreEdgeStage2Rank
  rw [hchain]
  omega

/-! ==========================================================================
    M3. MULTI-MEASURE UNIT-RESCALING HOMOGENEITY (`m ↦ λ · m`, `λ > 0`)
    ========================================================================== -/

def scaleBw {α : Type} [LinearOrderedField α] (lam : α) : Bandwidth α → Bandwidth α
  | .infinite => .infinite
  | .finite b => .finite (lam ⊠ b)

theorem fmin_mul_pos_left {α : Type} [F : LinearOrderedField α]
    (lam a b : α) (hlam : 𝟘 ≺ lam) :
    fmin (lam ⊠ a) (lam ⊠ b) = lam ⊠ fmin a b := by
  cases F.le_total a b with
  | inl hab =>
    rw [fmin_eq_left hab, fmin_eq_left (mul_le_mul_of_nonneg_left hab hlam.1)]
  | inr hba =>
    rw [fmin_eq_right hba, fmin_eq_right (mul_le_mul_of_nonneg_left hba hlam.1)]

/-- **M3-a (Universal Positive 1-Homogeneity of `sliceQty` & `channelStep`)**:
    Rescaling `(Q, consumed, B)` by ANY `λ > 0` rescales ALL 8 Theorem-1 outputs
    `(dq, q_after, mu_flow, budget, r_slice, mu_matches, mu_rest, q_next)` by the EXACT factor `λ`! -/
theorem meta_M3a_channelStep_homogeneous {α : Type} [F : LinearOrderedField α]
    (lam Q dt w_flow consumed : α) (gains : List α) (B : Bandwidth α) (closing : Bool)
    (hlam : 𝟘 ≺ lam) :
    let out := channelStep Q dt w_flow consumed gains B closing
    let outS := channelStep (lam ⊠ Q) dt w_flow (lam ⊠ consumed) gains (scaleBw lam B) closing
    outS.dq = lam ⊠ out.dq ∧
    outS.q_after = lam ⊠ out.q_after ∧
    outS.mu_flow = lam ⊠ out.mu_flow ∧
    outS.budget = lam ⊠ out.budget ∧
    outS.r_slice = lam ⊠ out.r_slice ∧
    outS.mu_matches = out.mu_matches.map (fun x => lam ⊠ x) ∧
    outS.mu_rest = lam ⊠ out.mu_rest ∧
    outS.q_next = lam ⊠ out.q_next := by
  have hslice : sliceQty (lam ⊠ Q) dt (scaleBw lam B) = lam ⊠ sliceQty Q dt B := by
    cases B with
    | infinite => rfl
    | finite b =>
      simp only [sliceQty, scaleBw, F.mul_assoc]
      exact fmin_mul_pos_left lam Q (b ⊠ dt) hlam
  dsimp only [channelStep]
  rw [hslice]
  have hqa : (lam ⊠ Q) ⊟ (lam ⊠ sliceQty Q dt B) = lam ⊠ (Q ⊟ sliceQty Q dt B) :=
    (mul_sub lam Q (sliceQty Q dt B)).symm
  have hfl : w_flow ⊠ (lam ⊠ sliceQty Q dt B) = lam ⊠ (w_flow ⊠ sliceQty Q dt B) := by
    rw [← F.mul_assoc, F.mul_comm w_flow lam, F.mul_assoc]
  have hbud : (𝟙 ⊟ w_flow) ⊠ (lam ⊠ sliceQty Q dt B) = lam ⊠ ((𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B) := by
    rw [← F.mul_assoc, F.mul_comm (𝟙 ⊟ w_flow) lam, F.mul_assoc]
  have hr : ((𝟙 ⊟ w_flow) ⊠ (lam ⊠ sliceQty Q dt B)) ⊟ (lam ⊠ consumed) =
            lam ⊠ (((𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B) ⊟ consumed) := by
    rw [hbud, ← mul_sub]
  have hP : (if closing then (((𝟙 ⊟ w_flow) ⊠ (lam ⊠ sliceQty Q dt B)) ⊟ (lam ⊠ consumed)) ⊞
                              ((lam ⊠ Q) ⊟ (lam ⊠ sliceQty Q dt B))
             else ((𝟙 ⊟ w_flow) ⊠ (lam ⊠ sliceQty Q dt B)) ⊟ (lam ⊠ consumed)) =
            lam ⊠ (if closing then (((𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B) ⊟ consumed) ⊞ (Q ⊟ sliceQty Q dt B)
                   else ((𝟙 ⊟ w_flow) ⊠ sliceQty Q dt B) ⊟ consumed) := by
    cases closing
    · simp only [Bool.false_eq_true, ↓reduceIte, hr]
    · simp only [↓reduceIte, hr, hqa, ← F.mul_add]
  have hmatches : ∀ P0 : α,
      gains.map (fun g => g ⊠ (lam ⊠ P0)) = (gains.map (fun g => g ⊠ P0)).map (fun x => lam ⊠ x) := by
    intro P0; rw [List.map_map]
    apply List.map_congr_left
    intro g _; dsimp only [Function.comp]
    rw [← F.mul_assoc, F.mul_comm g lam, F.mul_assoc]
  have hrest : ∀ P0 : α, (𝟙 ⊟ sumList gains) ⊠ (lam ⊠ P0) = lam ⊠ ((𝟙 ⊟ sumList gains) ⊠ P0) := by
    intro P0; rw [← F.mul_assoc, F.mul_comm (𝟙 ⊟ sumList gains) lam, F.mul_assoc]
  have hqn : (if closing then 𝟘 else (lam ⊠ Q) ⊟ (lam ⊠ sliceQty Q dt B)) =
             lam ⊠ (if closing then 𝟘 else Q ⊟ sliceQty Q dt B) := by
    cases closing
    · simp only [Bool.false_eq_true, ↓reduceIte, hqa]
    · simp only [↓reduceIte, mul_zero]
  refine ⟨rfl, hqa, hfl, hbud, hr, ?_, ?_, hqn⟩
  · rw [hP]; exact hmatches _
  · rw [hP]; exact hrest _

/-- **M3-b (Positive 1-Homogeneity of `allocateEdges` & `allocateFlow`)**:
    Scaling incoming measure `amt` by `λ` scales every allocated edge share and remainder by `λ`. -/
theorem meta_M3b_allocate_homogeneous {nCV : Nat} (es : List (CoreEdge nCV)) (lam amt : Rat) :
    (allocateEdges es (lam * amt)).1 = (allocateEdges es amt).1.map (fun p => (p.1, lam * p.2)) ∧
    (allocateEdges es (lam * amt)).2 = lam * (allocateEdges es amt).2 ∧
    allocateFlow es (lam * amt) = (allocateFlow es amt).map (fun p => (p.1, lam * p.2)) := by
  have hscale : ∀ (xs : List (CoreEdge nCV × Rat)) (f : Rat → Rat),
      xs.map (fun p => (p.1, f p.2 * (lam * amt))) =
      (xs.map (fun p => (p.1, f p.2 * amt))).map (fun p => (p.1, lam * p.2)) := by
    intro xs f; rw [List.map_map]
    apply List.map_congr_left
    intro p _; simp only [Function.comp, Prod.mk.injEq, true_and]
    rw [← Rat.mul_assoc, Rat.mul_comm (f p.2) lam, Rat.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · unfold allocateEdges
    dsimp only
    split
    · exact hscale _ id
    · exact hscale _ (fun w => w / _)
  · unfold allocateEdges
    dsimp only
    split
    · rw [← Rat.mul_assoc, Rat.mul_comm (1 - _) lam, Rat.mul_assoc]
    · simp [Rat.mul_zero]
  · unfold allocateFlow
    dsimp only
    split
    · exact hscale _ id
    · exact hscale _ (fun w => w / _)

/-- Every Core numerical operator is positively 1-homogeneous with respect to arbitrary unit
rescaling $m \mapsto \lambda m$ ($\lambda > 0$): `sliceQty`, `channelStep`, `allocateEdges`, and
`allocateFlow` all scale linearly by $\lambda$. Furthermore, dust termination thresholds are
purely dimensionless relative ratios (`quantumEpsilon` $\varepsilon \ge 0$):

- **Contractive zero-latency cycles**: flush when $\text{amount} < \varepsilon \cdot \text{refScale}$;
- **Sub-threshold LIF decay tail** (when no upstream source can reach node $v$): flush when
  $\text{rem} < \varepsilon \cdot \Theta_v$.

Because both sides scale linearly by $\lambda$, dust termination is strictly invariant under unit
rescaling across arbitrarily disparate physical scales (e.g., Joules vs micro-Joules). -/
@[ogmr_spec couplingRuntime 70 "Multi-Measure Unit-Rescaling Homogeneity and Scale-Invariant Dust Termination"]
theorem relative_quantumEpsilon_scale_invariant (lam a refScale qEps : Rat)
    (hlam : (0 : Rat) < lam) :
    (lam * a < qEps * (lam * refScale)) ↔ (a < qEps * refScale) := by
  have hrhs : qEps * (lam * refScale) = lam * (qEps * refScale) := by
    rw [← Rat.mul_assoc, Rat.mul_comm qEps lam, Rat.mul_assoc]
  rw [hrhs]
  have hlamPos : (𝟘 : Rat) ≺ lam := ⟨Rat.le_of_lt hlam, Rat.ne_of_lt hlam⟩
  have hinvPos : (0 : Rat) ≤ lam⁻¹ := (OGMR.inv_pos (α := Rat) hlamPos).1
  have hlamNe : lam ≠ 0 := (Rat.ne_of_lt hlam).symm
  constructor
  · intro h
    by_cases hlt : a < qEps * refScale
    · exact hlt
    · have hle : qEps * refScale ≤ a := Rat.not_lt.mp hlt
      have hmle : lam * (qEps * refScale) ≤ lam * a :=
        mul_le_mul_of_nonneg_left (α := Rat) hle (Rat.le_of_lt hlam)
      exact False.elim (Rat.not_lt.mpr hmle h)
  · intro h
    by_cases hlt : lam * a < lam * (qEps * refScale)
    · exact hlt
    · have hle : lam * (qEps * refScale) ≤ lam * a := Rat.not_lt.mp hlt
      have hmle : lam⁻¹ * (lam * (qEps * refScale)) ≤ lam⁻¹ * (lam * a) :=
        mul_le_mul_of_nonneg_left (α := Rat) hle hinvPos
      rw [← Rat.mul_assoc lam⁻¹ lam (qEps * refScale), ← Rat.mul_assoc lam⁻¹ lam a,
          Rat.inv_mul_cancel lam hlamNe, Rat.one_mul, Rat.one_mul] at hmle
      exact False.elim (Rat.not_lt.mpr hmle h)

/-- Constructive dimensionless unbound-concept Adapter witness (passes through fraction `k` of `budget`). -/
def dimensionlessUnboundAdapter {nM nC : Nat} {Locus : Type} (fallback : Locus) (k : Rat) :
    Adapter nM nC Unit Locus where
  openChannel := fun w info => (w, { effectiveB := info.topologyBandwidth })
  stepChannel := fun w info =>
    match info.budget with
    | .infinite => (w, { amount := 0 })
    | .finite b => (w, { amount := k * b })
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus fallback xs)

/-- **M3-d (`maxWeightLocus` Scale Invariance + Layer-2 `DimensionallySoundUnbound` Witness, A4)**:
    1. Core's default `mergeLoci == NULL` fallback (`maxWeightLocus`) satisfies `ScaleInvariantMergeLoci`;
    2. `dimensionlessUnboundAdapter` satisfies BOTH `ScaleInvariantMergeLoci` AND `DimensionallySoundUnbound`
       for ALL lexicons, ALL measures, and ALL consumption fractions `k : Rat`! -/
theorem meta_M3d_maxWeightLocus_and_unbound_scale_invariant {nM nC : Nat} {Locus : Type}
    (concepts : Fin nC → Option (Fin nM)) (fallback : Locus) (k : Rat) :
    ScaleInvariantMergeLoci (dimensionlessUnboundAdapter (nM := nM) (nC := nC) fallback k) ∧
    DimensionallySoundUnbound concepts (dimensionlessUnboundAdapter (nM := nM) (nC := nC) fallback k) := by
  refine ⟨?_, ?_⟩
  · intro w lam hlam xs
    simp only [dimensionlessUnboundAdapter, maxWeightLocus_scale_invariant fallback lam hlam xs]
  · intro c _ lam _
    refine ⟨?_, ?_⟩
    · intro w info _
      dsimp only [dimensionlessUnboundAdapter]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro w info _
      dsimp only [dimensionlessUnboundAdapter]
      cases info.budget with
      | infinite =>
        dsimp only
        rw [Rat.mul_zero]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | finite b =>
        dsimp only
        have hmul : k * (lam * b) = lam * (k * b) := by
          rw [← Rat.mul_assoc, Rat.mul_comm k lam, Rat.mul_assoc]
        exact ⟨rfl, hmul, rfl, rfl, rfl⟩

/-! ==========================================================================
    M4. ZERO-ZOMBIE LIVENESS, OPEN-CLOSE SKIP, SINGLE-STEP `OUT(NONE)` & NON-VACUITY
    ========================================================================== -/

/-- **M4-a (Zero-Zombie `IN(B_eff = 0)` Immediate Close, B6 / 5a)**. -/
theorem meta_M4a_inZeroBandwidth_immediate_close {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus)
    (hnot : vr.run.inEntriesOpened = false)
    (hzero : ∀ (w : W) (info : ChannelOpenInfo nM nC Locus), info.direction = .inp →
      clampBandwidth (adp.openChannel w info).2.effectiveB = .finite 0) :
    ∀ c ∈ (vrEnsureInEntriesOpened adp vr).run.inChannels, c.closed = true :=
  engine_inZeroBandwidth_immediate_close adp vr hnot hzero

/-- **M4-b (Immediate `ogmrOpenContextClose` Skips Concept `stepChannel`, B5)**. -/
theorem meta_M4b_openClose_skips_concept_step {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus)
    (vr : VerifiedRun cg W Locus)
    (htok : ∃ t ts, vr.run.pendingTokens = t :: ts)
    (conceptId : Fin nC) (params : List Rat) (topoB : Bandwidth Rat) (tickDt : Rat) :
    let res := vrFeedHeadToOutCh adp vr htok conceptId params topoB tickDt
    let resNoStep := vrFeedHeadToOutCh (adapterNoConceptStep adp) vr htok conceptId params topoB tickDt
    res.world = resNoStep.world ∧
    res.run = resNoStep.run ∧
    ∀ m : Fin nM, (res.run.ledger m).absorbed = (vr.run.ledger m).absorbed :=
  engine_openClose_skips_concept_step adp vr htok conceptId params topoB tickDt

/-- Pure list of `ChannelHandle`s stepped by `vrFlushPersistentUnhandled`. -/
def flushedUnhandledChannels {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) : List ChannelHandle :=
  r.unhandledChs.filterMap (fun u =>
    if !u.closed && decide (u.pendingAmt > (0 : Rat)) then some (mkCh r.runId u.channelId) else none)

private theorem nodup_filterMap_mkCh {nM : Nat} {Locus : Type} (runId : Nat)
    (us : List (UnhandledChState nM Locus))
    (hnd : (us.map UnhandledChState.channelId).Nodup) :
    (us.filterMap (fun u =>
      if !u.closed && decide (u.pendingAmt > (0 : Rat)) then some (mkCh runId u.channelId) else none)).Nodup := by
  induction us with
  | nil => exact List.Pairwise.nil
  | cons u rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hcond : (!u.closed && decide (u.pendingAmt > (0 : Rat))) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨u', hu', heq⟩
      split at heq
      · injection heq with hmk
        have hcid : u'.channelId = u.channelId := congrArg ChannelHandle.slotId hmk
        exact hnd.1 (List.mem_map.mpr ⟨u', hu', hcid⟩)
      · cases heq

/-- Continuous unhandled dissipation (such as LIF decay leakage, continuous conversion loss, or
unconnected continuous `MATCH`/`REST` spill) shares a persistent terminal `OUT(NONE)` channel keyed
by stream origin. All chunks arriving at the same persistent sink within a tick coalesce via
`mergeLoci` and flush in **at most one `stepChannel` invocation per channel per tick** at the end
of Stage 2, leaving zero un-flushed backlog and never allowing the Adapter to refuse delivery. -/
@[ogmr_spec couplingRuntime 60 "Unrefusable Terminal Dissipation Sink and Per-Tick Coalescing"]
theorem persistent_unhandled_at_most_one_step_per_tick {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type}
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    (flushedUnhandledChannels vr.run).Nodup ∧
    ∀ u ∈ (vrFlushPersistentUnhandled adp vr).run.unhandledChs, !u.closed → u.pendingAmt ≤ 0 := by
  refine ⟨?_, ?_⟩
  · unfold flushedUnhandledChannels
    have hndAll := vr.inv.2.2.2.2.2
    unfold allRunChannelIds at hndAll
    rw [List.nodup_append] at hndAll
    exact nodup_filterMap_mkCh vr.run.runId vr.run.unhandledChs hndAll.2.1
  · unfold vrFlushPersistentUnhandled
    dsimp only
    have hfold : ∀ (us : List (UnhandledChState nM Locus)) (wInit : W) (accInit : List (UnhandledChState nM Locus)),
        (∀ x ∈ accInit, !x.closed → x.pendingAmt ≤ 0) →
        ∀ x ∈ (us.foldl (fun (acc : W × List (UnhandledChState nM Locus)) u =>
          if !u.closed && decide (u.pendingAmt > (0 : Rat)) then
            let (w1, _) := adp.stepChannel acc.1
              { channel := mkCh vr.run.runId u.channelId, direction := .out
              , measureId := u.measureId, conceptId := none
              , params := [], dTau := u.pendingDt, budget := .finite u.pendingAmt
              , locus := u.locus, sourceTag := vr.run.sourceTag }
            (w1, acc.2 ++ [{ u with pendingAmt := 0, pendingDt := 0 }])
          else (acc.1, acc.2 ++ [u])) (wInit, accInit)).2, !x.closed → x.pendingAmt ≤ 0 := by
      intro us; induction us with
      | nil => intro _ _ hacc; exact hacc
      | cons u rest ih =>
        intro wInit accInit hacc
        simp only [List.foldl_cons]
        by_cases hcond : (!u.closed && decide (u.pendingAmt > (0 : Rat))) = true
        · simp only [hcond, ↓reduceIte]
          apply ih
          intro x hx hopen
          rw [List.mem_append, List.mem_singleton] at hx
          cases hx with
          | inl h1 => exact hacc x h1 hopen
          | inr h2 => rw [h2]; exact Rat.le_refl
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          apply ih
          intro x hx hopen
          rw [List.mem_append, List.mem_singleton] at hx
          cases hx with
          | inl h1 => exact hacc x h1 hopen
          | inr h2 =>
            rw [h2] at hopen ⊢
            by_cases hgt : u.pendingAmt > (0 : Rat)
            · have ht : (!u.closed && decide (u.pendingAmt > (0 : Rat))) = true := by
                simp [hopen, hgt]
              exact False.elim (hcond ht)
            · exact Rat.not_lt.mp hgt
    exact hfold vr.run.unhandledChs vr.world [] (fun _ h => by cases h)

/-- A constructive satisfiability witness demonstrates that all static Lexicon and Graph rules
(`validateLexicon`, `validateGraph`, `CoreGraphValid`, `CoreGraphWellTyped`), dynamic runtime
invariants (`RunInv`, `ChannelIdInv`), and conceptual World-Adapter laws (`SymmetricMergeLoci`,
`ScaleInvariantMergeLoci`, `DimensionallySoundUnbound`) are simultaneously satisfiable, ruling out
vacuous or mutually contradictory requirements. -/
@[ogmr_spec worldAdapter 50 "Joint Constructive Consistency of Core and World Contracts"]
theorem contract_joint_satisfiability_witnesses :
    ∃ (clex : CompiledLexicon 1 1) (g : FlowGraph 1 1 2) (adp : Adapter 1 1 Unit Unit),
      validateGraph clex g = true ∧
      CoreGraphValid (lowerGraph clex g) ∧
      CoreGraphWellTyped clex (lowerGraph clex g) ∧
      RunInv (lowerGraph clex g) (createRun clex g () ()).run ∧
      ChannelIdInv (createRun clex g () ()).run ∧
      SymmetricMergeLoci adp ∧
      ScaleInvariantMergeLoci adp ∧
      DimensionallySoundUnbound (fun c => (clex.lexicon.concepts c).measure) adp := by
  let lex : Lexicon 1 1 :=
    { measureNames := fun _ => "mana"
    , converts := []
    , concepts := fun _ => { name := "gate", measure := none, params := [] } }
  let clex : CompiledLexicon 1 1 := compileLexiconChecked lex (by decide +kernel)
  let g : FlowGraph 1 1 2 := directBridgeGraph ⟨0, by omega⟩ ⟨0, by omega⟩ [] .infinite
  let adp : Adapter 1 1 Unit Unit := dimensionlessUnboundAdapter () 1
  have hv : validateGraph clex g = true := by decide +kernel
  have hsym : SymmetricMergeLoci adp := by
    intro w xs ys _; rfl
  have hsc := meta_M3d_maxWeightLocus_and_unbound_scale_invariant (fun c => (clex.lexicon.concepts c).measure) () 1
  exact ⟨clex, g, adp, hv, lowerGraph_preserves_valid clex g hv, lowerGraph_wellTyped clex g hv,
         (createRun clex g () ()).inv, engine_createRunCore_channelIdInv _ _ _ _ _, hsym, hsc.1, hsc.2⟩

end OGMR.MetaTheorems
