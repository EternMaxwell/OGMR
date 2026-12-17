import OGMR.Theory.Field
import OGMR.Theory.Boundary
import OGMR.Theory.Bridge
import OGMR.Theory.Lexicon
import OGMR.Runtime.Ledger
import OGMR.Runtime.Graph
import OGMR.Runtime.Adapter
import OGMR.Runtime.Engine
import OGMR.Spec.Attr

/-!
  # OGMR.MetaTheorems — Universal Layer-1 & Layer-2 Architectural Meta-Theorems (v0.9.0)

  Machine-checked universal (`∀`) meta-theorems actively enforcing OGMR's architectural laws
  at Lean 4 compile time with ZERO `sorry` and ZERO custom axioms:

  - **Canonical Entry Ordering & Structural IR Equivalences**:
    - `autoIn_canonical_order_iso_equivariant`: Graph isomorphism equivariance of canonical
      auto-`IN` opening order and Tick-1 opened entry measure sequence.
    - `stateless_router_splice_topoB_invariant`: Arbitrary-graph stateless router contraction
      (`coreDrainCap` / `coreSupplyCap`), arbitrary-graph combined LIF+WorldOut surface lowering,
      and end-to-end `topoInBandwidth` / `topoOutBandwidth` invariance.
    - `parallel_edge_superposition_equiv`: Arbitrary-edge-list parallel-edge linear superposition
      for both `allocateEdges` and `allocateFlow`.

  - **Multi-Stage Continuous Pipe Semigroup & Stage-2 Causal Wave**:
    - `two_stage_skorokhod_semigroup`: Exact 2-stage Skorokhod Refill-Then-Slice semigroup
      invariance (`step(dt1 + dt2) = step(dt2) ∘ step(dt1)`).
    - `stage2_causal_rank_strict_order`: Strict inter-SCC condensation-DAG rank ordering
      derived from `coreTopoRank_strict_lt_of_interScc_edge`, plus global minimum-key selection
      on executable `pickNextStage2Item`.

  - **Full-Engine Unit-Rescaling Homogeneity (`m ↦ λ · m`, `λ > 0`)**:
    - `relative_quantumEpsilon_scale_invariant`: Bundles scale-invariant relative dust thresholds,
      1-homogeneity of `allocateEdges` / `allocateFlow` / `channelStep`, the universal
      `scaleAdapter` bridge (`AdapterScalePair`), and full-engine single-tick & multi-tick
      homogeneity (`engine_stepRunCore_scale_homogeneous` & `engine_runStepsCore_scale_homogeneous`).
    - `dimensionlessUnboundAdapter` & `maxWeightLocus_and_unbound_scale_invariant`: Constructive
      witness for `ScaleInvariantMergeLoci` and `DimensionallySoundUnbound`.

  - **Persistent Terminal Dissipation & Joint Contract Satisfiability**:
    - `persistent_unhandled_at_most_one_step_per_tick`: `Nodup` per-tick flush channel IDs,
      exact zero post-flush `pendingAmt = 0`, and `stepRunCore` preservation of `UnhandledNonneg`.
    - `contract_joint_satisfiability_witnesses`: Joint constructive satisfiability witness for
      static Lexicon/Graph validity, dynamic `RunInv`/`ChannelIdInv`, and Adapter laws.
-/

namespace OGMR.MetaTheorems

open OGMR
open OGMR.Theory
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

theorem bwDivPos_one (x : Bandwidth Rat) : bwDivPos 1 x = x := bwDivPos_one_rat x
theorem bwScalePos_one (x : Bandwidth Rat) : bwScalePos 1 x = x := bwScalePos_one_rat x
theorem bwAdd_zero_left (x : Bandwidth Rat) : bwAdd (.finite 0) x = x := bwAdd_zero_left_rat x

/-! ==========================================================================
    M1. GRAPH-ADAPTER ORTHOGONALITY, ORDER-B EQUIVARIANCE & IR EQUIVALENCES
    ========================================================================== -/

/-- Every concept-less node with total internal in-degree $0$ automatically becomes an entry `IN`
channel when compiling a runnable graph. Core sorts all automatic `IN` entries by a canonical
topological signature derived strictly from graph structure, measures, concepts, weights, and
bandwidths (entries with identical signatures retain stable insertion order). Under any graph
isomorphism $\pi : G_1 \cong G_2$ whose automatic `IN` entries have **distinct** topological
signatures (`((autoInNodes g1).map (topoSig clex g1 nV)).Nodup`):

1. `canonicalAutoInNodes` is strictly $\pi$-equivariant (`canonicalAutoInNodes clex g2 = (canonicalAutoInNodes clex g1).map π`);
2. The lowered `(lowerGraph clex g).inEntries` lists carry the **identically equal** sequence of
   entry measures;
3. On any fresh active Run created via `createRunCore` (`inEntriesOpened = false`), Stage 0
   (`vrEnsureInEntriesOpened`) opens `inChannels` in exact `inEntries` order, producing the
   identically equal opened measure sequence for `g1` and `g2`. -/
@[ogmr_prop core_ir_lowering 30 "Isomorphism-Equivariant Automatic IN Entry Order"]
theorem autoIn_canonical_order_iso_equivariant {nM nC nV : Nat} (clex : CompiledLexicon nM nC)
    (g1 g2 : FlowGraph nM nC nV) (π : Fin nV → Fin nV)
    (hiso : FlowGraphIso g1 g2 π)
    (hdist : ((autoInNodes g1).map (topoSig clex g1 nV)).Nodup) :
    canonicalAutoInNodes clex g2 = (canonicalAutoInNodes clex g1).map π ∧
    (lowerGraph clex g2).inEntries.map (·.measure) = (lowerGraph clex g1).inEntries.map (·.measure) ∧
    (∀ {W Locus : Type} (adp : Adapter nM nC W Locus) (w0 : W) (initLocus : Locus) (tag runId : Nat),
      (vrEnsureInEntriesOpened adp (createRunCore (lowerGraph clex g2) w0 initLocus tag runId)).run.inChannels.map (·.measureId) =
        (lowerGraph clex g2).inEntries.map (·.measure) ∧
      (vrEnsureInEntriesOpened adp (createRunCore (lowerGraph clex g2) w0 initLocus tag runId)).run.inChannels.map (·.measureId) =
        (vrEnsureInEntriesOpened adp (createRunCore (lowerGraph clex g1) w0 initLocus tag runId)).run.inChannels.map (·.measureId)) := by
  have heq := canonicalAutoInNodes_iso_equivariant clex g1 g2 π hiso hdist
  have hmeas : (lowerGraph clex g2).inEntries.map (·.measure) = (lowerGraph clex g1).inEntries.map (·.measure) := by
    unfold lowerGraph
    simp only [List.map_map, heq]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp, hiso.2.1 v]
  have hopen_meas : ∀ {nCV : Nat} (cg : CoreGraph nM nC nCV) {W Locus : Type}
      (adp : Adapter nM nC W Locus) (w0 : W) (initLocus : Locus) (tag runId : Nat),
      (vrEnsureInEntriesOpened adp (createRunCore cg w0 initLocus tag runId)).run.inChannels.map (·.measureId) =
        cg.inEntries.map (·.measure) := by
    intro nCV cg W Locus adp w0 initLocus tag runId
    unfold vrEnsureInEntriesOpened createRunCore
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfold : ∀ (f : (W × List (InChState nM nCV Locus) × Nat) → InEntryDef nM nCV → (W × List (InChState nM nCV Locus) × Nat)),
        (∀ acc p, (f acc p).2.1.map (·.measureId) = acc.2.1.map (·.measureId) ++ [p.measure]) →
        ∀ (es : List (InEntryDef nM nCV)) (acc : W × List (InChState nM nCV Locus) × Nat),
        (es.foldl f acc).2.1.map (·.measureId) = acc.2.1.map (·.measureId) ++ es.map (·.measure) := by
      intro f hf es; induction es with
      | nil => intro acc; simp
      | cons p ps ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons]
        rw [ih, hf, List.append_assoc, List.singleton_append]
    refine (hfold _ ?_ cg.inEntries (w0, [], 1)).trans ?_
    · intro acc p; dsimp only [openAutoInStep]; simp only [List.map_append, List.map_cons, List.map_nil]
    · simp only [List.map_nil, List.nil_append]
  refine ⟨heq, hmeas, ?_⟩
  intro W Locus adp w0 initLocus tag runId
  have h2 := hopen_meas (lowerGraph clex g2) adp w0 initLocus tag runId
  have h1 := hopen_meas (lowerGraph clex g1) adp w0 initLocus tag runId
  exact ⟨h2, h2.trans (hmeas.trans h1.symm)⟩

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

/-- Codex Track 1 #4 cyclic self-loop router graph:
    `Entry(0) --(w=1, B=1)--> Router(1) --(w=1/2, B=100)--> Router(1)` and
    `Router(1) --(w=1/2, B=∞)--> WorldOut(2)`. Exact steady-state fixed point: `S(1) = 2`, `topoOut(2) = 1`. -/
def cyclicSelfLoopGraph {nM nC : Nat} (m : Fin nM) (c : Fin nC) (ps : List Rat) :
    FlowGraph nM nC 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m, conceptId := none }
    | 1 => { measure := m, conceptId := none }
    | _ => { measure := m, conceptId := some c, params := ps }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 1 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .finite 100 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

/-- Unit-weight router `R0(1)` spliced into the entry edge of `cyclicSelfLoopGraph`:
    `Entry(0) --(w=1, B=1)--> R0(1) --(w=1, B=∞)--> Router(2) --(w=1/2, B=100)--> Router(2)`,
    `Router(2) --(w=1/2, B=∞)--> WorldOut(3)`. Exact steady-state fixed point MUST stay `topoOut(3) = 1`. -/
def cyclicSelfLoopSplicedGraph {nM nC : Nat} (m : Fin nM) (c : Fin nC) (ps : List Rat) :
    FlowGraph nM nC 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m, conceptId := none }
    | 1 => { measure := m, conceptId := none }
    | 2 => { measure := m, conceptId := none }
    | _ => { measure := m, conceptId := some c, params := ps }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 1 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .finite 100 },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

private theorem bw_pos_of_valid : ∀ (b : Bandwidth Rat), validInternalBandwidth b = true →
    (match b with | .infinite => .infinite | .finite q => if 0 < q then .finite q else .infinite) = b
  | .infinite, _ => rfl
  | .finite q, h => by
    simp only [validInternalBandwidth, decide_eq_true_eq] at h
    simp [h]

private theorem bwMin_valid_rat {a b : Bandwidth Rat}
    (ha : validInternalBandwidth a = true) (hb : validInternalBandwidth b = true) :
    validInternalBandwidth (bwMin a b) = true := by
  cases a with
  | infinite => exact hb
  | finite x =>
    cases b with
    | infinite => exact ha
    | finite y =>
      simp only [bwMin]
      split
      · exact ha
      · exact hb

set_option maxHeartbeats 1200000 in
private theorem router_splice_end_to_end {nM nC : Nat}
    (clex : CompiledLexicon nM nC) (m : Fin nM) (c : Fin nC) (ps : List Rat)
    (b1 b2 : Bandwidth Rat)
    (_hb1 : validInternalBandwidth b1 = true) (_hb2 : validInternalBandwidth b2 = true) :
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
  have hfr4 : List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := rfl
  have hfr6 : List.finRange 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] := rfl
  have hf43 : ((3 : Fin 4) : Nat) = 3 := rfl
  have hf63 : ((3 : Fin 6) : Nat) = 3 := rfl
  have hf64 : ((4 : Fin 6) : Nat) = 4 := rfl
  have hf65 : ((5 : Fin 6) : Nat) = 5 := rfl
  have hdir : lowerIntEdges (directBridgeGraph m c ps (bwMin b1 b2)) =
      ([{ edgeId := 0, fromNode := 0, toNode := 1, bandwidth := bwMin b1 b2 }], 1) := by
    cases b1 <;> cases b2 <;> rfl
  have hspl : lowerIntEdges (routerSplicedGraph m c ps b1 b2) =
      ([{ edgeId := 0, fromNode := 0, toNode := 1, bandwidth := b1 },
        { edgeId := 1, fromNode := 1, toNode := 2, bandwidth := b2 }], 2) := by
    cases b1 <;> cases b2 <;> rfl
  have hdirIn : topoInBandwidth clex (directBridgeGraph m c ps (bwMin b1 b2)) ⟨0, by omega⟩ = bwMin b1 b2 := by
    unfold topoInBandwidth lowerGraph
    rw [hdir]
    dsimp only [directBridgeGraph]
    have hcanon : canonicalAutoInNodes clex (directBridgeGraph m c ps (bwMin b1 b2)) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, directBridgeGraph, hfr2, sortBySig, insertBySig]
    simp only [directBridgeGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr2, hfr4, coreDrainCapExact, coreDrainCap_zero, coreDrainCap_succ_eq, coreDrainCapStep,
          hnot0, hlt1, bwMin_inf_left, bwMin_inf_right, bwDivPos_one, hf43]
  have hdirOut : topoOutBandwidth clex (directBridgeGraph m c ps (bwMin b1 b2)) ⟨1, by omega⟩ = bwMin b1 b2 := by
    unfold topoOutBandwidth lowerGraph
    rw [hdir]
    dsimp only [directBridgeGraph]
    have hcanon : canonicalAutoInNodes clex (directBridgeGraph m c ps (bwMin b1 b2)) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, directBridgeGraph, hfr2, sortBySig, insertBySig]
    simp only [directBridgeGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr2, hfr4, coreWorldOutTopoB, coreSupplyCapExact,
          coreDrainCapExact, coreDrainCap_zero, coreDrainCap_succ_eq, coreDrainCapStep, hself, hnot0, hlt1,
          bwMin_inf_right, bwScalePos_one, bwAdd_zero_left, hf43]
  have hsplIn : topoInBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨0, by omega⟩ = bwMin b1 b2 := by
    unfold topoInBandwidth lowerGraph
    rw [hspl]
    dsimp only [routerSplicedGraph]
    have hcanon : canonicalAutoInNodes clex (routerSplicedGraph m c ps b1 b2) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, routerSplicedGraph, hfr3, sortBySig, insertBySig]
    simp only [routerSplicedGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr3, hfr6, coreDrainCapExact, coreDrainCap_zero, coreDrainCap_succ_eq, coreDrainCapStep,
          hself, hnot0, hlt1, bwMin_inf_left, bwMin_inf_right, bwDivPos_one, hf63, hf64, hf65]
  have hsplOut : topoOutBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨2, by omega⟩ = bwMin b1 b2 := by
    have hacyclic : activeRoutersAcyclic (nCV := 6)
        [{ edgeId := 0, fromNode := 0, toNode := 1, bandwidth := b1 },
         { edgeId := 1, fromNode := 1, toNode := 2, bandwidth := b2 }] [1] = true := by rfl
    unfold topoOutBandwidth lowerGraph
    rw [hspl]
    dsimp only [routerSplicedGraph]
    have hcanon : canonicalAutoInNodes clex (routerSplicedGraph m c ps b1 b2) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, routerSplicedGraph, hfr3, sortBySig, insertBySig]
    simp only [routerSplicedGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr3, hfr6, coreWorldOutTopoB, coreSupplyCapExact, coreSupplyCap_zero, coreSupplyCap_succ_eq, coreSupplyCapStep,
          coreDrainCapExact, coreDrainCap_zero, coreDrainCap_succ_eq, coreDrainCapStep, hself, hnot0, hlt1,
          hacyclic, bwMin_inf_right, bwScalePos_one, bwAdd_zero_left, bwMin_comm, hf63, hf64, hf65]
  exact ⟨hsplIn.trans hdirIn.symm, hsplOut.trans hdirOut.symm, hsplIn⟩

set_option maxHeartbeats 1200000 in
private theorem lif_worldOut_sugar_end_to_end {nM nC : Nat}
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
  have hfr4 : List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := rfl
  have hfr6 : List.finRange 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] := rfl
  have hf43 : ((3 : Fin 4) : Nat) = 3 := rfl
  have hf63 : ((3 : Fin 6) : Nat) = 3 := rfl
  have hf64 : ((4 : Fin 6) : Nat) = 4 := rfl
  have hf65 : ((5 : Fin 6) : Nat) = 5 := rfl
  have hsugar : lowerIntEdges (m1eSugarGraph m c ps theta gamma bIn) =
      ([{ edgeId := 0, fromNode := 0, toNode := 1, bandwidth := bIn }], 1) := by
    cases bIn <;> rfl
  have hexplicit : lowerIntEdges (m1eExplicitGraph m c ps theta gamma bIn) =
      ([{ edgeId := 0, fromNode := 0, toNode := 1, bandwidth := bIn },
        { edgeId := 1, fromNode := 1, toNode := 2 }], 2) := by
    cases bIn <;> rfl
  have h1In : topoInBandwidth clex (m1eSugarGraph m c ps theta gamma bIn) ⟨0, by omega⟩ = bIn := by
    unfold topoInBandwidth lowerGraph
    rw [hsugar]
    dsimp only [m1eSugarGraph]
    have hcanon : canonicalAutoInNodes clex (m1eSugarGraph m c ps theta gamma bIn) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, m1eSugarGraph, hfr2, sortBySig, insertBySig]
    simp only [m1eSugarGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, lowerOutSlot, hfr2, hfr4, coreDrainCapExact, coreDrainCap_zero, coreDrainCap_succ_eq, coreDrainCapStep,
          hnot0, hth_gt, hlt1, bwMin_inf_left, bwMin_inf_right, bwDivPos_one, hf43]
  have h2In : topoInBandwidth clex (m1eExplicitGraph m c ps theta gamma bIn) ⟨0, by omega⟩ = bIn := by
    unfold topoInBandwidth lowerGraph
    rw [hexplicit]
    dsimp only [m1eExplicitGraph]
    have hcanon : canonicalAutoInNodes clex (m1eExplicitGraph m c ps theta gamma bIn) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, m1eExplicitGraph, hfr3, sortBySig, insertBySig]
    simp only [m1eExplicitGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr3, hfr6, coreDrainCapExact, coreDrainCap_zero, coreDrainCap_succ_eq, coreDrainCapStep,
          hnot0, hth_gt, hlt1, bwMin_inf_left, bwMin_inf_right, bwDivPos_one, hf63, hf64, hf65]
  have h1Out : topoOutBandwidth clex (m1eSugarGraph m c ps theta gamma bIn) ⟨1, by omega⟩ = .infinite := by
    unfold topoOutBandwidth lowerGraph
    rw [hsugar]
    dsimp only [m1eSugarGraph]
    have hcanon : canonicalAutoInNodes clex (m1eSugarGraph m c ps theta gamma bIn) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, m1eSugarGraph, hfr2, sortBySig, insertBySig]
    simp only [m1eSugarGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, lowerOutSlot, hfr2, hfr4, coreWorldOutTopoB, coreSupplyCapExact,
          coreDrainCapExact, coreDrainCap_zero, coreDrainCap_succ_eq, coreDrainCapStep, hnot0, hth_gt, hlt1,
          bwMin_inf_right, bwScalePos_one, bwAdd_zero_left, hf43, hself]
  have h2Out : topoOutBandwidth clex (m1eExplicitGraph m c ps theta gamma bIn) ⟨2, by omega⟩ = .infinite := by
    unfold topoOutBandwidth lowerGraph
    rw [hexplicit]
    dsimp only [m1eExplicitGraph]
    have hcanon : canonicalAutoInNodes clex (m1eExplicitGraph m c ps theta gamma bIn) = [⟨0, by omega⟩] := by
      simp [canonicalAutoInNodes, autoInNodes, inEdges, m1eExplicitGraph, hfr3, sortBySig, insertBySig]
    simp only [m1eExplicitGraph] at hcanon
    rw [hcanon]
    simp [isWorldActionNode, hfr3, hfr6, coreWorldOutTopoB, coreSupplyCapExact,
          coreDrainCapExact, coreDrainCap_zero, coreDrainCap_succ_eq, coreDrainCapStep, hself, hnot0, hth_gt, hlt1,
          bwMin_inf_right, bwScalePos_one, bwAdd_zero_left, hf63, hf64, hf65]
  exact ⟨h1In.trans h2In.symm, h1Out.trans h2Out.symm⟩

def cyclicSpliceLex : Lexicon 1 1 where
  measureNames := fun _ => "m"
  converts := []
  concepts := fun _ => { name := "c", measure := some ⟨0, by omega⟩, params := [] }

def cyclicSpliceClex : CompiledLexicon 1 1 := compileLexiconChecked cyclicSpliceLex

def unfedCyclicRouterGraph (m : Fin 1) (c : Fin 1) (ps : List Rat) : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m, conceptId := none }
    | 1 => { measure := m, conceptId := none }
    | _ => { measure := m, conceptId := some c, params := ps }
  edges := [
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .finite 100 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .finite 7 }
  ]

def infLoopUnfedGraph {nM nC : Nat} (m : Fin nM) (c : Fin nC) (ps : List Rat) :
    FlowGraph nM nC 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m, conceptId := none }
    | 1 => { measure := m, conceptId := none }
    | _ => { measure := m, conceptId := some c, params := ps }
  edges := [
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

def infLoopFedGraph {nM nC : Nat} (m : Fin nM) (c : Fin nC) (ps : List Rat) :
    FlowGraph nM nC 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m, conceptId := none }
    | 1 => { measure := m, conceptId := none }
    | _ => { measure := m, conceptId := some c, params := ps }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 1 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

private theorem cyclic_router_splice_end_to_end :
    let m : Fin 1 := ⟨0, by omega⟩
    let c : Fin 1 := ⟨0, by omega⟩
    validateGraph cyclicSpliceClex (cyclicSelfLoopGraph m c []) = true ∧
    validateGraph cyclicSpliceClex (cyclicSelfLoopSplicedGraph m c []) = true ∧
    topoOutBandwidth cyclicSpliceClex (cyclicSelfLoopGraph m c []) ⟨2, by omega⟩ = .finite 1 ∧
    topoOutBandwidth cyclicSpliceClex (cyclicSelfLoopSplicedGraph m c []) ⟨3, by omega⟩ = .finite 1 ∧
    topoInBandwidth cyclicSpliceClex (cyclicSelfLoopGraph m c []) ⟨0, by omega⟩ = .finite 1 ∧
    topoInBandwidth cyclicSpliceClex (cyclicSelfLoopSplicedGraph m c []) ⟨0, by omega⟩ = .finite 1 ∧
    validateGraph cyclicSpliceClex (unfedCyclicRouterGraph m c []) = true ∧
    topoOutBandwidth cyclicSpliceClex (unfedCyclicRouterGraph m c []) ⟨2, by omega⟩ = .finite 0 ∧
    validateGraph cyclicSpliceClex (infLoopUnfedGraph m c []) = true ∧
    topoOutBandwidth cyclicSpliceClex (infLoopUnfedGraph m c []) ⟨2, by omega⟩ = .finite 0 ∧
    validateGraph cyclicSpliceClex (infLoopFedGraph m c []) = true ∧
    topoOutBandwidth cyclicSpliceClex (infLoopFedGraph m c []) ⟨2, by omega⟩ = .finite 1 := by
  decide +kernel

/-- Exact fixed-point topological bandwidth soundness and invariance under stateless router splicing
and combined-node lowering:

1. **General executable solver soundness**:
   - On **every** graph with edge weights $\le 1$ and positive internal bandwidths (in particular every
     validated `FlowGraph`), `coreDrainCapExact` unconditionally attains the **exact greatest fixed
     point** of `coreDrainCapStep` and is strictly positive (`> 0` or `+∞`) at every slot;
   - Whenever `coreSupplyCapExact` satisfies `coreSupplyCapStep S u = S u` on `activeRouters`, it
     satisfies the exact `coreSupplyCapStep` fixed-point equation at **all** `nCV` slots; and
     whenever `activeRoutersAcyclic` holds and the `activeRouters.length`-step fast path converges
     (`coreSupplyCapStep sN = sN` on `activeRouters`), `coreSupplyCapExact` attains the **exact
     greatest fixed point** of `coreSupplyCapStep`;
2. **Arbitrary-graph exact fixed-point router splice identities** (covering both acyclic and cyclic
   graphs with zero fuel shift): for any fixed points $D$ of `coreDrainCapStep` and $S$ of
   `coreSupplyCapStep` on any `CoreGraph` edge list, splicing a non-entry stateless `.router` $r$
   with singleton unit-weight incoming `[e1]` ($u \to r$) and outgoing `[e2]` ($r \to v$) of equal
   measure satisfies `bwMin e1.bandwidth (D r) = bwMin (bwMin e1.bandwidth e2.bandwidth) downV` and
   `bwMin e2.bandwidth (S r) = bwMin (bwMin e1.bandwidth e2.bandwidth) (S u)`;
3. **Arbitrary-graph threshold-and-concept lowering**: in any `FlowGraph` of any size, lowering a
   combined surface node `Node(Θ > 0, γ, concept c)` splits it into `.lif` at `vLif` and
   `.worldOut` at `vOut`, whose filtered incoming edge list in `cg.edges` is the **exact singleton**
   `[{ edgeId := eid, fromNode := vLif, toNode := vOut, exit := none, weight := 1, bandwidth := .infinite }]`;
4. **End-to-end acyclic, cyclic, and unfed-SCC verification**: the acyclic 3-node router-spliced
   conduit (`routerSplicedGraph` vs `directBridgeGraph` with `min(b₁, b₂)`), the combined
   `Node(Θ > 0, γ, c)` sugar (`m1eSugarGraph` vs `m1eExplicitGraph`), the finite-B and infinite-B
   fed contractive self-loop routers (`cyclicSelfLoopGraph`, `cyclicSelfLoopSplicedGraph`,
   `infLoopFedGraph` -> exact steady-state limit `1`), and the finite-B and infinite-B dead unfed
   contractive router SCCs (`unfedCyclicRouterGraph`, `infLoopUnfedGraph` -> exact steady-state
   supply `0`) all yield exact fixed-point `topoInBandwidth` and `topoOutBandwidth`. -/
@[ogmr_prop core_topo_bw 20 "Exact Fixed-Point Soundness and Stateless Router Splice Invariance"]
theorem stateless_router_splice_topoB_invariant {nM nC : Nat}
    (clex : CompiledLexicon nM nC) :
    (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
        (isRouter isWorldOutSlot : Fin nCV → Bool) (edges : List (CoreEdge nCV)),
        (∀ ce ∈ edges, ce.weight ≤ 1) →
        (∀ ce ∈ edges, validInternalBandwidth ce.bandwidth = true) →
        let D := coreDrainCapExact clex slotMeasure isRouter isWorldOutSlot edges
        (∀ u : Fin nCV,
          coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges D u = D u) ∧
        (∀ (X : Fin nCV → Bandwidth Rat),
          (∀ u, bwLe (X u) (coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges X u)) →
          ∀ u, bwLe (X u) (D u)) ∧
        (∀ u : Fin nCV, validInternalBandwidth (D u) = true)) ∧
    (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
        (isRouter isEntrySlot : Fin nCV → Bool) (edges : List (CoreEdge nCV)),
        let activeRouters := (List.finRange nCV).filter (fun u =>
          isRouter u && !isEntrySlot u &&
          !(edges.filter (fun ce => decide (ce.toNode = u ∧ 0 < ce.weight))).isEmpty)
        let S := coreSupplyCapExact clex slotMeasure isRouter isEntrySlot edges
        ((∀ u ∈ activeRouters, coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u = S u) →
          ∀ u : Fin nCV, coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u = S u) ∧
        (activeRoutersAcyclic edges activeRouters = true ∧
          activeRouters.all (fun u =>
            decide (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges
              (coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length) u =
              coreSupplyCap clex slotMeasure isRouter isEntrySlot edges activeRouters.length u)) = true →
          (∀ u : Fin nCV, coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S u = S u) ∧
          (∀ (X : Fin nCV → Bandwidth Rat),
            (∀ u, bwLe (X u) (coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges X u)) →
            ∀ u, bwLe (X u) (S u)))) ∧
    (∀ {nCV : Nat} (slotMeasure : Fin nCV → Fin nM)
        (isRouter isWorldOutSlot isEntrySlot : Fin nCV → Bool)
        (edges : List (CoreEdge nCV)) (u r v : Fin nCV) (e1 e2 : CoreEdge nCV)
        (D S : Fin nCV → Bandwidth Rat),
        (∀ x, coreDrainCapStep clex slotMeasure isRouter isWorldOutSlot edges D x = D x) →
        (∀ x, coreSupplyCapStep clex slotMeasure isRouter isEntrySlot edges S x = S x) →
        isRouter r = true → isEntrySlot r = false →
        slotMeasure u = slotMeasure r → slotMeasure r = slotMeasure v →
        e1.fromNode = u → e1.weight = 1 → e2.toNode = v → e2.weight = 1 →
        edges.filter (fun ce => decide (ce.fromNode = r ∧ 0 < ce.weight) &&
          (if isWorldOutSlot r then decide (ce.exit = some .flow) else true)) = [e2] →
        edges.filter (fun ce => decide (ce.toNode = r ∧ 0 < ce.weight)) = [e1] →
        let downV := if isRouter v then D v else .infinite
        bwMin e1.bandwidth (D r) = bwMin (bwMin e1.bandwidth e2.bandwidth) downV ∧
        bwMin e2.bandwidth (S r) = bwMin (bwMin e1.bandwidth e2.bandwidth) (S u)) ∧
    (∀ {nV : Nat} (g : FlowGraph nM nC nV) (v : Fin nV) (c : Fin nC),
        (g.nodes v).threshold > 0 → (g.nodes v).conceptId = some c →
        let cg := lowerGraph clex g
        let vLif : Fin (2 * nV) := ⟨v.val, by omega⟩
        let vOut : Fin (2 * nV) := ⟨nV + v.val, by omega⟩
        cg.nodes vLif = .lif (g.nodes v).measure (g.nodes v).threshold (g.nodes v).leak ∧
        (∃ tb, cg.nodes vOut = .worldOut (g.nodes v).measure c (clampParams (clex.lexicon.concepts c).params (g.nodes v).params) tb) ∧
        (∃ eid : Nat,
          cg.edges.filter (fun ce => decide (ce.toNode = vOut)) =
            [{ edgeId := eid, fromNode := vLif, toNode := vOut, exit := none, weight := 1, bandwidth := .infinite }])) ∧
    (∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (b1 b2 : Bandwidth Rat),
        validInternalBandwidth b1 = true → validInternalBandwidth b2 = true →
        topoInBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨0, by omega⟩ =
          topoInBandwidth clex (directBridgeGraph m c ps (bwMin b1 b2)) ⟨0, by omega⟩ ∧
        topoOutBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨2, by omega⟩ =
          topoOutBandwidth clex (directBridgeGraph m c ps (bwMin b1 b2)) ⟨1, by omega⟩ ∧
        topoInBandwidth clex (routerSplicedGraph m c ps b1 b2) ⟨0, by omega⟩ = bwMin b1 b2) ∧
    (∀ (m : Fin nM) (c : Fin nC) (ps : List Rat) (theta gamma : Rat),
        (0 : Rat) < theta → ∀ (bIn : Bandwidth Rat),
        topoInBandwidth clex (m1eSugarGraph m c ps theta gamma bIn) ⟨0, by omega⟩ =
          topoInBandwidth clex (m1eExplicitGraph m c ps theta gamma bIn) ⟨0, by omega⟩ ∧
        topoOutBandwidth clex (m1eSugarGraph m c ps theta gamma bIn) ⟨1, by omega⟩ =
          topoOutBandwidth clex (m1eExplicitGraph m c ps theta gamma bIn) ⟨2, by omega⟩) ∧
    (validateGraph cyclicSpliceClex (cyclicSelfLoopGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) = true ∧
     validateGraph cyclicSpliceClex (cyclicSelfLoopSplicedGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) = true ∧
     topoOutBandwidth cyclicSpliceClex (cyclicSelfLoopGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) ⟨2, by omega⟩ = .finite 1 ∧
     topoOutBandwidth cyclicSpliceClex (cyclicSelfLoopSplicedGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) ⟨3, by omega⟩ = .finite 1 ∧
     topoInBandwidth cyclicSpliceClex (cyclicSelfLoopGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) ⟨0, by omega⟩ = .finite 1 ∧
     topoInBandwidth cyclicSpliceClex (cyclicSelfLoopSplicedGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) ⟨0, by omega⟩ = .finite 1 ∧
     validateGraph cyclicSpliceClex (unfedCyclicRouterGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) = true ∧
     topoOutBandwidth cyclicSpliceClex (unfedCyclicRouterGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) ⟨2, by omega⟩ = .finite 0 ∧
     validateGraph cyclicSpliceClex (infLoopUnfedGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) = true ∧
     topoOutBandwidth cyclicSpliceClex (infLoopUnfedGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) ⟨2, by omega⟩ = .finite 0 ∧
     validateGraph cyclicSpliceClex (infLoopFedGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) = true ∧
     topoOutBandwidth cyclicSpliceClex (infLoopFedGraph ⟨0, by omega⟩ ⟨0, by omega⟩ []) ⟨2, by omega⟩ = .finite 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nCV slotMeasure isRouter isWorldOutSlot edges hW hBw
    exact coreDrainCapExact_fixedPoint_of_valid clex slotMeasure isRouter isWorldOutSlot edges hW hBw
  · intro nCV slotMeasure isRouter isEntrySlot edges
    exact coreSupplyCapExact_fixedPoint_of_active clex slotMeasure isRouter isEntrySlot edges
  · intro nCV slotMeasure isRouter isWorldOutSlot isEntrySlot edges u r v e1 e2 D S
      hD hS hr hn hmur hmrv he1f he1w he2t he2w ho hi
    have h := coreRouter_splice_cap_exact clex slotMeasure isRouter isWorldOutSlot isEntrySlot
      edges u r v e1 e2 D S hD hS (compiledLexicon_self_route clex) hr hn hmur hmrv he1f he1w he2t he2w ho hi
    exact ⟨h.2.1, h.2.2.2⟩
  · intro nV g v c hth hc
    exact lowerGraph_lifWorldOut_inCap_infinite clex g v c hth hc
  · intro m c ps b1 b2 hb1 hb2
    exact router_splice_end_to_end clex m c ps b1 b2 hb1 hb2
  · intro m c ps theta gamma hth bIn
    exact lif_worldOut_sugar_end_to_end clex m c ps theta gamma hth bIn
  · exact cyclic_router_splice_end_to_end

private theorem foldl_add_snd_init {α : Type} (l : List (α × Rat)) (init : Rat) :
    l.foldl (fun acc p => acc + p.2) init = init + l.foldl (fun acc p => acc + p.2) 0 := by
  induction l generalizing init with
  | nil => simp [Rat.add_zero]
  | cons p ps ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + p.2), ih p.2, Rat.add_assoc]

private theorem foldl_add_snd_append {α : Type} (xs ys : List (α × Rat)) :
    (xs ++ ys).foldl (fun acc p => acc + p.2) 0 =
      xs.foldl (fun acc p => acc + p.2) 0 + ys.foldl (fun acc p => acc + p.2) 0 := by
  rw [List.foldl_append, foldl_add_snd_init]

/-- Inside **any** outgoing edge list `pre ++ [e1, e2] ++ suf`, replacing two parallel non-negative
edges `e1, e2` of weights $w_1, w_2 \ge 0$ by a single merged edge `eMerged` of weight $w_1 + w_2$
preserves the total allocated measure, the exact remainder, the `FLOW` allocation sum, every
sibling edge's allocated share in `pre` and `suf`, and satisfies exact linear superposition
(`d1 + d2`) across both sub-Markovian ($\sum w \le 1$) and normalized ($\sum w > 1$) regimes. -/
@[ogmr_prop core_topo_bw 30 "Parallel-Edge Linear Superposition"]
theorem parallel_edge_superposition_equiv {nCV : Nat}
    (pre suf : List (CoreEdge nCV)) (e1 e2 eMerged : CoreEdge nCV) (w1 w2 dq : Rat)
    (hw1 : (0 : Rat) ≤ w1) (hw2 : (0 : Rat) ≤ w2)
    (he1 : e1.weight = w1) (he2 : e2.weight = w2) (hem : eMerged.weight = w1 + w2) :
    let es1 := pre ++ [e1, e2] ++ suf
    let es2 := pre ++ [eMerged] ++ suf
    (allocateEdges es1 dq).1.foldl (fun acc p => acc + p.2) 0 =
      (allocateEdges es2 dq).1.foldl (fun acc p => acc + p.2) 0 ∧
    (allocateEdges es1 dq).2 = (allocateEdges es2 dq).2 ∧
    (allocateFlow es1 dq).foldl (fun acc p => acc + p.2) 0 =
      (allocateFlow es2 dq).foldl (fun acc p => acc + p.2) 0 ∧
    (∃ preA sufA d1 d2,
      (allocateEdges es1 dq).1 = preA ++ [(e1, d1), (e2, d2)] ++ sufA ∧
      (allocateEdges es2 dq).1 = preA ++ [(eMerged, d1 + d2)] ++ sufA) := by
  dsimp only
  have hc1 : clampNonneg w1 = w1 := clampNonneg_of_nonneg hw1
  have hc2 : clampNonneg w2 = w2 := clampNonneg_of_nonneg hw2
  have hw12 : (0 : Rat) ≤ w1 + w2 := by
    have h := add_le_add (α := Rat) hw1 hw2
    change (0 : Rat) + 0 ≤ w1 + w2 at h
    rwa [Rat.zero_add] at h
  have hc12 : clampNonneg (w1 + w2) = w1 + w2 := clampNonneg_of_nonneg hw12
  let mkClean (l : List (CoreEdge nCV)) := l.map (fun e => (e, clampNonneg e.weight))
  have hW : (mkClean (pre ++ [e1, e2] ++ suf)).foldl (fun acc p => acc + p.2) 0 =
            (mkClean (pre ++ [eMerged] ++ suf)).foldl (fun acc p => acc + p.2) 0 := by
    dsimp only [mkClean]
    simp only [List.map_append, List.map_cons, List.map_nil, he1, he2, hem, hc1, hc2, hc12,
               foldl_add_snd_append, List.foldl_cons, List.foldl_nil, Rat.zero_add]
  have hsum_scale : ∀ (l1 l2 : List (CoreEdge nCV × Rat)) (k : Rat),
      l1.foldl (fun acc p => acc + p.2) 0 = l2.foldl (fun acc p => acc + p.2) 0 →
      (l1.map (fun p => (p.1, p.2 * k))).foldl (fun acc p => acc + p.2) 0 =
        (l2.map (fun p => (p.1, p.2 * k))).foldl (fun acc p => acc + p.2) 0 := by
    intro l1 l2 k hEq
    rw [foldl_map_mul_snd, foldl_map_mul_snd, hEq]
  have hsum_div : ∀ (l1 l2 : List (CoreEdge nCV × Rat)) (W k : Rat),
      l1.foldl (fun acc p => acc + p.2) 0 = l2.foldl (fun acc p => acc + p.2) 0 →
      (l1.map (fun p => (p.1, (p.2 / W) * k))).foldl (fun acc p => acc + p.2) 0 =
        (l2.map (fun p => (p.1, (p.2 / W) * k))).foldl (fun acc p => acc + p.2) 0 := by
    intro l1 l2 W k hEq
    have hrew : ∀ (l : List (CoreEdge nCV × Rat)),
        l.map (fun p => (p.1, (p.2 / W) * k)) = l.map (fun p => (p.1, p.2 * (W⁻¹ * k))) := by
      intro l; apply List.map_congr_left; intro p _
      simp only [Rat.div_def, Rat.mul_assoc]
    rw [hrew l1, hrew l2]
    exact hsum_scale l1 l2 (W⁻¹ * k) hEq
  have hW_raw : ((pre ++ [eMerged] ++ suf).map (fun e => (e, clampNonneg e.weight))).foldl (fun acc p => acc + p.2) 0 =
                ((pre ++ [e1, e2] ++ suf).map (fun e => (e, clampNonneg e.weight))).foldl (fun acc p => acc + p.2) 0 := hW.symm
  unfold allocateEdges allocateFlow
  dsimp only
  rw [hW_raw]
  generalize ((pre ++ [e1, e2] ++ suf).map (fun e => (e, clampNonneg e.weight))).foldl (fun acc p => acc + p.2) 0 = W
  by_cases hle : W ≤ 1
  · simp only [hle, ↓reduceIte]
    refine ⟨hsum_scale _ _ dq hW, trivial, hsum_scale _ _ dq hW, ?_⟩
    refine ⟨(mkClean pre).map (fun p => (p.1, p.2 * dq)),
            (mkClean suf).map (fun p => (p.1, p.2 * dq)),
            w1 * dq, w2 * dq, ?_, ?_⟩
    · dsimp only [mkClean]
      simp only [List.map_append, List.map_cons, List.map_nil, he1, he2, hc1, hc2]
    · dsimp only [mkClean]
      simp only [List.map_append, List.map_cons, List.map_nil, hem, hc12, Rat.add_mul]
  · simp only [hle, ↓reduceIte]
    refine ⟨hsum_div _ _ W dq hW, trivial, hsum_div _ _ W dq hW, ?_⟩
    refine ⟨(mkClean pre).map (fun p => (p.1, (p.2 / W) * dq)),
            (mkClean suf).map (fun p => (p.1, (p.2 / W) * dq)),
            (w1 / W) * dq, (w2 / W) * dq, ?_, ?_⟩
    · dsimp only [mkClean]
      simp only [List.map_append, List.map_cons, List.map_nil, he1, he2, hc1, hc2]
    · dsimp only [mkClean]
      simp only [List.map_append, List.map_cons, List.map_nil, hem, hc12]
      have hdiv_add : ((w1 + w2) / W) * dq = (w1 / W) * dq + (w2 / W) * dq := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.add_mul]
      rw [hdiv_add]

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
@[ogmr_prop lifecycle_pipeline 10 "Cascaded Multi-Stage Pipe Semigroup Invariance"]
theorem two_stage_skorokhod_semigroup {α : Type} [F : LinearOrderedField α]
    (Q1 Q2 I b1 b2 dt1 dt2 : α)
    (hQ1 : 𝟘 ≼ Q1) (hQ2 : 𝟘 ≼ Q2) (hI : 𝟘 ≼ I) (hb1 : 𝟘 ≼ b1) (_hb2 : 𝟘 ≼ b2)
    (h1 : 𝟘 ≼ dt1) (h2 : 𝟘 ≼ dt2) :
    let s1 := twoStageSkorokhodStep Q1 Q2 I b1 b2 dt1
    let s2 := twoStageSkorokhodStep s1.1 s1.2.1 I b1 b2 dt2
    let st := twoStageSkorokhodStep Q1 Q2 I b1 b2 (dt1 ⊞ dt2)
    (s1.2.2 ⊞ s2.2.2 = st.2.2) ∧ (s2.1 = st.1) ∧ (s2.2.1 = st.2.1) := by
  have hst1 := (OGMR.Theory.bridge_skorokhod_refill_then_slice_exact Q1 I b1 dt1 dt2 hQ1 hI hb1 h1 h2).2.2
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

private theorem foldl_stage2_min (xs : List ((Nat × Nat) × Stage2Choice))
    (seen : List ((Nat × Nat) × Stage2Choice)) (best : (Nat × Nat) × Stage2Choice)
    (hmem : best ∈ seen)
    (hmin : ∀ p ∈ seen, stage2KeyLt p.1 best.1 = false) :
    let res := xs.foldl (fun b cur => if stage2KeyLt cur.1 b.1 then cur else b) best
    res ∈ (seen ++ xs) ∧ ∀ p ∈ (seen ++ xs), stage2KeyLt p.1 res.1 = false := by
  induction xs generalizing seen best with
  | nil =>
    simp only [List.foldl_nil, List.append_nil]
    exact ⟨hmem, hmin⟩
  | cons cur rest ih =>
    simp only [List.foldl_cons]
    have hassoc : seen ++ (cur :: rest) = (seen ++ [cur]) ++ rest := by simp
    rw [hassoc]
    cases hlt : stage2KeyLt cur.1 best.1 with
    | true =>
      simp only [↓reduceIte]
      apply ih (seen ++ [cur]) cur
      · exact List.mem_append_right _ (List.Mem.head _)
      · intro p hp
        rw [List.mem_append, List.mem_singleton] at hp
        cases hp with
        | inl hs =>
          have hpb := hmin p hs
          unfold stage2KeyLt at hlt hpb ⊢
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt hpb ⊢
          omega
        | inr hc =>
          rw [hc]; unfold stage2KeyLt; simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih (seen ++ [cur]) best
      · exact List.mem_append_left _ hmem
      · intro p hp
        rw [List.mem_append, List.mem_singleton] at hp
        cases hp with
        | inl hs => exact hmin p hs
        | inr hc => rw [hc]; exact hlt

/-- During Stage 2, ready internal buffers (`IntBuf`) and open output channels (`OutCh`) advance in
strict **condensation-DAG causal rank order**:

1. **Strict inter-SCC rank increase**: across every positive-weight inter-SCC edge $(u \to v)$
   of any `CoreGraph` (`coreReach cg v u = false`), `coreTopoRank` strictly increases ($r(u) < r(v)$),
   so
   $$\text{rank}(\text{OutCh}(u)) = 2\,r(u) \;<\; \text{rank}(\text{IntBuf}(u \to v)) = 2\,r(u) + 1 \;<\; \text{rank}(\text{OutCh}(v)) = 2\,r(v)$$
   and every downstream edge from $v$ strictly follows $\text{IntBuf}(u \to v)$;
2. **Global minimum-key executable selection**: whenever `pickNextStage2Item` returns `some chosen`,
   `chosen` belongs to `stage2Candidates` and no other ready candidate has a strictly smaller
   `(rank, priority)` key, so ready upstream items strictly precede ready downstream items. -/
@[ogmr_unit runtimeLifecycle 20 lifecycle_pipeline "Causal Wave Ordering, Internal Queues, and Substep Precision"]
theorem stage2_causal_rank_strict_order {nM nC nCV : Nat}
    (cg : CoreGraph nM nC nCV) :
    (∀ (ce1 ce2 : CoreEdge nCV),
      ce1 ∈ cg.edges → (0 : Rat) < ce1.weight →
      coreReach cg ce1.toNode ce1.fromNode = false →
      ce2.fromNode = ce1.toNode →
      coreTopoRank cg ce1.fromNode < coreTopoRank cg ce1.toNode ∧
      coreNodeStage2Rank cg ce1.fromNode < coreEdgeStage2Rank cg ce1 ∧
      coreEdgeStage2Rank cg ce1 < coreNodeStage2Rank cg ce1.toNode ∧
      coreEdgeStage2Rank cg ce1 < coreEdgeStage2Rank cg ce2) ∧
    (∀ {Locus : Type} (r : RunState nM nC nCV Locus) (steppedEdges : List Nat) (chosen : Stage2Choice),
      pickNextStage2Item cg r steppedEdges = some chosen →
      ∃ kChosen, (kChosen, chosen) ∈ stage2Candidates cg r steppedEdges ∧
        ∀ kOther other, (kOther, other) ∈ stage2Candidates cg r steppedEdges →
          stage2KeyLt kOther kChosen = false) := by
  refine ⟨?_, ?_⟩
  · intro ce1 ce2 hmem hw hinter hchain
    have hlt := coreTopoRank_strict_lt_of_interScc_edge cg ce1 hmem hw hinter
    unfold coreNodeStage2Rank coreEdgeStage2Rank
    rw [hchain]
    omega
  · intro Locus r steppedEdges chosen hpick
    unfold pickNextStage2Item at hpick
    cases hcs : stage2Candidates cg r steppedEdges with
    | nil => rw [hcs] at hpick; cases hpick
    | cons first rest =>
      rw [hcs] at hpick
      injection hpick with hch
      have hres := foldl_stage2_min rest [first] first (List.Mem.head _) (fun p hp => by
        simp only [List.mem_singleton] at hp; rw [hp]; unfold stage2KeyLt; simp)
      simp only [List.singleton_append] at hres
      let final := rest.foldl (fun best cur => if stage2KeyLt cur.1 best.1 then cur else best) first
      refine ⟨final.1, ?_, ?_⟩
      · rw [← hch]; exact hres.1
      · intro kOther other hmem
        exact hres.2 (kOther, other) hmem

/-! ==========================================================================
    M3. FULL-ENGINE MULTI-MEASURE UNIT-RESCALING HOMOGENEITY (`m ↦ λ · m`)
    ========================================================================== -/

/-- Positive 1-homogeneity of `allocateEdges` & `allocateFlow`:
    scaling incoming measure `amt` by `λ` scales every allocated edge share and remainder by `λ`. -/
theorem allocate_homogeneous {nCV : Nat} (es : List (CoreEdge nCV)) (lam amt : Rat) :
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

/-- Under any uniform positive rational unit-rescaling factor $\lambda > 0$ ($m \mapsto \lambda m$),
Core's relative dust threshold, allocation/boundary operators (`allocateEdges`, `allocateFlow`,
`channelStep`), canonical rescaled adapter bridge (`scaleAdapter_pair`), and executable runtime
operations (`cancelRunCore`, `stepRunCore`, and multi-tick `runStepsCore`) are positively
1-homogeneous:

1. **Scale-invariant relative dust termination**: dimensionless `quantumEpsilon` thresholds
   ($\text{amount} < \varepsilon \cdot \text{refScale}$ for zero-latency cycles and
   $\text{rem} < \varepsilon \cdot \Theta_v$ for sub-threshold LIF decay tails) are strictly
   invariant under multiplying both sides by $\lambda > 0$;
2. **Core allocation and boundary operator 1-homogeneity**: `allocateEdges`, `allocateFlow`, and
   `channelStep` scale linearly by $\lambda$;
3. **Universal unit-rescaled adapter bridge**: any `ScaleInvariantMergeLoci` adapter forms a
   valid `AdapterScalePair` with its canonical rescaled counterpart `scaleAdapter λ adp`;
4. **Full-engine commutation (`cancelRunCore`, `stepRunCore`, `runStepsCore`)**: for any compiled
   lexicon, `CoreGraph`, `RunConfig` (both `FIXED` and `EXACT_SUBSTEP`), `AdapterScalePair adp1 adp2 λ`,
   equal initial worlds (`vr2.world = vr1.world`), $\lambda$-scaled initial run state
   (`vr2.run = scaleRunState λ vr1.run`), and any common duration $\Delta\tau$ or multi-tick
   schedule of `(worldUpdate, wakeList, dTau)`, executing `cancelRunCore`, `stepRunCore`, and
   `runStepsCore` on `scaleCoreGraph λ cg` yields the **identically equal** final `World` and
   **identically equal** $\lambda$-rescaled `RunState`. -/
@[ogmr_prop adapter_dimensional 20 "Whole-Engine Positive 1-Homogeneity and Scale-Invariant Dust Termination"]
theorem relative_quantumEpsilon_scale_invariant (lam : Rat) (hlam : (0 : Rat) < lam) :
    (∀ (a refScale qEps : Rat), (lam * a < qEps * (lam * refScale)) ↔ (a < qEps * refScale)) ∧
    (∀ {nCV : Nat} (es : List (CoreEdge nCV)) (amt : Rat),
      (allocateEdges es (lam * amt)).1 = (allocateEdges es amt).1.map (fun p => (p.1, lam * p.2)) ∧
      (allocateEdges es (lam * amt)).2 = lam * (allocateEdges es amt).2 ∧
      allocateFlow es (lam * amt) = (allocateFlow es amt).map (fun p => (p.1, lam * p.2))) ∧
    (∀ (Q dt w_flow consumed : Rat) (gains : List Rat) (B : Bandwidth Rat) (closing : Bool),
      let out := channelStep Q dt w_flow consumed gains B closing
      let outS := channelStep (lam * Q) dt w_flow (lam * consumed) gains (B.scale lam) closing
      outS.dq = lam * out.dq ∧ outS.q_after = lam * out.q_after ∧
      outS.mu_flow = lam * out.mu_flow ∧ outS.budget = lam * out.budget ∧
      outS.r_slice = lam * out.r_slice ∧
      outS.mu_matches = out.mu_matches.map (fun x => lam * x) ∧
      outS.mu_rest = lam * out.mu_rest ∧ outS.q_next = lam * out.q_next) ∧
    (∀ {nM nC : Nat} {W Locus : Type} (adp : Adapter nM nC W Locus),
      ScaleInvariantMergeLoci adp → AdapterScalePair adp (scaleAdapter lam adp) lam) ∧
    (∀ {nM nC nCV : Nat} (clex : CompiledLexicon nM nC) (cg : CoreGraph nM nC nCV)
      {W Locus : Type} [DecidableEq Locus] (adp1 adp2 : Adapter nM nC W Locus) (cfg : RunConfig),
      AdapterScalePair adp1 adp2 lam →
      ∀ (vr1 : VerifiedRun cg W Locus) (vr2 : VerifiedRun (scaleCoreGraph lam cg) W Locus),
        vr2.world = vr1.world → vr2.run = scaleRunState lam vr1.run →
        ((cancelRunCore (scaleCoreGraph lam cg) adp2 vr2).world =
            (cancelRunCore cg adp1 vr1).world ∧
          (cancelRunCore (scaleCoreGraph lam cg) adp2 vr2).run =
            scaleRunState lam (cancelRunCore cg adp1 vr1).run) ∧
        (∀ dTau : Rat,
          (stepRunCore clex (scaleCoreGraph lam cg) adp2 cfg vr2 dTau).world =
            (stepRunCore clex cg adp1 cfg vr1 dTau).world ∧
          (stepRunCore clex (scaleCoreGraph lam cg) adp2 cfg vr2 dTau).run =
            scaleRunState lam (stepRunCore clex cg adp1 cfg vr1 dTau).run) ∧
        (∀ schedule : List ((W → W) × List ChannelHandle × Rat),
          (runStepsCore clex (scaleCoreGraph lam cg) adp2 cfg vr2 schedule).world =
            (runStepsCore clex cg adp1 cfg vr1 schedule).world ∧
          (runStepsCore clex (scaleCoreGraph lam cg) adp2 cfg vr2 schedule).run =
            scaleRunState lam (runStepsCore clex cg adp1 cfg vr1 schedule).run)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a refScale qEps
    have hrhs : qEps * (lam * refScale) = lam * (qEps * refScale) := by
      rw [← Rat.mul_assoc, Rat.mul_comm qEps lam, Rat.mul_assoc]
    rw [hrhs]
    exact rat_mul_lt_mul_iff_left hlam
  · intro _ es amt
    exact allocate_homogeneous es lam amt
  · intro Q dt w_flow consumed gains B closing
    exact channelStep_scale gains B closing hlam
  · intro _ _ _ _ adp hmerge
    exact scaleAdapter_pair adp lam hlam hmerge
  · intro _ _ _ clex cg _ _ _ adp1 adp2 cfg hdim vr1 vr2 hw hr
    exact ⟨engine_cancelRunCore_scale_homogeneous cg adp1 adp2 lam hdim vr1 vr2 hw hr,
           fun dTau => engine_stepRunCore_scale_homogeneous clex cg adp1 adp2 cfg lam hlam hdim vr1 vr2 hw hr dTau,
           fun schedule => engine_runStepsCore_scale_homogeneous clex cg adp1 adp2 cfg lam hlam hdim schedule vr1 vr2 hw hr⟩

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

/-- Constructive witness showing that `dimensionlessUnboundAdapter` (using default `maxWeightLocus`)
simultaneously satisfies both `ScaleInvariantMergeLoci` and `DimensionallySoundUnbound` for arbitrary
measure-unbound concept signatures and rational passthrough fractions $k$. -/
@[ogmr_prop adapter_dimensional 10 "Constructive Witness for Scale-Invariant Merge and Unbound Concepts"]
theorem maxWeightLocus_and_unbound_scale_invariant {nM nC : Nat} {Locus : Type}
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
    M4. SINGLE-STEP PERSISTENT `OUT(NONE)` & JOINT CONTRACT SATISFIABILITY
    ========================================================================== -/

/-- Pure list of `ChannelHandle`s stepped by `vrFlushPersistentUnhandled`. -/
def flushedUnhandledChannels {nM nC nCV : Nat} {Locus : Type}
    (r : RunState nM nC nCV Locus) : List ChannelHandle :=
  r.unhandledChs.filterMap (fun u =>
    if !u.closed && decide (u.pendingAmt > (0 : Rat)) then some (mkCh r.contextId r.runId u.channelId) else none)

private theorem nodup_filterMap_mkCh {nM : Nat} {Locus : Type} (ctxId runId : Nat)
    (us : List (UnhandledChState nM Locus))
    (hnd : (us.map UnhandledChState.channelId).Nodup) :
    (us.filterMap (fun u =>
      if !u.closed && decide (u.pendingAmt > (0 : Rat)) then some (mkCh ctxId runId u.channelId) else none)).Nodup := by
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
by stream origin. This includes the unallocated REST of an immediately rejected continuous OUT.
A feed reuses its live channel ID and contributes the incoming active span clipped to the
available window. For an immediately rejected impulse, a positive REST spill instead emits
`openCh`, `stepCh` with the available window, and `closeCh(.depleted)` immediately.
At the end of Stage 2, `vrFlushPersistentUnhandled` steps each distinct open
positive-pending persistent channel **at most once per tick**
(`(flushedUnhandledChannels vr.run).Nodup`), preserves non-negativity across ticks, and drains every
open persistent channel to **exact zero** (`u.pendingAmt = 0`), regardless of the Adapter's `stepChannel` reply. -/
@[ogmr_unit runtimeLifecycle 50 lifecycle_firewall "Unrefusable Terminal Dissipation Sink, Status Guards, and Adversarial Clamping"]
theorem persistent_unhandled_at_most_one_step_per_tick {nM nC nCV : Nat}
    {cg : CoreGraph nM nC nCV} {W Locus : Type} [DecidableEq Locus]
    (adp : Adapter nM nC W Locus) (vr : VerifiedRun cg W Locus) :
    (flushedUnhandledChannels vr.run).Nodup ∧
    (∀ (w0 : W) (initLocus : Locus) (tag runId : Nat),
      UnhandledNonneg (createRunCore cg w0 initLocus tag runId).run) ∧
    (UnhandledNonneg (vrFlushPersistentUnhandled adp vr).run ∧
      ∀ u ∈ (vrFlushPersistentUnhandled adp vr).run.unhandledChs,
        !u.closed → u.pendingAmt = 0) ∧
    (∀ (clex : CompiledLexicon nM nC) (cfg : RunConfig) (dTau : Rat),
      UnhandledNonneg (stepRunCore clex cg adp cfg vr dTau).run) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold flushedUnhandledChannels
    have hndAll := vr.inv.2.2.2.2.2
    unfold allRunChannelIds at hndAll
    rw [List.nodup_append] at hndAll
    exact nodup_filterMap_mkCh vr.run.contextId vr.run.runId vr.run.unhandledChs hndAll.2.1
  · intro w0 initLocus tag runId u hu; cases hu
  · exact vrFlushPersistentUnhandled_exact_zero adp vr
  · intro clex cfg dTau
    exact engine_stepRunCore_preserves_unhandledNonneg clex cg adp cfg vr dTau

/-- A constructive satisfiability witness demonstrates that all static Lexicon and Graph rules
(`validateLexicon`, `validateGraph`, `CoreGraphValid`, `CoreGraphWellTyped`), dynamic runtime
invariants (`RunInv`, `ChannelIdInv`), and conceptual World-Adapter laws (`SymmetricMergeLoci`,
`ScaleInvariantMergeLoci`, `DimensionallySoundUnbound`) are simultaneously satisfiable, ruling out
vacuous or mutually contradictory requirements. -/
@[ogmr_prop adapter_boundary 20 "Joint Constructive Consistency of Core and World Contracts"]
theorem contract_joint_satisfiability_witnesses :
    ∃ (clex : CompiledLexicon 1 1) (g : FlowGraph 1 1 2) (adp : Adapter 1 1 Unit Unit),
      validateGraph clex g = true ∧
      CoreGraphValid (lowerGraph clex g) ∧
      CoreGraphWellTyped clex (lowerGraph clex g) ∧
      RunInv (lowerGraph clex g) (createRun clex g () () 0 1).run ∧
      ChannelIdInv (createRun clex g () () 0 1).run ∧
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
  have hsc := maxWeightLocus_and_unbound_scale_invariant (fun c => (clex.lexicon.concepts c).measure) () 1
  exact ⟨clex, g, adp, hv, lowerGraph_preserves_valid clex g hv, lowerGraph_wellTyped clex g hv,
         (createRun clex g () () 0 1).inv, engine_createRunCore_channelIdInv _ _ _ _ _, hsym, hsc.1, hsc.2⟩

end OGMR.MetaTheorems
