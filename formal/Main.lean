import OGMR

/-!
  # Main — Executable OGMR v0.9.0 Formally Verified Reference Oracle CLI

  Compiles to a native binary (`ogmr_verify`) via `lake build` and executes all 7 verified
  world-adapter scenarios plus engine regression checks with strict non-zero failure assertions.
-/

open OGMR
open OGMR.Examples

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"ORACLE ASSERTION FAILED: {label}"

open OGMR.ApiContract in
def r7ContextIsolation : Bool :=
  let make := fun n adp => do
    let p := ctxCreateRun (ctxEmpty none n) AuditTests.clex1
      (lowerGraph AuditTests.clex1 AuditTests.r6RestGraph) adp {} "p"
    let ctx ← (ctxStepRun p.1 p.2 1).toOption
    let h ← ctx.world
    pure (ctx, h)
  AuditTests.r7Contexts make ctxChannelGetRun (fun ctx h => ctxChannelWake ctx (some h))

theorem r7_context_isolation : r7ContextIsolation = true := by decide +kernel

open OGMR.ApiContract in
def r8StandaloneWake : Bool :=
  let make := fun adp => do
    let p := ctxCreateRun (ctxEmpty none 11) AuditTests.clex1
      (lowerGraph AuditTests.clex1 AuditTests.r6RestGraph) adp {} "p"
    let ctx ← (ctxStepRun p.1 p.2 1).toOption
    let h ← ctx.world
    pure (ctx, h)
  AuditTests.r8Wake make fun ctx h =>
    match ctxChannelWake ctx (some h) with
    | .ok next => next.runs.any fun e =>
      e.state.contextId == 11 && e.state.inChannels.any (·.woken)
    | .error _ => false

theorem r8_standalone_wake_context : r8StandaloneWake = true := by decide +kernel

def main : IO Unit := do
  IO.println "=== OGMR v0.9.0 Lean 4 Verified Reference Oracle ==="
  let ex1Inf := Ex1.runDiscrete .infinite
  let ex1Big := Ex1.runDiscrete (.finite 1000000)
  assertTrue "Ex1 B=inf == B=1e6" (ex1Inf.world == ex1Big.world)
  assertTrue "Ex1 finished & exact values" (ex1Inf.run.status == .finished && ex1Inf.world.shockDmg == 56 && ex1Inf.world.heatDmg == 14 && ex1Inf.world.novaDmg == 3)
  let ex1Cont := Ex1.runContinuous
  assertTrue "Ex1 continuous single channels" (ex1Cont.world.sensorOpens == 1 && ex1Cont.world.shockOpens == 1 && ex1Cont.world.heatOpens == 1)
  let t1 := Ex1.runThrottled_1x1
  let t2 := Ex1.runThrottled_2x05
  let t4 := Ex1.runThrottled_4x025
  let tz := Ex1.runThrottled_withZeroTick
  assertTrue "Ex1 throttled substep+dt0 invariance" (t1.world == t2.world && t2.world == t4.world && t4.world == tz.world && t1.held Ex1.mMana == 6)
  assertTrue "Ex2A bare fireball" (Ex2.run2A.run.status == .finished && Ex2.run2A.world.propConsumed == 9 && Ex2.run2A.world.sparksTrail == 4 && Ex2.run2A.world.wallExplosion == 87)
  assertTrue "Ex2B pierce" (Ex2.run2B_pierce.run.status == .finished && Ex2.run2B_pierce.world.enemy1Dmg == 36 && Ex2.run2B_pierce.world.enemy2Dmg == 44)
  assertTrue "Ex2C self-loop pierce" (Ex2.run2C_selfLoop.run.status == .finished && Ex2.run2C_selfLoop.world.enemy1Dmg == 36 && Ex2.run2C_selfLoop.world.enemy2Dmg == 44)
  assertTrue "Ex2B max-range & partial" (Ex2.run2B_maxRange.world.selfDetDmg == 70 && Ex2.run2B_partial_mid.world.boomCount == 0 && Ex2.run2B_partial_end.world.selfDetDmg == 50)
  assertTrue "Ex3 escrow dormant & settlements" (Ex3.runFunded.world.escrowStepCalls == 0 && Ex3.runDeal.world.paidC == 100 && Ex3.runCancel.world.refundA == 60 && Ex3.runCancel.world.refundB == 40 && Ex3.runCrowdfundFail.world.refundA == 60)
  assertTrue "Ex4 laser keep-alive & exactSubstep" (Ex4.runEx4_t4.run.status == .active && Ex4.runEx4_t7.world.laserOpens == 1 && Ex4.runEx4_t7.world.laserEmitted == 30 && Ex4.runEx4_substep_t3.world.laserEmitted < Ex4.runEx4_fixed_t3.world.laserEmitted)
  assertTrue "Ex5 echo feedback & dead-state flush" (Ex5.runEx5.run.status == .finished && Ex5.runEx5.world.pulses == [50, 5, 5, 5, 5, 5, 5, 5, 5, 5] && Ex5.runEx5.world.flushed == 5)
  assertTrue "Ex6 reversible shield" (Ex6.runEx6_naturalExpiry.world.upkeepPaid == 50 && Ex6.runEx6_shattered.world.bossRecoilDmg == 30 && Ex6.runEx6_shattered_dt1.world.bossRecoilDmg == 30 && Ex6.runEx6_cancelled.run.status == .cancelled && Ex6.runEx6_cancelled.world.bossRecoilDmg == 0)
  assertTrue "Ex7 anti-spam & coincidence" (Ex7.runSingleSourceSpam.world.summonCount == 0 && Ex7.runDualCoincidence.world.summonCount == 1 && Ex7.runStaggerWithinWindow.world.summonCount == 1 && Ex7.runStaggerOutsideWindow.world.summonCount == 0)
  assertTrue "Structural Bug6 & decay termination" ((StructuralTests.runBug6 [(id, [], 1)]).world.emitted == (StructuralTests.runBug6 [(id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]).world.emitted && StructuralTests.runDecayTerm.run.status == .finished && StructuralTests.runDecayTerm.world.unhandled == 1)
  assertTrue "Audit cycles, diamond, 2-stage pipe & substep" (AuditTests.runE1RouterCycleCont.world.diags == [] && AuditTests.runE1WorldOutFlowCycle.run.status == .finished && AuditTests.runE1DagTinySlice.world.absorbed == (1 : Rat) / 10000000 && AuditTests.runDiamondInf.world == AuditTests.runDiamondBig.world && (AuditTests.runPipe2Stage [1]).world.absorbed == (AuditTests.runPipe2Stage [(1:Rat)/4,(1:Rat)/4,(1:Rat)/4,(1:Rat)/4]).world.absorbed && AuditTests.runSubstepDirect.world == AuditTests.runSubstepPiped.world)
  assertTrue "Audit all 5 diagnostics" (AuditTests.runAll5Diags.length == 5)
  assertTrue "Audit open-close, zero-IN & single-step leak" (AuditTests.runOpenCloseSibling.world.outOpens == 2 && AuditTests.runOpenCloseSibling.world.outSteps == 1 && AuditTests.runZeroIn.run.status == .finished && AuditTests.runB7SingleStepLeakTick2.world.unhStepCount == 1)
  assertTrue "Audit Track1/3 regressions (T1-H1/H2/M4/M5/M6/M7/M8, T3-M8)" (
    AuditTests.runT1H1.world == (3 : Rat) / 2 &&
    AuditTests.runT1H1.held AuditTests.m0 == (3 : Rat) / 4 &&
    AuditTests.runT1H2Direct.world == [(1 : Rat) / 4] &&
    AuditTests.runT1H2Mixed.world == [(1 : Rat) / 4] &&
    validateGraph AuditTests.clex1 AuditTests.t1h2SameSccGraph &&
    AuditTests.runT1H2SameScc.world == [(1 : Rat) / 4] &&
    validateGraph AuditTests.clex1 AuditTests.t1r3UnequalWindowGraph &&
    AuditTests.runT1R3UnequalWindow.world == [(1 : Rat) / 4] &&
    validateGraph AuditTests.clex1 AuditTests.t1r4FeedbackUnequalWindowGraph &&
    AuditTests.runT1R4FeedbackUnequalWindow.world == [(1 : Rat) / 6] &&
    validateGraph AuditTests.clex1 AuditTests.t2r4InfLoopUnfedGraph &&
    topoOutBandwidth AuditTests.clex1 AuditTests.t2r4InfLoopUnfedGraph ⟨2, by omega⟩ == .finite 0 &&
    validateGraph AuditTests.clex1 AuditTests.t2r4InfLoopFedGraph &&
    topoOutBandwidth AuditTests.clex1 AuditTests.t2r4InfLoopFedGraph ⟨2, by omega⟩ == .finite 1 &&
    AuditTests.runT1M5.world == [(9 : Rat) / 10, (9 : Rat) / 100, (9 : Rat) / 1000, (9 : Rat) / 10000] &&
    AuditTests.runT1M6OpenReject.run.status == .finished &&
    AuditTests.runT1M6OpenReject.world.unhandled == 1 &&
    AuditTests.runT1M6OpenReject.world.diags == 0 &&
    AuditTests.runT1M6StepZero.run.status == .finished &&
    AuditTests.runT1M6StepZero.world.unhandled == 1 &&
    AuditTests.runT1M6StepZero.world.diags == 0 &&
    validateGraph AuditTests.clex1 AuditTests.t1m6RestFlowCycleGraph &&
    AuditTests.runT1M6RestFlowOpen.run.status == .finished &&
    AuditTests.runT1M6RestFlowOpen.world.unhandled == 1 &&
    AuditTests.runT1M6RestFlowOpen.world.diags == 0 &&
    AuditTests.runT1M6RestFlowStep.run.status == .finished &&
    AuditTests.runT1M6RestFlowStep.world.unhandled == 1 &&
    AuditTests.runT1M6RestFlowStep.world.diags == 0 &&
    AuditTests.runT1M6ZeroGainMatch.run.status == .finished &&
    AuditTests.runT1M6ZeroGainMatch.world.unhandled == 1 &&
    AuditTests.runT1M6ZeroGainMatch.world.diags == 0 &&
    AuditTests.runT1R3PosGainZeroBudget.run.status == .finished &&
    AuditTests.runT1R3PosGainZeroBudget.world.unhandled == 1 &&
    AuditTests.runT1R3PosGainZeroBudget.world.diags == 0 &&
    AuditTests.runT1R3ZeroWeightMergeCount == 0 &&
    validateGraph AuditTests.clex1 AuditTests.t1m4UnfedCyclicRouterGraph &&
    topoOutBandwidth AuditTests.clex1 AuditTests.t1m4UnfedCyclicRouterGraph ⟨2, by omega⟩ == .finite 0 &&
    AuditTests.runT1M7Order.world == ["openC", "closeC", "openU", "stepU", "closeU"] &&
    AuditTests.runT1M8Nary.world.mergeCalls == 1 &&
    AuditTests.runT1M8Nary.world.seenLocus == "L4" &&
    AuditTests.runT3M8.run.nodeAcc ⟨3, by omega⟩ == 0 &&
    AuditTests.runT3M8.world == 1)
  assertTrue "T1-R5-M1 prefix boundary" AuditTests.r5Horizon
  assertTrue "T1-R5-M2 active FLOW interval" AuditTests.r5Flow
  assertTrue "T1-R5-M2 overlapping FLOW intervals" AuditTests.r5Overlap
  assertTrue "T1-R5-M3 truncated pipe allowance" AuditTests.r5Pipe
  assertTrue "T3-R5-M1 subthreshold impulse" AuditTests.r5Impulse
  assertTrue "T3-R5-H3 single activation progress" AuditTests.r5Fuel
  assertTrue "T1-R6-H1 thresholded REST open rejection" (AuditTests.r6Rest true)
  assertTrue "T1-R6-H1 thresholded REST zero consumption" (AuditTests.r6Rest false)
  assertTrue "T1-R6-M1 pending upstream world action" AuditTests.r6Order
  assertTrue "T1-R6-M2 relay span" AuditTests.r6Relay
  assertTrue "T1-R6-M3 late pulse causality" AuditTests.r6Pipe
  assertTrue "T1-R6-M3 piecewise pipe discharge" AuditTests.r6PipeSlopes
  assertTrue "T1-R6-M4 retained callback token" OGMR.ApiContract.r6Contexts
  assertTrue "T1-R6-M5 final dust removal" AuditTests.r6Dust
  assertTrue "T1-R6-M6 parallel loop colors" AuditTests.r6Loops
  assertTrue "T1-R7-H1 fractional REST rejection and zero consumption" AuditTests.r7FractionalRest
  assertTrue "T1-R7-H1 mixed fresh retry" (AuditTests.r7Retry .fixed && AuditTests.r7Retry .exactSubstep)
  assertTrue "T1-R7-M1 finite relay depletion" AuditTests.r7FiniteRelay
  assertTrue "T1-R7-M2 disjoint relay and router control" AuditTests.r7Disjoint
  assertTrue "T1-R7-M3 FLOW REST MATCH intervals" AuditTests.r7OpenExits
  assertTrue "T1-R7-M4 Stage-0 fuel resumption in both edge orders" AuditTests.r7Stage0
  assertTrue "T1-R7-M5 context ownership and foreign wake" r7ContextIsolation
  assertTrue "T1-R7-M6 materialized 16-router chain" AuditTests.r7Chain
  assertTrue "T1-R8-H1 reconverging REST histories" AuditTests.r8ReconvergingRest
  assertTrue "T1-R8-H2 unit MATCH self-loop" AuditTests.r8MatchSelf
  assertTrue "T1-R8-H2 alternating MATCH cycle" AuditTests.r8MatchCycle
  assertTrue "T1-R8-H2 progressing Unit-locus MATCH chain" AuditTests.r8MatchChain
  assertTrue "T1-R8-H2 distinct-locus MATCH mirror" AuditTests.r8MatchMirror
  assertTrue "T1-R8-M1 separated FLOW, REST and MATCH intervals" AuditTests.r8SeparatedExits
  assertTrue "T1-R8-M1 final discharge endpoint" AuditTests.r8Backlog
  assertTrue "T1-R8-M2 standalone and contextual wake ownership" r8StandaloneWake
  assertTrue "T1-R9-H1 fractional MATCH with REST" AuditTests.r9FractionalMatchRest
  assertTrue "T1-R9-H1 half-weight FLOW with unit MATCH" AuditTests.r9FractionalFlowMatch
  assertTrue "T1-R9-M1 continuous carry support" AuditTests.r9CarrySupport
  assertTrue "T1-R9-M1 unfed FLOW, REST and MATCH across tick subdivision" AuditTests.r9UnfedExits
  assertTrue "T1-R9-M2 continuous REST on immediate rejection" AuditTests.r9OpenStream
  assertTrue "T1-R9-M2 discrete REST on immediate rejection" AuditTests.r9OpenImpulse
  assertTrue "T1-R9-H1 open A to B, MATCH at A and REST at B" (AuditTests.r10OpenLoop .rest)
  assertTrue "T1-R9-H1 open A to B, FLOW at B and MATCH at A" (AuditTests.r10OpenLoop .flow)
  assertTrue "T1-R10-M1 depleted MATCH spill duration" (AuditTests.r10ClosingSpill true false)
  assertTrue "T1-R10-M1 world-closed MATCH spill duration" (AuditTests.r10ClosingSpill true true)
  assertTrue "T1-R10-M1 depleted REST spill duration" (AuditTests.r10ClosingSpill false false)
  assertTrue "T1-R10-M1 world-closed REST spill duration" (AuditTests.r10ClosingSpill false true)
  assertTrue "T1-R10-M2 rejected stream reuses terminal ID" AuditTests.r10RejectReuse
  assertTrue "T1-R10-M2 rejected finite pipe clips terminal duration" (AuditTests.r10RejectSingle true)
  assertTrue "T1-R10-M2 rejected impulse emits terminal triple" (AuditTests.r10RejectSingle false)
  assertTrue "T1-R11-H1 mixed firing with immediate REST" (AuditTests.r11MixedRetry true false)
  assertTrue "T1-R11-H1 mixed firing with stepped REST" (AuditTests.r11MixedRetry false false)
  assertTrue "T1-R11-H1 mixed firing with unit MATCH" (AuditTests.r11MixedRetry false true)
  assertTrue "T1-R11-M1 router and rejected REST duration" (AuditTests.r11RouterSplit)
  assertTrue "T1-R11-M1 router dust duration" (AuditTests.r11RouterDust)
  assertTrue "T1-R11-M1 two conversion loss durations" (AuditTests.r11ConversionLoss)
  assertTrue "T1-R11-M2 blocked REST duration" (AuditTests.r11BlockedSingle true false)
  assertTrue "T1-R11-M2 blocked MATCH duration" (AuditTests.r11BlockedSingle true true)
  assertTrue "T1-R11-M2 blocked REST channel reuse" (AuditTests.r11BlockedReuse false)
  assertTrue "T1-R11-M2 blocked MATCH channel reuse" (AuditTests.r11BlockedReuse true)
  assertTrue "T1-R11-M2 blocked impulse triples" (AuditTests.r11BlockedSingle false false && AuditTests.r11BlockedSingle false true)
  assertTrue "T1-R12-M1 parallel OUT edges preserve eligible shares and separate cycle dust" AuditTests.r12CycleDust
  assertTrue "T1-R12-M1 parallel OUT edges preserve absorption at default epsilon" AuditTests.r12DefaultDust
  IO.println "ALL VERIFIED SCENARIOS & ENGINE ORACLE ASSERTIONS PASSED!"
