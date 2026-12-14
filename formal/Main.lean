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
  IO.println "ALL VERIFIED SCENARIOS & ENGINE ORACLE ASSERTIONS PASSED!"
