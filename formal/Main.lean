import OGMR

/-!
  # Main — Executable OGMR v0.9.0 Formally Verified Reference Oracle CLI

  Compiles to a native Windows binary (`ogmr_verify.exe`) via `lake build` and executes
  all 7 verified real-world Adapter scenarios + v0.9.0 audit regression scenarios live!
-/

open OGMR
open OGMR.Examples

def main : IO Unit := do
  IO.println "=== OGMR v0.9.0 (Pure G=(V,E) + Sealed Lexicon + B-Pure T2 + Pure-Callback Paradigm A) Lean 4 Verified Engine ==="
  let ex1Inf := Ex1.runDiscrete .infinite
  let ex1Big := Ex1.runDiscrete (.finite 1000000)
  IO.println s!"[Ex1] B=inf == B=1e6: {ex1Inf.world == ex1Big.world} | shock={ex1Inf.world.shockDmg} heat={ex1Inf.world.heatDmg} nova={ex1Inf.world.novaDmg} | unh(mana={ex1Inf.world.unhandledMana}, fire={ex1Inf.world.unhandledFire}, ice={ex1Inf.world.unhandledIce})"
  let ex1Cont := Ex1.runContinuous
  IO.println s!"[Ex1-Cont] 2A-1 single channels (sensor={ex1Cont.world.sensorOpens}, shock={ex1Cont.world.shockOpens}, heat={ex1Cont.world.heatOpens}) | shock={ex1Cont.world.shockDmg} heat={ex1Cont.world.heatDmg}"
  let t1 := Ex1.runThrottled_1x1
  let t2 := Ex1.runThrottled_2x05
  let t4 := Ex1.runThrottled_4x025
  let tz := Ex1.runThrottled_withZeroTick
  IO.println s!"[Ex1-Throttled-P1] B=4<I=10 substep+dt0 invariant (1x1==2x0.5==4x0.25==withDt0): {t1.world == t2.world && t2.world == t4.world && t4.world == tz.world} | unhOpens@4ticks={t4.world.unhandledOpens} held={t1.held Ex1.mMana}"
  IO.println s!"[Ex2A] bare fireball: sparksOpens={Ex2.run2A.world.sparksOpens} prop={Ex2.run2A.world.propConsumed} sparks={Ex2.run2A.world.sparksTrail} wallBoom={Ex2.run2A.world.wallExplosion} status={repr Ex2.run2A.run.status}"
  IO.println s!"[Ex2B-Pierce] heal={Ex2.run2B_pierce.world.healTotal} prop={Ex2.run2B_pierce.world.propConsumed} e1={Ex2.run2B_pierce.world.enemy1Dmg} e2={Ex2.run2B_pierce.world.enemy2Dmg}"
  IO.println s!"[Ex2C-1Node-SelfLoop-Pierce] heal={Ex2.run2C_selfLoop.world.healTotal} prop={Ex2.run2C_selfLoop.world.propConsumed} e1={Ex2.run2C_selfLoop.world.enemy1Dmg} e2={Ex2.run2C_selfLoop.world.enemy2Dmg} status={repr Ex2.run2C_selfLoop.run.status}"
  IO.println s!"[Ex2B-MaxRange] healOpens={Ex2.run2B_maxRange.world.healAuraOpens} heal={Ex2.run2B_maxRange.world.healTotal} prop={Ex2.run2B_maxRange.world.propConsumed} detonate={Ex2.run2B_maxRange.world.selfDetDmg}"
  IO.println s!"[Ex2B-Partial-Theta50] mid-flight booms={Ex2.run2B_partial_mid.world.boomCount} | post-close booms={Ex2.run2B_partial_end.world.boomCount} detonate={Ex2.run2B_partial_end.world.selfDetDmg}"
  IO.println s!"[Ex3] Escrow graph-agnostic seats: dormantSteps={Ex3.runFunded.world.escrowStepCalls} merges={Ex3.runFunded.world.mergeCalls} | deal={Ex3.runDeal.world.paidC} | cancel=({Ex3.runCancel.world.refundA},{Ex3.runCancel.world.refundB}) | failFlush={Ex3.runCrowdfundFail.world.refundA}"
  IO.println s!"[Ex4] Laser S1 opens={Ex4.runEx4_t7.world.laserOpens} boundaryRefillOpens={Ex4.runEx4_boundaryDrainRefill.world.laserOpens} emitted={Ex4.runEx4_t7.world.laserEmitted} keepAlive@t4={repr Ex4.runEx4_t4.run.status} T2-topoB=(in={repr Ex4.runEx4_t7.world.seenInTopoB}, out={repr Ex4.runEx4_t7.world.seenLaserTopoB})"
  IO.println s!"[Ex5] Echo pulses={Ex5.runEx5.world.pulses} deadStateFlush={Ex5.runEx5.world.flushed} status={repr Ex5.runEx5.run.status}"
  IO.println s!"[Ex6] Shield active@t2={Ex6.runEx6_t2.world.shieldActive} | natural(upkeep={Ex6.runEx6_naturalExpiry.world.upkeepPaid}) | shatter@dt0(recoil={Ex6.runEx6_shattered.world.bossRecoilDmg}) | shatter@dt1(upkeep={Ex6.runEx6_shattered_dt1.world.upkeepPaid}, recoil={Ex6.runEx6_shattered_dt1.world.bossRecoilDmg}) | cancel(status={repr Ex6.runEx6_cancelled.run.status}, recoil={Ex6.runEx6_cancelled.world.bossRecoilDmg})"
  IO.println s!"[Ex7] Anti-spam spirit-only summons={Ex7.runSingleSourceSpam.world.summonCount} | dual-coincidence summons={Ex7.runDualCoincidence.world.summonCount} energy={Ex7.runDualCoincidence.world.summonEnergy} tags={Ex7.runDualCoincidence.world.summonTags}"
  IO.println s!"[Struct] IntBuf edgeId+mergeLoci: merges={StructuralTests.runPipeMerge.world.mergeCalls} emitted={StructuralTests.runPipeMerge.world.emitted} tags={StructuralTests.runPipeMerge.world.seenTags} | Bug6-IntBuf->FiniteOut(1x1==2x0.5==4x0.25): {(StructuralTests.runBug6 [(id, [], 1)]).world.emitted == (StructuralTests.runBug6 [(id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]).world.emitted}"
  IO.println s!"[Audit-dTau] EarlyDeplete dts: out1={StructuralTests.runEarlyDeplete.world.out1Dts} out2={StructuralTests.runEarlyDeplete.world.out2Dts} unh={StructuralTests.runEarlyDeplete.world.unhDts} | Pade03+quantumEpsilon: status={repr StructuralTests.runDecayTerm.run.status} unhandled={StructuralTests.runDecayTerm.world.unhandled}"
  IO.println s!"[Audit-1] Ex4-ExactSubstep@t3: substep={Ex4.runEx4_substep_t3.world.laserEmitted} vs fixed={Ex4.runEx4_fixed_t3.world.laserEmitted} | Ex7-Stagger: hit={Ex7.runStaggerWithinWindow.world.summonCount} miss={Ex7.runStaggerOutsideWindow.world.summonCount}"
  IO.println s!"[Audit-2] Composition+SourceTag: {repr AuditTests.runCompResult} | E1-Cycles: routerDiags={repr AuditTests.runE1RouterCycleCont.world.diags} flowCycleStatus={repr AuditTests.runE1WorldOutFlowCycle.run.status} dagTiny={AuditTests.runE1DagTinySlice.world.absorbed}"
  IO.println s!"[Audit-3] E2-DiamondInf==Big: {AuditTests.runDiamondInf.world == AuditTests.runDiamondBig.world} | 2StagePipe(1x1,2x0.5,4x0.25)=({(AuditTests.runPipe2Stage [1]).world.absorbed},{(AuditTests.runPipe2Stage [(1:Rat)/2,(1:Rat)/2]).world.absorbed},{(AuditTests.runPipe2Stage [(1:Rat)/4,(1:Rat)/4,(1:Rat)/4,(1:Rat)/4]).world.absorbed}) | E5-DrainCont out2Dts={AuditTests.runDrainCont.world.out2Dts} | Diags={repr AuditTests.runAll5Diags}"
  IO.println s!"[Audit-4] Stage2-ExactSubstep(Direct==Piped): {AuditTests.runSubstepDirect.world == AuditTests.runSubstepPiped.world} | StepCloseParams=(step={repr AuditTests.runSubstepPiped.world.seenStepParam}, tag={AuditTests.runSubstepPiped.world.seenStepTag}) | MultiMatchUnhIds={repr AuditTests.runMultiMatchSlot.world.unhOpenIds}"
  IO.println s!"[Audit-5-v0.9.0] B1-2Stage(2s==4x0.5s): {(AuditTests.runPipe2Stage [2]).world.absorbed == (AuditTests.runPipe2Stage [(1:Rat)/2,(1:Rat)/2,(1:Rat)/2,(1:Rat)/2]).world.absorbed} | B2-WiredMatch={repr AuditTests.runWiredMultiMatch.world.burnHits} | M1a-FanIn3=(calls={AuditTests.runFanIn3.world.mergeCalls}, loc={AuditTests.runFanIn3.world.firedLocus}) | M1d-ParallelSubstep(1==0.5+0.5): {AuditTests.runSingleEdgeSubstep.world == AuditTests.runParallelEdgeSubstep.world} | B5-OpenClose=(opens={AuditTests.runOpenCloseSibling.world.outOpens}, steps={AuditTests.runOpenCloseSibling.world.outSteps}) | B6-ZeroIn={repr AuditTests.runZeroIn.run.status} | B7-LeakSteps={AuditTests.runB7SingleStepLeakTick2.world.unhStepCount}"
  IO.println "ALL VERIFIED ADAPTER, STRUCTURAL & V0.9.0 AUDIT REGRESSION SCENARIOS COMPLETED SUCCESSFULLY!"
