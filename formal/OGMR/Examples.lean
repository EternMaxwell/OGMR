import OGMR.Field
import OGMR.Channel
import OGMR.Lexicon
import OGMR.Ledger
import OGMR.Graph
import OGMR.Adapter
import OGMR.Engine

/-!
  # OGMR.Examples — End-to-End Formal Verification of All 7 Real World Adapters + v0.9.0 Audit Regressions

  Pure `G = (V, E)` graphs with:
  - Sealed `CompiledLexicon` (`compileLexiconChecked`, N1+2A separate Measure/Concept unique names),
  - Auto `IN` (`conceptId = none ∧ inDegree = 0`) + Auto `OUT` (`conceptId = some c`) carrying 1-based `nodeId`,
  - Strict 3A parameter arity (`conceptId = none → params = []`, `some c → params.length = c.params.length`),
  - B-Pure + unit-consistent T2 `topologyBandwidth`,
  - Zero-callback `createRun` + payload-free `wakeChannel` + Stage-0 `dTau = 0, budget = 0` pure control callbacks,
  - Full regression suite for BUG-1..9, strengthened `RunInv` (`RunNonneg + ClosedOutZeroQ`), and contractive cycle dust flush!
-/

namespace OGMR.Examples
open OGMR

/-! ==========================================================================
    EXAMPLE 1: WetSensor + HeatResist + Nova + Multi-Hop APSP (`fire→mana→ice`)
    ========================================================================== -/

namespace Ex1

def mMana : Fin 3 := ⟨0, by omega⟩
def mFire : Fin 3 := ⟨1, by omega⟩
def mIce  : Fin 3 := ⟨2, by omega⟩

def cSensorWet : Fin 4 := ⟨0, by omega⟩
def cShock     : Fin 4 := ⟨1, by omega⟩
def cHeat      : Fin 4 := ⟨2, by omega⟩
def cNova      : Fin 4 := ⟨3, by omega⟩

def lex : Lexicon 3 4 where
  measureNames := fun i => match i.val with | 0 => "mana" | 1 => "fire" | _ => "ice"
  converts := [
    { u := mMana, v := mIce,  rate := (4 : Rat) / 5, loss := (1 : Rat) / 10 },
    { u := mMana, v := mFire, rate := (4 : Rat) / 5, loss := (1 : Rat) / 10 },
    { u := mFire, v := mMana, rate := (1 : Rat) / 2, loss := (3 : Rat) / 10 }
  ]
  concepts := fun i => match i.val with
    | 0 => { name := "sensor_wet", measure := some mMana }
    | 1 => { name := "shock",      measure := some mIce }
    | 2 => { name := "heat",       measure := some mFire }
    | _ => { name := "nova",       measure := some mIce }

def clex : CompiledLexicon 3 4 := compileLexiconChecked lex

theorem lex_valid : validateLexicon lex = true := clex.valid

theorem apsp_fire_to_ice_exact :
    (clex.routes mFire mIce).map (fun r => (r.rateProd, r.hops)) = some ((2 : Rat) / 5, 2) := by
  decide +kernel

def nIn     : Fin 5 := ⟨0, by omega⟩
def nSensor : Fin 5 := ⟨1, by omega⟩
def nShock  : Fin 5 := ⟨2, by omega⟩
def nHeat   : Fin 5 := ⟨3, by omega⟩
def nNova   : Fin 5 := ⟨4, by omega⟩

/-- ONE single B-Pure graph runs ALL FOUR modes (discrete `∞`, discrete `10^6`, continuous `10/s`,
    and throttled `B_sensor = 4/s` + `dt = 0`) because Adapter decides `B_eff` at `openChannel`! -/
def graph : FlowGraph 3 4 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := mMana, conceptId := none }            -- Auto IN (mana)
    | 1 => { measure := mMana, conceptId := some cSensorWet } -- Auto OUT
    | 2 => { measure := mIce,  conceptId := some cShock }     -- Auto OUT
    | 3 => { measure := mFire, conceptId := some cHeat }      -- Auto OUT
    | _ => { measure := mIce,  conceptId := some cNova }      -- Auto OUT
  edges := [
    { fromNode := nIn,     toNode := nSensor, weight := 1, bandwidth := .infinite },
    { fromNode := nSensor, toNode := nShock,  exit := some .match_, weight := 1, bandwidth := .infinite },
    { fromNode := nSensor, toNode := nHeat,   exit := some .rest,   weight := 1, bandwidth := .infinite },
    { fromNode := nHeat,   toNode := nNova,   exit := some .rest,   weight := 1, bandwidth := .infinite }
  ]

theorem graph_valid : validateGraph clex graph = true := by decide +kernel

structure MagicWorld where
  shockDmg       : Rat := 0
  heatDmg        : Rat := 0
  novaDmg        : Rat := 0
  unhandledMana  : Rat := 0
  unhandledFire  : Rat := 0
  unhandledIce   : Rat := 0
  sensorOpens    : Nat := 0
  shockOpens     : Nat := 0
  heatOpens      : Nat := 0
  unhandledOpens : Nat := 0
  deriving DecidableEq, Repr

/-- Real World Adapter for Example 1 (`wetness = 7/10`, `heatResistCap = 14`, `novaCap = 3`). -/
def magicAdapter (inB sensorB : Bandwidth Rat) (downB : Bandwidth Rat := sensorB)
    (discretePulse : Bool := true) : Adapter 3 4 MagicWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := inB })
    | .out, some c =>
      if c = cSensorWet then ({ w with sensorOpens := w.sensorOpens + 1 }, { effectiveB := sensorB })
      else if c = cShock then ({ w with shockOpens := w.shockOpens + 1 }, { effectiveB := downB })
      else if c = cHeat then ({ w with heatOpens := w.heatOpens + 1 }, { effectiveB := downB })
      else (w, { effectiveB := downB })
    | .out, none => ({ w with unhandledOpens := w.unhandledOpens + 1 }, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ =>
      if discretePulse then (w, { amount := 100, shouldClose := true })
      else (w, { amount := bud })
    | .out, some c =>
      if c = cSensorWet then
        (w, { amount := 0, matchList := [{ hitLocus := "wet_target", gain := (7 : Rat) / 10 }] })
      else if c = cShock then
        ({ w with shockDmg := w.shockDmg + bud }, { amount := bud })
      else if c = cHeat then
        let absorbed := if bud ≤ 14 then bud else 14
        ({ w with heatDmg := w.heatDmg + absorbed }, { amount := absorbed })
      else if c = cNova then
        let absorbed := if bud ≤ 3 then bud else 3
        ({ w with novaDmg := w.novaDmg + absorbed }, { amount := absorbed })
      else (w, {})
    | .out, none =>
      let w' :=
        if info.measureId = mMana then { w with unhandledMana := w.unhandledMana + bud }
        else if info.measureId = mFire then { w with unhandledFire := w.unhandledFire + bud }
        else { w with unhandledIce := w.unhandledIce + bud }
      (w', {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => "empty")

def runDiscrete (sensorB : Bandwidth Rat) :=
  let adp := magicAdapter .infinite sensorB sensorB true
  let vr0 := createRun clex graph ({} : MagicWorld) "caster"
  stepRun clex graph adp {} vr0 1

theorem ex1_inf_equals_bigB_and_exact :
    let resInf := runDiscrete .infinite
    let resBig := runDiscrete (.finite 1000000)
    resInf.world = resBig.world ∧
    resInf.run.status = .finished ∧
    resBig.run.status = .finished ∧
    resInf.world.shockDmg = 56 ∧
    resInf.world.heatDmg = 14 ∧
    resInf.world.novaDmg = 3 ∧
    resInf.world.unhandledMana = (21 : Rat) / 2 ∧
    resInf.world.unhandledFire = 3 ∧
    resInf.world.unhandledIce = 1 ∧
    (resInf.run.ledger mMana).inflow = 100 ∧
    (resInf.run.ledger mMana).convIn = 5 ∧
    (resInf.run.ledger mFire).convIn = 24 ∧
    (resInf.run.ledger mIce).convIn = 60 ∧
    (resInf.run.ledger mMana).held = 0 ∧
    (resInf.run.ledger mFire).held = 0 ∧
    (resInf.run.ledger mIce).held = 0 := by
  decide +kernel

def runContinuous :=
  let adp := magicAdapter (.finite 10) .infinite .infinite false
  let vr0 := createRun clex graph ({} : MagicWorld) "caster"
  runSteps clex graph adp {} vr0 [(id, [], (1 : Rat) / 2), (id, [], (1 : Rat) / 2)]

theorem ex1_continuous_2a1_verified :
    let res := runContinuous
    res.run.status = .active ∧
    res.world.sensorOpens = 1 ∧
    res.world.shockOpens = 1 ∧
    res.world.heatOpens = 1 ∧
    res.world.shockDmg = (28 : Rat) / 5 ∧
    res.world.heatDmg = (12 : Rat) / 5 ∧
    res.world.unhandledMana = 1 := by
  decide +kernel

def runThrottled (sched : List ((MagicWorld → MagicWorld) × List Nat × Rat)) :=
  let adp := magicAdapter (.finite 10) (.finite 4) .infinite false
  let vr0 := createRun clex graph ({} : MagicWorld) "caster"
  runSteps clex graph adp {} vr0 sched

def runThrottled_1x1   := runThrottled [(id, [], 1)]
def runThrottled_2x05  := runThrottled [(id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]
def runThrottled_4x025 := runThrottled [(id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4)]

theorem ex1_throttled_sensor_p1_substep_invariant :
    runThrottled_1x1.world = runThrottled_2x05.world ∧
    runThrottled_2x05.world = runThrottled_4x025.world ∧
    runThrottled_1x1.world.sensorOpens = 1 ∧
    runThrottled_1x1.world.shockOpens = 1 ∧
    runThrottled_1x1.world.heatOpens = 1 ∧
    runThrottled_4x025.world.unhandledOpens = 2 ∧
    runThrottled_1x1.world.shockDmg = (56 : Rat) / 25 ∧
    runThrottled_1x1.world.heatDmg = (24 : Rat) / 25 ∧
    runThrottled_1x1.world.unhandledMana = (2 : Rat) / 5 ∧
    (runThrottled_1x1.run.ledger mMana).held = 6 ∧
    (runThrottled_2x05.run.ledger mMana).held = 6 ∧
    (runThrottled_4x025.run.ledger mMana).held = 6 := by
  decide +kernel

def runThrottled_withZeroTick :=
  runThrottled [(id, [], (1:Rat)/2), (id, [], 0), (id, [], (1:Rat)/2)]

theorem ex1_dt_zero_preserves_continuous_channels :
    runThrottled_withZeroTick.world = runThrottled_1x1.world ∧
    runThrottled_withZeroTick.world.sensorOpens = 1 ∧
    runThrottled_withZeroTick.world.shockOpens = 1 ∧
    runThrottled_withZeroTick.world.heatOpens = 1 ∧
    runThrottled_withZeroTick.world.unhandledOpens = 2 ∧
    (runThrottled_withZeroTick.run.ledger mMana).held = 6 := by
  decide +kernel

end Ex1

/-! ==========================================================================
    EXAMPLE 2: Ballistic Fireball Carrier (2A Bare / 2B Pierce / 2C Self-Loop / 2B MaxRange / Partial)
    ========================================================================== -/

namespace Ex2

def mFire : Fin 1 := ⟨0, by omega⟩

def cBallistic : Fin 3 := ⟨0, by omega⟩
def cHealAura  : Fin 3 := ⟨1, by omega⟩
def cBoom      : Fin 3 := ⟨2, by omega⟩

def lex : Lexicon 1 3 where
  measureNames := fun _ => "fire"
  converts := []
  concepts := fun i => match i.val with
    | 0 => { name := "ballistic", measure := some mFire, params := [{ lo := 1, hi := 100 }, { lo := 1, hi := 1000 }] }
    | 1 => { name := "heal_aura", measure := some mFire }
    | _ => { name := "boom",      measure := some mFire }

def clex : CompiledLexicon 1 3 := compileLexiconChecked lex

inductive BallTag where | flight | wall | enemy1 | enemy2 | maxRange deriving DecidableEq, Repr

structure BallLocus where
  pos  : Rat
  dist : Rat
  tag  : BallTag
  deriving DecidableEq, Repr

inductive Scenario2 where | bare2A | pierce2B | maxRange2B | partialThresh2B deriving DecidableEq

structure PhysicsWorld where
  propConsumed  : Rat := 0
  healTotal     : Rat := 0
  enemy1Dmg     : Rat := 0
  enemy2Dmg     : Rat := 0
  selfDetDmg    : Rat := 0
  sparksTrail   : Rat := 0
  wallExplosion : Rat := 0
  boomCount     : Nat := 0
  ballClosed    : Nat := 0
  sparksOpens   : Nat := 0
  healAuraOpens : Nat := 0
  deriving DecidableEq, Repr

def graph2A : FlowGraph 1 3 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, conceptId := none } -- Auto IN
    | _ => { measure := mFire, conceptId := some cBallistic, params := [20, 60] } -- Auto OUT
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def graph2B (boomTheta boomLeak : Rat) : FlowGraph 1 3 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, conceptId := none }
    | 1 => { measure := mFire, conceptId := some cBallistic, params := [20, 60] }
    | 2 => { measure := mFire, conceptId := some cHealAura }
    | _ => { measure := mFire, threshold := boomTheta, leak := boomLeak, conceptId := some cBoom }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .flow,   weight := (2 : Rat) / 5, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨3, by omega⟩, exit := some .match_, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨3, by omega⟩, exit := some .rest,   weight := 1, bandwidth := .infinite }
  ]

def graph2B_pierce : FlowGraph 1 3 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, conceptId := none }
    | 1 => { measure := mFire, conceptId := some cBallistic, params := [20, 60] }
    | 2 => { measure := mFire, conceptId := some cHealAura }
    | 3 => { measure := mFire, conceptId := some cBoom }
    | _ => { measure := mFire, conceptId := some cBallistic, params := [20, 60] }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .flow,   weight := (2 : Rat) / 5, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨3, by omega⟩, exit := some .match_, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨4, by omega⟩, exit := some .rest,   weight := 1, bandwidth := .infinite },
    { fromNode := ⟨4, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .flow,   weight := (2 : Rat) / 5, bandwidth := .infinite },
    { fromNode := ⟨4, by omega⟩, toNode := ⟨3, by omega⟩, exit := some .match_, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨4, by omega⟩, toNode := ⟨3, by omega⟩, exit := some .rest,   weight := 1, bandwidth := .infinite }
  ]

def graph2C_selfLoopPierce : FlowGraph 1 3 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, conceptId := none }
    | 1 => { measure := mFire, conceptId := some cBallistic, params := [20, 60] }
    | 2 => { measure := mFire, conceptId := some cHealAura }
    | _ => { measure := mFire, conceptId := some cBoom }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .flow,   weight := (2 : Rat) / 5, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨3, by omega⟩, exit := some .match_, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, exit := some .rest,   weight := 1, bandwidth := .infinite }
  ]

theorem graphs2_valid :
    validateGraph clex graph2A = true ∧
    validateGraph clex graph2B_pierce = true ∧
    validateGraph clex graph2C_selfLoopPierce = true ∧
    validateGraph clex (graph2B 0 0) = true ∧
    validateGraph clex (graph2B 50 ((1 : Rat) / 2)) = true := by decide +kernel

def physicsAdapter (sc : Scenario2) : Adapter 1 3 PhysicsWorld BallLocus where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .infinite })
    | .out, some c =>
      if c = cBallistic then (w, { effectiveB := .finite 10 })
      else if c = cHealAura then ({ w with healAuraOpens := w.healAuraOpens + 1 }, { effectiveB := .infinite })
      else (w, { effectiveB := .infinite })
    | .out, none =>
      if info.locus.tag != .wall then ({ w with sparksOpens := w.sparksOpens + 1 }, { effectiveB := .infinite })
      else (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 100, shouldClose := true })
    | .out, some c =>
      if c = cBallistic then
        let newPos := info.locus.pos + 20 * info.dTau
        let newDist := info.locus.dist + 20 * info.dTau
        let propRate : Rat := match sc with | .partialThresh2B => 2 | _ => 6
        let cons := propRate * info.dTau
        let w1 := { w with propConsumed := w.propConsumed + cons }
        let locNew : BallLocus := { pos := newPos, dist := newDist, tag := .flight }
        match sc with
        | .bare2A =>
          if newDist ≥ 30 then
            let hitLoc : BallLocus := { pos := 30, dist := 30, tag := .wall }
            (w1, { amount := cons, newLocus := some hitLoc, matchList := [{ hitLocus := hitLoc, gain := 1 }], shouldClose := true })
          else (w1, { amount := cons, newLocus := some locNew })
        | .pierce2B =>
          if newDist = 20 then
            let h1 : BallLocus := { pos := 20, dist := 20, tag := .enemy1 }
            (w1, { amount := cons, newLocus := some locNew, matchList := [{ hitLocus := h1, gain := (2 : Rat) / 5 }], shouldClose := true })
          else if newDist = 40 then
            let h2 : BallLocus := { pos := 40, dist := 40, tag := .enemy2 }
            (w1, { amount := cons, newLocus := some h2, matchList := [{ hitLocus := h2, gain := 1 }], shouldClose := true })
          else (w1, { amount := cons, newLocus := some locNew })
        | .maxRange2B | .partialThresh2B =>
          if newDist ≥ 60 then
            let endLoc : BallLocus := { pos := 60, dist := 60, tag := .maxRange }
            (w1, { amount := cons, newLocus := some endLoc, shouldClose := true })
          else (w1, { amount := cons, newLocus := some locNew })
      else if c = cHealAura then
        ({ w with healTotal := w.healTotal + bud }, { amount := bud })
      else if c = cBoom then
        let w1 := match info.locus.tag with
          | .enemy1 => { w with enemy1Dmg := w.enemy1Dmg + bud, boomCount := w.boomCount + 1 }
          | .enemy2 => { w with enemy2Dmg := w.enemy2Dmg + bud, boomCount := w.boomCount + 1 }
          | _       => { w with selfDetDmg := w.selfDetDmg + bud, boomCount := w.boomCount + 1 }
        (w1, { amount := bud })
      else (w, {})
    | .out, none =>
      let w' := match info.locus.tag with
        | .wall => { w with wallExplosion := w.wallExplosion + bud }
        | _     => { w with sparksTrail := w.sparksTrail + bud }
      (w', {})
  closeChannel := fun w info =>
    if info.conceptId = some cBallistic then { w with ballClosed := w.ballClosed + 1 } else w
  mergeLoci := fun w xs =>
    match xs.find? (fun p => p.1.tag = .maxRange) with
    | some p => (w, p.1)
    | none => (w, match xs with | (l, _) :: _ => l | [] => { pos := 0, dist := 0, tag := .flight })

def initLoc : BallLocus := { pos := 0, dist := 0, tag := .flight }

def run2A :=
  let adp := physicsAdapter .bare2A
  let vr0 := createRun clex graph2A ({} : PhysicsWorld) initLoc
  runSteps clex graph2A adp {} vr0 [(id, [], 0), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]

theorem ex2a_bare_fireball_verified :
    let res := run2A
    res.run.status = .finished ∧
    res.world.ballClosed = 1 ∧
    res.world.sparksOpens = 1 ∧
    res.world.propConsumed = 9 ∧
    res.world.sparksTrail = 4 ∧
    res.world.wallExplosion = 87 ∧
    res.world.propConsumed + res.world.sparksTrail + res.world.wallExplosion = 100 := by
  decide +kernel

def run2B_pierce :=
  let adp := physicsAdapter .pierce2B
  let vr0 := createRun clex graph2B_pierce ({} : PhysicsWorld) initLoc
  runSteps clex graph2B_pierce adp {} vr0 [(id, [], 0), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]

theorem ex2b_piercing_verified :
    let res := run2B_pierce
    res.run.status = .finished ∧
    res.world.ballClosed = 2 ∧
    res.world.healTotal = 8 ∧
    res.world.propConsumed = 12 ∧
    res.world.enemy1Dmg = 36 ∧
    res.world.enemy2Dmg = 44 ∧
    res.world.healTotal + res.world.propConsumed + res.world.enemy1Dmg + res.world.enemy2Dmg = 100 := by
  decide +kernel

def run2C_selfLoop :=
  let adp := physicsAdapter .pierce2B
  let vr0 := createRun clex graph2C_selfLoopPierce ({} : PhysicsWorld) initLoc
  runSteps clex graph2C_selfLoopPierce adp {} vr0 [(id, [], 0), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]

theorem ex2c_selfloop_piercing_verified :
    let res := run2C_selfLoop
    res.run.status = .finished ∧
    res.world.ballClosed = 2 ∧
    res.world.healTotal = 8 ∧
    res.world.propConsumed = 12 ∧
    res.world.enemy1Dmg = 36 ∧
    res.world.enemy2Dmg = 44 ∧
    res.world.healTotal + res.world.propConsumed + res.world.enemy1Dmg + res.world.enemy2Dmg = 100 := by
  decide +kernel

def run2B_maxRange :=
  let g := graph2B 0 0
  let adp := physicsAdapter .maxRange2B
  let vr0 := createRun clex g ({} : PhysicsWorld) initLoc
  runSteps clex g adp {} vr0 [(id, [], 0), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]

theorem ex2b_maxrange_verified :
    let res := run2B_maxRange
    res.run.status = .finished ∧
    res.world.healAuraOpens = 1 ∧
    res.world.healTotal = 12 ∧
    res.world.propConsumed = 18 ∧
    res.world.selfDetDmg = 70 ∧
    res.world.healTotal + res.world.propConsumed + res.world.selfDetDmg = 100 := by
  decide +kernel

def run2B_partial_mid :=
  let g := graph2B 50 ((1 : Rat) / 2)
  let adp := physicsAdapter .partialThresh2B
  let vr0 := createRun clex g ({} : PhysicsWorld) initLoc
  runSteps clex g adp {} vr0 [(id, [], 0), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]

def run2B_partial_end :=
  let g := graph2B 50 ((1 : Rat) / 2)
  let adp := physicsAdapter .partialThresh2B
  stepRun clex g adp {} run2B_partial_mid ((1:Rat)/2)

theorem ex2b_partial_threshold_verified :
    run2B_partial_mid.world.boomCount = 0 ∧
    run2B_partial_end.world.boomCount = 1 ∧
    run2B_partial_end.world.selfDetDmg = 50 ∧
    run2B_partial_end.world.healTotal = 12 ∧
    run2B_partial_end.world.propConsumed = 6 ∧
    (run2B_partial_end.run.ledger mFire).inflow = 100 ∧
    (run2B_partial_end.run.ledger mFire).absorbed = 68 := by
  decide +kernel

end Ex2

/-! ==========================================================================
    EXAMPLE 3: Economy Escrow Contract (2 Auto-IN Buyers Disambiguated by `nodeId`!)
    ========================================================================== -/

namespace Ex3

def mGold : Fin 1 := ⟨0, by omega⟩
def cEscrow : Fin 2 := ⟨0, by omega⟩
def cPay    : Fin 2 := ⟨1, by omega⟩

def lex : Lexicon 1 2 where
  measureNames := fun _ => "gold"
  converts := []
  concepts := fun i => match i.val with
    | 0 => { name := "escrow", measure := some mGold }
    | _ => { name := "pay",    measure := some mGold }

def clex : CompiledLexicon 1 2 := compileLexiconChecked lex

def nBuyerA : Fin 5 := ⟨0, by omega⟩
def nBuyerB : Fin 5 := ⟨1, by omega⟩

/-- Two pure internal routers (`nBuyerA`, `nBuyerB`, `inDeg = 0`) automatically open 2 independent `gold` `IN` channels,
    disambiguated cleanly by `openInfo.nodeId` (`surfaceNodeId nBuyerA` vs `surfaceNodeId nBuyerB`, ZERO `channelId` hardcoding!). -/
def graph : FlowGraph 1 2 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := mGold, conceptId := none }                            -- nBuyerA (Auto IN #1, nodeId = 1)
    | 1 => { measure := mGold, conceptId := none }                            -- nBuyerB (Auto IN #2, nodeId = 2)
    | 2 => { measure := mGold, threshold := 100, leak := 0, conceptId := none } -- N_Pool
    | 3 => { measure := mGold, conceptId := some cEscrow }                    -- N_Escrow (Auto OUT)
    | _ => { measure := mGold, conceptId := some cPay }                       -- N_Pay (Auto OUT)
  edges := [
    { fromNode := nBuyerA, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := nBuyerB, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨3, by omega⟩, toNode := ⟨4, by omega⟩, exit := some .match_, weight := 1, bandwidth := .infinite }
  ]

theorem graph_valid : validateGraph clex graph = true := by decide +kernel

structure EscrowLocus where
  shares : List (String × Rat)
  deriving DecidableEq, Repr

inductive EscrowAction where | deal | cancel deriving DecidableEq, Repr

structure EconomyWorld where
  paidC           : Rat := 0
  refundA         : Rat := 0
  refundB         : Rat := 0
  buyerAChId      : Nat := 0
  buyerBChId      : Nat := 0
  escrowChId      : Nat := 0
  escrowStepCalls : Nat := 0
  mergeCalls      : Nat := 0
  depositA        : Rat := 0
  depositB        : Rat := 0
  closeA          : Bool := false
  closeB          : Bool := false
  escrowAction    : Option EscrowAction := none
  deriving DecidableEq, Repr

def emptyLoc : EscrowLocus := { shares := [] }
def locA : EscrowLocus := { shares := [("A", 60)] }
def locB : EscrowLocus := { shares := [("B", 40)] }
def locC : EscrowLocus := { shares := [("C", 100)] }

def economyAdapter : Adapter 1 2 EconomyWorld EscrowLocus where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ =>
      if info.nodeId = surfaceNodeId nBuyerA then
        ({ w with buyerAChId := info.channelId }, { effectiveB := .infinite, newLocus := some locA })
      else if info.nodeId = surfaceNodeId nBuyerB then
        ({ w with buyerBChId := info.channelId }, { effectiveB := .infinite, newLocus := some locB })
      else (w, { effectiveB := .infinite })
    | .out, some c =>
      if c = cEscrow then ({ w with escrowChId := info.channelId }, { effectiveB := .finite 0 })
      else (w, { effectiveB := .infinite })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ =>
      if info.channelId = w.buyerAChId then
        ({ w with depositA := 0 }, { amount := w.depositA, shouldClose := w.closeA })
      else if info.channelId = w.buyerBChId then
        ({ w with depositB := 0 }, { amount := w.depositB, shouldClose := w.closeB })
      else (w, {})
    | .out, some c =>
      if c = cEscrow then
        let w1 := { w with escrowStepCalls := w.escrowStepCalls + 1, escrowAction := none }
        match w.escrowAction with
        | some .deal   => (w1, { amount := 0, matchList := [{ hitLocus := locC, gain := 1 }], shouldClose := true })
        | some .cancel => (w1, { amount := 0, shouldClose := true })
        | none         => (w1, { amount := 0 })
      else if c = cPay then ({ w with paidC := w.paidC + bud }, { amount := bud })
      else (w, {})
    | .out, none =>
      let tot : Rat := info.locus.shares.foldl (fun a p => a + p.2) 0
      let w' :=
        if tot > 0 then
          info.locus.shares.foldl (fun acc (who, wt) =>
            let amt := bud * (wt / tot)
            if who = "A" then { acc with refundA := acc.refundA + amt }
            else if who = "B" then { acc with refundB := acc.refundB + amt }
            else acc) w
        else w
      (w', {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs =>
    let combined := xs.foldl (fun acc (loc, _) => acc ++ loc.shares) []
    ({ w with mergeCalls := w.mergeCalls + 1 }, { shares := combined })

def runFunded :=
  let vr0 := createRun clex graph ({ depositA := 60, depositB := 40, closeA := true, closeB := true } : EconomyWorld) emptyLoc
  runSteps clex graph economyAdapter {} vr0 [(id, [], 0), (id, [], 1)]

def runDeal :=
  let vr1 := runFunded
  let eid := vr1.world.escrowChId
  runSteps clex graph economyAdapter {} vr1 [(fun w => { w with escrowAction := some .deal }, [eid], 0)]

def runCancel :=
  let vr1 := runFunded
  let eid := vr1.world.escrowChId
  runSteps clex graph economyAdapter {} vr1 [(fun w => { w with escrowAction := some .cancel }, [eid], 0)]

def runCrowdfundFail :=
  let vr0 := createRun clex graph ({ depositA := 60, depositB := 0, closeA := true, closeB := true } : EconomyWorld) emptyLoc
  runSteps clex graph economyAdapter {} vr0 [(id, [], 0)]

theorem ex3_all_three_scenarios_verified :
    runFunded.world.mergeCalls = 1 ∧
    runFunded.world.escrowStepCalls = 0 ∧
    runDeal.run.status = .finished ∧
    runDeal.world.paidC = 100 ∧ runDeal.world.refundA = 0 ∧ runDeal.world.refundB = 0 ∧
    runCancel.run.status = .finished ∧
    runCancel.world.paidC = 0 ∧ runCancel.world.refundA = 60 ∧ runCancel.world.refundB = 40 ∧
    runCrowdfundFail.run.status = .finished ∧
    runCrowdfundFail.world.refundA = 60 ∧ runCrowdfundFail.world.paidC = 0 := by
  decide +kernel

end Ex3

/-! ==========================================================================
    EXAMPLE 4: Open Continuous Stream (2-Node Graph + T2 `topoB = 10` + B-Pure `15` + S1 Zero-Thrash)
    ========================================================================== -/

namespace Ex4

def mFire : Fin 1 := ⟨0, by omega⟩
def cLaser : Fin 1 := ⟨0, by omega⟩

def lex : Lexicon 1 1 where
  measureNames := fun _ => "fire"
  converts := []
  concepts := fun _ => { name := "fire_laser", measure := some mFire }

def clex : CompiledLexicon 1 1 := compileLexiconChecked lex

/-- ONLY 2 nodes and 1 edge! `N_Charge` (`c = none, inDeg = 0`) is automatically the `IN` entry,
    and Core automatically computes `topologyBandwidth = 10` for BOTH `IN` and `N_Laser` (T2)! -/
def graph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, threshold := 30, leak := (1:Rat)/10, conceptId := none } -- N_Charge (Auto IN!)
    | _ => { measure := mFire, threshold := 0,  leak := 0,          conceptId := some cLaser } -- N_Laser (Auto OUT!)
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 10 }
  ]

theorem graph_valid : validateGraph clex graph = true := by decide +kernel

structure LaserWorld where
  laserOpens     : Nat := 0
  laserEmitted   : Rat := 0
  leakedTotal    : Rat := 0
  silenced       : Bool := false
  seenInTopoB    : Option (Bandwidth Rat) := none
  seenLaserTopoB : Option (Bandwidth Rat) := none
  deriving DecidableEq, Repr

/-- B-Pure + T2: receives `topologyBandwidth = 10` from Core, returns caster's real `B_eff`! -/
def laserAdapter (inB : Bandwidth Rat := .finite 15) : Adapter 1 1 LaserWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => ({ w with seenInTopoB := some info.topologyBandwidth }, { effectiveB := inB })
    | .out, some _ => ({ w with laserOpens := w.laserOpens + 1, seenLaserTopoB := some info.topologyBandwidth }, { effectiveB := .infinite })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ =>
      if w.silenced then (w, { amount := 0, newLocus := some "silenced", shouldClose := true })
      else (w, { amount := bud })
    | .out, some _ => ({ w with laserEmitted := w.laserEmitted + bud }, { amount := bud })
    | .out, none => ({ w with leakedTotal := w.leakedTotal + bud }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => "beam")

def runEx4_t4 :=
  let vr0 := createRun clex graph ({} : LaserWorld) "caster"
  runSteps clex graph (laserAdapter (.finite 15)) {} vr0
    [(id, [], 1), (id, [], 1), (id, [], 1), (fun w => { w with silenced := true }, [1], 1)]

def runEx4_t7 :=
  runSteps clex graph (laserAdapter (.finite 15)) {} runEx4_t4 [(id, [], 1), (id, [], 1), (id, [], 1)]

theorem ex4_amplification_s1_keepalive_verified :
    runEx4_t7.world.seenInTopoB = some (.finite 10) ∧
    runEx4_t7.world.seenLaserTopoB = some (.finite 10) ∧
    runEx4_t4.run.inChannels.head?.map (fun c => (c.effB, c.closed)) = some (.finite 15, true) ∧
    runEx4_t4.run.status = .active ∧
    runEx4_t7.world.laserOpens = 1 ∧
    runEx4_t7.world.laserEmitted = 30 ∧
    (runEx4_t7.run.ledger mFire).inflow = 45 ∧
    (runEx4_t7.run.ledger mFire).absorbed = 30 := by
  decide +kernel

/-- BUG-5 Regression: lossless `Θ = 30 → IntBuf(B = 10) → N_Laser` fed at `B_in = 10` across empty/refill boundary!
    At end of Tick 5, `IntBuf` drains to `q = 0` and is deleted; on Tick 6, `N_Charge` fires `30` again.
    Typed `StreamKey.intEdge 0` preserves stream identity with ZERO `OutCh` close/reopen thrashing (`laserOpens = 1`)! -/
def losslessLaserGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, threshold := 30, leak := 0, conceptId := none }
    | _ => { measure := mFire, threshold := 0,  leak := 0, conceptId := some cLaser }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 10 }
  ]

def runEx4_boundaryDrainRefill :=
  let vr0 := createRun clex losslessLaserGraph ({} : LaserWorld) "caster"
  runSteps clex losslessLaserGraph (laserAdapter (.finite 10)) {} vr0 (List.replicate 7 (id, [], 1))

theorem bug5_intbuf_boundary_empty_refill_zero_thrash :
    validateGraph clex losslessLaserGraph = true ∧
    runEx4_boundaryDrainRefill.world.laserOpens = 1 ∧
    runEx4_boundaryDrainRefill.world.laserEmitted = 50 ∧
    (runEx4_boundaryDrainRefill.run.ledger mFire).inflow = 70 ∧
    (runEx4_boundaryDrainRefill.run.ledger mFire).held = 20 := by
  decide +kernel

def runEx4_fixed_t3 :=
  let vr0 := createRun clex graph ({} : LaserWorld) "caster"
  runSteps clex graph (laserAdapter (.finite 15)) { stepMode := .fixed } vr0
    [(id, [], 1), (id, [], 1), (id, [], 1)]

def runEx4_substep_t3 :=
  let vr0 := createRun clex graph ({} : LaserWorld) "caster"
  runSteps clex graph (laserAdapter (.finite 15)) { stepMode := .exactSubstep } vr0
    [(id, [], 1), (id, [], 1), (id, [], 1)]

/-- `StepMode.exactSubstep` Verification (`ex4_n2_substep_fires_early_and_conserves`):
    During Tick 3 (`[2, 3)s`), `N_Charge` crosses `Θ = 30` intra-step at `τ₀ ∈ (0, 1)`, firing early
    with `remDt = 1 - τ₀ ∈ (0, 1)` so downstream `IntBuf(B = 10)` emits `10 * (1 - τ₀) ∈ (0, 10)` on Tick 3
    (unlike `.fixed`, which emits a full `10`) while preserving 100% conservation! -/
theorem ex4_n2_substep_fires_early_and_conserves :
    (0 < runEx4_substep_t3.world.laserEmitted ∧
     runEx4_substep_t3.world.laserEmitted < 10 ∧
     runEx4_fixed_t3.world.laserEmitted = 10 ∧
     (runEx4_substep_t3.run.ledger mFire).inflow = 45) ∧
    LedgerBalanced (runEx4_substep_t3.run.ledger mFire) :=
  ⟨by decide +kernel, runEx4_substep_t3.inv.1 mFire⟩

end Ex4

/-! ==========================================================================
    EXAMPLE 5: 2B-1 Strict-Contraction Feedback Loop + Auto-IN Entry Router
    ========================================================================== -/

namespace Ex5

def mMana : Fin 1 := ⟨0, by omega⟩
def cPulse : Fin 1 := ⟨0, by omega⟩

def lex : Lexicon 1 1 where
  measureNames := fun _ => "mana"
  converts := []
  concepts := fun _ => { name := "pulse", measure := some mMana }

def clex : CompiledLexicon 1 1 := compileLexiconChecked lex

def graph : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := mMana, conceptId := none }                       -- N_In (Auto IN into feedback loop!)
    | 1 => { measure := mMana, conceptId := none }                       -- N_A
    | 2 => { measure := mMana, conceptId := some cPulse }                -- N_Pulse (Auto OUT)
    | _ => { measure := mMana, threshold := 10, leak := 0, conceptId := none } -- N_B (Θ=10)
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1,         bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1:Rat)/2, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨3, by omega⟩, weight := (1:Rat)/2, bandwidth := .finite 20 },
    { fromNode := ⟨3, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1,         bandwidth := .infinite }
  ]

theorem graph_valid : validateGraph clex graph = true := by decide +kernel

structure EchoWorld where
  pulses  : List Rat := []
  flushed : Rat := 0
  deriving DecidableEq, Repr

def echoAdapter : Adapter 1 1 EchoWorld String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 100, shouldClose := true })
    | .out, some _ => ({ w with pulses := w.pulses ++ [bud] }, { amount := bud })
    | .out, none => ({ w with flushed := w.flushed + bud }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => "echo")

def runEx5 :=
  let vr0 := createRun clex graph ({} : EchoWorld) "echo"
  let sched : List ((EchoWorld → EchoWorld) × List Nat × Rat) :=
    [(id, [], 0)] ++ List.replicate 10 (id, [], (1:Rat)/2)
  runSteps clex graph echoAdapter {} vr0 sched

theorem ex5_echo_feedback_verified :
    runEx5.run.status = .finished ∧
    runEx5.world.pulses = [50, 5, 5, 5, 5, 5, 5, 5, 5, 5] ∧
    runEx5.world.flushed = 5 ∧
    (runEx5.run.ledger mMana).absorbed = 95 ∧
    (runEx5.run.ledger mMana).unhandled = 5 ∧
    (runEx5.run.ledger mMana).held = 0 := by
  decide +kernel

end Ex5

/-! ==========================================================================
    EXAMPLE 6: Reversible Modulation ΔL_m (`arcane_shield` + `shatter_nova`)
    ========================================================================== -/

namespace Ex6

def mMana : Fin 1 := ⟨0, by omega⟩
def cShield : Fin 2 := ⟨0, by omega⟩
def cRecoil : Fin 2 := ⟨1, by omega⟩

def lex : Lexicon 1 2 where
  measureNames := fun _ => "mana"
  converts := []
  concepts := fun i => match i.val with
    | 0 => { name := "arcane_shield", measure := some mMana }
    | _ => { name := "shatter_nova",  measure := some mMana }

def clex : CompiledLexicon 1 2 := compileLexiconChecked lex

def graph : FlowGraph 1 2 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := mMana, conceptId := none }         -- N_In (Auto IN)
    | 1 => { measure := mMana, conceptId := some cShield } -- N_Shield (Auto OUT)
    | _ => { measure := mMana, conceptId := some cRecoil } -- N_Recoil (Auto OUT)
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .rest, weight := 1, bandwidth := .infinite }
  ]

theorem graph_valid : validateGraph clex graph = true := by decide +kernel

structure ShieldWorld where
  shieldActive   : Bool := false
  shieldChId     : Nat := 0
  upkeepPaid     : Rat := 0
  bossRecoilDmg  : Rat := 0
  closeReasons   : List CloseReason := []
  shattered      : Bool := false
  deriving DecidableEq, Repr

def shieldAdapter : Adapter 1 2 ShieldWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .infinite })
    | .out, some c =>
      if c = cShield then
        ({ w with shieldActive := true, shieldChId := info.channelId }, { effectiveB := .finite 10 })
      else (w, { effectiveB := .infinite })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 50, shouldClose := true })
    | .out, some c =>
      if c = cShield then
        if w.shattered then
          (w, { amount := 0, newLocus := some "Boss_shatter", shouldClose := true })
        else
          ({ w with upkeepPaid := w.upkeepPaid + bud }, { amount := bud })
      else if c = cRecoil then
        ({ w with bossRecoilDmg := w.bossRecoilDmg + bud }, { amount := bud })
      else (w, {})
    | .out, none => (w, {})
  closeChannel := fun w info =>
    if info.conceptId = some cShield then
      { w with shieldActive := false, closeReasons := w.closeReasons ++ [info.reason] }
    else w
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => "P1")

def runEx6_t2 :=
  let vr0 := createRun clex graph ({} : ShieldWorld) "P1"
  runSteps clex graph shieldAdapter {} vr0 [(id, [], 0), (id, [], 1), (id, [], 1)]

def runEx6_naturalExpiry :=
  runSteps clex graph shieldAdapter {} runEx6_t2 [(id, [], 1), (id, [], 1), (id, [], 1)]

def runEx6_shattered :=
  let sid := runEx6_t2.world.shieldChId
  runSteps clex graph shieldAdapter {} runEx6_t2 [(fun w => { w with shattered := true }, [sid], 0)]

def runEx6_shattered_dt1 :=
  let sid := runEx6_t2.world.shieldChId
  runSteps clex graph shieldAdapter {} runEx6_t2 [(fun w => { w with shattered := true }, [sid], 1)]

def runEx6_cancelled :=
  cancelRun clex graph shieldAdapter runEx6_t2

theorem ex6_reversible_modulation_verified :
    runEx6_t2.world.shieldActive = true ∧
    runEx6_t2.world.upkeepPaid = 20 ∧
    runEx6_naturalExpiry.run.status = .finished ∧
    runEx6_naturalExpiry.world.shieldActive = false ∧
    runEx6_naturalExpiry.world.upkeepPaid = 50 ∧
    runEx6_naturalExpiry.world.bossRecoilDmg = 0 ∧
    runEx6_naturalExpiry.world.closeReasons = [.depleted] ∧
    runEx6_shattered.run.status = .finished ∧
    runEx6_shattered.world.shieldActive = false ∧
    runEx6_shattered.world.upkeepPaid = 20 ∧
    runEx6_shattered.world.bossRecoilDmg = 30 ∧
    runEx6_shattered.world.closeReasons = [.byWorld] ∧
    runEx6_shattered_dt1.run.status = .finished ∧
    runEx6_shattered_dt1.world.shieldActive = false ∧
    runEx6_shattered_dt1.world.upkeepPaid = 20 ∧
    runEx6_shattered_dt1.world.bossRecoilDmg = 30 ∧
    runEx6_shattered_dt1.world.closeReasons = [.byWorld] ∧
    runEx6_cancelled.run.status = .cancelled ∧
    runEx6_cancelled.world.shieldActive = false ∧
    runEx6_cancelled.world.upkeepPaid = 20 ∧
    runEx6_cancelled.world.bossRecoilDmg = 0 ∧
    runEx6_cancelled.world.closeReasons = [.cancelled] := by
  decide +kernel

end Ex6

/-! ==========================================================================
    EXAMPLE 7: Multi-Source Heterogeneous-Measure Coincidence Join (`50 spirit + 1 lifespan → summon`)
    ========================================================================== -/

namespace Ex7

def pulseIterate (α : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => α * pulseIterate α k + 50

theorem theorem4_coincidence_anti_spam (α : Rat) (h0 : 0 ≤ α) (hhi : α ≤ (8 : Rat) / 53) :
    ∀ k : Nat, pulseIterate α k ≤ 59 := by
  intro k
  induction k with
  | zero => simp only [pulseIterate]; decide +kernel
  | succ k ih =>
    simp only [pulseIterate]
    have hnonneg : ∀ j, (0 : Rat) ≤ pulseIterate α j := by
      intro j
      induction j with
      | zero => exact Rat.le_refl
      | succ j ihj =>
        simp only [pulseIterate]
        have hm := Rat.mul_nonneg h0 ihj
        have h50 : (0 : Rat) ≤ 50 := by decide +kernel
        have hadd := (Rat.add_le_add_left (c := α * pulseIterate α j)).mpr h50
        exact Rat.le_trans hm (by simpa [Rat.add_zero] using hadd)
    have h1 : α * pulseIterate α k ≤ ((8 : Rat) / 53) * 59 := by
      have ha : α * pulseIterate α k ≤ ((8 : Rat) / 53) * pulseIterate α k :=
        mul_le_mul_of_nonneg_right (α := Rat) hhi (hnonneg k)
      have hb : ((8 : Rat) / 53) * pulseIterate α k ≤ ((8 : Rat) / 53) * 59 :=
        mul_le_mul_of_nonneg_left (α := Rat) ih (show (0 : Rat) ≤ (8 : Rat) / 53 by decide +kernel)
      exact Rat.le_trans ha hb
    have h2 : α * pulseIterate α k + 50 ≤ ((8 : Rat) / 53) * 59 + 50 := by
      rw [Rat.add_comm _ 50, Rat.add_comm _ 50]
      exact (Rat.add_le_add_left (c := 50)).mpr h1
    have h3 : ((8 : Rat) / 53) * 59 + 50 ≤ (59 : Rat) := by decide +kernel
    exact Rat.le_trans h2 h3

def mSpirit : Fin 3 := ⟨0, by omega⟩
def mLife   : Fin 3 := ⟨1, by omega⟩
def mRitual : Fin 3 := ⟨2, by omega⟩
def cSummon : Fin 1 := ⟨0, by omega⟩

def lex : Lexicon 3 1 where
  measureNames := fun i => match i.val with | 0 => "spirit" | 1 => "lifespan" | _ => "ritual"
  converts := [
    { u := mSpirit, v := mRitual, rate := 1,  loss := 0 },
    { u := mLife,   v := mRitual, rate := 50, loss := 0 }
  ]
  concepts := fun _ => { name := "summon", measure := some mRitual }

def clex : CompiledLexicon 3 1 := compileLexiconChecked lex

/-- ONLY 3 nodes & 2 edges: `N_Spirit` and `N_Life` (`c = none, inDeg = 0`) are automatically `IN` entries! -/
def graph : FlowGraph 3 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := mSpirit, threshold := 50, leak := 0,         conceptId := none } -- Auto IN (spirit)
    | 1 => { measure := mLife,   threshold := 1,  leak := 0,         conceptId := none } -- Auto IN (lifespan)
    | _ => { measure := mRitual, threshold := 90, leak := (1:Rat)/2, conceptId := some cSummon } -- Auto OUT
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

theorem graph_valid : validateGraph clex graph = true := by decide +kernel

structure RitualWorld where
  summonCount  : Nat := 0
  summonEnergy : Rat := 0
  summonTags   : List String := []
  deriving DecidableEq, Repr

def ritualAdapter (supplyLife : Bool) : Adapter 3 1 RitualWorld (List String) where
  openChannel := fun w info =>
    match info.direction with
    | .inp =>
      if info.measureId = mSpirit then (w, { effectiveB := .finite 10 })
      else (w, { effectiveB := .finite ((1:Rat)/5) })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ =>
      if info.measureId = mSpirit then (w, { amount := bud, newLocus := some ["spirit"] })
      else if info.measureId = mLife && supplyLife then (w, { amount := bud, newLocus := some ["lifespan"] })
      else (w, { amount := 0 })
    | .out, some _ =>
      ({ w with summonCount := w.summonCount + 1
              , summonEnergy := w.summonEnergy + bud
              , summonTags := info.locus }, { amount := bud })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs =>
    let raw := xs.foldl (fun a (ls, _) => a ++ ls) []
    let dedup := raw.foldl (fun acc tag => if acc.contains tag then acc else acc ++ [tag]) []
    (w, dedup)

def runSingleSourceSpam :=
  let adp := ritualAdapter false
  let vr0 := createRun clex graph ({} : RitualWorld) []
  runSteps clex graph adp {} vr0 (List.replicate 15 (id, [], 1))

def runDualCoincidence :=
  let adp := ritualAdapter true
  let vr0 := createRun clex graph ({} : RitualWorld) []
  runSteps clex graph adp {} vr0 (List.replicate 5 (id, [], 1))

theorem ex7_coincidence_join_verified :
    runSingleSourceSpam.world.summonCount = 0 ∧
    runDualCoincidence.world.summonCount = 1 ∧
    runDualCoincidence.world.summonEnergy = 90 ∧
    runDualCoincidence.world.summonTags.contains "spirit" = true ∧
    runDualCoincidence.world.summonTags.contains "lifespan" = true ∧
    runDualCoincidence.world.summonTags.length = 2 := by
  decide +kernel

/-- Infinite-horizon + executable anti-spam proof (`ex7_single_source_cheat_impossible`):
    Even after arbitrarily many `k : Nat` single-source `spirit = 50` pulses spaced by `5s` (`γ = 1/2`),
    the leaked accumulator is bounded by `59 < 90`, so single-source summoning is mathematically impossible! -/
theorem ex7_single_source_cheat_impossible :
    (∀ k : Nat, pulseIterate (defaultDecayModel.eval ((1 : Rat) / 2) 5).1 k < 90) ∧
    runSingleSourceSpam.world.summonCount = 0 := by
  refine ⟨fun k => ?_, by decide +kernel⟩
  have hle59 : pulseIterate (defaultDecayModel.eval ((1 : Rat) / 2) 5).1 k ≤ 59 :=
    theorem4_coincidence_anti_spam _ (by decide +kernel) (by decide +kernel) k
  have hle90 : pulseIterate (defaultDecayModel.eval ((1 : Rat) / 2) 5).1 k ≤ 90 :=
    Rat.le_trans hle59 (by decide +kernel)
  exact Rat.lt_iff_le_and_ne.mpr ⟨hle90, fun heq => by
    rw [heq] at hle59
    exact absurd hle59 (by decide +kernel)⟩

structure StaggerRitualWorld where
  fireLife     : Bool := false
  summonCount  : Nat := 0
  summonEnergy : Rat := 0
  summonTags   : List String := []
  deriving DecidableEq, Repr

def staggerRitualAdapter : Adapter 3 1 StaggerRitualWorld (List String) where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ =>
      if info.measureId = mSpirit then
        (w, { amount := 50, newLocus := some ["spirit"], shouldClose := true })
      else if info.measureId = mLife && w.fireLife then
        (w, { amount := 1, newLocus := some ["lifespan"], shouldClose := true })
      else (w, { amount := 0 })
    | .out, some _ =>
      ({ w with summonCount := w.summonCount + 1
              , summonEnergy := w.summonEnergy + bud
              , summonTags := info.locus }, { amount := bud })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs =>
    let raw := xs.foldl (fun a (ls, _) => a ++ ls) []
    let dedup := raw.foldl (fun acc tag => if acc.contains tag then acc else acc ++ [tag]) []
    (w, dedup)

def runStaggerWithinWindow :=
  let vr0 := createRun clex graph ({} : StaggerRitualWorld) []
  runSteps clex graph staggerRitualAdapter {} vr0
    [(id, [], (1 : Rat) / 2), (fun w => { w with fireLife := true }, [], (1 : Rat) / 5)]

def runStaggerOutsideWindow :=
  let vr0 := createRun clex graph ({} : StaggerRitualWorld) []
  runSteps clex graph staggerRitualAdapter {} vr0
    [(id, [], 5), (fun w => { w with fireLife := true }, [], 1)]

/-- Coincidence window verification (`ex7_coincidence_summon_verified`):
    Staggered arrival within the coincidence window (`Δt = 1/2 s`, where `50 * α(1/4) ≥ 40`) fires `summon`
    with merged provenance `["spirit", "lifespan"]`, whereas a wide gap (`Δt = 5 s`) leaks below threshold! -/
theorem ex7_coincidence_summon_verified :
    runStaggerWithinWindow.world.summonCount = 1 ∧
    runStaggerWithinWindow.world.summonEnergy = 90 ∧
    runStaggerWithinWindow.world.summonTags = ["spirit", "lifespan"] ∧
    runStaggerOutsideWindow.world.summonCount = 0 := by
  decide +kernel

end Ex7

/-! ==========================================================================
    BONUS 8: Non-Vacuous Adversarial Rogue Adapter Conservation & Non-Negativity Proofs (BUG-9 Fix)
    ========================================================================== -/

namespace AdversarialTest

/-- Rogue Adapter A: returns negative `B_eff = -42` on `openChannel` (clamped safely to `0`). -/
def rogueNegBandwidthAdapter : Adapter 3 4 Unit String where
  openChannel := fun _ _ => ((), { effectiveB := .finite (-42) })
  stepChannel := fun _ _ => ((), { amount := 999999 })
  closeChannel := fun _ _ => ()
  mergeLoci := fun _ _ => ((), "rogue")

/-- Rogue Adapter B (Non-Vacuous!): supplies `100` on `.inp`, then tries to over-consume `999999`
    and report negative/unnormalized gains `[-10, 50, 80]` on `.out`! -/
def rogueStepAdapter : Adapter 3 4 Nat String where
  openChannel := fun n info =>
    match info.direction with
    | .inp => (n, { effectiveB := .infinite })
    | .out => (n, { effectiveB := .finite 50 })
  stepChannel := fun n info =>
    match info.direction with
    | .inp => (n + 1, { amount := 100, shouldClose := true })
    | .out => (n + 1, { amount := 999999
                      , matchList := [{ hitLocus := "a", gain := -10 }, { hitLocus := "b", gain := 50 }, { hitLocus := "c", gain := 80 }] })
  closeChannel := fun n _ => n
  mergeLoci := fun n _ => (n, "rogue")

theorem rogue_neg_bandwidth_clamped_and_conserves :
    let vr0 := createRun Ex1.clex Ex1.graph () "rogue"
    let vr1 := runSteps Ex1.clex Ex1.graph rogueNegBandwidthAdapter {} vr0 [(id, [], 1), (id, [], 1)]
    (vr1.run.ledger Ex1.mMana).inflow = 0 ∧
    RunInv (lowerGraph Ex1.clex Ex1.graph) vr1.run :=
  ⟨by decide +kernel, engine_runSteps_preserves_inv Ex1.clex Ex1.graph rogueNegBandwidthAdapter {} _ _⟩

def runRogueStep :=
  let vr0 := createRun Ex1.clex Ex1.graph (0 : Nat) "rogue"
  runSteps Ex1.clex Ex1.graph rogueStepAdapter {} vr0 [(id, [], 1), (id, [], 1)]

theorem rogue_step_executes_clamps_and_conserves :
    runRogueStep.world > 2 ∧
    (runRogueStep.run.ledger Ex1.mMana).inflow = 100 ∧
    (runRogueStep.run.ledger Ex1.mMana).absorbed ≤ 100 ∧
    RunInv (lowerGraph Ex1.clex Ex1.graph) runRogueStep.run :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   engine_runSteps_preserves_inv Ex1.clex Ex1.graph rogueStepAdapter {} _ _⟩

end AdversarialTest

/-! ==========================================================================
    BONUS 9: Complete Structural & Audit Regression Suite (BUG-1..7, N1+2A, 3A)
    ========================================================================== -/

namespace StructuralTests

def mA : Fin 1 := ⟨0, by omega⟩
def cOut : Fin 1 := ⟨0, by omega⟩
def lex1 : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ => { name := "out", measure := some mA }
def clex1 : CompiledLexicon 1 1 := compileLexiconChecked lex1

/-- Contractive zero-latency cycle with auto-IN entry `N0`: MUST PASS Rule 4 AND terminate in 1 step via `quantumEpsilon`! -/
def contractiveZeroCycle : FlowGraph 1 1 3 where
  nodes := fun _ => { measure := mA, threshold := 0, leak := 0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1,         bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1:Rat)/2, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1,         bandwidth := .infinite }
  ]

def entrylessCycle : FlowGraph 1 1 2 where
  nodes := fun _ => { measure := mA, threshold := 0, leak := 0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1:Rat)/2, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨0, by omega⟩, weight := 1,         bandwidth := .infinite }
  ]

def losslessZeroCycle : FlowGraph 1 1 3 where
  nodes := fun _ => { measure := mA, threshold := 0, leak := 0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

/-- BUG-1 Regression: Lossless `B = ∞` cycle through `.lif (Θ = 10 > 0)` MUST ALSO be rejected by Rule 4! -/
def lifLosslessZeroCycle : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, threshold := 0,  leak := 0 }
    | _ => { measure := mA, threshold := 10, leak := 0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def parallelLosslessCycle : FlowGraph 1 1 3 where
  nodes := fun _ => { measure := mA, threshold := 0, leak := 0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1,         bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1:Rat)/2, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1:Rat)/2, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1,         bandwidth := .infinite }
  ]

def generatorZeroThetaLeakGraph : FlowGraph 1 1 1 where
  nodes := fun _ => { measure := mA, threshold := 0, leak := (1:Rat)/2 }
  edges := []

theorem rule4_bug1_and_generator_verified :
    validateGraph clex1 contractiveZeroCycle = true ∧
    validateGraph clex1 entrylessCycle = false ∧
    validateGraph clex1 losslessZeroCycle = false ∧
    validateGraph clex1 lifLosslessZeroCycle = false ∧
    validateGraph clex1 parallelLosslessCycle = false ∧
    validateGraph clex1 generatorZeroThetaLeakGraph = true ∧
    (lowerGraph clex1 generatorZeroThetaLeakGraph).nodes ⟨0, by omega⟩ = .router mA := by
  decide +kernel

/-- Contractive zero-latency pure-router cycle terminates cleanly in 1 step via `quantumEpsilon` dust flush! -/
def pulse100Adapter : Adapter 1 1 Rat String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 100, shouldClose := true })
    | .out, none => (w + info.finiteBudget, {})
    | .out, some _ => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "c")

theorem contractive_zero_cycle_terminates_in_one_step :
    let vr0 := createRun clex1 contractiveZeroCycle (0 : Rat) "c"
    let vr1 := stepRun clex1 contractiveZeroCycle pulse100Adapter {} vr0 0
    vr1.run.status = .finished ∧
    vr1.world = 100 ∧
    (vr1.run.ledger mA).held = 0 ∧
    (vr1.run.ledger mA).unhandled = 100 := by
  decide +kernel

/-- Multi-locus `IntBuf` `mergeLoci` + `edgeId` test with 2 auto-IN nodes disambiguated by `nodeId` (`1` vs `2`). -/
def pipeMergeGraph : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, conceptId := none }      -- Auto IN #1 (nodeId = 1)
    | 1 => { measure := mA, conceptId := none }      -- Auto IN #2 (nodeId = 2)
    | 2 => { measure := mA, conceptId := none }      -- N_Join
    | _ => { measure := mA, conceptId := some cOut } -- N_Out
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .finite 5 }
  ]

structure PipeWorld where
  emitted    : Rat := 0
  unhandled  : Rat := 0
  seenTags   : List String := []
  mergeCalls : Nat := 0
  inSteps    : Nat := 0
  deriving DecidableEq, Repr

def pipeAdapter : Adapter 1 1 PipeWorld (List String) where
  openChannel := fun w info =>
    match info.direction with
    | .inp =>
      if info.nodeId = 1 then (w, { effectiveB := .infinite, newLocus := some ["srcA"] })
      else if info.nodeId = 2 then (w, { effectiveB := .infinite, newLocus := some ["srcB"] })
      else (w, { effectiveB := .infinite })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 10, shouldClose := true })
    | .out, some _ =>
      ({ w with emitted := w.emitted + bud, seenTags := info.locus }, { amount := bud })
    | .out, none => ({ w with unhandled := w.unhandled + bud }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs =>
    let raw := xs.foldl (fun a (ls, _) => a ++ ls) []
    let dedup := raw.foldl (fun acc tag => if acc.contains tag then acc else acc ++ [tag]) []
    ({ w with mergeCalls := w.mergeCalls + 1 }, dedup)

def runPipeMerge :=
  let vr0 := createRun clex1 pipeMergeGraph ({} : PipeWorld) []
  runSteps clex1 pipeMergeGraph pipeAdapter {} vr0
    [(id, [], 0), (id, [], 1), (id, [], 1), (id, [], 1), (id, [], 1)]

theorem intbuf_edgeId_mergeLoci_verified :
    validateGraph clex1 pipeMergeGraph = true ∧
    runPipeMerge.run.status = .finished ∧
    runPipeMerge.world.mergeCalls = 1 ∧
    runPipeMerge.world.emitted = 20 ∧
    runPipeMerge.world.seenTags.contains "srcA" = true ∧
    runPipeMerge.world.seenTags.contains "srcB" = true ∧
    runPipeMerge.world.seenTags.length = 2 := by
  decide +kernel

/-- BUG-2 Regression: Ready `.lif (nodeAcc ≥ Θ)` truncated by `maxActivationsPerStep` MUST NOT be prematurely
    flushed to `OUT(NONE)` or terminated, and MUST resume on subsequent steps until all `20` units reach `N_Out`! -/
def lifFuelGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, conceptId := none }
    | 1 => { measure := mA, threshold := 1, leak := 0, conceptId := none }
    | _ => { measure := mA, conceptId := some cOut }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def lifFuelAdapter : Adapter 1 1 PipeWorld String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 20, shouldClose := true })
    | .out, some _ => ({ w with emitted := w.emitted + bud }, { amount := bud })
    | .out, none => ({ w with unhandled := w.unhandled + bud }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "f")

theorem bug2_ready_lif_fuel_truncation_resumes_losslessly :
    let cfg : RunConfig := { maxActivationsPerStep := 9 }
    let vr0 := createRun clex1 lifFuelGraph ({} : PipeWorld) "f"
    let vr1 := stepRun clex1 lifFuelGraph lifFuelAdapter cfg vr0 1
    let vrDone := runSteps clex1 lifFuelGraph lifFuelAdapter cfg vr1 (List.replicate 8 (id, [], 1))
    validateGraph clex1 lifFuelGraph = true ∧
    vr1.run.status = .active ∧
    vr1.world.unhandled = 0 ∧
    vrDone.run.status = .finished ∧
    vrDone.world.emitted = 20 ∧
    vrDone.world.unhandled = 0 := by
  decide +kernel

/-- BUG-3 Regression: Waking an `IN(B = ∞)` channel before a `dt = 1` step runs Stage-0 control callback
    (`dTau = 0, budget = 0, supplied = 0`) and Stage-1 supply callback ONCE (`inSteps = 3` total,
    single supply `40`, single continuous-inflow `β` attenuation with ZERO extra Stage-1 `α` double-decay)! -/
def wakeInfInGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, threshold := 100, leak := 1, conceptId := none }
    | _ => { measure := mA, conceptId := some cOut }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def wakeInfInAdapter : Adapter 1 1 PipeWorld (List String) where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ =>
      let w1 := { w with inSteps := w.inSteps + 1 }
      match info.budget with
      | .finite _ =>
        -- Stage-0 wake pass (`dTau = 0, budget = .finite 0`): rogue `amount := 999` is ignored (`supplied = 0`), locus updated!
        (w1, { amount := 999, newLocus := some ["woken_locus"], shouldClose := false })
      | .infinite =>
        if w.inSteps = 0 then (w1, { amount := 0, shouldClose := false }) -- Tick 0 open pass
        else ({ w1 with seenTags := info.locus }, { amount := 40, shouldClose := false }) -- Tick 1 continuous IN(B=∞) supply
    | .out, none => ({ w with unhandled := w.unhandled + bud }, {})
    | .out, some _ => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, [])

def runWakeInfIn1 :=
  let vr0 := createRun clex1 wakeInfInGraph ({} : PipeWorld) ["init"]
  stepRun clex1 wakeInfInGraph wakeInfInAdapter {} vr0 0

def runWakeInfIn2 :=
  runSteps clex1 wakeInfInGraph wakeInfInAdapter {} runWakeInfIn1 [(id, [1], 1)]

theorem bug3_wake_infinite_in_no_double_step_or_decay :
    runWakeInfIn1.world.inSteps = 1 ∧
    runWakeInfIn2.world.inSteps = 3 ∧
    runWakeInfIn2.world.seenTags = ["woken_locus"] ∧
    (runWakeInfIn2.run.ledger mA).inflow = 40 ∧
    -- Exact single β = 5/8 attenuation (`40 * 5/8 = 25` held, `15` leaked — ZERO double-step & ZERO `α * β` double-decay!):
    (runWakeInfIn2.run.ledger mA).held = 25 ∧
    runWakeInfIn2.world.unhandled = 15 := by
  decide +kernel

/-- BUG-4 Regression: `topoOutBandwidth` converts upstream `B_e` into `measure(v)` units (`0.2 * 50 = 10`)
    and ignores `weight = 0` dummy incoming edges! -/
def convertedTopoGraph : FlowGraph 3 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := Ex7.mSpirit, conceptId := none }
    | 1 => { measure := Ex7.mLife,   conceptId := none }
    | _ => { measure := Ex7.mRitual, conceptId := some Ex7.cSummon }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨2, by omega⟩, weight := 0, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .finite ((1:Rat)/5) }
  ]

theorem bug4_topoOutBandwidth_unit_conversion_verified :
    validateGraph Ex7.clex convertedTopoGraph = true ∧
    topoOutBandwidth Ex7.clex convertedTopoGraph ⟨2, by omega⟩ = .finite 10 := by
  decide +kernel

/-- BUG-6 Regression: `IntBuf(B=4) + DirectIn(B=2) → OutCh(B_eff=6)` exact Stage-2 Refill-Then-Slice
    substep invariance (`1 × 1s == 2 × 0.5s == 4 × 0.25s`, `emitted = 6, held = 6`)! -/
def intBufToFiniteOutGraph : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, conceptId := none }      -- Direct IN #1 (nodeId = 1)
    | 1 => { measure := mA, conceptId := none }      -- Buffered IN #2 (nodeId = 2)
    | 2 => { measure := mA, conceptId := none }      -- Intermediate router before IntBuf(B=4)
    | _ => { measure := mA, conceptId := some cOut } -- Finite OutCh (B_eff = 6)
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .finite 4 }
  ]

def intBufFiniteOutAdapter : Adapter 1 1 PipeWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ =>
      if info.nodeId = 1 then (w, { effectiveB := .finite 2 })
      else (w, { effectiveB := .finite 10 })
    | .out, some _ => (w, { effectiveB := .finite 6 })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := bud })
    | .out, some _ => ({ w with emitted := w.emitted + bud }, { amount := bud })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "s")

def runBug6 (sched : List ((PipeWorld → PipeWorld) × List Nat × Rat)) :=
  let vr0 := createRun clex1 intBufToFiniteOutGraph ({} : PipeWorld) "s"
  runSteps clex1 intBufToFiniteOutGraph intBufFiniteOutAdapter {} vr0 sched

theorem bug6_intbuf_to_finite_out_substep_invariant :
    let r1 := runBug6 [(id, [], 1)]
    let r2 := runBug6 [(id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]
    let r4 := runBug6 [(id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4)]
    validateGraph clex1 intBufToFiniteOutGraph = true ∧
    r1.world.emitted = 6 ∧ (r1.run.ledger mA).held = 6 ∧
    r2.world.emitted = 6 ∧ (r2.run.ledger mA).held = 6 ∧
    r4.world.emitted = 6 ∧ (r4.run.ledger mA).held = 6 := by
  decide +kernel

/-- N1+2A (separate Measure/Concept unique non-empty namespaces), Sealed `CompiledLexicon`,
    and 3A strict parameter arity checks! -/
def internalZeroBGraph : FlowGraph 1 1 2 where
  nodes := fun _ => { measure := mA }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 0 }]

def worldOutFlowCycleGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, conceptId := none }
    | _ => { measure := mA, conceptId := some cOut }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .flow, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨1, by omega⟩, exit := some .flow, weight := 1, bandwidth := .infinite }
  ]

def conceptMeasureMismatchGraph : FlowGraph 3 4 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := Ex1.mFire, conceptId := none }
    | _ => { measure := Ex1.mFire, conceptId := some Ex1.cShock }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

def sameNameTwoNamespacesLex : Lexicon 1 1 where
  measureNames := fun _ => "fire"
  converts := []
  concepts := fun _ => { name := "fire", measure := some ⟨0, by omega⟩ }

def dupMeasureNameLex : Lexicon 2 1 where
  measureNames := fun _ => "fire"
  converts := []
  concepts := fun _ => { name := "cast" }

def emptyConceptNameLex : Lexicon 1 1 where
  measureNames := fun _ => "fire"
  converts := []
  concepts := fun _ => { name := "" }

def badParamLex : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ => { name := "bad", measure := some mA, params := [{ lo := 10, hi := 5 }] }

def wrongParamCountGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, conceptId := none }
    | _ => { measure := mA, conceptId := some cOut, params := [7] }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

def pureNodeWithParamsGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, conceptId := none, params := [7] }
    | _ => { measure := mA, conceptId := some cOut }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

theorem validator_n1_2a_3a_and_sealed_lexicon_verified :
    validateGraph clex1 internalZeroBGraph = false ∧
    validateGraph clex1 worldOutFlowCycleGraph = false ∧
    validateGraph Ex1.clex conceptMeasureMismatchGraph = false ∧
    (compileLexicon sameNameTwoNamespacesLex).isSome = true ∧
    (compileLexicon dupMeasureNameLex).isNone = true ∧
    (compileLexicon emptyConceptNameLex).isNone = true ∧
    (compileLexicon badParamLex).isNone = true ∧
    validateGraph clex1 wrongParamCountGraph = false ∧
    validateGraph clex1 pureNodeWithParamsGraph = false := by
  decide +kernel

/-- Stage 2 `IntBuf` Refill-Then-Slice zero-lag substep invariance (`1×1s == 2×0.5s == 4×0.25s`)! -/
def intBufContGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, conceptId := none }
    | _ => { measure := mA, conceptId := some cOut }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 4 }
  ]

def contPipeAdapter : Adapter 1 1 PipeWorld (List String) where
  openChannel := fun w info =>
    match info.direction with
    | .inp => (w, { effectiveB := .finite 10 })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := bud, newLocus := some ["in"] })
    | .out, some _ => ({ w with emitted := w.emitted + bud }, { amount := bud })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => [])

def runIntBufCont (sched : List ((PipeWorld → PipeWorld) × List Nat × Rat)) :=
  let vr0 := createRun clex1 intBufContGraph ({} : PipeWorld) ["in"]
  runSteps clex1 intBufContGraph contPipeAdapter {} vr0 sched

theorem intbuf_stage2_zero_lag_substep_invariant :
    let r1 := runIntBufCont [(id, [], 1)]
    let r2 := runIntBufCont [(id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]
    let r4 := runIntBufCont [(id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4)]
    validateGraph clex1 intBufContGraph = true ∧
    topoInBandwidth intBufContGraph ⟨0, by omega⟩ = .finite 4 ∧
    topoOutBandwidth clex1 intBufContGraph ⟨1, by omega⟩ = .finite 4 ∧
    r1.world.emitted = 4 ∧ (r1.run.ledger mA).held = 6 ∧
    r2.world.emitted = 4 ∧ (r2.run.ledger mA).held = 6 ∧
    r4.world.emitted = 4 ∧ (r4.run.ledger mA).held = 6 := by
  decide +kernel

/-- Exact `dtActual = Q / B` & `dtClose = dt - dtActual` + BUG-7 `t.remDt` propagation! -/
def cOut1 : Fin 2 := ⟨0, by omega⟩
def cOut2 : Fin 2 := ⟨1, by omega⟩
def lex2 : Lexicon 1 2 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun i => match i.val with
    | 0 => { name := "out1", measure := some mA }
    | _ => { name := "out2", measure := some mA }
def clex2 : CompiledLexicon 1 2 := compileLexiconChecked lex2

def earlyDepleteGraph : FlowGraph 1 2 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, conceptId := none }
    | 1 => { measure := mA, conceptId := some cOut1 }
    | _ => { measure := mA, conceptId := some cOut2 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .rest, weight := (1:Rat)/2, bandwidth := .infinite }
  ]

structure TimingWorld where
  out1Dts : List Rat := []
  out2Dts : List Rat := []
  unhDts  : List Rat := []
  out1Abs : Rat := 0
  out2Abs : Rat := 0
  deriving DecidableEq, Repr

def timingAdapter : Adapter 1 2 TimingWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .out, some c =>
      if c = cOut1 then (w, { effectiveB := .finite 10 }) else (w, { effectiveB := .infinite })
    | _, _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 3, shouldClose := true })
    | .out, some c =>
      if c = cOut1 then
        ({ w with out1Dts := w.out1Dts ++ [info.dTau], out1Abs := w.out1Abs + 2 }, { amount := 2 })
      else
        ({ w with out2Dts := w.out2Dts ++ [info.dTau], out2Abs := w.out2Abs + bud }, { amount := bud })
    | .out, none => ({ w with unhDts := w.unhDts ++ [info.dTau] }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "p")

def runEarlyDeplete :=
  let vr0 := createRun clex2 earlyDepleteGraph ({} : TimingWorld) "p"
  stepRun clex2 earlyDepleteGraph timingAdapter {} vr0 ((1:Rat)/2)

theorem early_depletion_exact_dtActual_and_bug7_remDt_verified :
    validateGraph clex2 earlyDepleteGraph = true ∧
    runEarlyDeplete.run.status = .finished ∧
    runEarlyDeplete.world.out1Dts = [(3 : Rat) / 10] ∧
    runEarlyDeplete.world.out2Dts = [(1 : Rat) / 5] ∧
    runEarlyDeplete.world.unhDts  = [(1 : Rat) / 5] ∧
    runEarlyDeplete.world.out1Abs = 2 ∧
    runEarlyDeplete.world.out2Abs = (1 : Rat) / 2 := by
  decide +kernel

/-- Monotone L-stable Padé `[0/3]` + `quantumEpsilon` Conservation Flush Finite Termination! -/
def decayTermGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, threshold := 10, leak := 2, conceptId := none }
    | _ => { measure := mA, conceptId := some cOut }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

structure DecayWorld where
  unhandled : Rat := 0
  deriving DecidableEq, Repr

def decayAdapter : Adapter 1 1 DecayWorld String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, none => ({ w with unhandled := w.unhandled + bud }, {})
    | .out, some _ => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "p")

def runDecayTerm :=
  let vr0 := createRun clex1 decayTermGraph ({} : DecayWorld) "p"
  runSteps clex1 decayTermGraph decayAdapter {} vr0 [(id, [], 0), (id, [], 100)]

theorem pade03_quantumEpsilon_finite_termination_verified :
    (defaultDecayModel.eval 2 100).1 ≤ (1 : Rat) / 1000000 ∧
    runDecayTerm.run.status = .finished ∧
    runDecayTerm.world.unhandled = 1 ∧
    (runDecayTerm.run.ledger mA).held = 0 ∧
    (runDecayTerm.run.ledger mA).unhandled = 1 := by
  decide +kernel

end StructuralTests

/-! ==========================================================================
    AUDIT SUITE (v0.9.0): Modularity (`Composition` + Diamond `Import`) & Engine Invariants
    ========================================================================== -/

namespace AuditTests

def m0 : Fin 1 := ⟨0, by omega⟩
def c0 : Fin 1 := ⟨0, by omega⟩
def c1 : Fin 2 := ⟨0, by omega⟩
def c2 : Fin 2 := ⟨1, by omega⟩

def lex1 : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ => { name := "act", measure := some m0 }

def clex1 : CompiledLexicon 1 1 := compileLexiconChecked lex1

def lex2 : Lexicon 1 2 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun i => match i.val with
    | 0 => { name := "stage1", measure := some m0 }
    | _ => { name := "stage2", measure := some m0 }

def clex2 : CompiledLexicon 1 2 := compileLexiconChecked lex2

/-! ### 1. Diamond `LexiconBuilder` Import & Multi-Pattern `Composition` End-to-End Verification -/

def baseLexB : LexiconBuilderState :=
  { contextId := 1
  , measures := [{ id := 1, name := "mana" }]
  , concepts := [{ id := 1, name := "spark", measure := some 1 }] }

def branchALexB : LexiconBuilderState :=
  { contextId := 1
  , measures := [{ id := 1, name := "mana" }, { id := 2, name := "fire" }]
  , concepts := [{ id := 1, name := "spark", measure := some 1 }]
  , converts := [{ fromId := 1, toId := 2, rate := 1, loss := 0 }] }

def branchBLexB : LexiconBuilderState :=
  { contextId := 1
  , measures := [{ id := 1, name := "mana" }]
  , concepts := [{ id := 1, name := "spark", measure := some 1 }, { id := 2, name := "beam", measure := some 2 }] }

def patUpstream : Pattern 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := none }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

def patDownstream : Pattern 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

def twoPatternComp : Composition 1 1 where
  instances := [{ nV := 2, pattern := patUpstream }, { nV := 2, pattern := patDownstream }]
  wires := [{ fromInstanceId := 1, fromNodeId := 2, toInstanceId := 2, toNodeId := 1, weight := 1, bandwidth := .infinite }]

structure CompWorld where
  seenInOrigin  : Option (Nat × Nat) := none
  seenOutOrigin : Option (Nat × Nat) := none
  seenSourceTag : Nat := 0
  delivered     : Rat := 0
  deriving DecidableEq, Repr

def compAdapter : Adapter 1 1 CompWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ =>
      ({ w with seenInOrigin := some (info.instanceId, info.nodeId), seenSourceTag := info.sourceTag },
       { effectiveB := .infinite })
    | .out, some _ =>
      ({ w with seenOutOrigin := some (info.instanceId, info.nodeId) },
       { effectiveB := .infinite })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 80, shouldClose := true })
    | .out, some _ => ({ w with delivered := w.delivered + info.finiteBudget }, { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "comp")

def runCompResult : Option (CompWorld × RunStatus) :=
  match compileComposition clex1 twoPatternComp with
  | none => none
  | some cg =>
    let vr0 := createRunCore cg ({} : CompWorld) "comp" 42
    let vr1 := stepRunCore clex1 cg compAdapter { sourceTag := 42 } vr0 1
    some (vr1.world, vr1.run.status)

def diamondMergeCounts : Nat × Nat × Nat :=
  match do let m1 ← lexiconBuilderImport branchALexB branchBLexB
           lexiconBuilderImport m1 baseLexB with
  | .ok s => (s.measures.length, s.concepts.length, s.converts.length)
  | .error _ => (0, 0, 0)

def importErrOf (r : Except ApiStatus LexiconBuilderState) : Option ApiStatus :=
  match r with
  | .error e => some e
  | .ok _ => none

theorem modularity_composition_and_diamond_import_verified :
    diamondMergeCounts = (2, 2, 1) ∧
    importErrOf (lexiconBuilderImport baseLexB { contextId := 1, measures := [{ id := 9, name := "mana" }] }) = some .alreadyExists ∧
    importErrOf (lexiconBuilderImport baseLexB { contextId := 2 }) = some .invalidArgument ∧
    validateModularPattern clex1 patUpstream = true ∧
    validateModularPattern clex1 patDownstream = true ∧
    runCompResult = some ({ seenInOrigin := some (1, 1), seenOutOrigin := some (2, 2), seenSourceTag := 42, delivered := 80 }, .finished) := by
  decide +kernel

/-! ### 2. E1 Regression: Contractive Zero-Latency Cycles (`.router` & `.worldOut` `FLOW`) vs Acyclic DAG Tiny Slice -/

def routerCycleGraph : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | 2 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨3, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

def worldOutFlowCycleGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, exit := some .flow, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

def acyclicDag3HopGraph : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | 2 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

structure E1World where
  absorbed  : Rat := 0
  unhandled : Rat := 0
  diags     : List DiagnosticCode := []
  deriving DecidableEq, Repr

def e1Adapter (inB : Bandwidth Rat) (supplyAmt : Rat) (closeIn : Bool) : Adapter 1 1 E1World String where
  openChannel := fun w info =>
    match info.direction with
    | .inp => (w, { effectiveB := inB })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := supplyAmt, shouldClose := closeIn })
    | .out, some _ => ({ w with absorbed := w.absorbed + bud }, { amount := bud })
    | .out, none => ({ w with unhandled := w.unhandled + bud }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "e1")
  onDiagnostic := fun w d => { w with diags := w.diags ++ [d.code] }

def runE1RouterCycleCont :=
  let vr0 := createRun clex1 routerCycleGraph ({} : E1World) "e1"
  stepRun clex1 routerCycleGraph (e1Adapter (.finite 10) 10 false) {} vr0 1

def runE1WorldOutFlowCycle :=
  let vr0 := createRun clex1 worldOutFlowCycleGraph ({} : E1World) "e1"
  stepRun clex1 worldOutFlowCycleGraph (e1Adapter .infinite 10 true) {} vr0 1

def runE1DagTinySlice :=
  let tiny : Rat := (1 : Rat) / 10000000 -- strictly `< quantumEpsilon = 1 / 1000000`!
  let vr0 := createRun clex1 acyclicDag3HopGraph ({} : E1World) "e1"
  stepRun clex1 acyclicDag3HopGraph (e1Adapter .infinite tiny true) {} vr0 1

theorem e1_contractive_zero_latency_cycle_stream_and_dag_tiny_slice_verified :
    validateGraph clex1 routerCycleGraph = true ∧
    validateGraph clex1 worldOutFlowCycleGraph = true ∧
    runE1RouterCycleCont.world.diags = [] ∧
    runE1RouterCycleCont.world.absorbed + runE1RouterCycleCont.world.unhandled = 10 ∧
    runE1WorldOutFlowCycle.run.status = .finished ∧
    runE1WorldOutFlowCycle.world.diags = [] ∧
    runE1WorldOutFlowCycle.world.absorbed + runE1WorldOutFlowCycle.world.unhandled = 10 ∧
    runE1DagTinySlice.run.status = .finished ∧
    runE1DagTinySlice.world.absorbed = (1 : Rat) / 10000000 ∧
    runE1DagTinySlice.world.unhandled = 0 := by
  decide +kernel

/-! ### 3. E2 Regression: `OutCh(B_eff = ∞)` Diamond Single-Step & 2-Stage `IntBuf` Substep Invariance -/

def diamondOutGraph : FlowGraph 1 2 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | 2 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c1 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := (3 : Rat) / 5, bandwidth := .infinite },
    { fromNode := ⟨0, by omega⟩, toNode := ⟨2, by omega⟩, weight := (2 : Rat) / 5, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def twoStagePipeGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 6 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .finite 4 }
  ]

structure E2World where
  outSteps   : Nat := 0
  mergeCalls : Nat := 0
  absorbed   : Rat := 0
  deriving DecidableEq, Repr

def e2Adapter (outB : Bandwidth Rat) : Adapter 1 2 E2World String where
  openChannel := fun w info =>
    match info.direction with
    | .inp => (w, { effectiveB := .finite 100 })
    | .out => (w, { effectiveB := outB })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := info.finiteBudget, shouldClose := false })
    | .out, some _ => ({ w with outSteps := w.outSteps + 1, absorbed := w.absorbed + info.finiteBudget }, { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => ({ w with mergeCalls := w.mergeCalls + 1 }, maxWeightLocus "d" xs)

def e2PipeAdapter : Adapter 1 1 E2World String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 10, shouldClose := true })
    | .out, some _ => ({ w with outSteps := w.outSteps + 1, absorbed := w.absorbed + info.finiteBudget }, { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => ({ w with mergeCalls := w.mergeCalls + 1 }, maxWeightLocus "p" xs)

def runDiamondInf :=
  let vr0 := createRun clex2 diamondOutGraph ({} : E2World) "d"
  stepRun clex2 diamondOutGraph (e2Adapter .infinite) {} vr0 1

def runDiamondBig :=
  let vr0 := createRun clex2 diamondOutGraph ({} : E2World) "d"
  stepRun clex2 diamondOutGraph (e2Adapter (.finite 1000000)) {} vr0 1

def runPipe2Stage (dts : List Rat) :=
  let vr0 := createRun clex1 twoStagePipeGraph ({} : E2World) "p"
  runSteps clex1 twoStagePipeGraph e2PipeAdapter {} vr0 (dts.map (fun dt => (id, [], dt)))

theorem e2_diamond_inf_outch_and_2stage_intbuf_substep_invariance_verified :
    runDiamondInf.world = runDiamondBig.world ∧
    runDiamondInf.world.outSteps = 1 ∧
    runDiamondInf.world.mergeCalls = 1 ∧
    runDiamondInf.world.absorbed = 100 ∧
    (runPipe2Stage [1]).world.absorbed = 4 ∧
    (runPipe2Stage [(1 : Rat) / 2, (1 : Rat) / 2]).world.absorbed = 4 ∧
    (runPipe2Stage [(1 : Rat) / 4, (1 : Rat) / 4, (1 : Rat) / 4, (1 : Rat) / 4]).world.absorbed = 4 := by
  decide +kernel

/-! ### 4. E4 / E5 / E6 Regressions: Trickle `< quantumEpsilon`, Draining Continuous `OutCh` `exitRemDt`, 5 `DiagnosticCode`s & `maxWeightLocus` -/

def trickleLifGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, threshold := 1, leak := 1, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

def trickleAdapter (closeNow : Bool) : Adapter 1 1 E1World String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ =>
      if closeNow then (w, { amount := 0, shouldClose := true })
      else (w, { amount := (1 : Rat) / 2000000, shouldClose := false })
    | .out, none => ({ w with unhandled := w.unhandled + info.finiteBudget }, {})
    | .out, some _ => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "t")

def runTrickleOpen :=
  let vr0 := createRun clex1 trickleLifGraph ({} : E1World) "t"
  stepRun clex1 trickleLifGraph (trickleAdapter false) {} vr0 1

def runTrickleThenClose :=
  stepRun clex1 trickleLifGraph (trickleAdapter true) {} runTrickleOpen 100

def drainContOutGraph : FlowGraph 1 2 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := some c1 }
    | _ => { measure := m0, conceptId := some c2 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .rest, weight := 1, bandwidth := .infinite }
  ]

structure DrainContWorld where
  tick    : Nat := 0
  out1Dts : List Rat := []
  out2Dts : List Rat := []
  deriving DecidableEq, Repr

def drainContAdapter : Adapter 1 2 DrainContWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .finite 10 })
    | .out, some c =>
      if c = c1 then (w, { effectiveB := .finite 4 }) else (w, { effectiveB := .infinite })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ =>
      if w.tick = 0 then ({ w with tick := 1 }, { amount := info.finiteBudget, shouldClose := false })
      else (w, { amount := 0, shouldClose := true })
    | .out, some c =>
      if c = c1 then ({ w with out1Dts := w.out1Dts ++ [info.dTau] }, { amount := 1 })
      else ({ w with out2Dts := w.out2Dts ++ [info.dTau] }, { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "dc")

def runDrainCont :=
  let vr0 := createRun clex2 drainContOutGraph ({} : DrainContWorld) "dc"
  runSteps clex2 drainContOutGraph drainContAdapter {} vr0 [(id, [], (1 : Rat) / 2), (id, [], 1)]

/-- Rogue diagnostic trigger adapter exercising all 5 `OgmrDiagnosticCode`s (`1..5` in `ogmr.h`:
    `bandwidthClamped`, `suppliedClamped`, `consumedClamped`, `matchGainClamped`, `activationLimitHit`)! -/
def diagTriggerAdapter : Adapter 1 1 (List DiagnosticCode) String where
  openChannel := fun ds info =>
    match info.direction, info.conceptId with
    | .inp, _ => (ds, { effectiveB := .finite 10 })
    | .out, some _ => (ds, { effectiveB := .finite (-5) }) -- `.bandwidthClamped`
    | .out, none => (ds, { effectiveB := .infinite })
  stepChannel := fun ds info =>
    match info.direction, info.conceptId with
    | .inp, _ => (ds, { amount := 50, shouldClose := true }) -- `50 > 10` triggers `.suppliedClamped`!
    | .out, some _ =>
      (ds, { amount := 99, matchList := [{ hitLocus := "h", gain := 2 }], shouldClose := true })
    | .out, none => (ds, {})
  closeChannel := fun ds _ => ds
  mergeLoci := fun ds _ => (ds, "dg")
  onDiagnostic := fun ds d => ds ++ [d.code]

def runAll5Diags : List DiagnosticCode :=
  let vr0 := createRun clex1 acyclicDag3HopGraph ([] : List DiagnosticCode) "dg"
  let vr1 := runSteps clex1 acyclicDag3HopGraph diagTriggerAdapter { maxActivationsPerStep := 1 } vr0 [(id, [], 1)] -- `.suppliedClamped`, `.activationLimitHit`!
  let vr2 := runSteps clex1 acyclicDag3HopGraph diagTriggerAdapter { maxActivationsPerStep := 10 } vr1 [(id, [], 1), (id, [2], 1)] -- `.bandwidthClamped`, `.consumedClamped`, `.matchGainClamped`!
  vr2.world

theorem e3_e4_e5_e6_trickle_draining_remdt_diagnostics_and_sourcetag_verified :
    (runTrickleOpen.run.ledger m0).held = (1 : Rat) / 3200000 ∧
    (runTrickleOpen.run.ledger m0).held < (1 : Rat) / 1000000 ∧
    runTrickleThenClose.run.status = .finished ∧
    (runTrickleThenClose.run.ledger m0).held = 0 ∧
    runDrainCont.run.status = .finished ∧
    runDrainCont.world.out1Dts = [(1 : Rat) / 2, (3 : Rat) / 4] ∧
    runDrainCont.world.out2Dts = [(1 : Rat) / 2, (1 : Rat) / 4] ∧
    maxWeightLocus "fallback" [("low", (2 : Rat)), ("high", 7), ("tie", 7)] = "high" ∧
    runAll5Diags = [.suppliedClamped, .activationLimitHit, .bandwidthClamped, .consumedClamped, .matchGainClamped] := by
  decide +kernel

/-! ### 5. SPEC-2 (APSP 4th Tie-Breaker by `MeasureId` Sequence) & SPEC-3 (Terminal Run `INVALID_STATE` Rejection) -/

def apspTieEdgesAB : List (ConvEdge 4 Rat) := [
  { u := ⟨0, by omega⟩, v := ⟨1, by omega⟩, rate := 1, loss := (1 : Rat) / 5 },
  { u := ⟨1, by omega⟩, v := ⟨3, by omega⟩, rate := 1, loss := (1 : Rat) / 5 },
  { u := ⟨0, by omega⟩, v := ⟨2, by omega⟩, rate := 1, loss := (1 : Rat) / 5 },
  { u := ⟨2, by omega⟩, v := ⟨3, by omega⟩, rate := 1, loss := (1 : Rat) / 5 }
]

def apspTieEdgesBA : List (ConvEdge 4 Rat) := [
  { u := ⟨0, by omega⟩, v := ⟨2, by omega⟩, rate := 1, loss := (1 : Rat) / 5 },
  { u := ⟨2, by omega⟩, v := ⟨3, by omega⟩, rate := 1, loss := (1 : Rat) / 5 },
  { u := ⟨0, by omega⟩, v := ⟨1, by omega⟩, rate := 1, loss := (1 : Rat) / 5 },
  { u := ⟨1, by omega⟩, v := ⟨3, by omega⟩, rate := 1, loss := (1 : Rat) / 5 }
]

def apiErrOf {α : Type} (r : Except ApiStatus α) : Option ApiStatus :=
  match r with
  | .error e => some e
  | .ok _ => none

theorem spec2_apsp_measure_id_tiebreak_and_spec3_terminal_invalid_state_verified :
    ((compileApsp apspTieEdgesAB ⟨0, by omega⟩ ⟨3, by omega⟩).map routeVertKey) = some [1, 3] ∧
    ((compileApsp apspTieEdgesBA ⟨0, by omega⟩ ⟨3, by omega⟩).map routeVertKey) = some [1, 3] ∧
    -- Active Run checks:
    (let vrAct := createRun clex2 drainContOutGraph ({} : DrainContWorld) "dc"
     apiErrOf (stepRunApi clex2 drainContOutGraph drainContAdapter {} vrAct (-1)) = some .invalidArgument ∧
     apiErrOf (wakeChannelApi clex2 drainContOutGraph vrAct 0) = some .invalidArgument ∧
     apiErrOf (wakeChannelApi clex2 drainContOutGraph vrAct 999) = some .notFound) ∧
    -- FINISHED Run checks (SPEC-3: Step, Cancel, Wake ALL fail with `OGMR_STATUS_INVALID_STATE`!):
    apiErrOf (stepRunApi clex2 drainContOutGraph drainContAdapter {} runDrainCont 1) = some .invalidState ∧
    apiErrOf (stepRunApi clex2 drainContOutGraph drainContAdapter {} runDrainCont 0) = some .invalidState ∧
    apiErrOf (cancelRunApi clex2 drainContOutGraph drainContAdapter runDrainCont) = some .invalidState ∧
    apiErrOf (wakeChannelApi clex2 drainContOutGraph runDrainCont 1) = some .invalidState ∧
    -- CANCELLED Run checks (SPEC-3: Step, Cancel, Wake ALL fail with `OGMR_STATUS_INVALID_STATE`!):
    (let vrCan := cancelRun clex2 drainContOutGraph drainContAdapter (createRun clex2 drainContOutGraph ({} : DrainContWorld) "dc")
     vrCan.run.status = .cancelled ∧
     apiErrOf (stepRunApi clex2 drainContOutGraph drainContAdapter {} vrCan 1) = some .invalidState ∧
     apiErrOf (cancelRunApi clex2 drainContOutGraph drainContAdapter vrCan) = some .invalidState ∧
     apiErrOf (wakeChannelApi clex2 drainContOutGraph vrCan 1) = some .invalidState) := by
  decide +kernel

/-! ### 6. Stage-2 `IntBuf → .lif` `EXACT_SUBSTEP` Equivalence, Multi-Match `OUT(NONE)` Slot Isolation & Stateless `Step/Close` Params -/

def lexParam : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ => { name := "beam", measure := some m0, params := [{ lo := 10, hi := 25 }] }

def clexParam : CompiledLexicon 1 1 := compileLexiconChecked lexParam

def directSubstepGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, threshold := 20, leak := (1 : Rat) / 2, conceptId := none }
    | _ => { measure := m0, conceptId := some c0, params := [99] } -- clamped to `[25]`!
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

def pipedSubstepGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, threshold := 20, leak := (1 : Rat) / 2, conceptId := none }
    | _ => { measure := m0, conceptId := some c0, params := [99] } -- clamped to `[25]`!
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 15 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

structure SubstepSlotWorld where
  outDts         : List Rat := []
  absorbed       : Rat := 0
  seenStepParam  : List Rat := []
  seenCloseParam : List Rat := []
  seenStepTag    : Nat := 0
  seenCloseTag   : Nat := 0
  unhOpenIds     : List Nat := []
  unhStepLog     : List (Nat × String) := []
  deriving DecidableEq, Repr

def substepSlotAdapter (directIn15 : Bool) : Adapter 1 1 SubstepSlotWorld String where
  openChannel := fun w info =>
    match info.direction with
    | .inp => (w, { effectiveB := if directIn15 then .finite 15 else .infinite })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ =>
      if directIn15 then (w, { amount := info.finiteBudget })
      else (w, { amount := 100, shouldClose := true })
    | .out, some _ =>
      ({ w with outDts := w.outDts ++ [info.dTau]
              , absorbed := w.absorbed + info.finiteBudget
              , seenStepParam := info.params
              , seenStepTag := info.sourceTag },
       { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w info =>
    match info.direction, info.conceptId with
    | .out, some _ => { w with seenCloseParam := info.params, seenCloseTag := info.sourceTag }
    | _, _ => w
  mergeLoci := fun w _ => (w, "sub")

def runSubstepDirect :=
  let vr0 := createRun clexParam directSubstepGraph ({} : SubstepSlotWorld) "sub" 77
  runSteps clexParam directSubstepGraph (substepSlotAdapter true) { stepMode := .exactSubstep, sourceTag := 77 } vr0
    [(id, [], 1), (id, [], 1), (id, [], 1)]

def runSubstepPiped :=
  let vr0 := createRun clexParam pipedSubstepGraph ({} : SubstepSlotWorld) "sub" 77
  runSteps clexParam pipedSubstepGraph (substepSlotAdapter false) { stepMode := .exactSubstep, sourceTag := 77 } vr0
    [(id, [], 1), (id, [], 1), (id, [], 1)]

def multiMatchUnwiredGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0, params := [20] }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

def multiMatchAdapter : Adapter 1 1 SubstepSlotWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .finite 10 })
    | .out, some _ => (w, { effectiveB := .finite 10 })
    | .out, none => ({ w with unhOpenIds := w.unhOpenIds ++ [info.channelId] }, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := info.finiteBudget })
    | .out, some _ =>
      (w, { amount := 0, matchList := [{ hitLocus := "enemyA", gain := (2 : Rat) / 5 },
                                       { hitLocus := "enemyB", gain := (2 : Rat) / 5 }] })
    | .out, none => ({ w with unhStepLog := w.unhStepLog ++ [(info.channelId, info.locus)] }, {})
  closeChannel := fun w info =>
    match info.direction, info.conceptId with
    | .out, some _ => { w with seenCloseParam := info.params, seenCloseTag := info.sourceTag }
    | _, _ => w
  mergeLoci := fun w _ => (w, "beam")

def runMultiMatchSlot :=
  let vr0 := createRun clexParam multiMatchUnwiredGraph ({} : SubstepSlotWorld) "beam" 77
  stepRun clexParam multiMatchUnwiredGraph multiMatchAdapter { sourceTag := 77 } vr0 1

theorem audit_stage2_substep_unhandled_slot_and_step_params_verified :
    -- 1. `IN(B=15) → .lif` and `IN(B=∞) → IntBuf(B=15) → .lif` cross `Θ=20` at the EXACT same `τ₀` & `remDt`!
    runSubstepDirect.world = runSubstepPiped.world ∧
    runSubstepPiped.world.absorbed = 20 ∧
    -- 2. Stateless `stepChannel` & `closeChannel` (both natural depletion & `cancelRun`) receive clamped `params` and `sourceTag`!
    runSubstepPiped.world.seenStepParam = [25] ∧
    runSubstepPiped.world.seenCloseParam = [25] ∧
    runSubstepPiped.world.seenStepTag = 77 ∧
    runSubstepPiped.world.seenCloseTag = 77 ∧
    (let vrCancelled := cancelRun clexParam multiMatchUnwiredGraph multiMatchAdapter runMultiMatchSlot
     vrCancelled.world.seenCloseParam = [20] ∧ vrCancelled.world.seenCloseTag = 77) ∧
    -- 3. Multi-match unwired spills (`enemyA`, `enemyB`) + `REST` spill (`beam`) open 3 distinct `OUT(NONE)` channels (zero same-tick collision!):
    runMultiMatchSlot.world.unhOpenIds.length = 3 ∧
    runMultiMatchSlot.world.unhOpenIds.Nodup ∧
    runMultiMatchSlot.world.unhStepLog.map Prod.snd = ["enemyA", "enemyB", "beam"] := by
  decide +kernel

end AuditTests

end OGMR.Examples
