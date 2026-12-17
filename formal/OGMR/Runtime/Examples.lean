import OGMR.Theory.Field
import OGMR.Theory.Boundary
import OGMR.Theory.Lexicon
import OGMR.Runtime.Ledger
import OGMR.Runtime.Graph
import OGMR.Runtime.Adapter
import OGMR.Runtime.Engine.Step
import OGMR.Runtime.Engine.Theorems
import OGMR.Runtime.Engine.TraceTheorems
import OGMR.Spec.Attr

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
  let vr0 := createRun clex graph ({} : MagicWorld) "caster" 0 1
  stepRun clex graph adp {} vr0 1

/-- **Topology & Mechanics**: A three-measure magic lexicon (`mana`, `fire`, `ice`) with indirect
conversion `fire → mana → ice` (via APSP) feeds a `mana` entry into a world sensor node: the
sensor's `MATCH` exit drives `shock`, the sensor's `REST` exit drives `heat`, and `heat`'s
downstream `REST` exit drives `nova`.

**Illustrative Outcomes**:
- Discrete execution at $B = +\infty$ produces **identically equal** world effects (`shock = 56`,
  `heat = 14`, `nova = 3`, `unhandled = (21/2 mana, 3 fire, 1 ice)`) and `held = 0` as large
  finite bandwidth $B = 10^6$ (representative theorem below);
- Companion theorem `Ex1.ex1_continuous_2a1_verified`: continuous execution ($B_{\text{in}} = 10$)
  maintains single persistent channels across ticks without close/reopen churn;
- Companion theorems `Ex1.ex1_throttled_sensor_p1_substep_invariant` and
  `Ex1.ex1_dt_zero_preserves_continuous_channels`: throttled continuous execution
  ($B_{\text{sensor}} = 4 < I = 10$) yields identical world state and `held = 6` across
  $1\times 1.0$, $2\times 0.5$, $4\times 0.25$, and interleaved $\Delta\tau = 0$ schedules. -/
@[ogmr_example runtimeScenarios 10 ex1 "Scenario 1: Multi-Measure Conversion Diamond and Throttled Sensor"]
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
    resInf.held mMana = 0 ∧
    resInf.held mFire = 0 ∧
    resInf.held mIce = 0 := by
  decide +kernel

def runContinuous :=
  let adp := magicAdapter (.finite 10) .infinite .infinite false
  let vr0 := createRun clex graph ({} : MagicWorld) "caster" 0 1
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

def runThrottled (sched : List ((MagicWorld → MagicWorld) × List ChannelHandle × Rat)) :=
  let adp := magicAdapter (.finite 10) (.finite 4) .infinite false
  let vr0 := createRun clex graph ({} : MagicWorld) "caster" 0 1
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
    runThrottled_1x1.held mMana = 6 ∧
    runThrottled_2x05.held mMana = 6 ∧
    runThrottled_4x025.held mMana = 6 := by
  decide +kernel

def runThrottled_withZeroTick :=
  runThrottled [(id, [], (1:Rat)/2), (id, [], 0), (id, [], (1:Rat)/2)]

theorem ex1_dt_zero_preserves_continuous_channels :
    runThrottled_withZeroTick.world = runThrottled_1x1.world ∧
    runThrottled_withZeroTick.world.sensorOpens = 1 ∧
    runThrottled_withZeroTick.world.shockOpens = 1 ∧
    runThrottled_withZeroTick.world.heatOpens = 1 ∧
    runThrottled_withZeroTick.world.unhandledOpens = 2 ∧
    runThrottled_withZeroTick.held mMana = 6 := by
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
    | 0 => { name := "ballistic", measure := some mFire, params := [{ lo := some 1, hi := some 100 }, { lo := some 1, hi := some 1000 }] }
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
  let vr0 := createRun clex graph2A ({} : PhysicsWorld) initLoc 0 1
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
  let vr0 := createRun clex graph2B_pierce ({} : PhysicsWorld) initLoc 0 1
  runSteps clex graph2B_pierce adp {} vr0 [(id, [], 0), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]

/-- **Topology & Mechanics**: A ballistic fireball projectile is modeled by a finite-bandwidth
flight channel (`propel`) whose `FLOW` exit powers a continuous healing aura, `MATCH` exit routes
impact energy to pierced enemies, and `REST` exit triggers residual detonation or self-loop continuation.

**Illustrative Outcomes**:
- **Multi-target pierce** (representative theorem below, plus companion `Ex2.ex2c_selfloop_piercing_verified`
  for the 1-node self-loop): sustains `heal = 8`, `propel = 12`, deals `36` to Enemy 1 and `44` to
  Enemy 2 (`8 + 12 + 36 + 44 = 100`);
- **Bare projectile** (companion `Ex2.ex2a_bare_fireball_verified`): consumes `9` for propulsion,
  emits `4` sparks via persistent `OUT(NONE)`, and releases `87` on wall impact (`9 + 4 + 87 = 100`, `status = FINISHED`);
- **Max-range & partial threshold detonation** (companions `Ex2.ex2b_maxrange_verified`,
  `Ex2.ex2b_partial_threshold_verified`): respects the sealed-buffer law while in flight and
  releases the full unspent pool cleanly upon channel close. -/
@[ogmr_example runtimeScenarios 20 ex2 "Scenario 2: Ballistic Projectile Carrier, Multi-Target Pierce, and Detonation"]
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
  let vr0 := createRun clex graph2C_selfLoopPierce ({} : PhysicsWorld) initLoc 0 1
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
  let vr0 := createRun clex g ({} : PhysicsWorld) initLoc 0 1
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
  let vr0 := createRun clex g ({} : PhysicsWorld) initLoc 0 1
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
    bound graph-agnostically by `EconomyWorld` popping participant deposit seats on `IN(gold)` open! -/
def graph : FlowGraph 1 2 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := mGold, conceptId := none }                            -- nBuyerA (Auto IN #1)
    | 1 => { measure := mGold, conceptId := none }                            -- nBuyerB (Auto IN #2)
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
  escrowCh        : Option ChannelHandle := none
  escrowStepCalls : Nat := 0
  mergeCalls      : Nat := 0
  pendingSeats    : List (EscrowLocus × Rat × Bool) := []
  activeDeposits  : List (ChannelHandle × Rat × Bool) := []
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
      match w.pendingSeats with
      | (loc, dep, cls) :: rest =>
        ({ w with pendingSeats := rest, activeDeposits := (info.channel, dep, cls) :: w.activeDeposits },
         { effectiveB := .infinite, newLocus := some loc })
      | [] => (w, { effectiveB := .infinite })
    | .out, some c =>
      if c = cEscrow then ({ w with escrowCh := some info.channel }, { effectiveB := .finite 0 })
      else (w, { effectiveB := .infinite })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    let bud := info.finiteBudget
    match info.direction, info.conceptId with
    | .inp, _ =>
      match w.activeDeposits.find? (fun p => p.1 = info.channel) with
      | some (_, dep, cls) =>
        let rest := w.activeDeposits.filter (fun p => p.1 ≠ info.channel)
        ({ w with activeDeposits := rest }, { amount := dep, shouldClose := cls })
      | none => (w, {})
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
  let vr0 := createRun clex graph ({ pendingSeats := [(locA, 60, true), (locB, 40, true)] } : EconomyWorld) emptyLoc 0 1
  runSteps clex graph economyAdapter {} vr0 [(id, [], 0), (id, [], 1)]

def runDeal :=
  let vr1 := runFunded
  let wakes := match vr1.world.escrowCh with | some ch => [ch] | none => []
  runSteps clex graph economyAdapter {} vr1 [(fun w => { w with escrowAction := some .deal }, wakes, 0)]

def runCancel :=
  let vr1 := runFunded
  let wakes := match vr1.world.escrowCh with | some ch => [ch] | none => []
  runSteps clex graph economyAdapter {} vr1 [(fun w => { w with escrowAction := some .cancel }, wakes, 0)]

def runCrowdfundFail :=
  let vr0 := createRun clex graph ({ pendingSeats := [(locA, 60, true), (locB, 0, true)] } : EconomyWorld) emptyLoc 0 1
  runSteps clex graph economyAdapter {} vr0 [(id, [], 0)]

/-- **Topology & Mechanics**: Two independent depositor `IN` entries merge into a shared thresholded
escrow pool ($\Theta = 100$) feeding an `escrow` action node with effective bandwidth $B_{\text{eff}} = 0$
(dormant hold). Because $B_{\text{eff}} = 0$, the channel executes **zero** `stepChannel` ticks while
waiting and wakes strictly via a payload-free `Wake` signal.

**Illustrative Outcomes**:
- Merged loci carry both depositors' weights in a single `mergeLoci` call (`mergeCalls = 1`, `escrowStepCalls = 0` while waiting);
- **Deal settled**: waking and matching transfers all `100` to Recipient C (`status = FINISHED`);
- **Cancelled deal**: waking and closing returns `(60, 40)` proportionally to Depositors A and B;
- **Underfunded failure**: closing entries below $\Theta$ flushes the unreachable `60` dead-state balance back to Depositor A. -/
@[ogmr_example runtimeScenarios 30 ex3 "Scenario 3: Dormant Escrow ($B_{\\text{eff}} = 0$) and Payload-Free Channel Wake"]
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
  let vr0 := createRun clex graph ({} : LaserWorld) "caster" 0 1
  runSteps clex graph (laserAdapter (.finite 15)) {} vr0
    [(id, [], 1), (id, [], 1), (id, [], 1), (fun w => { w with silenced := true }, [mkCh 0 1 1], 1)]

def runEx4_t7 :=
  runSteps clex graph (laserAdapter (.finite 15)) {} runEx4_t4 [(id, [], 1), (id, [], 1), (id, [], 1)]

/-- **Topology & Mechanics**: A minimal 2-node graph (`N_Charge` with $\Theta = 30, \gamma = 0.1$
connected via a finite-bandwidth internal pipe $B = 10$ to `N_Laser`) demonstrates automatic
boundary deduction, transitive `topologyBandwidth`, stream persistence, and intra-step timing.

**Illustrative Outcomes**:
- Core derives `topologyBandwidth = 10` for both entry `IN` and `N_Laser`, while the Adapter
  authoritatively sets $B_{\text{in}} = 15$ (representative theorem below);
- Silencing the caster at Tick 4 closes `IN` while keeping the Run `ACTIVE` until the internal pipe
  fully drains all `30` units (`laserOpens = 1`, zero channel thrash across empty/refill boundaries);
- Companion theorem `Ex4.ex4_n2_substep_fires_early_and_conserves`: in `EXACT_SUBSTEP` mode,
  intra-step threshold crossing at $\tau_0 \in (0, 1)$ propagates exact `remDt = 1 - τ₀` downstream
  (`0 < emitted < 10`), contrasting with `FIXED` mode (`emitted = 10`), while preserving exact ledger balance. -/
@[ogmr_example runtimeScenarios 40 ex4 "Scenario 4: Charge-and-Beam LIF Laser (FIXED vs EXACT_SUBSTEP)"]
theorem ex4_charge_laser_keepalive_verified :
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
  let vr0 := createRun clex losslessLaserGraph ({} : LaserWorld) "caster" 0 1
  runSteps clex losslessLaserGraph (laserAdapter (.finite 10)) {} vr0 (List.replicate 7 (id, [], 1))

theorem bug5_intbuf_boundary_empty_refill_zero_thrash :
    validateGraph clex losslessLaserGraph = true ∧
    runEx4_boundaryDrainRefill.world.laserOpens = 1 ∧
    runEx4_boundaryDrainRefill.world.laserEmitted = 50 ∧
    (runEx4_boundaryDrainRefill.run.ledger mFire).inflow = 70 ∧
    runEx4_boundaryDrainRefill.held mFire = 20 := by
  decide +kernel

def runEx4_fixed_t3 :=
  let vr0 := createRun clex graph ({} : LaserWorld) "caster" 0 1
  runSteps clex graph (laserAdapter (.finite 15)) { stepMode := .fixed } vr0
    [(id, [], 1), (id, [], 1), (id, [], 1)]

def runEx4_substep_t3 :=
  let vr0 := createRun clex graph ({} : LaserWorld) "caster" 0 1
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
    LedgerBalanced (runEx4_substep_t3.run.ledger mFire) (runEx4_substep_t3.held mFire) :=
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
  let vr0 := createRun clex graph ({} : EchoWorld) "echo" 0 1
  let sched : List ((EchoWorld → EchoWorld) × List ChannelHandle × Rat) :=
    [(id, [], 0)] ++ List.replicate 10 (id, [], (1:Rat)/2)
  runSteps clex graph echoAdapter {} vr0 sched

/-- **Topology & Mechanics**: An auto-`IN` router (`N_In`) feeds a contractive feedback splitter
(`N_A`), which splits half its measure (`w = 1/2, B = +∞`) to a pulse action node (`N_Pulse`,
`concept = pulse`) and half (`w = 1/2, B = 20`) through a finite-bandwidth pipe into a zero-leak
LIF accumulator (`N_B`, $\Theta = 10, \gamma = 0$) that feeds back (`w = 1, B = +∞`) to `N_A`,
producing a decaying train of echoes from an initial `100` mana pulse.

**Illustrative Outcomes**:
- Emits deterministic pulses `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]` (`absorbed = 95`);
- Once the remaining sub-threshold energy (`5` units, below $\Theta = 10$ after the final firing)
  can no longer fire and no upstream source remains live, Stage 3 flushes the dead-state remainder
  (`unhandled = 5`, `held = 0`) and terminates cleanly (`status = FINISHED`). -/
@[ogmr_example runtimeScenarios 50 ex5 "Scenario 5: Contractive Feedback Echo Loop and Dead-State Flush"]
theorem ex5_echo_feedback_verified :
    runEx5.run.status = .finished ∧
    runEx5.world.pulses = [50, 5, 5, 5, 5, 5, 5, 5, 5, 5] ∧
    runEx5.world.flushed = 5 ∧
    (runEx5.run.ledger mMana).absorbed = 95 ∧
    (runEx5.run.ledger mMana).unhandled = 5 ∧
    runEx5.held mMana = 0 := by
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
  shieldCh       : Option ChannelHandle := none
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
        ({ w with shieldActive := true, shieldCh := some info.channel }, { effectiveB := .finite 10 })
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
  let vr0 := createRun clex graph ({} : ShieldWorld) "P1" 0 1
  runSteps clex graph shieldAdapter {} vr0 [(id, [], 0), (id, [], 1), (id, [], 1)]

def runEx6_naturalExpiry :=
  runSteps clex graph shieldAdapter {} runEx6_t2 [(id, [], 1), (id, [], 1), (id, [], 1)]

def runEx6_shattered :=
  let wakes := match runEx6_t2.world.shieldCh with | some ch => [ch] | none => []
  runSteps clex graph shieldAdapter {} runEx6_t2 [(fun w => { w with shattered := true }, wakes, 0)]

def runEx6_shattered_dt1 :=
  let wakes := match runEx6_t2.world.shieldCh with | some ch => [ch] | none => []
  runSteps clex graph shieldAdapter {} runEx6_t2 [(fun w => { w with shattered := true }, wakes, 1)]

def runEx6_cancelled :=
  cancelRun clex graph shieldAdapter runEx6_t2

/-- **Topology & Mechanics**: A reversible magical barrier (`shield`) consumes continuous upkeep
(`10/s`) from a `50` mana pool while active, with a `REST` exit connected to a recoil shock node.

**Illustrative Outcomes**:
- **Natural expiry**: pays `50` total upkeep, closes with `DEPLETED`, reverts `shieldActive = false`,
  and deals `0` recoil damage;
- **External shatter via `Wake`**: waking at $t = 2$ (both at $\Delta\tau = 0$ and
  $\Delta\tau = 1$) pays `20` upkeep, closes with `BY_WORLD`, reverts `shieldActive = false`, and
  routes the sealed `30` remainder into `bossRecoilDmg = 30`;
- **Explicit `Cancel`**: immediately closes with `CANCELLED`, reverts `shieldActive = false`,
  and triggers `0` recoil (zero `stepChannel` calls, zero downstream cascades). -/
@[ogmr_example runtimeScenarios 60 ex6 "Scenario 6: Reversible Upkeep Shield, Shatter Recoil, and Cancellation Rollback"]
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
  let vr0 := createRun clex graph ({} : RitualWorld) [] 0 1
  runSteps clex graph adp {} vr0 (List.replicate 15 (id, [], 1))

def runDualCoincidence :=
  let adp := ritualAdapter true
  let vr0 := createRun clex graph ({} : RitualWorld) [] 0 1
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
  let vr0 := createRun clex graph ({} : StaggerRitualWorld) [] 0 1
  runSteps clex graph staggerRitualAdapter {} vr0
    [(id, [], (1 : Rat) / 2), (fun w => { w with fireLife := true }, [], (1 : Rat) / 5)]

def runStaggerOutsideWindow :=
  let vr0 := createRun clex graph ({} : StaggerRitualWorld) [] 0 1
  runSteps clex graph staggerRitualAdapter {} vr0
    [(id, [], 5), (fun w => { w with fireLife := true }, [], 1)]

/-- **Topology & Mechanics**: Two distinct measure sources (`spirit` and `lifespan`) convert into a
shared leaky coincidence gate ($\Theta = 90, \gamma = 0.5$) feeding a `summon` action node.

**Illustrative Outcomes**:
- **Dual-stream coincidence window** (representative theorem below): staggered arrival within the temporal window ($\Delta t = 0.5\text{ s}$)
  crosses $\Theta$ and fires `summon` (`energy = 90`, merged provenance `["spirit", "lifespan"]`),
  whereas arrival outside the window ($\Delta t = 5\text{ s}$) leaks below threshold (`summonCount = 0`);
- **Anti-spam resistance** (companions `Ex7.ex7_coincidence_join_verified`, `Ex7.ex7_single_source_cheat_impossible`):
  feeding only `spirit` repeatedly cannot reach $\Theta$ because its steady-state limit $I / \gamma$
  remains strictly below $\Theta$ (`summonCount = 0`). -/
@[ogmr_example runtimeScenarios 70 ex7 "Scenario 7: Coincidence Gate, Anti-Spam Leak, and Dual-Stream Activation"]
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
    let vr0 := createRun Ex1.clex Ex1.graph () "rogue" 0 1
    let vr1 := runSteps Ex1.clex Ex1.graph rogueNegBandwidthAdapter {} vr0 [(id, [], 1), (id, [], 1)]
    (vr1.run.ledger Ex1.mMana).inflow = 0 ∧
    RunInv (lowerGraph Ex1.clex Ex1.graph) vr1.run :=
  ⟨by decide +kernel, engine_runSteps_preserves_inv Ex1.clex Ex1.graph rogueNegBandwidthAdapter {} _ _⟩

def runRogueStep :=
  let vr0 := createRun Ex1.clex Ex1.graph (0 : Nat) "rogue" 0 1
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
    let vr0 := createRun clex1 contractiveZeroCycle (0 : Rat) "c" 0 1
    let vr1 := stepRun clex1 contractiveZeroCycle pulse100Adapter {} vr0 0
    vr1.run.status = .finished ∧
    vr1.world = 100 ∧
    vr1.held mA = 0 ∧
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
  emitted     : Rat := 0
  unhandled   : Rat := 0
  seenTags    : List String := []
  pendingLoci : List (List String) := [["srcA"], ["srcB"]]
  mergeCalls  : Nat := 0
  inSteps     : Nat := 0
  deriving DecidableEq, Repr

def pipeAdapter : Adapter 1 1 PipeWorld (List String) where
  openChannel := fun w info =>
    match info.direction with
    | .inp =>
      match w.pendingLoci with
      | tag :: rest => ({ w with pendingLoci := rest }, { effectiveB := .infinite, newLocus := some tag })
      | [] => (w, { effectiveB := .infinite })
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
  let vr0 := createRun clex1 pipeMergeGraph ({} : PipeWorld) [] 0 1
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
    let vr0 := createRun clex1 lifFuelGraph ({} : PipeWorld) "f" 0 1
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
  let vr0 := createRun clex1 wakeInfInGraph ({} : PipeWorld) ["init"] 0 1
  stepRun clex1 wakeInfInGraph wakeInfInAdapter {} vr0 0

def runWakeInfIn2 :=
  runSteps clex1 wakeInfInGraph wakeInfInAdapter {} runWakeInfIn1 [(id, [mkCh 0 1 1], 1)]

theorem bug3_wake_infinite_in_no_double_step_or_decay :
    runWakeInfIn1.world.inSteps = 1 ∧
    runWakeInfIn2.world.inSteps = 3 ∧
    runWakeInfIn2.world.seenTags = ["woken_locus"] ∧
    (runWakeInfIn2.run.ledger mA).inflow = 40 ∧
    -- Exact single β = 5/8 attenuation (`40 * 5/8 = 25` held, `15` leaked — ZERO double-step & ZERO `α * β` double-decay!):
    runWakeInfIn2.held mA = 25 ∧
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

/-- BUG-6 Regression: `IntBuf(B=4) + DirectIn(2/s) → OutCh(B_eff=6)` exact Stage-2 Refill-Then-Slice
    substep invariance (`1 × 1s == 2 × 0.5s == 4 × 0.25s`, `emitted = 6, held = 6`)! -/
def intBufToFiniteOutGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := mA, conceptId := none }      -- Single IN router (B_eff = 12: 2/s direct + 10/s into IntBuf)
    | 1 => { measure := mA, conceptId := none }      -- Intermediate router before IntBuf(B=4)
    | _ => { measure := mA, conceptId := some cOut } -- Finite OutCh (B_eff = 6)
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1:Rat)/6, bandwidth := .infinite },
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := (5:Rat)/6, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .finite 4 }
  ]

def intBufFiniteOutAdapter : Adapter 1 1 PipeWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .finite 12 })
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

def runBug6 (sched : List ((PipeWorld → PipeWorld) × List ChannelHandle × Rat)) :=
  let vr0 := createRun clex1 intBufToFiniteOutGraph ({} : PipeWorld) "s" 0 1
  runSteps clex1 intBufToFiniteOutGraph intBufFiniteOutAdapter {} vr0 sched

theorem bug6_intbuf_to_finite_out_substep_invariant :
    let r1 := runBug6 [(id, [], 1)]
    let r2 := runBug6 [(id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]
    let r4 := runBug6 [(id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4)]
    validateGraph clex1 intBufToFiniteOutGraph = true ∧
    r1.world.emitted = 6 ∧ r1.held mA = 6 ∧
    r2.world.emitted = 6 ∧ r2.held mA = 6 ∧
    r4.world.emitted = 6 ∧ r4.held mA = 6 := by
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
  concepts := fun _ => { name := "bad", measure := some mA, params := [{ lo := some 10, hi := some 5 }] }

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

def runIntBufCont (sched : List ((PipeWorld → PipeWorld) × List ChannelHandle × Rat)) :=
  let vr0 := createRun clex1 intBufContGraph ({} : PipeWorld) ["in"] 0 1
  runSteps clex1 intBufContGraph contPipeAdapter {} vr0 sched

theorem intbuf_stage2_zero_lag_substep_invariant :
    let r1 := runIntBufCont [(id, [], 1)]
    let r2 := runIntBufCont [(id, [], (1:Rat)/2), (id, [], (1:Rat)/2)]
    let r4 := runIntBufCont [(id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4), (id, [], (1:Rat)/4)]
    validateGraph clex1 intBufContGraph = true ∧
    topoInBandwidth clex1 intBufContGraph ⟨0, by omega⟩ = .finite 4 ∧
    topoOutBandwidth clex1 intBufContGraph ⟨1, by omega⟩ = .finite 4 ∧
    r1.world.emitted = 4 ∧ r1.held mA = 6 ∧
    r2.world.emitted = 4 ∧ r2.held mA = 6 ∧
    r4.world.emitted = 4 ∧ r4.held mA = 6 := by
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
  let vr0 := createRun clex2 earlyDepleteGraph ({} : TimingWorld) "p" 0 1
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

/-- Positive-real monotone Padé `[0/3]` + `quantumEpsilon` Conservation Flush Finite Termination! -/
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
  let vr0 := createRun clex1 decayTermGraph ({} : DecayWorld) "p" 0 1
  runSteps clex1 decayTermGraph decayAdapter { quantumEpsilon := (1 : Rat) / 1000000 } vr0 [(id, [], 0), (id, [], 100)]

theorem pade03_quantumEpsilon_finite_termination_verified :
    (defaultDecayModel.eval 2 100).1 ≤ (1 : Rat) / 1000000 ∧
    runDecayTerm.run.status = .finished ∧
    runDecayTerm.world.unhandled = 1 ∧
    runDecayTerm.held mA = 0 ∧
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

/-! ### 1. E1 Regression: Contractive Zero-Latency Cycles (`.router` & `.worldOut` `FLOW`) vs Acyclic DAG Tiny Slice -/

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
  let vr0 := createRun clex1 routerCycleGraph ({} : E1World) "e1" 0 1
  stepRun clex1 routerCycleGraph (e1Adapter (.finite 10) 10 false) {} vr0 1

def runE1WorldOutFlowCycle :=
  let vr0 := createRun clex1 worldOutFlowCycleGraph ({} : E1World) "e1" 0 1
  stepRun clex1 worldOutFlowCycleGraph (e1Adapter .infinite 10 true) {} vr0 1

def runE1DagTinySlice :=
  let tiny : Rat := (1 : Rat) / 10000000 -- strictly `< quantumEpsilon = 1 / 1000000`!
  let vr0 := createRun clex1 acyclicDag3HopGraph ({} : E1World) "e1" 0 1
  stepRun clex1 acyclicDag3HopGraph (e1Adapter .infinite tiny true) { quantumEpsilon := (1 : Rat) / 1000000 } vr0 1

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
  let vr0 := createRun clex2 diamondOutGraph ({} : E2World) "d" 0 1
  stepRun clex2 diamondOutGraph (e2Adapter .infinite) {} vr0 1

def runDiamondBig :=
  let vr0 := createRun clex2 diamondOutGraph ({} : E2World) "d" 0 1
  stepRun clex2 diamondOutGraph (e2Adapter (.finite 1000000)) {} vr0 1

def runPipe2Stage (dts : List Rat) :=
  let vr0 := createRun clex1 twoStagePipeGraph ({} : E2World) "p" 0 1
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
  let vr0 := createRun clex1 trickleLifGraph ({} : E1World) "t" 0 1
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
  let vr0 := createRun clex2 drainContOutGraph ({} : DrainContWorld) "dc" 0 1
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
  let vr0 := createRun clex1 acyclicDag3HopGraph ([] : List DiagnosticCode) "dg" 0 1
  let vr1 := runSteps clex1 acyclicDag3HopGraph diagTriggerAdapter { maxActivationsPerStep := 1 } vr0 [(id, [], 1)] -- `.suppliedClamped`, `.activationLimitHit`!
  let vr2 := runSteps clex1 acyclicDag3HopGraph diagTriggerAdapter { maxActivationsPerStep := 10 } vr1 [(id, [], 1), (id, [mkCh 0 1 2], 1)] -- `.bandwidthClamped`, `.consumedClamped`, `.matchGainClamped`!
  vr2.world

theorem e3_e4_e5_e6_trickle_draining_remdt_diagnostics_and_sourcetag_verified :
    runTrickleOpen.held m0 = (1 : Rat) / 3200000 ∧
    runTrickleOpen.held m0 < (1 : Rat) / 1000000 ∧
    runTrickleThenClose.run.status = .finished ∧
    runTrickleThenClose.held m0 = 0 ∧
    runDrainCont.run.status = .finished ∧
    runDrainCont.world.out1Dts = [(1 : Rat) / 2, (3 : Rat) / 4] ∧
    runDrainCont.world.out2Dts = [(1 : Rat) / 2, (3 : Rat) / 4] ∧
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
    -- Active Run checks (A1: `OgmrChannel` opaque handle!):
    (let vrAct := createRun clex2 drainContOutGraph ({} : DrainContWorld) "dc" 0 1
     apiErrOf (stepRunApi clex2 drainContOutGraph drainContAdapter {} vrAct (-1)) = some .invalidArgument ∧
     apiErrOf (wakeChannelApi clex2 drainContOutGraph vrAct none) = some .invalidArgument ∧
     apiErrOf (wakeChannelApi clex2 drainContOutGraph vrAct (some (mkCh 0 1 999))) = some .invalidState) ∧
    -- FINISHED Run checks (SPEC-3: Step, Cancel, Wake ALL fail with `OGMR_STATUS_INVALID_STATE`!):
    apiErrOf (stepRunApi clex2 drainContOutGraph drainContAdapter {} runDrainCont 1) = some .invalidState ∧
    apiErrOf (stepRunApi clex2 drainContOutGraph drainContAdapter {} runDrainCont 0) = some .invalidState ∧
    apiErrOf (cancelRunApi clex2 drainContOutGraph drainContAdapter runDrainCont) = some .invalidState ∧
    apiErrOf (wakeChannelApi clex2 drainContOutGraph runDrainCont (some (mkCh 0 1 1))) = some .invalidState ∧
    -- CANCELLED Run checks (SPEC-3: Step, Cancel, Wake ALL fail with `OGMR_STATUS_INVALID_STATE`!):
    (let vrCan := cancelRun clex2 drainContOutGraph drainContAdapter (createRun clex2 drainContOutGraph ({} : DrainContWorld) "dc" 0 1)
     vrCan.run.status = .cancelled ∧
     apiErrOf (stepRunApi clex2 drainContOutGraph drainContAdapter {} vrCan 1) = some .invalidState ∧
     apiErrOf (cancelRunApi clex2 drainContOutGraph drainContAdapter vrCan) = some .invalidState ∧
     apiErrOf (wakeChannelApi clex2 drainContOutGraph vrCan (some (mkCh 0 1 1))) = some .invalidState) := by
  decide +kernel

/-! ### 6. Stage-2 `IntBuf → .lif` `EXACT_SUBSTEP` Equivalence, Multi-Match `OUT(NONE)` Slot Isolation & Stateless `Step/Close` Params -/

def lexParam : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ => { name := "beam", measure := some m0, params := [{ lo := some 10, hi := some 25 }] }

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
  let vr0 := createRun clexParam directSubstepGraph ({} : SubstepSlotWorld) "sub" 77 1
  runSteps clexParam directSubstepGraph (substepSlotAdapter true) { stepMode := .exactSubstep } vr0
    [(id, [], 1), (id, [], 1), (id, [], 1)]

def runSubstepPiped :=
  let vr0 := createRun clexParam pipedSubstepGraph ({} : SubstepSlotWorld) "sub" 77 1
  runSteps clexParam pipedSubstepGraph (substepSlotAdapter false) { stepMode := .exactSubstep } vr0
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
    | .out, none => ({ w with unhOpenIds := w.unhOpenIds ++ [info.channel.slotId] }, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := info.finiteBudget })
    | .out, some _ =>
      (w, { amount := 0, matchList := [{ hitLocus := "enemyA", gain := (2 : Rat) / 5 },
                                       { hitLocus := "enemyB", gain := (2 : Rat) / 5 }] })
    | .out, none => ({ w with unhStepLog := w.unhStepLog ++ [(info.channel.slotId, info.locus)] }, {})
  closeChannel := fun w info =>
    match info.direction, info.conceptId with
    | .out, some _ => { w with seenCloseParam := info.params, seenCloseTag := info.sourceTag }
    | _, _ => w
  mergeLoci := fun w _ => (w, "beam")

def runMultiMatchSlot :=
  let vr0 := createRun clexParam multiMatchUnwiredGraph ({} : SubstepSlotWorld) "beam" 77 1
  stepRun clexParam multiMatchUnwiredGraph multiMatchAdapter {} vr0 1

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

/-! ### 7. v0.9.0 Meta-Audit Regression Suite (`B1/B2/B4/B5/B6/B7` + `M1-a,c,d,e` + Unbounded `ParamRange`) -/

/-- B1 / M2 Regression: multi-tick 2-stage `IntBuf(6) → IntBuf(4)` exact semigroup substep invariance
    across 2s (`[2] == [1,1] == [1/2,1/2,1/2,1/2] == 8`) and 3s (`[3] == [1,1,1] == 10`)! -/
theorem b1_multiTick_2stage_intbuf_substep_invariant :
    (runPipe2Stage [2]).world.absorbed = 8 ∧
    (runPipe2Stage [1, 1]).world.absorbed = 8 ∧
    (runPipe2Stage [(1 : Rat) / 2, (1 : Rat) / 2, (1 : Rat) / 2, (1 : Rat) / 2]).world.absorbed = 8 ∧
    (runPipe2Stage [3]).world.absorbed = 10 ∧
    (runPipe2Stage [1, 1, 1]).world.absorbed = 10 := by
  decide +kernel

/-- B2 Regression: wired multi-target `AddMatch("enemyA", 0.3)` + `AddMatch("enemyB", 0.3)` opens
    2 distinct downstream `OutCh`s (`StreamKey.matchSlot`) instead of merging into 1 channel! -/
def wiredMultiMatchGraph : FlowGraph 1 2 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := some c1 }
    | _ => { measure := m0, conceptId := some c2 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .match_, weight := 1, bandwidth := .infinite }
  ]

structure WiredMatchWorld where
  burnOpenLoci : List String := []
  burnHits     : List (String × Rat) := []
  deriving DecidableEq, Repr

def wiredMatchAdapter : Adapter 1 2 WiredMatchWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .finite 10 })
    | .out, some c =>
      if c = c2 then ({ w with burnOpenLoci := w.burnOpenLoci ++ [info.locus] }, { effectiveB := .infinite })
      else (w, { effectiveB := .finite 10 })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := info.finiteBudget })
    | .out, some c =>
      if c = c1 then
        (w, { amount := 0, matchList := [{ hitLocus := "enemyA", gain := (3 : Rat) / 10 },
                                         { hitLocus := "enemyB", gain := (3 : Rat) / 10 }] })
      else
        ({ w with burnHits := w.burnHits ++ [(info.locus, info.finiteBudget)] }, { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "m" xs)

def runWiredMultiMatch :=
  let vr0 := createRun clex2 wiredMultiMatchGraph ({} : WiredMatchWorld) "beam" 0 1
  stepRun clex2 wiredMultiMatchGraph wiredMatchAdapter {} vr0 1

/-- M1-a Regression: 3-branch fan-in `(C, 3), (B, 4), (A, 6)` with an intermediate `.router`
    merges in ONE `N`-ary `mergeLoci` call (`maxWeightLocus` picks `"A"`, NOT `"B"` from `3+4=7 > 6`)! -/
def fanIn3Graph : FlowGraph 1 1 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none } -- IN A (6)
    | 1 => { measure := m0, conceptId := none } -- IN B (4)
    | 2 => { measure := m0, conceptId := none } -- IN C (3) → router 3
    | 3 => { measure := m0, conceptId := none } -- intermediate router
    | _ => { measure := m0, threshold := 10, conceptId := some c0 } -- target LIF + OutCh
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨4, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨4, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨3, by omega⟩, toNode := ⟨4, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

structure FanIn3World where
  openIdx     : Nat := 0
  inSlots     : List (Nat × String × Rat) := []
  mergeCalls  : Nat := 0
  firedLocus  : String := ""
  deriving DecidableEq, Repr

def fanIn3Adapter : Adapter 1 1 FanIn3World String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ =>
      -- Assign `(C,3), (B,4), (A,6)` across the 3 auto-IN entries
      let (loc, amt) := match w.openIdx with
        | 0 => ("C", (3 : Rat))
        | 1 => ("B", (4 : Rat))
        | _ => ("A", (6 : Rat))
      ({ w with openIdx := w.openIdx + 1, inSlots := (info.channel.slotId, loc, amt) :: w.inSlots },
       { effectiveB := .infinite, newLocus := some loc })
    | .out, some _ => ({ w with firedLocus := info.locus }, { effectiveB := .infinite })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ =>
      match w.inSlots.find? (fun p => p.1 = info.channel.slotId) with
      | some (_, _, amt) => (w, { amount := amt, shouldClose := true })
      | none => (w, { amount := 0, shouldClose := true })
    | .out, some _ => (w, { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => ({ w with mergeCalls := w.mergeCalls + 1 }, maxWeightLocus "none" xs)

def runFanIn3 :=
  let vr0 := createRun clex1 fanIn3Graph ({} : FanIn3World) "init" 0 1
  stepRun clex1 fanIn3Graph fanIn3Adapter {} vr0 1

/-- M1-c & M1-e Regression: transitive stateless `.router` `topologyBandwidth` & 1-node vs 2-node `.lif → .worldOut` `topoB`! -/
def directTopoGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 10 }]

def routerSplicedTopoGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none } -- spliced stateless router
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 10 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def oneNodeLifOutGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, threshold := 5, conceptId := some c0 }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 10 }]

def twoNodeLifOutGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, threshold := 5, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 10 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

/-- M1-d Regression: parallel edges `w = 0.5 + 0.5` vs `w = 1.0` produce identical exact `EXACT_SUBSTEP` crossing (`remDt = 2/5`)! -/
def singleEdgeSubstepGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, threshold := 6, leak := 0, conceptId := some c0 }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

def parallelEdgeSubstepGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, threshold := 6, leak := 0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite },
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

/-- B7 Regression: `.lif` node with BOTH standing `α`-decay AND continuous inflow `β`-leak in the SAME tick
    flushes its persistent `OUT(NONE)` channel in AT MOST ONE `stepChannel` callback (`unhStepCount = 1`)! -/
def b7SingleStepLeakGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, threshold := 20, leak := 1, conceptId := some c0 }
  edges := [{ fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }]

structure SubstepCheckWorld where
  outDts       : List Rat := []
  absorbed     : Rat := 0
  unhStepCount : Nat := 0
  unhBudgetSum : Rat := 0
  deriving DecidableEq, Repr

def substepCheckAdapter : Adapter 1 1 SubstepCheckWorld String where
  openChannel := fun w info =>
    match info.direction with
    | .inp => (w, { effectiveB := .finite 10 })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := info.finiteBudget })
    | .out, some _ =>
      ({ w with outDts := w.outDts ++ [info.dTau], absorbed := w.absorbed + info.finiteBudget },
       { amount := info.finiteBudget })
    | .out, none =>
      ({ w with unhStepCount := w.unhStepCount + 1, unhBudgetSum := w.unhBudgetSum + info.finiteBudget }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)

def runSingleEdgeSubstep :=
  let vr0 := createRun clex1 singleEdgeSubstepGraph ({} : SubstepCheckWorld) "p" 0 1
  stepRun clex1 singleEdgeSubstepGraph substepCheckAdapter { stepMode := .exactSubstep } vr0 1

def runParallelEdgeSubstep :=
  let vr0 := createRun clex1 parallelEdgeSubstepGraph ({} : SubstepCheckWorld) "p" 0 1
  stepRun clex1 parallelEdgeSubstepGraph substepCheckAdapter { stepMode := .exactSubstep } vr0 1

def runB7SingleStepLeakTick2 :=
  let vr0 := createRun clex1 b7SingleStepLeakGraph ({} : SubstepCheckWorld) "p" 0 1
  let vr1 := stepRun clex1 b7SingleStepLeakGraph substepCheckAdapter {} vr0 1
  -- Tick 2 has BOTH standing `nodeAcc > 0` `α`-decay AND new continuous inflow `β`-leak on the same `.lif` node!
  stepRun clex1 b7SingleStepLeakGraph substepCheckAdapter {} { vr1 with world := { vr1.world with unhStepCount := 0 } } 1

/-- B5 Regression: `openChannel` returning `shouldClose = true` immediately closes `OutCh #1` without
    hijacking sibling discrete pulses! -/
def openCloseSiblingGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none } -- IN1
    | 1 => { measure := m0, conceptId := none } -- IN2
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

structure OpenCloseWorld where
  outOpens   : Nat := 0
  outSteps   : Nat := 0
  outCloses  : List CloseReason := []
  absorbed   : Rat := 0
  unhandled  : Rat := 0
  deriving DecidableEq, Repr

def openCloseSiblingAdapter : Adapter 1 1 OpenCloseWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .infinite })
    | .out, some _ =>
      let closeFirst := w.outOpens == 0
      ({ w with outOpens := w.outOpens + 1 }, { effectiveB := .infinite, shouldClose := closeFirst })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 10, shouldClose := true })
    | .out, some _ => ({ w with outSteps := w.outSteps + 1, absorbed := w.absorbed + info.finiteBudget }, { amount := info.finiteBudget })
    | .out, none => ({ w with unhandled := w.unhandled + info.finiteBudget }, {})
  closeChannel := fun w info =>
    match info.direction, info.conceptId with
    | .out, some _ => { w with outCloses := w.outCloses ++ [info.reason] }
    | _, _ => w
  mergeLoci := fun w _ => (w, "oc")

def runOpenCloseSibling :=
  let vr0 := createRun clex1 openCloseSiblingGraph ({} : OpenCloseWorld) "oc" 0 1
  stepRun clex1 openCloseSiblingGraph openCloseSiblingAdapter {} vr0 1

/-- B6 (5a) Regression: `IN(B_eff = 0)` immediately closes with `.byWorld` and finishes on Tick 1! -/
def zeroInAdapter : Adapter 1 1 (List CloseReason) String where
  openChannel := fun rs info =>
    match info.direction with
    | .inp => (rs, { effectiveB := .finite 0 })
    | .out => (rs, { effectiveB := .infinite })
  stepChannel := fun rs _ => (rs, {})
  closeChannel := fun rs info => rs ++ [info.reason]
  mergeLoci := fun rs _ => (rs, "z")

def runZeroIn :=
  let vr0 := createRun clex1 directTopoGraph ([] : List CloseReason) "z" 0 1
  stepRun clex1 directTopoGraph zeroInAdapter {} vr0 1

/-- Unbounded `ParamRange` (`lo := none, hi := none`) & `lexiconFindMeasure / lexiconFindConcept`! -/
def unboundedRangeLex : Lexicon 1 1 where
  measureNames := fun _ => "mana"
  converts := []
  concepts := fun _ =>
    { name := "open_op", measure := none
    , params := [{ lo := none, hi := none }, { lo := some 0, hi := none }, { lo := none, hi := some 10 }] }

theorem audit_v090_b2_b4_b5_b6_b7_and_m1_regressions_verified :
    -- B2: wired multi-target `AddMatch` opens 2 separate downstream `OutCh`s
    runWiredMultiMatch.world.burnOpenLoci = ["enemyA", "enemyB"] ∧
    runWiredMultiMatch.world.burnHits = [("enemyA", 3), ("enemyB", 3)] ∧
    -- M1-a: 3-branch fan-in `(C,3),(B,4),(A,6)` + intermediate `.router` merges in 1 `N`-ary call -> `"A"`!
    runFanIn3.world.mergeCalls = 1 ∧
    runFanIn3.world.firedLocus = "A" ∧
    -- M1-c & M1-e: transitive `topologyBandwidth` invariance across router splice & 1-node vs 2-node `.lif → .worldOut`
    ((lowerGraph clex1 directTopoGraph).inEntries.map (·.topoB) =
     (lowerGraph clex1 routerSplicedTopoGraph).inEntries.map (·.topoB)) ∧
    ((lowerGraph clex1 oneNodeLifOutGraph).nodes ⟨3, by omega⟩ =
     (lowerGraph clex1 twoNodeLifOutGraph).nodes ⟨2, by omega⟩) ∧
    -- M1-d & B7: parallel wire `w = 0.5 + 0.5 == w = 1.0` in `EXACT_SUBSTEP` (`remDt = 2/5`) AND single-step per-tick `OUT(NONE)`!
    runSingleEdgeSubstep.world = runParallelEdgeSubstep.world ∧
    runSingleEdgeSubstep.world.outDts = [(2 : Rat) / 5] ∧
    runB7SingleStepLeakTick2.world.unhStepCount = 1 ∧
    -- B5: immediate `openChannel` close on `OutCh #1` leaves `OutCh #2` un-hijacked (`absorbed = 10, unhandled = 10`)!
    runOpenCloseSibling.world.outOpens = 2 ∧
    runOpenCloseSibling.world.outSteps = 1 ∧
    runOpenCloseSibling.world.absorbed = 10 ∧
    runOpenCloseSibling.world.unhandled = 10 ∧
    runOpenCloseSibling.world.outCloses = [.byWorld, .depleted] ∧
    -- B6 (5a): `IN(B_eff = 0)` immediately closes with `.byWorld` & finishes (zero zombie ACTIVE run)!
    runZeroIn.run.status = .finished ∧
    runZeroIn.world = [.byWorld] ∧
    -- Unbounded `ParamRange` compiles & clamps cleanly (`[-∞, +∞]`, `[0, +∞]`, `[-∞, 10]`)!
    (compileLexicon unboundedRangeLex).isSome = true ∧
    ParamRange.clamp { lo := none, hi := none } (-999) = -999 ∧
    ParamRange.clamp { lo := some 0, hi := none } (-5) = 0 ∧
    ParamRange.clamp { lo := none, hi := some 10 } 25 = 10 := by
  have hSub1 : runSingleEdgeSubstep.world = { outDts := [(2 : Rat) / 5], absorbed := 6, unhStepCount := 0, unhBudgetSum := 0 } := by decide +kernel
  have hSub2 : runParallelEdgeSubstep.world = { outDts := [(2 : Rat) / 5], absorbed := 6, unhStepCount := 0, unhBudgetSum := 0 } := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, hSub1.trans hSub2.symm, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Track 1 / Track 3 End-to-End Formal Regression Suite (`v0.9.0` audit fixes):
    1. `T1-H1`: `EXACT_SUBSTEP` empty `IntBuf` late LIF refill uses refill `remDt = 1/6` (delivers `1/2`, not `1`).
    2. `T1-H2`: `EXACT_SUBSTEP` simultaneous direct + piped LIF inflows coalesce (`remDt = 1/4` matches both-unbounded).
    3. `T1-M5`: finite-bandwidth `OUT` `FLOW` self-loop resets `exitZeroHops = 0` after positive finite step (`1/1000` survives).
    4. `T1-M6` / `A2`: zero-progress zero-latency `REST` self-loop dissipates to `OUT(NONE)` in 1 tick (both `open.shouldClose` and `B_eff=+∞, consumed=0`).
    5. `T1-M7`: `openChannel` returning `shouldClose = true` closes concept channel STRICTLY BEFORE `OUT(NONE)` callbacks.
    6. `T1-M8`: finite pipe `IntBuf` accumulates raw loci `[2, 3, 4]` and dispatches ONE N-ary `mergeLoci` selecting `"L4"`.
    7. `T3-M8`: zero-weight edge from open `OUT` does NOT block dead-upstream LIF quantum flush. -/

def t1h1EmptyPipeGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, threshold := 1, leak := 0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .finite 3 }
  ]

def t1h1Adapter : Adapter 1 1 Rat String where
  openChannel := fun w info =>
    match info.direction with
    | .inp => (w, { effectiveB := .finite ((3 : Rat) / 2) })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := info.finiteBudget })
    | .out, some _ => (w + info.finiteBudget, { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)

def runT1H1 :=
  let vr0 := createRun clex1 t1h1EmptyPipeGraph (0 : Rat) "p" 0 1
  let vr1 := stepRun clex1 t1h1EmptyPipeGraph t1h1Adapter { stepMode := .exactSubstep } vr0 1
  stepRun clex1 t1h1EmptyPipeGraph t1h1Adapter { stepMode := .exactSubstep } vr1 ((1 : Rat) / 2)

def t1h2SimulLifGraph (pipeB : Bandwidth Rat) : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | 2 => { measure := m0, threshold := (3 : Rat) / 2, leak := 0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := pipeB },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def t1h2Adapter : Adapter 1 1 (List Rat) String where
  openChannel := fun w info =>
    match info.direction with
    | .inp => (w, { effectiveB := .finite 1 })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := info.finiteBudget })
    | .out, some _ => (w ++ [info.dTau], { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)

def runT1H2Direct :=
  let vr0 := createRun clex1 (t1h2SimulLifGraph .infinite) ([] : List Rat) "p" 0 1
  stepRun clex1 (t1h2SimulLifGraph .infinite) t1h2Adapter { stepMode := .exactSubstep } vr0 1

def runT1H2Mixed :=
  let vr0 := createRun clex1 (t1h2SimulLifGraph (.finite 1)) ([] : List Rat) "p" 0 1
  stepRun clex1 (t1h2SimulLifGraph (.finite 1)) t1h2Adapter { stepMode := .exactSubstep } vr0 1

/-- Same-SCC simultaneous direct + ready finite-pipe input to a zero-leak LIF (`theta = 3/2`):
    adding an initially empty finite feedback edge `LIF 2 -> router 1` merges `1` and `2` into
    the same SCC, yet `EXACT_SUBSTEP` MUST still coalesce both inflows (`dTau = 1/4`). -/
def t1h2SameSccGraph : FlowGraph 1 1 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | 2 => { measure := m0, threshold := (3 : Rat) / 2, leak := 0, conceptId := none }
    | 3 => { measure := m0, conceptId := some c0 }
    | _ => { measure := m0, conceptId := none }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨4, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .finite 1 },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .finite 1 },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

def runT1H2SameScc :=
  let vr0 := createRun clex1 t1h2SameSccGraph ([] : List Rat) "p" 0 1
  stepRun clex1 t1h2SameSccGraph t1h2Adapter { stepMode := .exactSubstep } vr0 1

def t1m5FlowSelfLoopGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, exit := some .flow, weight := (1 : Rat) / 10, bandwidth := .infinite }
  ]

def t1m5Adapter : Adapter 1 1 (List Rat) String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .infinite })
    | .out, some _ => (w, { effectiveB := .finite 1 })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ => (w ++ [info.finiteBudget], { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)

def runT1M5 :=
  let cfg : RunConfig := { quantumEpsilon := (1 : Rat) / 5 }
  let vr0 := createRun clex1 t1m5FlowSelfLoopGraph ([] : List Rat) "p" 0 1
  runSteps clex1 t1m5FlowSelfLoopGraph t1m5Adapter cfg vr0 [(id, [], 1), (id, [], 1)]

def t1m6RestSelfLoopGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, exit := some .rest, weight := 1, bandwidth := .infinite }
  ]

structure RestLoopWorld where
  unhandled : Rat := 0
  diags     : Nat := 0
  deriving DecidableEq, Repr

def t1m6Adapter (rejectOnOpen : Bool) : Adapter 1 1 RestLoopWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .infinite })
    | .out, some _ => (w, { effectiveB := .infinite, shouldClose := rejectOnOpen })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ => (w, { amount := 0 })
    | .out, none => ({ w with unhandled := w.unhandled + info.finiteBudget }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)
  onDiagnostic := fun w _ => { w with diags := w.diags + 1 }

def runT1M6OpenReject :=
  let vr0 := createRun clex1 t1m6RestSelfLoopGraph ({} : RestLoopWorld) "p" 0 1
  stepRun clex1 t1m6RestSelfLoopGraph (t1m6Adapter true) { maxActivationsPerStep := 10 } vr0 1

def runT1M6StepZero :=
  let vr0 := createRun clex1 t1m6RestSelfLoopGraph ({} : RestLoopWorld) "p" 0 1
  stepRun clex1 t1m6RestSelfLoopGraph (t1m6Adapter false) { maxActivationsPerStep := 10 } vr0 1

/-- Validated unit-weight `A --REST--> B --FLOW--> A` cycle (`in 0 -> A`, `A --REST(1)--> B`,
    `B --FLOW(1)--> A`): both immediate open rejection at `A` and infinite-bandwidth zero-progress
    stepping at `A` MUST dissipate cleanly with zero diagnostics. -/
def t1m6RestFlowCycleGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := some c0 }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .rest, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨1, by omega⟩, exit := some .flow, weight := 1, bandwidth := .infinite }
  ]

def t1m6RestFlowAdapter (rejectAOnOpen : Bool) : Adapter 1 1 RestLoopWorld String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .infinite })
    | .out, some _ =>
      -- Open rejection only on the first concept channel (node A, slot 2); node B stays open to forward FLOW
      let rej := rejectAOnOpen && decide (info.channel.slotId = 2)
      (w, { effectiveB := .infinite, shouldClose := rej })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ => (w, { amount := 0 })
    | .out, none => ({ w with unhandled := w.unhandled + info.finiteBudget }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)
  onDiagnostic := fun w _ => { w with diags := w.diags + 1 }

def runT1M6RestFlowOpen :=
  let vr0 := createRun clex1 t1m6RestFlowCycleGraph ({} : RestLoopWorld) "p" 0 1
  stepRun clex1 t1m6RestFlowCycleGraph (t1m6RestFlowAdapter true) { maxActivationsPerStep := 10 } vr0 1

def runT1M6RestFlowStep :=
  let vr0 := createRun clex1 t1m6RestFlowCycleGraph ({} : RestLoopWorld) "p" 0 1
  stepRun clex1 t1m6RestFlowCycleGraph (t1m6RestFlowAdapter false) { maxActivationsPerStep := 10 } vr0 1

/-- REST self-loop where the adapter reports a single zero-gain `MATCH` (`gain = 0`): MUST STILL
    be treated as zero-progress and dissipate cleanly with zero diagnostics. -/
def t1m6ZeroGainMatchAdapter : Adapter 1 1 RestLoopWorld String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ => (w, { amount := 0, matchList := [{ hitLocus := "p", gain := 0 }] })
    | .out, none => ({ w with unhandled := w.unhandled + info.finiteBudget }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)
  onDiagnostic := fun w _ => { w with diags := w.diags + 1 }

def runT1M6ZeroGainMatch :=
  let vr0 := createRun clex1 t1m6RestSelfLoopGraph ({} : RestLoopWorld) "p" 0 1
  stepRun clex1 t1m6RestSelfLoopGraph t1m6ZeroGainMatchAdapter { maxActivationsPerStep := 10 } vr0 1

/-- Validated graph with isolated auto-IN `0` and unfed cyclic router SCC `1` (`w=1/2, B=100`
    self-loop, `w=1/2, B=7` to `worldOut 2`): exact supply fixed point `S(1) = 0`, so
    `topoOutBandwidth = .finite 0`. -/
def t1m4UnfedCyclicRouterGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .finite 100 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .finite 7 }
  ]

def t1m7OrderAdapter : Adapter 1 1 (List String) String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .infinite })
    | .out, some _ => (w ++ ["openC"], { effectiveB := .infinite, shouldClose := true })
    | .out, none => (w ++ ["openU"], { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ => (w ++ ["stepC"], { amount := 0 })
    | .out, none => (w ++ ["stepU"], {})
  closeChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => w
    | .out, some _ => w ++ ["closeC"]
    | .out, none => w ++ ["closeU"]
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)

def runT1M7Order :=
  let vr0 := createRun clex1 directTopoGraph ([] : List String) "p" 0 1
  stepRun clex1 directTopoGraph t1m7OrderAdapter {} vr0 1

def t1m8PipeNaryGraph : FlowGraph 1 1 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | 2 => { measure := m0, conceptId := none }
    | 3 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨3, by omega⟩, toNode := ⟨4, by omega⟩, weight := 1, bandwidth := .finite 100 }
  ]

structure NaryPipeWorld where
  inIdx      : Nat := 0
  mergeCalls : Nat := 0
  seenLocus  : String := ""
  deriving DecidableEq, Repr

def t1m8Adapter : Adapter 1 1 NaryPipeWorld String where
  openChannel := fun w info =>
    match info.direction with
    | .inp =>
      let loc := match w.inIdx with | 0 => "L2" | 1 => "L3" | _ => "L4"
      ({ w with inIdx := w.inIdx + 1 }, { effectiveB := .infinite, newLocus := some loc })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ =>
      let amt : Rat := if info.locus == "L2" then 2 else if info.locus == "L3" then 3 else 4
      (w, { amount := amt, shouldClose := true })
    | .out, some _ => ({ w with seenLocus := info.locus }, { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => ({ w with mergeCalls := w.mergeCalls + 1 }, maxWeightLocus "p" xs)

def runT1M8Nary :=
  let vr0 := createRun clex1 t1m8PipeNaryGraph ({} : NaryPipeWorld) "p" 0 1
  stepRun clex1 t1m8PipeNaryGraph t1m8Adapter {} vr0 1

def t3m8ZeroWeightOutLifGraph : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := some c0 }
    | 2 => { measure := m0, conceptId := none }
    | _ => { measure := m0, threshold := 10, leak := 1, conceptId := none }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨3, by omega⟩, exit := some .rest, weight := 0, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def t3m8Adapter : Adapter 1 1 Rat String where
  openChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { effectiveB := .infinite })
    | .out, some _ => (w, { effectiveB := .finite 0 })
    | .out, none => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ => (w, { amount := 0 })
    | .out, none => (w + info.finiteBudget, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)

def runT3M8 :=
  let cfg : RunConfig := { quantumEpsilon := (1 : Rat) / 10 }
  let vr0 := createRun clex1 t3m8ZeroWeightOutLifGraph (0 : Rat) "p" 0 1
  runSteps clex1 t3m8ZeroWeightOutLifGraph t3m8Adapter cfg vr0 [(id, [], 1), (id, [], 1)]

/-- Round 3 T1-R3-M1 regression: validated 5-node graph with unequal overlapping continuous inflow
    windows on a target LIF (`theta = 1, gamma = 0`):
    - Entry `0` feeds target LIF `3` directly at rate `1` over `[0, 1]`;
    - Entry `1` feeds upstream LIF `2` (`theta = 1/2, gamma = 0`) at rate `1` over `[0, 1]`, which
      fires `1/2` at `t = 1/2` into a `B = 1` pipe `2 -> 3` (`remDt = 1/2`, rate `1` over `[1/2, 1]`);
    - Target LIF `3` crosses `theta = 1` at exact `t = 3/4` -> OUT node `4` receives `dTau = 1/4`! -/
def t1r3UnequalWindowGraph : FlowGraph 1 1 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | 2 => { measure := m0, threshold := (1 : Rat) / 2, leak := 0, conceptId := none }
    | 3 => { measure := m0, threshold := 1, leak := 0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .finite 1 },
    { fromNode := ⟨3, by omega⟩, toNode := ⟨4, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def t1r3UnequalWindowAdapter : Adapter 1 1 (List Rat) String where
  openChannel := fun w info =>
    match info.direction with
    | .inp => (w, { effectiveB := .finite 1 })
    | .out => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := info.finiteBudget, shouldClose := true })
    | .out, some _ => (w ++ [info.dTau], { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)

def runT1R3UnequalWindow :=
  let vr0 := createRun clex1 t1r3UnequalWindowGraph ([] : List Rat) "p" 0 1
  stepRun clex1 t1r3UnequalWindowGraph t1r3UnequalWindowAdapter { stepMode := .exactSubstep } vr0 1

/-- Round 4 T1-R4-M1 regression: validated 5-node feedback-SCC graph where upstream LIF `2`
    (`theta = 1/2`, rate `1` over `[0, 1]`) and downstream LIF `3` (`theta = 3/4`, direct rate
    `1/2` over `[0, 1]`) share an SCC via an initially-empty finite feedback edge `3 -> 2`
    (`weight = 1/2, B = 1`). LIF `2` crosses at `t = 1/2` into `B = 1` pipe `2 -> 3` (rate `1`
    over `[1/2, 1]`), so LIF `3` crosses at exact `t = 5/6` and OUT `4` receives `dTau = 1/6`! -/
def t1r4FeedbackUnequalWindowGraph : FlowGraph 1 1 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | 2 => { measure := m0, threshold := (1 : Rat) / 2, leak := 0, conceptId := none }
    | 3 => { measure := m0, threshold := (3 : Rat) / 4, leak := 0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨3, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := 1, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨3, by omega⟩, weight := 1, bandwidth := .finite 1 },
    { fromNode := ⟨3, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .finite 1 },
    { fromNode := ⟨3, by omega⟩, toNode := ⟨4, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

def runT1R4FeedbackUnequalWindow :=
  let vr0 := createRun clex1 t1r4FeedbackUnequalWindowGraph ([] : List Rat) "p" 0 1
  stepRun clex1 t1r4FeedbackUnequalWindowGraph t1r3UnequalWindowAdapter { stepMode := .exactSubstep } vr0 1

/-- Round 4 T2-R4-M1 regressions: contractive infinite-bandwidth router self-loops (`weight = 1/2,
    B = +∞`) MUST bypass the `+∞` fast path and yield exact steady-state `topoOutBandwidth`:
    `0` when unfed (`t2r4InfLoopUnfedGraph`), and `1` when fed by `B = 1` (`t2r4InfLoopFedGraph`,
    solving `S = 1 + (1/2) S = 2`, `OUT = (1/2) * 2 = 1`). -/
def t2r4InfLoopUnfedGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

def t2r4InfLoopFedGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 1 => { measure := m0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 1 },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1 : Rat) / 2, bandwidth := .infinite }
  ]

/-- Round 3 T1-R3-M2 regression: on validated `A --REST(1)--> B --FLOW(1)--> A`, `B` receives
    `budget = 0` (100% FLOW) and reports positive `gain = 1` on its zero-budget step (0 routed
    `MATCH` measure). MUST STILL propagate `zeroRejected` on `FLOW` and dissipate with 0 diags. -/
def t1r3PosGainZeroBudgetAdapter : Adapter 1 1 RestLoopWorld String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ =>
      if decide (info.finiteBudget = 0) then
        (w, { amount := 0, matchList := [{ hitLocus := "p", gain := 1 }] })
      else
        (w, { amount := 0 })
    | .out, none => ({ w with unhandled := w.unhandled + info.finiteBudget }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)
  onDiagnostic := fun w _ => { w with diags := w.diags + 1 }

def runT1R3PosGainZeroBudget :=
  let vr0 := createRun clex1 t1m6RestFlowCycleGraph ({} : RestLoopWorld) "p" 0 1
  stepRun clex1 t1m6RestFlowCycleGraph t1r3PosGainZeroBudgetAdapter { maxActivationsPerStep := 10 } vr0 1

/-- Round 3 T1-R3-L2 regression: standalone `resolvePoolLocus` with zero-weight incoming entries
    emits 0 `mergeLoci` callbacks and returns the fallback locus directly. -/
def runT1R3ZeroWeightMergeCount : Nat :=
  let adp : Adapter 1 1 Nat String :=
    { openChannel := fun w _ => (w, { effectiveB := .infinite })
    , stepChannel := fun w _ => (w, {})
    , closeChannel := fun w _ => w
    , mergeLoci := fun w xs => (w + 1, maxWeightLocus "fb" xs) }
  (resolvePoolLocus adp 0 "fb" none [("a", 0), ("b", 0)]).1

theorem audit_v090_track1_track3_regressions_verified :
    runT1H1.world = (3 : Rat) / 2 ∧
    runT1H1.held m0 = (3 : Rat) / 4 ∧
    runT1H2Direct.world = [(1 : Rat) / 4] ∧
    runT1H2Mixed.world = [(1 : Rat) / 4] ∧
    validateGraph clex1 t1h2SameSccGraph = true ∧
    runT1H2SameScc.world = [(1 : Rat) / 4] ∧
    validateGraph clex1 t1r3UnequalWindowGraph = true ∧
    runT1R3UnequalWindow.world = [(1 : Rat) / 4] ∧
    validateGraph clex1 t1r4FeedbackUnequalWindowGraph = true ∧
    runT1R4FeedbackUnequalWindow.world = [(1 : Rat) / 6] ∧
    validateGraph clex1 t2r4InfLoopUnfedGraph = true ∧
    topoOutBandwidth clex1 t2r4InfLoopUnfedGraph ⟨2, by omega⟩ = .finite 0 ∧
    validateGraph clex1 t2r4InfLoopFedGraph = true ∧
    topoOutBandwidth clex1 t2r4InfLoopFedGraph ⟨2, by omega⟩ = .finite 1 ∧
    runT1M5.world = [(9 : Rat) / 10, (9 : Rat) / 100, (9 : Rat) / 1000, (9 : Rat) / 10000] ∧
    runT1M6OpenReject.run.status = .finished ∧
    runT1M6OpenReject.world = { unhandled := 1, diags := 0 } ∧
    runT1M6StepZero.run.status = .finished ∧
    runT1M6StepZero.world = { unhandled := 1, diags := 0 } ∧
    validateGraph clex1 t1m6RestFlowCycleGraph = true ∧
    runT1M6RestFlowOpen.run.status = .finished ∧
    runT1M6RestFlowOpen.world = { unhandled := 1, diags := 0 } ∧
    runT1M6RestFlowStep.run.status = .finished ∧
    runT1M6RestFlowStep.world = { unhandled := 1, diags := 0 } ∧
    runT1M6ZeroGainMatch.run.status = .finished ∧
    runT1M6ZeroGainMatch.world = { unhandled := 1, diags := 0 } ∧
    runT1R3PosGainZeroBudget.run.status = .finished ∧
    runT1R3PosGainZeroBudget.world = { unhandled := 1, diags := 0 } ∧
    runT1R3ZeroWeightMergeCount = 0 ∧
    validateGraph clex1 t1m4UnfedCyclicRouterGraph = true ∧
    topoOutBandwidth clex1 t1m4UnfedCyclicRouterGraph ⟨2, by omega⟩ = .finite 0 ∧
    runT1M7Order.world = ["openC", "closeC", "openU", "stepU", "closeU"] ∧
    runT1M8Nary.world.mergeCalls = 1 ∧
    runT1M8Nary.world.seenLocus = "L4" ∧
    runT3M8.run.nodeAcc ⟨3, by omega⟩ = 0 ∧
    runT3M8.world = 1 := by
  decide +kernel

/-! ### Round 5. Exact event order, active intervals and truncated ticks -/

/-- The pipe from node 2 starts at t = 3/5. Node 3 then sees rate 3/2 and
    fires at 7/10, before node 4's unaided crossing at 19/20. -/
def r5HorizonGraph : FlowGraph 1 1 6 where
  nodes := fun i => match i.val with
    | 2 => { measure := m0, threshold := 3/5, leak := 0, conceptId := none }
    | 3 => { measure := m0, threshold := 9/20, leak := 0, conceptId := none }
    | 4 => { measure := m0, threshold := 19/40, leak := 0, conceptId := none }
    | 5 => { measure := m0, conceptId := some c0 }
    | _ => { measure := m0, conceptId := none }
  edges := [
    { fromNode := 0, toNode := 2, weight := 1, bandwidth := .infinite },
    { fromNode := 1, toNode := 3, weight := 1/2, bandwidth := .infinite },
    { fromNode := 1, toNode := 4, weight := 1/2, bandwidth := .infinite },
    { fromNode := 2, toNode := 3, weight := 1, bandwidth := .finite 1 },
    { fromNode := 3, toNode := 4, weight := 1/3, bandwidth := .infinite },
    { fromNode := 4, toNode := 5, weight := 1, bandwidth := .infinite } ]

def r5Run {n : Nat} (g : FlowGraph 1 1 n) (adp : Adapter 1 1 (List Rat) String)
    (fuel : Nat) (ticks : List Rat) :=
  runSteps clex1 g adp { stepMode := .exactSubstep, maxActivationsPerStep := fuel }
    (createRun clex1 g [] "p" 0 1) (ticks.map fun dt => (id, [], dt))

def r5Horizon :=
  let r := r5Run r5HorizonGraph t1r3UnequalWindowAdapter 64 [1]
  let boundary := r5Run r5HorizonGraph t1r3UnequalWindowAdapter 6 [1]
  validateGraph clex1 r5HorizonGraph && r.world == [3/10] &&
    boundary.run.nodeAcc 3 == 3/10 && boundary.run.nodeAcc 4 == 0 &&
    (boundary.run.pendingTokens.filter (fun t => t.targetNode == 3)).map (·.remDt) == [2/5, 2/5] &&
    r.run.intBufs.map (·.q) == [1/5]

theorem r5_prefix_boundary_before_later_crossing : r5Horizon = true := by decide +kernel

def r5FlowGraph : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 2 => { measure := m0, threshold := 3/4, leak := 0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [
    { fromNode := 0, toNode := 1, weight := 1, bandwidth := .infinite },
    { fromNode := 1, toNode := 2, weight := 1, exit := some .flow, bandwidth := .infinite },
    { fromNode := 2, toNode := 3, weight := 1, bandwidth := .infinite } ]

def r5FlowAdapter : Adapter 1 1 (List Rat) String :=
  { t1r3UnequalWindowAdapter with
    openChannel := fun w info => match info.direction with
      | .inp => (w, { effectiveB := .infinite })
      | .out => (w, { effectiveB := .finite 2 })
    stepChannel := fun w info => match info.direction, info.conceptId with
      | .inp, _ => (w, { amount := 1, shouldClose := true })
      | .out, some _ => (w ++ [info.dTau], { amount := info.finiteBudget })
      | .out, none => (w, {}) }

def r5Flow :=
  let one := r5Run r5FlowGraph r5FlowAdapter 64 [1]
  let two := r5Run r5FlowGraph r5FlowAdapter 64 [1/2, 1/2]
  let trace := fun fuel => (r5Run r5FlowGraph r5FlowAdapter fuel [1]).run.pendingTokens.map
    (fun t => (t.amount, t.remDt, t.spanDt, t.isContinuous))
  validateGraph clex1 r5FlowGraph && one.world == [1/2, 3/8] &&
    trace 3 == [(1, 1, 1/2, true)] &&
    trace 5 == [(3/4, 5/8, 0, false), (1/4, 5/8, 1/8, true)] &&
    (one.run.ledger m0).absorbed == 3/4 && (two.run.ledger m0).absorbed == 3/4 &&
    one.held m0 == 0 && two.held m0 == 0 && one.run.status == .finished && two.run.status == .finished

theorem r5_flow_partition_invariant : r5Flow = true := by decide +kernel

/-- Both FLOWs start at zero. Their common rate is 2 until the first
    depletion at 1/2, so the crossing is at 7/16 (9/16 left). -/
def r5OverlapGraph : FlowGraph 1 2 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, conceptId := none }
    | 3 => { measure := m0, threshold := 7/8, leak := 0, conceptId := none }
    | 4 => { measure := m0, conceptId := some c2 }
    | _ => { measure := m0, conceptId := some c1 }
  edges := [
    { fromNode := 0, toNode := 1, weight := 1/3, bandwidth := .infinite },
    { fromNode := 0, toNode := 2, weight := 2/3, bandwidth := .infinite },
    { fromNode := 1, toNode := 3, weight := 1, exit := some .flow, bandwidth := .infinite },
    { fromNode := 2, toNode := 3, weight := 1, exit := some .flow, bandwidth := .infinite },
    { fromNode := 3, toNode := 4, weight := 1, bandwidth := .infinite } ]

def r5OverlapAdapter : Adapter 1 2 (List Rat) String where
  openChannel := fun w info =>
    (w, { effectiveB := if info.conceptId == some c1 then .finite 1 else .infinite })
  stepChannel := fun w info => match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 3/2, shouldClose := true })
    | .out, some c => (if c == c2 then w ++ [info.dTau] else w, { amount := info.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)

def r5Overlap :=
  let r := stepRun clex2 r5OverlapGraph r5OverlapAdapter { stepMode := .exactSubstep }
    (createRun clex2 r5OverlapGraph [] "p" 0 1) 1
  validateGraph clex2 r5OverlapGraph && r.world == [9/16] && (r.run.ledger m0).absorbed == 7/8

theorem r5_unequal_spans_share_prefix : r5Overlap = true := by decide +kernel

def r5PipeGraph : FlowGraph 1 1 4 where
  nodes := fun i => { measure := m0, conceptId := if i.val = 3 then some c0 else none }
  edges := [
    { fromNode := 0, toNode := 1, weight := 1, bandwidth := .infinite },
    { fromNode := 1, toNode := 2, weight := 1, bandwidth := .infinite },
    { fromNode := 2, toNode := 3, weight := 1, bandwidth := .finite 1 } ]

def r5Pipe :=
  let run := r5Run r5PipeGraph t1r3UnequalWindowAdapter 2
  validateGraph clex1 r5PipeGraph && (run [1]).run.pendingTokens.map (·.remDt) == [1] &&
    (run [1, 0]).run.intBufs.map (·.q) == [1] &&
    (run [1, 1/10]).run.intBufs.map (·.q) == [9/10]

theorem r5_carry_uses_current_tick : r5Pipe = true := by decide +kernel

/-- Node 2 receives an impulse of 3/4 and rate 1/2 at time zero.
    Node 3 receives rate 1 and half of node 2's pulse at time 1/2. -/
def r5ImpulseGraph : FlowGraph 1 1 5 where
  nodes := fun i => match i.val with
    | 2 => { measure := m0, threshold := 1, leak := 0, conceptId := none }
    | 3 => { measure := m0, threshold := 7/8, leak := 0, conceptId := none }
    | 4 => { measure := m0, conceptId := some c0 }
    | _ => { measure := m0, conceptId := none }
  edges := [
    { fromNode := 0, toNode := 2, weight := 1, bandwidth := .infinite },
    { fromNode := 1, toNode := 2, weight := 1/3, bandwidth := .infinite },
    { fromNode := 1, toNode := 3, weight := 2/3, bandwidth := .infinite },
    { fromNode := 2, toNode := 3, weight := 1/2, bandwidth := .infinite },
    { fromNode := 3, toNode := 4, weight := 1, bandwidth := .infinite } ]

def r5ImpulseAdapter : Adapter 1 1 (List Rat) String :=
  { t1r3UnequalWindowAdapter with
    openChannel := fun w info =>
      if info.direction == .inp && info.channel.slotId == 2 then (w, { effectiveB := .finite (3/2) })
      else (w, { effectiveB := .infinite })
    stepChannel := fun w info =>
      if info.direction == .inp && info.channel.slotId == 1 then (w, { amount := 3/4, shouldClose := true })
      else t1r3UnequalWindowAdapter.stepChannel w info }

def r5Impulse :=
  validateGraph clex1 r5ImpulseGraph && (r5Run r5ImpulseGraph r5ImpulseAdapter 64 [1]).world == [1/2]

theorem r5_subthreshold_impulse_first : r5Impulse = true := by decide +kernel

def r5FuelGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, threshold := 1, leak := 0, conceptId := none }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := 0, toNode := 1, weight := 1, bandwidth := .infinite }]

def r5FuelAdapter : Adapter 1 1 (List Rat) String :=
  { t1r3UnequalWindowAdapter with
    openChannel := fun w info => match info.direction with
      | .inp => (w, { effectiveB := .finite 2 })
      | .out => (w, { effectiveB := .infinite }) }

def r5Fuel :=
  let run := r5Run r5FuelGraph r5FuelAdapter 1
  let first := run [1]
  let second := run [1, 1]
  let done := run (List.replicate 8 1)
  validateGraph clex1 r5FuelGraph && first.run.nodeAcc 0 == 1 &&
    first.run.pendingTokens.map (fun t => (t.amount, t.remDt, t.spanDt)) == [(1, 1/2, 1/2)] &&
    second.run.nodeAcc 0 == 0 &&
    second.run.pendingTokens.length == 2 && done.run.status == .finished &&
    (done.run.ledger m0).absorbed == 2 && done.held m0 == 0

theorem r5_ready_lif_progress : r5Fuel = true := by decide +kernel

/-! ## Round 6 causal timing and lifetime regressions -/

def r6RestGraph : FlowGraph 1 1 2 :=
  { t1m6RestSelfLoopGraph with nodes := fun v =>
      { t1m6RestSelfLoopGraph.nodes v with threshold := if v == 1 then 1 else 0 } }

def r6Rest (reject : Bool) : Bool :=
  let cfg : RunConfig := { stepMode := .exactSubstep, maxActivationsPerStep := 12 }
  let check := fun ticks =>
    let r := runSteps clex1 r6RestGraph (t1m6Adapter reject) cfg
      (createRun clex1 r6RestGraph ({} : RestLoopWorld) "p" 0 1) ticks
    r.run.status == .finished && r.world.unhandled == 1 && (r.run.ledger m0).unhandled == 1 &&
      r.held m0 == 0 && r.run.outChannels.length == 1 && r.world.diags == 0
  validateGraph clex1 r6RestGraph && check [(id, [], 1)] && check (List.replicate 3 (id, [], 1))

theorem r6_rest_open_rejection : r6Rest true = true := by decide +kernel
theorem r6_rest_zero_consumption : r6Rest false = true := by decide +kernel

def r6OrderGraph (rev : Bool) : FlowGraph 1 1 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0 }
    | 2 => { measure := m0, threshold := 3/4 }
    | 3 => { measure := m0, threshold := 2 }
    | _ => { measure := m0, conceptId := some c0 }
  edges :=
    let targets : List (Fin 5) := [1, 2, 3]
    ((if rev then targets.reverse else targets).map fun v =>
      { fromNode := 0, toNode := v, weight := 1/3 }) ++
    [{ fromNode := 1, toNode := 2, exit := some .flow },
     { fromNode := 2, toNode := 4, bandwidth := .finite 1 }]

def r6Order : Bool :=
  let adp := { t1r3UnequalWindowAdapter with openChannel := fun w info =>
    (w, { effectiveB := if info.direction == .inp then .finite 3 else .infinite }) }
  [false, true].all fun rev =>
    let g := r6OrderGraph rev
    let r := r5Run g adp 64 [1]
    validateGraph clex1 g && r.world == [1, 5/8] && (r.run.ledger m0).absorbed == 5/8 &&
      r.run.intBufs.map (·.q) == [7/8]

theorem r6_pending_world_before_lif : r6Order = true := by decide +kernel

def r6RelayGraph : FlowGraph 1 1 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0 }
    | 3 => { measure := m0, threshold := 3/4 }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := 0, toNode := 1 },
            { fromNode := 1, toNode := 2, exit := some .flow },
            { fromNode := 2, toNode := 3, exit := some .flow },
            { fromNode := 3, toNode := 4 }]

def r6Relay : Bool :=
  validateGraph clex1 r6RelayGraph && [Bandwidth.infinite, .finite 3].all fun bw =>
    let adp := { r5FlowAdapter with openChannel := fun w info =>
      if info.channel.slotId == 3 then (w, { effectiveB := bw })
      else r5FlowAdapter.openChannel w info }
    [[1], [1/2, 1/2]].all fun ticks =>
      let r := r5Run r6RelayGraph adp 64 ticks
      (r.run.ledger m0).absorbed == 3/4 && r.held m0 == 0 && r.run.status == .finished &&
        r.world.take 2 == [1/2, 1/2]

theorem r6_relay_span : r6Relay = true := by decide +kernel

def r6PipeGraph : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, threshold := 1/2 }
    | 1 => { measure := m0, threshold := 3/4 }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := 0, toNode := 1, bandwidth := .finite 2 },
            { fromNode := 1, toNode := 2 }]

def r6Pipe : Bool :=
  let adp := { t1r3UnequalWindowAdapter with stepChannel := fun w info =>
    if info.direction == .inp then (w, { amount := info.finiteBudget })
    else t1r3UnequalWindowAdapter.stepChannel w info }
  validateGraph clex1 r6PipeGraph && [[1], [1/2, 1/4, 1/4]].all fun ticks =>
    let r := r5Run r6PipeGraph adp 64 ticks
    (r.run.ledger m0).absorbed == 0 && r.held m0 == 1 && r.run.intBufs.map (·.q) == [1/2] &&
      r.run.nodeAcc 1 == 1/2 && r.world == []

theorem r6_late_pulse_causality : r6Pipe = true := by decide +kernel

/-- A backlog of 1/2 drains at net rate 1 in half a tick. The trailing rate is 1. -/
def r6PipeSlopes : Bool :=
  let b : IntBuf 1 1 Unit :=
    { edgeId := 1, targetNode := 0, measureId := 0, bandwidth := .finite 2,
      q := 3/2, locus := (), availDt := 1, arrivals := [⟨1, 1, 1, ()⟩] }
  let trace := fun buf => ((pipeSchedule buf).map (pipeToken buf ())).map
    (fun t => (t.amount, t.remDt, t.spanDt))
  trace b == [(1, 1, 1/2), (1/2, 1/2, 1/2)] &&
    trace { b with arrivals := [], q := 1/2 } == [(1/2, 1, 1/4)] &&
    trace { b with arrivals := [⟨1/2, 0, 1/2, ()⟩, ⟨0, 0, 1/2, ()⟩], q := 1 } == [(1/2, 1/2, 1/4)]

theorem r6_piecewise_discharge : r6PipeSlopes = true := by decide +kernel

def r6DustGraph : FlowGraph 1 1 1 where
  nodes := fun _ => { measure := m0, threshold := 1, leak := 1 }
  edges := []

def r6Dust : Bool :=
  let adp := { t1r3UnequalWindowAdapter with stepChannel := fun w info =>
    if info.direction == .inp then
      (w ++ [info.dTau], { amount := if w.isEmpty then 1/5 else 1/100, shouldClose := !w.isEmpty })
    else (w, {}) }
  let cfg : RunConfig := { stepMode := .exactSubstep, quantumEpsilon := 1/10 }
  let one := stepRun clex1 r6DustGraph adp cfg (createRun clex1 r6DustGraph [] "p" 0 1) 1
  let two := stepRun clex1 r6DustGraph adp cfg one 1
  validateGraph clex1 r6DustGraph && one.run.status == .active && one.run.nodeAcc 0 == 1/8 &&
    two.run.status == .finished && two.run.nodeAcc 0 == 0 && two.held m0 == 0 &&
    (two.run.ledger m0).unhandled == 21/100

theorem r6_exhausted_decay_dust : r6Dust = true := by decide +kernel

def r6LoopsGraph : FlowGraph 1 1 10 where
  nodes := fun _ => { measure := m0 }
  edges := [{ fromNode := 0, toNode := 2 }, { fromNode := 1, toNode := 2 },
            { fromNode := 2, toNode := 2, weight := 1/4 }, { fromNode := 2, toNode := 2, weight := 1/4 }] ++
    ((List.finRange 10).drop 3).map (fun i => { fromNode := i, toNode := i, weight := 0 })

def r6Loops : Bool :=
  let g := r6LoopsGraph
  validateGraph clex1 g && canonicalAutoInNodes clex1 g == [0, 1] &&
    canonicalAutoInNodes clex1 { g with edges := g.edges.reverse } == [0, 1] &&
    (List.finRange 10).map (topoSig clex1 g 10) == [[2], [2], [1], [0], [0], [0], [0], [0], [0], [0]]

theorem r6_parallel_loop_colors : r6Loops = true := by decide +kernel

/-! ## Round 7. Fractional feedback, exact exit intervals and context ownership -/

def r7Rest (reject : Bool) (mode : StepMode) (amt : Rat) : Bool :=
  let adp := { t1m6Adapter reject with stepChannel := fun w info =>
    if info.direction == .inp then (w, { amount := amt, shouldClose := true })
    else (t1m6Adapter reject).stepChannel w info }
  let cfg : RunConfig := { stepMode := mode, maxActivationsPerStep := 24 }
  let r := runSteps clex1 r6RestGraph adp cfg
    (createRun clex1 r6RestGraph ({} : RestLoopWorld) "p" 0 1) (List.replicate 4 (id, [], 1))
  r.run.status == .finished && r.held m0 == 0 && r.world.unhandled == amt &&
    (r.run.ledger m0).unhandled == amt && r.world.diags == 0

def r7FractionalRest : Bool :=
  [StepMode.exactSubstep, .fixed].all fun mode =>
    [true, false].all fun reject => [3/2, 5/2].all (r7Rest reject mode)

/-- The first rejection sends 2/5 back through REST. A fresh 3/5 in tick two
    must earn a new attempt on the unit bridge. -/
def r7RetryGraph : FlowGraph 1 1 2 :=
  { r6RestGraph with edges := r6RestGraph.edges.map fun e =>
      if e.exit == some .rest then { e with weight := 2/5 } else e }

def r7RetryAdapter (second : Bool) : Adapter 1 1 RestLoopWorld String :=
  { t1m6Adapter (!second) with stepChannel := fun w info =>
    if info.direction == .inp then (w, { amount := if second then 3/5 else 1, shouldClose := second })
    else if info.conceptId.isSome then (w, { amount := info.finiteBudget })
    else (t1m6Adapter false).stepChannel w info }

def r7Retry (mode : StepMode) :=
  let cfg : RunConfig := { stepMode := mode, maxActivationsPerStep := 24 }
  let first := stepRun clex1 r7RetryGraph (r7RetryAdapter false) cfg
    (createRun clex1 r7RetryGraph ({} : RestLoopWorld) "p" 0 1) 1
  let r := stepRun clex1 r7RetryGraph (r7RetryAdapter true) cfg first 1
  validateGraph clex1 r7RetryGraph && first.run.nodeAcc 1 == 2/5 &&
    first.run.nodeCleanAcc 1 == 0 && first.run.nodeZeroRejected 1 == [.node 3] &&
    r.run.status == .finished && r.held m0 == 0 && (r.run.ledger m0).absorbed == 1 &&
    r.world.unhandled == 3/5 && r.world.diags == 0

def r7DisjointGraph (relay : Bool) : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0, threshold := 1/4 }
    | 1 => { measure := m0, conceptId := if relay then some c0 else none }
    | 2 => { measure := m0, threshold := 1/2 }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := 0, toNode := 1, bandwidth := .finite 2 },
            { fromNode := 1, toNode := 2, exit := if relay then some .flow else none },
            { fromNode := 2, toNode := 3, bandwidth := .finite 1 }]

def r7RateAdapter : Adapter 1 1 (List Rat) String :=
  { t1r3UnequalWindowAdapter with stepChannel := fun w info =>
    if info.direction == .inp then (w, { amount := info.finiteBudget })
    else t1r3UnequalWindowAdapter.stepChannel w info }

def r7Schedules : List (List Rat) := [[1], [1/2, 1/2], List.replicate 4 (1/4)]

def r7FiniteRelay : Bool :=
  let adp := { r5FlowAdapter with openChannel := fun w info =>
    if info.channel.slotId == 3 then (w, { effectiveB := .finite (3/2) })
    else r5FlowAdapter.openChannel w info }
  validateGraph clex1 r6RelayGraph && r7Schedules.all fun ticks =>
    let r := r5Run r6RelayGraph adp 64 ticks
    (r.run.ledger m0).absorbed == 3/4 && r.held m0 == 0 && r.run.status == .finished &&
      (ticks != [1] || r.world == [1/2, 2/3, 3/8])

/-- Unit inflow fires at quarter ticks. The first three pulses leave the pipe in
    separate eighth-tick intervals. The downstream threshold crosses at 5/8. -/
def r7Disjoint : Bool :=
  [false, true].all fun relay =>
    let g := r7DisjointGraph relay
    validateGraph clex1 g && r7Schedules.all fun ticks =>
      let r := r5Run g r7RateAdapter 64 ticks
      (r.run.ledger m0).absorbed == 3/8 && r.run.intBufs.map (·.q) == [1/4, 1/8] &&
        (ticks != [1] || r.world == (if relay then [3/8, 3/8] else [3/8]))

def r7ExitGraph (kind : ExitKind) : FlowGraph 1 1 5 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0 }
    | 3 => { measure := m0, threshold := 3/4 }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := 0, toNode := 1 },
            { fromNode := 1, toNode := 2, exit := some .flow },
            { fromNode := 2, toNode := 3, exit := some kind },
            { fromNode := 3, toNode := 4, bandwidth := .finite 1 }]

def r7ExitAdapter (kind : ExitKind) : Adapter 1 1 (List Rat) String :=
  { r5FlowAdapter with
    openChannel := fun w info =>
      if info.channel.slotId == 2 then (w, { effectiveB := .finite 2 })
      else (w, { effectiveB := .infinite })
    stepChannel := fun w info =>
      if info.channel.slotId == 3 then
        (w ++ [info.dTau], { amount := 0, matchList := if kind == .match_ then
          [{ hitLocus := info.locus, gain := 1 }] else [] })
      else r5FlowAdapter.stepChannel w info }

def r7OpenExits : Bool :=
  [ExitKind.flow, .rest, .match_].all fun kind =>
    let g := r7ExitGraph kind
    validateGraph clex1 g && r7Schedules.all fun ticks =>
      let r := r5Run g (r7ExitAdapter kind) 64 ticks
      (r.run.ledger m0).absorbed == 5/8 && r.run.intBufs.map (·.q) == [1/8]

def r7OrderGraph (rev : Bool) : FlowGraph 1 1 16 where
  nodes := fun i => match i.val with
    | 12 | 15 => { measure := m0, conceptId := some c0 }
    | 13 => { measure := m0, threshold := 3/4 }
    | 14 => { measure := m0, threshold := 2 }
    | _ => { measure := m0 }
  edges :=
    let targets : List (Fin 16) := [12, 13, 14]
    ((List.finRange 11).map fun v =>
      { fromNode := ⟨v.val, by omega⟩, toNode := ⟨v.val + 1, by omega⟩ }) ++
    ((if rev then targets.reverse else targets).map fun v =>
      { fromNode := 11, toNode := v, weight := 1/3 }) ++
    [{ fromNode := 12, toNode := 13, exit := some .flow },
     { fromNode := 13, toNode := 15, bandwidth := .finite 1 }]

def r7OrderAdapter : Adapter 1 1 (List Rat) String :=
  { t1r3UnequalWindowAdapter with openChannel := fun w info =>
    (w, { effectiveB := if info.direction == .inp then .finite 3 else .infinite }) }

/-- The twelve router activations consume the entire first tick's fuel.
    Resume with the very same configuration and three pending destinations. -/
def r7Stage0 : Bool :=
  [false, true].all fun rev =>
    let g := r7OrderGraph rev
    let cfg : RunConfig := { stepMode := .exactSubstep, maxActivationsPerStep := 12 }
    let first := stepRun clex1 g r7OrderAdapter cfg (createRun clex1 g [] "p" 0 1) 1
    let r := stepRun clex1 g r7OrderAdapter cfg first 1
    validateGraph clex1 g && first.world.isEmpty && first.run.pendingTokens.length == 3 &&
      r.world == [1, 5/8] && (r.run.ledger m0).absorbed == 5/8 && r.run.intBufs.map (·.q) == [7/8]

/-- Main supplies the real multi-run operations across the Tier 1 / Tier 2 boundary.
    Contexts deliberately reuse the same numerical run and channel slot. -/
def r7Contexts {Ctx : Type}
    (make : Nat → Adapter 1 1 (Option ChannelHandle) String → Option (Ctx × ChannelHandle))
    (getRun : Ctx → Option ChannelHandle → Option Nat)
    (wake : Ctx → ChannelHandle → Except ApiStatus Ctx) : Bool :=
  let adp : Adapter 1 1 (Option ChannelHandle) String :=
    { openChannel := fun _ i => (some i.channel, { effectiveB := .finite 1 })
      stepChannel := fun _ i => (some i.channel, { amount := 0 })
      closeChannel := fun w _ => w
      mergeLoci := fun w _ => (w, "p") }
  match make 11 adp, make 22 adp with
  | some (a, x), some (b, y) =>
    x.contextId == 11 && y.contextId == 22 && x.runId == y.runId && x.slotId == y.slotId &&
    getRun a (some x) == some x.runId && getRun b (some y) == some y.runId &&
    getRun b (some x) == none && getRun a (some y) == none &&
    match wake a x, wake b y, wake b x, wake a y with
    | .ok _, .ok _, .error .invalidState, .error .invalidState => true
    | _, _, _, _ => false
  | _, _ => false

def chain16 : List (CoreEdge 16) :=
  (List.finRange 15).map fun i =>
    { edgeId := i.val, fromNode := ⟨i.val, by omega⟩, toNode := ⟨i.val+1, by omega⟩,
      bandwidth := .finite 2 }

def r7Chain : Bool :=
  coreDrainCap clex1 (fun _ => m0) (fun _ => true) (fun _ => false) chain16 16 0 == .finite 2 &&
  coreSupplyCap clex1 (fun _ => m0) (fun _ => true) (fun i => i == 0) chain16 16 15 == .finite 2

theorem r7_fractional_rest : r7FractionalRest = true := by decide +kernel
theorem r7_clean_retry : r7Retry .fixed && r7Retry .exactSubstep := by decide +kernel

/-! ## Round 8 rejection histories, causal exits and wake ownership -/

/-- Two rejected half pulses return through the same threshold. -/
def r8RestGraph : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0 }
    | 1 => { measure := m0, threshold := 1 }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := 0, toNode := 1 },
            { fromNode := 1, toNode := 2, weight := 1/2 },
            { fromNode := 1, toNode := 3, weight := 1/2 },
            { fromNode := 2, toNode := 1, exit := some .rest },
            { fromNode := 3, toNode := 1, exit := some .rest }]

def r8Modes : List StepMode := [.exactSubstep, .fixed]

def r8Drains {n : Nat} {L : Type} [DecidableEq L] (g : FlowGraph 1 1 n)
    (adp : Adapter 1 1 RestLoopWorld L) (loc : L) (absorbed : Rat) (steps : Nat) : Bool :=
  validateGraph clex1 g && r8Modes.all fun mode =>
    let r := stepRun clex1 g adp { stepMode := mode, maxActivationsPerStep := 32 }
      (createRun clex1 g {} loc 0 1) 1
    r.run.status == .finished && r.held m0 == 0 && (r.run.ledger m0).absorbed == absorbed &&
      (r.run.ledger m0).unhandled == 1 - absorbed && r.world.unhandled == 1 - absorbed &&
      r.world.diags == 0 && r.run.outChannels.length == steps

def r8ReconvergingRest : Bool :=
  [true, false].all fun reject => r8Drains r8RestGraph (t1m6Adapter reject) "A" 0 2

def r8SelfGraph : FlowGraph 1 1 2 :=
  { r6RestGraph with edges := r6RestGraph.edges.map fun e =>
      if e.exit == some .rest then { e with exit := some .match_ } else e }

def r8CycleGraph : FlowGraph 1 1 3 where
  nodes := fun i => { measure := m0, conceptId := if i == 0 then none else some c0 }
  edges := [{ fromNode := 0, toNode := 1 },
            { fromNode := 1, toNode := 2, exit := some .match_ },
            { fromNode := 2, toNode := 1, exit := some .match_ }]

def r8ChainGraph : FlowGraph 1 1 4 where
  nodes := fun i => { measure := m0, conceptId := if i == 0 then none else some c0 }
  edges := [{ fromNode := 0, toNode := 1 },
            { fromNode := 1, toNode := 2, exit := some .match_ },
            { fromNode := 2, toNode := 3, exit := some .match_ }]

def r8Matches {L : Type} (loc : L) (hit : L → L) (consume : L → Nat → Bool) :
    Adapter 1 1 RestLoopWorld L where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w info =>
    match info.direction, info.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ =>
      if consume info.locus info.channel.slotId then (w, { amount := info.finiteBudget })
      else (w, { matchList := [{ hitLocus := hit info.locus, gain := 1 }] })
    | .out, none => ({ w with unhandled := w.unhandled + info.finiteBudget }, {})
  closeChannel := fun w _ => w
  mergeLoci := fun w xs => (w, maxWeightLocus loc xs)
  onDiagnostic := fun w _ => { w with diags := w.diags + 1 }

def r8MatchSelf := r8Drains r8SelfGraph (r8Matches "A" id (fun _ _ => false)) "A" 0 1
def r8MatchCycle := r8Drains r8CycleGraph (r8Matches false (!·) (fun _ _ => false)) false 0 2
def r8MatchChain := r8Drains r8ChainGraph (r8Matches () id (fun _ slot => slot == 4)) () 1 3
def r8MatchMirror := r8Drains r8SelfGraph (r8Matches "A" (fun _ => "B") (fun l _ => l == "B")) "A" 1 2

def r8RelayGraph (kind : ExitKind) : FlowGraph 1 1 6 where
  nodes := fun i => match i.val with
    | 1 => { measure := m0, threshold := 3/4 }
    | 3 | 5 => { measure := m0, conceptId := some c0 }
    | 4 => { measure := m0, threshold := 1/2 }
    | _ => { measure := m0 }
  edges := [{ fromNode := 0, toNode := 2 },
            { fromNode := 1, toNode := 2 },
            { fromNode := 2, toNode := 3, bandwidth := .finite 4 },
            { fromNode := 3, toNode := 4, exit := some kind },
            { fromNode := 4, toNode := 5, bandwidth := .finite 1 }]

def r8RelayAdapter (kind : ExitKind) (close : Bool) : Adapter 1 1 (List Rat) String :=
  { t1r3UnequalWindowAdapter with
    openChannel := fun w i =>
      if i.direction == .inp then (w, { effectiveB := if i.channel.slotId == 1 then .infinite else .finite 1 })
      else (w, { effectiveB := if i.channel.slotId == 3 then .finite 4 else .infinite })
    stepChannel := fun w i =>
      if i.direction == .inp then (w, { amount := if i.channel.slotId == 1 then 1/4 else 1, shouldClose := true })
      else if i.channel.slotId == 3 then
        (w ++ [i.dTau], { amount := 0, shouldClose := close, matchList := if kind == .match_ then
          [{ hitLocus := i.locus, gain := 1 }] else [] })
      else t1r3UnequalWindowAdapter.stepChannel w i }

/-- An impulse and a later LIF pulse share a rate-four pipe. The second pulse
    begins at 3/4, so the downstream threshold is reached at 13/16. -/
def r8Relay (kind : ExitKind) (close : Bool) : Bool :=
  let g := r8RelayGraph kind
  let adp := r8RelayAdapter kind close
  let r := r5Run g adp 64 [1]
  let trace := fun fuel => (r5Run g adp fuel [1]).run.pendingTokens.map
    (fun t => (t.targetNode.val, t.amount, t.remDt, t.spanDt))
  validateGraph clex1 g &&
    trace 9 == [(4, 1/4, 1, 1/16), (4, 3/4, 1/4, 3/16)] &&
    trace 11 == [(4, 1/2, 3/16, 1/8)] && r.world == [1/4, 3/16] &&
    (r.run.ledger m0).absorbed == 3/16 && r.run.intBufs.map (·.q) == [0, 13/16]

def r8SeparatedExits : Bool :=
  r8Relay .flow false && [false, true].all fun close =>
    r8Relay .rest close && r8Relay .match_ close

/-- A final arrival at the tick boundary cannot be served. Closing flushes it
    with REST at the end of the last discharge interval. -/
def r8Backlog : Bool :=
  let g := r8RelayGraph .rest
  let vr := createRun clex1 g ([] : List Rat) "p" 0 1
  let c : OutChState 1 1 12 String :=
    { channelId := 3, nodeId := 3, measureId := m0, conceptId := c0, effB := .finite 4
      q := 2, openLocus := "p", locus := "p", streamKey := some (.intEdge 2), flowStreamKey := .intEdge 2
      fedThisTick := true, closed := false, availDt := 1, activeSpan := 1/4
      arrivals := [⟨1, 1/16, 1/4, "p"⟩, ⟨1/4, 3/16, 3/4, "p"⟩, ⟨0, 0, 1, "p"⟩] }
  let pieces := outSupport c 1 c.effB
  let wr := vrSettleOutChWorldRun (r8RelayAdapter .rest true) vr [] c [] 1 false false 1
  pieces.map (fun p => (p.remDt, p.spanDt, c.q * p.amount)) ==
      [(1, 1/16, 1/4), (1/4, 3/16, 3/4)] &&
    c.q - c.q * pipeVolume pieces == 1 && wr.1 == [1/4] &&
    wr.2.pendingTokens.map (fun t => (t.amount, t.remDt, t.spanDt, t.isContinuous)) ==
      [(2, 1/16, 0, false)]

/-- Main provides the context operations so the runtime examples stay in Tier 1. -/
def r8Wake {Ctx : Type}
    (make : Adapter 1 1 (Option ChannelHandle) String → Option (Ctx × ChannelHandle))
    (wake : Ctx → ChannelHandle → Bool) : Bool :=
  let adp : Adapter 1 1 (Option ChannelHandle) String :=
    { openChannel := fun _ i => (some i.channel, { effectiveB := .finite 1 })
      stepChannel := fun _ i => (some i.channel, { amount := 0 })
      closeChannel := fun w _ => w
      mergeLoci := fun w _ => (w, "p") }
  let vr := stepRun clex1 r6RestGraph adp {} (createRun clex1 r6RestGraph none "p" 0 1) 1
  match make adp, vr.world with
  | some (ctx, other), some own =>
    let api := fun h => wakeChannelApi clex1 r6RestGraph vr (some h)
    other == mkCh 11 1 1 && own == mkCh 0 1 1 && wake ctx other &&
      !(wakeChannelCore vr other).run.inChannels.any (·.woken) &&
      match api other, api own, api { other with slotId := 0 } with
      | .error .invalidState, .ok r, .error .invalidArgument => r.run.inChannels.any (·.woken)
      | _, _, _ => false
  | _, _ => false

theorem r8_reconverging_rest : r8ReconvergingRest = true := by decide +kernel
theorem r8_match_self : r8MatchSelf = true := by decide +kernel
theorem r8_match_cycle : r8MatchCycle = true := by decide +kernel
theorem r8_match_chain : r8MatchChain = true := by decide +kernel
theorem r8_match_mirror : r8MatchMirror = true := by decide +kernel
theorem r8_separated_exits : r8SeparatedExits = true := by decide +kernel
theorem r8_backlog_endpoint : r8Backlog = true := by decide +kernel

/-! ## Round 9 mixed exits, unfed relay carry and immediate rejection -/

/-- Both shares of the original pulse return to the same unit threshold. -/
def r9MatchLoop (gain : Rat) (sibling : ExitKind) : Bool :=
  let g := { r8SelfGraph with edges := r8SelfGraph.edges ++
    [{ fromNode := 1, toNode := 1, exit := some sibling,
       weight := if sibling == .flow then 1/2 else 1 }] }
  let base := r8Matches "A" id (fun _ _ => false)
  let adp := { base with stepChannel := fun w i =>
    if i.direction == .out && i.conceptId.isSome then
      (w, { matchList := [{ hitLocus := i.locus, gain := gain }] })
    else base.stepChannel w i }
  r8Drains g adp "A" 0 1

def r9FractionalMatchRest := r9MatchLoop (1/2) .rest && r9MatchLoop (1/3) .rest
def r9FractionalFlowMatch := r9MatchLoop 1 .flow

theorem r9_fractional_match_rest : r9FractionalMatchRest = true := by decide +kernel
theorem r9_fractional_flow_match : r9FractionalFlowMatch = true := by decide +kernel

def r9RelayGraph (kind : ExitKind) (bw : Bandwidth Rat) (theta : Rat) : FlowGraph 1 1 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0 }
    | 2 => { measure := m0, threshold := theta }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := 0, toNode := 1, bandwidth := bw },
            { fromNode := 1, toNode := 2, exit := some kind },
            { fromNode := 2, toNode := 3, bandwidth := .finite 1 }]

def r9CarryAdapter (kind : ExitKind) : Adapter 1 1 (List Rat) String :=
  { t1r3UnequalWindowAdapter with
    openChannel := fun w i =>
      (w, { effectiveB := if i.channel.slotId == 2 then .finite 1 else .infinite })
    stepChannel := fun w i =>
      if i.direction == .inp then (w, { amount := 3/2, shouldClose := true })
      else if i.channel.slotId == 2 then
        (w, { matchList := if kind == .match_ then [{ hitLocus := i.locus, gain := 1 }] else [] })
      else t1r3UnequalWindowAdapter.stepChannel w i }

/-- Check normalized volume for partial service as well as full depletion. -/
def r9CarrySupport : Bool :=
  let c : OutChState 1 1 4 String :=
    { channelId := 2, nodeId := 1, measureId := m0, conceptId := c0, effB := .finite 1
      q := 1/2, openLocus := "p", locus := "p", streamKey := some (.intEdge 0), flowStreamKey := .intEdge 0
      fedThisTick := false, closed := false, availDt := 1 }
  let support := fun ch dt bw => (outSupport ch dt bw).map (fun p => (p.remDt, p.spanDt, p.amount))
  support c 1 (.finite 1) == [(1, 1/2, 1)] &&
    support c (1/2) (.finite 1) == [(1/2, 1/2, 1)] &&
    support c (1/4) (.finite 1) == [(1/4, 1/4, 1/2)] &&
    support c 1 .infinite == [(1, 1, 1)] &&
    support { c with q := 0 } 1 (.finite 1) == [] &&
    support c 0 (.finite 1) == [] && support c 1 (.finite 0) == []

theorem r9_carry_support : r9CarrySupport = true := by decide +kernel

/-- An initial 3/2 pulse leaves 1/2 in the relay and 1 at the LIF. Inspect the
    discharge and the split at the crossing before letting the tick finish. -/
def r9UnfedRelay (kind : ExitKind) : Bool :=
  let g := r9RelayGraph kind (.finite 2) (5/4)
  let adp := r9CarryAdapter kind
  let first := r5Run g adp 64 [1]
  let next := fun fuel dt => stepRun clex1 g adp
    { stepMode := .exactSubstep, maxActivationsPerStep := fuel } first dt
  let trace := fun fuel dt => (next fuel dt).run.pendingTokens.map
    (fun t => (t.targetNode.val, t.amount, t.remDt, t.spanDt, t.isContinuous))
  let whole := next 64 1
  let half := next 64 (1/2)
  let split := stepRun clex1 g adp { stepMode := .exactSubstep, maxActivationsPerStep := 64 } half (1/2)
  let result := fun (r : VerifiedRun (lowerGraph clex1 g) (List Rat) String) =>
    ((r.run.ledger m0).absorbed, (r.run.ledger m0).unhandled, r.run.nodeAcc 2,
     r.run.intBufs.map (·.q), r.held m0)
  validateGraph clex1 g && first.run.nodeAcc 2 == 1 &&
    first.run.outChannels.map (·.q) == [1/2] &&
    [1, 1/2].all (fun dt =>
      trace 1 dt == [(2, 1/2, dt, 1/2, true)] &&
      (next 2 dt).run.nodeAcc 2 == 5/4 && trace 2 dt == [(2, 1/4, dt - 1/4, 1/4, true)]) &&
    whole.world == [3/4] && split.world == [1/4, 1/2] &&
    result whole == (3/4, 0, 1/4, [0, 1/2], 3/4) && result whole == result split

def r9UnfedExits := [ExitKind.flow, .rest, .match_].all r9UnfedRelay

theorem r9_unfed_relay_exits : r9UnfedExits = true := by decide +kernel

def r9OpenAdapter (continuous reject close : Bool) : Adapter 1 1 (List Rat) String :=
  { t1r3UnequalWindowAdapter with
    openChannel := fun w i =>
      if i.direction == .inp then (w, { effectiveB := if continuous then .finite 1 else .infinite })
      else (w, { effectiveB := .infinite, shouldClose := reject && i.channel.slotId == 2 })
    stepChannel := fun w i =>
      if i.direction == .inp then (w, { amount := 1, shouldClose := true })
      else if i.channel.slotId == 2 then (w ++ [0], { shouldClose := close })
      else t1r3UnequalWindowAdapter.stepChannel w i }

/-- The relay logs zero for each step. Only downstream callbacks log their
    active duration, so immediate rejection must leave a singleton trace. -/
def r9OpenCase (continuous reject close : Bool) (kind : ExitKind) : Bool :=
  let g := r9RelayGraph kind .infinite (1/2)
  let adp := r9OpenAdapter continuous reject close
  let run := fun fuel => r5Run g adp fuel [1]
  let routed := if reject then 2 else 3
  let tokens := fun fuel => (run fuel).run.pendingTokens.map
    (fun t => (t.targetNode.val, t.amount, t.remDt, t.spanDt, t.isContinuous))
  let r := run 64
  let dt : Rat := if continuous then 1/2 else 1
  validateGraph clex1 g &&
    tokens routed == [(2, 1, 1, if continuous then 1 else 0, continuous)] &&
    (run routed).run.pendingTokens.all (fun t => t.zeroRejected == [.node 1]) &&
    (if continuous then
       (run (routed + 1)).run.nodeAcc 2 == 1/2 &&
       tokens (routed + 1) == [(2, 1/2, 1/2, 1/2, true)]
     else (run (routed + 1)).run.nodeAcc 2 == 1 && tokens (routed + 1) == []) &&
    r.world == (if reject then [dt] else [0, dt]) &&
    (r.run.ledger m0).absorbed == dt && r.held m0 == 1 - dt && r.run.intBufs.map (·.q) == [1 - dt]

def r9OpenStream :=
  r9OpenCase true true false .rest && r9OpenCase true false true .rest &&
  r9OpenCase true false false .rest && r9OpenCase true false false .flow

def r9OpenImpulse := r9OpenCase false true false .rest

theorem r9_open_rejection_stream : r9OpenStream = true := by decide +kernel
theorem r9_open_rejection_impulse : r9OpenImpulse = true := by decide +kernel

/-! ## Round 10 open-time replacement and terminal spill timing -/

/-- The two half shares meet again at the unit threshold. Resolve the tie to A
    in either routing order, so the return tests the pre-open visit directly. -/
def r10OpenLoop (sibling : ExitKind) : Bool :=
  let g := { r8SelfGraph with edges := r8SelfGraph.edges ++
    [{ fromNode := 1, toNode := 1, exit := some sibling,
       weight := if sibling == .flow then 1/2 else 1 }] }
  let base := r8Matches "A" id (fun _ _ => false)
  let adp := { base with
    openChannel := fun w i =>
      if i.direction == .out && i.conceptId.isSome && i.locus == "A" then
        (w, { effectiveB := .infinite, newLocus := some "B" })
      else base.openChannel w i
    stepChannel := fun w i =>
      if i.direction == .out && i.conceptId.isSome then
        (w, { matchList := [{ hitLocus := "A", gain := if sibling == .flow then 1 else 1/2 }] })
      else base.stepChannel w i
    mergeLoci := fun w _ => (w, "A") }
  validateGraph clex1 g && r8Modes.all fun mode =>
    let cfg : RunConfig := { stepMode := mode, maxActivationsPerStep := 32 }
    let first := stepRun clex1 g adp cfg (createRun clex1 g {} "A" 0 1) 1
    let resumed := runSteps clex1 g adp cfg first (List.replicate 3 (id, [], 1))
    [first, resumed].all fun r =>
      r.run.status == .finished && r.held m0 == 0 && r.run.pendingTokens.isEmpty &&
      (r.run.ledger m0).absorbed == 0 && (r.run.ledger m0).unhandled == 1 &&
      r.world.unhandled == 1 && r.world.diags == 0 &&
      r.run.outChannels.map (fun c => (c.openLocus, c.locus, c.closed)) == [("A", "B", true)]

theorem r10_open_match_rest : r10OpenLoop .rest = true := by decide +kernel
theorem r10_open_flow_match : r10OpenLoop .flow = true := by decide +kernel

inductive SpillEvent where
  | relayOpen (id : Nat)
  | relayStep (dt budget : Rat)
  | relayClose (reason : CloseReason)
  | sinkOpen (id : Nat)
  | sinkStep (id : Nat) (dt budget : Rat)
  | sinkClose (id : Nat) (reason : CloseReason)
  | diagnostic
  deriving DecidableEq, Repr

def r10SpillGraph (pipe : Bandwidth Rat) : FlowGraph 1 1 2 :=
  { t1m6RestSelfLoopGraph with edges := [{ fromNode := 0, toNode := 1, bandwidth := pipe }] }

/-- Record every OUT callback, including terminal IDs and the relay's close reason.
    The world requests closure only on the second, half-unit discharge. -/
def r10SpillAdapter (supply : Rat) (streamIn reject doMatch worldClose : Bool) :
    Adapter 1 1 (List SpillEvent) String where
  openChannel := fun w i =>
    match i.direction, i.conceptId with
    | .inp, _ => (w, { effectiveB := if streamIn then .finite 1 else .infinite })
    | .out, some _ => (w ++ [.relayOpen i.channel.slotId], { effectiveB := .finite 1, shouldClose := reject })
    | .out, none => (w ++ [.sinkOpen i.channel.slotId], { effectiveB := .infinite })
  stepChannel := fun w i =>
    match i.direction, i.conceptId with
    | .inp, _ => (w, { amount := supply, shouldClose := !streamIn || !w.isEmpty })
    | .out, some _ =>
      (w ++ [.relayStep i.dTau i.finiteBudget],
       { matchList := if doMatch then [{ hitLocus := i.locus, gain := 1 }] else []
         shouldClose := worldClose && i.finiteBudget == 1/2 })
    | .out, none => (w ++ [.sinkStep i.channel.slotId i.dTau i.finiteBudget], {})
  closeChannel := fun w i =>
    match i.direction, i.conceptId with
    | .inp, _ => w
    | .out, some _ => w ++ [.relayClose i.reason]
    | .out, none => w ++ [.sinkClose i.channel.slotId i.reason]
  mergeLoci := fun w xs => (w, maxWeightLocus "p" xs)
  onDiagnostic := fun w _ => w ++ [.diagnostic]

/-- The half-unit backlog has the same active duration for remaining windows
    of 0, 1/2 and 3/2. Check the two callback traces and the stream origin. -/
def r10ClosingSpill (doMatch worldClose : Bool) : Bool :=
  let g := r10SpillGraph (.finite 2)
  let adp := r10SpillAdapter (3/2) false false doMatch worldClose
  let key := if doMatch then UnhandledKey.matchSpill 1 0 (.intEdge 0) else .restSpill 1 (.intEdge 0)
  let reason := if worldClose then CloseReason.byWorld else .depleted
  validateGraph clex1 g && r8Modes.all fun mode =>
    let cfg : RunConfig := { stepMode := mode, maxActivationsPerStep := 64 }
    let first := stepRun clex1 g adp cfg (createRun clex1 g [] "p" 0 1) 1
    first.run.outChannels.map (·.q) == [1/2] &&
    first.world == [.relayOpen 2, .relayStep 1 1, .sinkOpen 3, .sinkStep 3 1 1] &&
    [(1/2 : Rat), 1, 2].all fun dt =>
      let last := stepRun clex1 g adp cfg first dt
      last.world == first.world ++ [.relayStep (1/2) (1/2), .relayClose reason,
        .sinkStep 3 (1/2) (1/2), .sinkClose 3 .depleted] &&
      last.run.unhandledChs.map (fun c => (c.channelId, c.key, c.closed)) == [(3, key, true)] &&
      last.run.status == .finished && last.held m0 == 0 && (last.run.ledger m0).unhandled == 3/2

theorem r10_match_depleted : r10ClosingSpill true false = true := by decide +kernel
theorem r10_match_world_close : r10ClosingSpill true true = true := by decide +kernel
theorem r10_rest_depleted : r10ClosingSpill false false = true := by decide +kernel
theorem r10_rest_world_close : r10ClosingSpill false true = true := by decide +kernel

/-- Two rejected concept channels share a single live terminal ID across ticks. -/
def r10RejectReuse : Bool :=
  let g := r10SpillGraph .infinite
  let adp := r10SpillAdapter 1 true true false false
  validateGraph clex1 g && r8Modes.all fun mode =>
    let cfg : RunConfig := { stepMode := mode, maxActivationsPerStep := 64 }
    let first := stepRun clex1 g adp cfg (createRun clex1 g [] "p" 0 1) 1
    let last := stepRun clex1 g adp cfg first 1
    let sinks := fun (r : VerifiedRun (lowerGraph clex1 g) (List SpillEvent) String) =>
      r.run.unhandledChs.map (fun c => (c.channelId, c.key, c.closed, c.pendingAmt, c.pendingDt))
    first.world == [.relayOpen 2, .relayClose .byWorld, .sinkOpen 3, .sinkStep 3 1 1] &&
    sinks first == [(3, .restSpill 1 (.inCh 1), false, 0, 0)] &&
    last.world == first.world ++ [.relayOpen 4, .relayClose .byWorld, .sinkStep 3 1 1, .sinkClose 3 .depleted] &&
    sinks last == [(3, .restSpill 1 (.inCh 1), true, 0, 0)] &&
    last.run.status == .finished && last.held m0 == 0 && (last.run.ledger m0).unhandled == 2

/-- An impulse crossing a finite pipe becomes a stream on [0, 1/2].
    A direct impulse instead emits the terminal triple during rejection. -/
def r10RejectSingle (pipe : Bool) : Bool :=
  let g := r10SpillGraph (if pipe then .finite 2 else .infinite)
  let adp := r10SpillAdapter 1 false true false false
  validateGraph clex1 g && r8Modes.all fun mode =>
    let cfg : RunConfig := { stepMode := mode, maxActivationsPerStep := 64 }
    let r := stepRun clex1 g adp cfg (createRun clex1 g [] "p" 0 1) 1
    let dt : Rat := if pipe then 1/2 else 1
    r.world == [.relayOpen 2, .relayClose .byWorld, .sinkOpen 3, .sinkStep 3 dt 1, .sinkClose 3 .depleted] &&
    r.run.unhandledChs.map (fun c => (c.channelId, c.key, c.closed)) ==
      (if pipe then [(3, .restSpill 1 (.intEdge 0), true)] else []) &&
    r.run.status == .finished && r.held m0 == 0 && (r.run.ledger m0).unhandled == 1

theorem r10_reject_reuse : r10RejectReuse = true := by decide +kernel
theorem r10_reject_clipped : r10RejectSingle true = true := by decide +kernel
theorem r10_reject_impulse : r10RejectSingle false = true := by decide +kernel

/-! ## Round 11 mixed LIF retries and terminal callback support -/

/-- Half the pulse returns immediately, the other half returns after a zero-consumption OUT. -/
def r11MixedGraph (doMatch : Bool) : FlowGraph 1 1 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := m0 }
    | 1 => { measure := m0, threshold := 1 }
    | _ => { measure := m0, conceptId := some c0 }
  edges := [{ fromNode := 0, toNode := 1 },
            { fromNode := 1, toNode := 1, weight := 1/2 },
            { fromNode := 1, toNode := 2, weight := 1/2 },
            { fromNode := 2, toNode := 1, exit := some (if doMatch then .match_ else .rest) }]

def r11MixedRetry (reject doMatch : Bool) : Bool :=
  let g := r11MixedGraph doMatch
  let adp := if doMatch then r8Matches "p" id (fun _ _ => false) else t1m6Adapter reject
  validateGraph clex1 g && r8Modes.all fun mode =>
    [(0 : Rat), 1].all fun dt => [4, 24].all fun fuel =>
      let cfg : RunConfig := { stepMode := mode, maxActivationsPerStep := fuel }
      let first := stepRun clex1 g adp cfg (createRun clex1 g {} "p" 0 1) dt
      let r := if fuel == 4 then runSteps clex1 g adp cfg first (List.replicate 7 (id, [], dt)) else first
      (first.run.status == .finished) == (fuel == 24) &&
      r.run.status == .finished && r.held m0 == 0 && r.run.pendingTokens.isEmpty &&
      (r.run.ledger m0).unhandled == 1 && (r.run.ledger m0).absorbed == 0 &&
      r.world.unhandled == 1 && r.run.outChannels.map (·.closed) == [true, true]

def r11Relay (streamIn reject doMatch : Bool) : Adapter 1 1 (List SpillEvent) String :=
  let base := r10SpillAdapter 1 streamIn reject doMatch false
  { base with openChannel := fun w i =>
      let p := base.openChannel w i
      (p.1, { p.2 with effectiveB := .infinite }) }

def r11RouterGraph : FlowGraph 1 1 3 where
  nodes := fun i => { measure := m0, conceptId := if i == 2 then some c0 else none }
  edges := [{ fromNode := 0, toNode := 1, bandwidth := .finite 2 },
            { fromNode := 1, toNode := 2, weight := 1/2 }]

def r11DustGraph : FlowGraph 1 1 2 where
  nodes := fun _ => { measure := m0 }
  edges := [{ fromNode := 0, toNode := 1, bandwidth := .finite 2 },
            { fromNode := 1, toNode := 1, weight := 1/2 }]

def r11BlockedGraph (pipe doMatch : Bool) : FlowGraph 1 1 2 :=
  { t1m6RestSelfLoopGraph with edges :=
    [{ fromNode := 0, toNode := 1, bandwidth := if pipe then .finite 2 else .infinite },
     { fromNode := 1, toNode := 1, exit := some (if doMatch then .match_ else .rest) }] }

def r11ConversionGraph : FlowGraph 3 4 2 where
  nodes := fun i => if i == 0 then { measure := Ex1.mFire }
    else { measure := Ex1.mIce, conceptId := some Ex1.cShock }
  edges := [{ fromNode := 0, toNode := 1, bandwidth := .finite 2 }]

def r11ConversionAdapter : Adapter 3 4 (List (Fin 3 × Rat × Rat)) String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w i => match i.direction, i.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ => (w, { amount := i.finiteBudget })
    | .out, none => (w ++ [(i.measureId, i.dTau, i.finiteBudget)], {})
  closeChannel := fun w _ => w
  mergeLoci := fun w _ => (w, "p")

def r11RouterSplit : Bool :=
  let g := r11RouterGraph
  let a := r11Relay false true false
  validateGraph clex1 g && r8Modes.all fun mode =>
    [(1/2 : Rat), 1, 2].all fun dt =>
      let r := stepRun clex1 g a { stepMode := mode } (createRun clex1 g [] "p" 0 1) dt
      r.world == [.sinkOpen 2, .relayOpen 3, .relayClose .byWorld, .sinkOpen 4,
        .sinkStep 2 (1/2) (1/2), .sinkStep 4 (1/2) (1/2),
        .sinkClose 2 .depleted, .sinkClose 4 .depleted] &&
      r.run.unhandledChs.map (·.key) == [.routerSpill 1 (.intEdge 0), .restSpill 2 (.intEdge 0)] &&
      r.run.status == .finished && (r.run.ledger m0).unhandled == 1

/-- After two halvings the remaining quarter is below the relative cutoff.
    Both deficits and that last quarter must share a single half-tick callback. -/
def r11RouterDust : Bool :=
  let g := r11DustGraph
  validateGraph clex1 g && r8Modes.all fun mode =>
    let cfg : RunConfig := { stepMode := mode, quantumEpsilon := 1/3, maxActivationsPerStep := 12 }
    let r := stepRun clex1 g (r11Relay false false false) cfg (createRun clex1 g [] "p" 0 1) 2
    r.world == [.sinkOpen 2, .sinkStep 2 (1/2) 1, .sinkClose 2 .depleted] &&
    r.run.unhandledChs.map (fun c => (c.key, c.closed)) == [(.routerSpill 1 (.intEdge 0), true)] &&
    r.run.status == .finished && r.held m0 == 0 && (r.run.ledger m0).unhandled == 1

def r11ConversionLoss : Bool :=
  let g := r11ConversionGraph
  validateGraph Ex1.clex g && r8Modes.all fun mode =>
    let r := stepRun Ex1.clex g r11ConversionAdapter { stepMode := mode }
      (createRun Ex1.clex g [] "p" 0 1) 2
    r.world == [(Ex1.mFire, 1/2, 3/10), (Ex1.mMana, 1/2, 1/20)] &&
    r.run.unhandledChs.map (·.key) == [.convLoss 1 1 0 (.intEdge 0), .convLoss 1 0 2 (.intEdge 0)] &&
    r.run.status == .finished && (r.run.ledger Ex1.mIce).absorbed == 2/5

def r11BlockedKey (doMatch : Bool) : UnhandledKey :=
  .restSpill 1 (if doMatch then .matchSlot 2 (.intEdge 0) 0 else .intEdge 0)

def r11BlockedSingle (pipe doMatch : Bool) : Bool :=
  let g := r11BlockedGraph pipe doMatch
  validateGraph clex1 g && r8Modes.all fun mode =>
    let r := stepRun clex1 g (r11Relay false false doMatch) { stepMode := mode }
      (createRun clex1 g [] "p" 0 1) 2
    r.world == (if pipe then
        [.relayOpen 2, .relayStep (1/2) 1, .sinkOpen 3, .sinkStep 3 (1/2) 1,
         .relayClose .depleted, .sinkClose 3 .depleted]
      else [.relayOpen 2, .relayStep 2 1, .relayClose .depleted,
            .sinkOpen 3, .sinkStep 3 2 1, .sinkClose 3 .depleted]) &&
    r.run.unhandledChs.map (fun c => (c.channelId, c.key, c.closed)) ==
      (if pipe then [(3, r11BlockedKey doMatch, true)] else []) &&
    r.run.status == .finished && r.held m0 == 0 && (r.run.ledger m0).unhandled == 1

def r11BlockedReuse (doMatch : Bool) : Bool :=
  let g := r11BlockedGraph true doMatch
  let a := r11Relay true false doMatch
  validateGraph clex1 g && r8Modes.all fun mode =>
    let cfg : RunConfig := { stepMode := mode }
    let first := stepRun clex1 g a cfg (createRun clex1 g [] "p" 0 1) (1/2)
    let last := stepRun clex1 g a cfg first 2
    let ids := fun (r : VerifiedRun (lowerGraph clex1 g) (List SpillEvent) String) =>
      (r.run.outChannels.map (fun c => (c.channelId, c.closed)),
       r.run.unhandledChs.map (fun c => (c.channelId, c.key, c.closed)))
    ids first == ([(2, false)], [(3, r11BlockedKey doMatch, false)]) &&
    first.world == [.relayOpen 2, .relayStep (1/2) 1, .sinkOpen 3, .sinkStep 3 (1/2) 1] &&
    ids last == ([(2, true)], [(3, r11BlockedKey doMatch, true)]) &&
    last.world == first.world ++ [.relayStep (1/2) 1, .sinkStep 3 (1/2) 1,
                                   .relayClose .depleted, .sinkClose 3 .depleted] &&
    last.run.status == .finished && last.held m0 == 0 && (last.run.ledger m0).unhandled == 2

theorem r11_mixed_open_rest : r11MixedRetry true false = true := by decide +kernel
theorem r11_mixed_stepped_rest : r11MixedRetry false false = true := by decide +kernel
theorem r11_mixed_match : r11MixedRetry false true = true := by decide +kernel
theorem r11_router_split : r11RouterSplit = true := by decide +kernel
theorem r11_router_dust : r11RouterDust = true := by decide +kernel
theorem r11_conversion_loss : r11ConversionLoss = true := by decide +kernel
theorem r11_blocked_rest : r11BlockedSingle true false = true := by decide +kernel
theorem r11_blocked_match : r11BlockedSingle true true = true := by decide +kernel
theorem r11_blocked_rest_reuse : r11BlockedReuse false = true := by decide +kernel
theorem r11_blocked_match_reuse : r11BlockedReuse true = true := by decide +kernel
theorem r11_blocked_impulse : (r11BlockedSingle false false && r11BlockedSingle false true) = true := by decide +kernel

/-! ## Round 12 world OUT coalescing across router generations -/

/-- A unit impulse crosses the B = 2 pipe, then a half-weight router loop.
    The loop is last so all six generations of the first witness queue before OUT. -/
def r12Graph (weight : Rat) (parallel : Bool) : FlowGraph 1 1 3 :=
  { r11RouterGraph with edges :=
      [{ fromNode := 0, toNode := 1, bandwidth := .finite 2 }] ++
      (if parallel then
        [{ fromNode := 1, toNode := 2, weight := weight / 2 },
         { fromNode := 1, toNode := 2, weight := weight / 2 }]
       else [{ fromNode := 1, toNode := 2, weight := weight }]) ++
      [{ fromNode := 1, toNode := 1, weight := 1/2 }] }

def r12Adapter : Adapter 1 1 (List SpillEvent) String :=
  let base := r11Relay false false false
  { base with stepChannel := fun w i =>
      let p := base.stepChannel w i
      match i.direction, i.conceptId with
      | .out, some _ => (p.1, { amount := i.finiteBudget })
      | _, _ => p }

/-- Compare the complete OUT trace and all five ledger columns for both edge layouts. -/
def r12Subdivision (weight : Rat) (cfg : RunConfig) (dts : List Rat)
    (absorbed unhandled : Rat) (events : List SpillEvent) : Bool :=
  let single := r12Graph weight false
  let parallel := r12Graph weight true
  validateGraph clex1 single && validateGraph clex1 parallel &&
  r8Modes.all fun mode => dts.all fun dt =>
    let run := fun (g : FlowGraph 1 1 3) =>
      stepRun clex1 g r12Adapter { cfg with stepMode := mode } (createRun clex1 g [] "p" 0 1) dt
    let a := run single
    let b := run parallel
    a.run.status == .finished && b.run.status == .finished &&
    a.held m0 == 0 && b.held m0 == 0 &&
    a.run.outChannels.map (fun c => (c.closed, c.refScale)) == [(true, 1)] &&
    b.run.outChannels.map (fun c => (c.closed, c.refScale)) == [(true, 1)] &&
    a.world == events && b.world == a.world &&
    a.run.ledger m0 == ⟨1, 0, 0, absorbed, unhandled⟩ && b.run.ledger m0 == a.run.ledger m0

/-- The first five OUT shares pass. The sixth and the router remainder each spill 1/64. -/
def r12CycleDust : Bool :=
  r12Subdivision (1/2) { quantumEpsilon := 1/8 } [1/2, 1, 2] (31/32) (1/32)
    [.sinkOpen 2, .sinkOpen 3, .relayOpen 4, .relayStep (1/2) (31/32),
     .sinkStep 2 (1/2) (1/64), .sinkStep 3 (1/2) (1/64), .relayClose .depleted,
     .sinkClose 2 .depleted, .sinkClose 3 .depleted]

/-- At the default cutoff the router emits 30 shares, totaling 2 * w * (1 - 2^(-30)). -/
def r12DefaultDust : Bool :=
  let absorbed : Rat := 1073741823/26843545600000000
  ({} : RunConfig).quantumEpsilon == 1/1000000000 &&
  r12Subdivision (1/50000000) {} [2] absorbed (1 - absorbed)
    [.sinkOpen 2, .relayOpen 3, .relayStep (1/2) absorbed,
     .sinkStep 2 (1/2) (1 - absorbed), .relayClose .depleted, .sinkClose 2 .depleted]

theorem r12_cycle_dust_subdivision : r12CycleDust = true := by decide +kernel
theorem r12_default_dust_subdivision : r12DefaultDust = true := by decide +kernel

/-! ## Round 13. Parallel infinite-bandwidth edges, callback inputs and router dust -/

private def observer : Adapter 1 1 Nat String where
  openChannel := fun w _ => (w, { effectiveB := .infinite })
  stepChannel := fun w i => match i.direction, i.conceptId with
    | .inp, _ => (w, { amount := 1, shouldClose := true })
    | .out, some _ => (w, { amount := i.finiteBudget })
    | .out, none => (w, {})
  closeChannel := fun w _ => w
  mergeLoci := fun _ xs => (xs.length, "p")

theorem observer_symmetric : SymmetricMergeLoci observer :=
  fun _ _ _ h => congrArg (fun n => (n, "p")) h.length_eq

theorem observer_scaleInvariant : ScaleInvariantMergeLoci observer := by
  intro w lam _ xs
  simp [observer]

/-- Split either the OUT branch or the feedback branch of the same half-weight loop. -/
def parallelGraph (k : Nat) (feedback : Bool) : FlowGraph 1 1 3 :=
  let shares := fun (v : Fin 3) (n : Nat) =>
    List.replicate n ({ fromNode := 1, toNode := v, weight := (1/2 : Rat) / n } : EdgeDef 3)
  { r11RouterGraph with
    edges := [{ fromNode := 0, toNode := 1, bandwidth := .finite 2 }] ++
      shares 2 (if feedback then 1 else k) ++ shares 1 (if feedback then k else 1) }

/-- Insert a stateless router between the loop and the absorbing action. -/
def midGraph (k : Nat) : FlowGraph 1 1 4 where
  nodes := fun i => { measure := m0, conceptId := if i == 3 then some c0 else none }
  edges := [{ fromNode := 0, toNode := 1, bandwidth := .finite 2 }] ++
    List.replicate k { fromNode := 1, toNode := 2, weight := (1/2 : Rat) / k } ++
    [{ fromNode := 1, toNode := 1, weight := 1/2 }, { fromNode := 2, toNode := 3 }]

def observe {n : Nat} (g : FlowGraph 1 1 n) (cfg : RunConfig) (dt : Rat) :=
  let r := stepRun clex1 g (traceAdapter observer) cfg (createRun clex1 g (0, []) "p" 0 1) dt
  (r.world, r.run.ledger m0, r.held m0, r.run.status)

-- Compare every callback payload, including the complete ordered list in each merge.
deriving instance DecidableEq for ChannelOpenInfo, ChannelStepInfo, ChannelCloseInfo, CallbackEvent

-- The two cache equalities in CoreGraph determine both cached fields from the edges.
local instance {nM nC n : Nat} : DecidableEq (CoreGraph nM nC n) := fun a b =>
  decidable_of_iff ((∀ i, a.nodes i = b.nodes i) ∧ a.inEntries = b.inEntries ∧ a.edges = b.edges) (by
    constructor
    · rintro ⟨hn, hi, he⟩
      have h := funext hn
      cases a
      cases b
      simp only at h hi he
      subst_vars
      rfl
    · rintro rfl
      exact ⟨fun _ => rfl, rfl, rfl⟩)

private def checkSubdivision {n : Nat} (graph : Nat → FlowGraph 1 1 n) (cfg : RunConfig)
    (dts : List Rat) (absorbed unhandled : Rat) : Bool :=
  let single := graph 1
  [1, 2, 4].all fun k =>
    let g := graph k
    validateGraph clex1 g && lowerGraph clex1 g == lowerGraph clex1 single &&
    r8Modes.all fun mode => dts.all fun dt =>
      let config := { cfg with stepMode := mode }
      let (world, result) := observe g config dt
      world == (observe single config dt).1 && world.2.any CallbackEvent.isMergeLoci &&
      result == (⟨1, 0, 0, absorbed, unhandled⟩, 0, .finished)

theorem r13_parallel_inf_mergeLoci_observer :
    checkSubdivision (fun k => parallelGraph k false) { quantumEpsilon := 1/8 }
      [1/2, 1, 2] (31/32) (1/32) = true := by decide +kernel

theorem r13_parallel_inf_router_dust :
    let loop := fun k => parallelGraph k true
    ({} : RunConfig).quantumEpsilon = 1/1000000000 ∧
    checkSubdivision midGraph { quantumEpsilon := 1/256 } [2] (255/256) (1/256) = true ∧
    checkSubdivision midGraph {} [2] (536870911/536870912) (1/536870912) = true ∧
    checkSubdivision loop { quantumEpsilon := 1/64 } [2] (127/128) (1/128) = true ∧
    checkSubdivision loop {} [2] (1073741823/1073741824) (1/1073741824) = true := by decide +kernel

/-- A separated parallel pair keeps its first ID across two independent finite pipes
and a different exit. A subsequent new edge gets the next unused ID. -/
theorem r13_parallel_inf_ids :
    let add := fun (acc : List (CoreEdge 2) × Nat) ex w bw => addOrMergeInfEdge acc 0 1 ex w bw
    let a := add ([], 0) (some .flow) (1/4) .infinite
    let b := add (add a (some .flow) (1/8) (.finite 2)) (some .flow) (1/8) (.finite 2)
    let c := add b (some .rest) (1/2) .infinite
    let d := add c (some .flow) (1/4) .infinite
    add d (some .match_) 1 .infinite =
      ([⟨0, 0, 1, some .flow, 1/2, .infinite⟩, ⟨1, 0, 1, some .flow, 1/8, .finite 2⟩,
        ⟨2, 0, 1, some .flow, 1/8, .finite 2⟩, ⟨3, 0, 1, some .rest, 1/2, .infinite⟩,
        ⟨4, 0, 1, some .match_, 1, .infinite⟩], 5) := by decide +kernel

end AuditTests

end OGMR.Examples
