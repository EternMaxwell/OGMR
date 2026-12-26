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

private def simpleLex1 (cName : String) : Lexicon 1 1 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun _ => { name := cName, measure := some 0 }

private def simpleLex2 (c1 c2 : String) : Lexicon 1 2 where
  measureNames := fun _ => "energy"
  converts := []
  concepts := fun i => match i.val with
    | 0 => { name := c1, measure := some 0 }
    | _ => { name := c2, measure := some 0 }

private def dedupTags (xs : List (List String × Rat)) : List String :=
  (xs.foldl (fun a (ls, _) => a ++ ls) []).foldl
    (fun acc tag => if acc.contains tag then acc else acc ++ [tag]) []

private def runTicks {nM nC n : Nat} {W L : Type} [DecidableEq L]
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC n) (adp : Adapter nM nC W L)
    (cfg : RunConfig) (w0 : W) (loc0 : L) (tag : Nat := 0) (dts : List Rat) :=
  runSteps clex g adp cfg (createRun clex g w0 loc0 tag 1) (dts.map (fun dt => (id, [], dt)))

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
  deriving DecidableEq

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
def runThrottled_2x05  := runThrottled (List.replicate 2 (id, [], (1:Rat)/2))
def runThrottled_4x025 := runThrottled (List.replicate 4 (id, [], (1:Rat)/4))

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
  deriving DecidableEq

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
  deriving DecidableEq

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
  runTicks clex graph2A (physicsAdapter .bare2A) {} ({} : PhysicsWorld) initLoc 0 (0 :: List.replicate 3 ((1:Rat)/2))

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
  runTicks clex graph2B_pierce (physicsAdapter .pierce2B) {} ({} : PhysicsWorld) initLoc 0 (0 :: List.replicate 4 ((1:Rat)/2))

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
  runTicks clex graph2C_selfLoopPierce (physicsAdapter .pierce2B) {} ({} : PhysicsWorld) initLoc 0 (0 :: List.replicate 4 ((1:Rat)/2))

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
  runTicks clex (graph2B 0 0) (physicsAdapter .maxRange2B) {} ({} : PhysicsWorld) initLoc 0 (0 :: List.replicate 6 ((1:Rat)/2))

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
  runTicks clex (graph2B 50 ((1 : Rat) / 2)) (physicsAdapter .partialThresh2B) {} ({} : PhysicsWorld) initLoc 0 (0 :: List.replicate 5 ((1:Rat)/2))

def run2B_partial_end :=
  let g := graph2B 50 ((1 : Rat) / 2)
  let adp := physicsAdapter .partialThresh2B
  stepRun clex g adp {} run2B_partial_mid ((1:Rat)/2)

theorem ex2b_partial_threshold_verified :
    let cg := lowerGraph clex (graph2B 50 ((1 : Rat) / 2))
    run2B_partial_mid.world.boomCount = 0 ∧
    run2B_partial_end.world.boomCount = 1 ∧
    run2B_partial_end.world.selfDetDmg = 50 ∧
    run2B_partial_end.world.healTotal = 12 ∧
    run2B_partial_end.world.propConsumed = 6 ∧
    (run2B_partial_end.run.ledger mFire).inflow = 100 ∧
    (run2B_partial_end.run.ledger mFire).absorbed = 68 ∧
    (run2B_partial_end.run.ledger mFire).absorbed +
      (run2B_partial_end.run.ledger mFire).unhandled +
      physicalHeld cg run2B_partial_end.run mFire = 100 := by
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
  deriving DecidableEq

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
  deriving DecidableEq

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
  deriving DecidableEq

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
  deriving DecidableEq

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
  deriving DecidableEq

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
  deriving DecidableEq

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
  mergeLoci := fun w xs => (w, dedupTags xs)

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
  deriving DecidableEq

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
  mergeLoci := fun w xs => (w, dedupTags xs)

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
  the executable discrete recurrence bound (`pulseIterate ≤ 59 < 90` for all `k : Nat`, matching the continuous
  steady-state intuition $I / \gamma < \Theta$) prevents single-source `spirit` pulses from ever reaching $\Theta$ (`summonCount = 0`). -/
@[ogmr_example runtimeScenarios 70 ex7 "Scenario 7: Coincidence Gate, Anti-Spam Leak, and Dual-Stream Activation"]
theorem ex7_coincidence_summon_verified :
    runStaggerWithinWindow.world.summonCount = 1 ∧
    runStaggerWithinWindow.world.summonEnergy = 90 ∧
    runStaggerWithinWindow.world.summonTags = ["spirit", "lifespan"] ∧
    runStaggerOutsideWindow.world.summonCount = 0 := by
  decide +kernel

end Ex7

end OGMR.Examples