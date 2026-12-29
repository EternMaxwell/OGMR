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
  # OGMR.Examples — End-to-End Formal Verification of All 7 World Adapters (v1.0.0)

  Pure `G = (V, E)` graphs verified under the OGMR v1.0.0 split bandwidth-sliced runtime:
  - Sealed `CompiledLexicon` (`compileLexiconChecked`, separate Measure/Concept namespaces,
    static `allowedMeasures` concept whitelists),
  - Automatic `IN` (`conceptId = none ∧ inDegree = 0`) and automatic `OUT` (`conceptId = some c`),
  - Parameter arity validation (`conceptId = none → params = []`, `some c → params.length = c.params.length`),
  - Split Adapter callbacks (`inChannelOpen`/`inChannelStep`/`inChannelClose`, `outChannelOpen`/`outChannelPulse`/`outChannelStream`/`outChannelClose`,
    `mergeLoci`) with explicit `FlowKind` (`continuous` vs `pulse`), read-only `topologyBandwidth`
    hints, Core bandwidth slicing by `B_eff`, and direct `OUT(NONE)` routing without `outChannelOpen`/`outChannelClose`,
  - Locus fiber separation (`x_in ⊥ x_out`), monotonic value `ChannelId`, zero-callback `createRun`,
    unified `RunInv` (`RunNonneg + ClosedOutZeroQ + ChannelIdInv`), and contractive cycle dust flush.
-/

namespace OGMR.Examples
open OGMR

private def dedupTags (xs : List (List String × Rat)) : List String :=
  (xs.foldl (fun a (ls, _) => a ++ ls) []).foldl
    (fun acc tag => if acc.contains tag then acc else acc ++ [tag]) []

private def recordChId (xs : List ChannelId) (cid : ChannelId) : List ChannelId :=
  if xs.contains cid then xs else xs ++ [cid]

private def runTicks {nM nC n : Nat} {W L : Type} [DecidableEq L]
    (clex : CompiledLexicon nM nC) (g : FlowGraph nM nC n) (adp : Adapter nM nC W L)
    (cfg : RunConfig) (w0 : W) (loc0 : L) (tag : Nat := 0) (dts : List Rat) :=
  runSteps clex g adp cfg (createRun clex g w0 loc0 tag 1) (dts.map (fun dt => (id, dt)))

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
    | 0 => { name := "sensor_wet", allowedMeasures := [mMana] }
    | 1 => { name := "shock",      allowedMeasures := [mIce] }
    | 2 => { name := "heat",       allowedMeasures := [mFire] }
    | _ => { name := "nova",       allowedMeasures := [mIce] }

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

/-- One graph runs single-tick, continuous, and throttled bandwidth-sliced modes because the
    Adapter chooses supply in `inChannelStep` and effective channel bandwidth `B_eff` in `outChannelOpen`. -/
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
  unhandledChIds : List ChannelId := []
  deriving DecidableEq

private def settleMagicOut (w : MagicWorld) (cid : ChannelId) (mId : Fin 3)
    (cOpt : Option (Fin 4)) (budget : Rat) : MagicWorld × OutStepReply String :=
  match cOpt with
  | some c =>
    if c = cSensorWet then
      (w, { consumed := 0, matchList := [{ hitLocus := "wet_target", gain := (7 : Rat) / 10 }] })
    else if c = cShock then
      ({ w with shockDmg := w.shockDmg + budget }, { consumed := budget })
    else if c = cHeat then
      let absorbed := fmin budget 14
      ({ w with heatDmg := w.heatDmg + absorbed }, { consumed := absorbed })
    else if c = cNova then
      let absorbed := fmin budget 3
      ({ w with novaDmg := w.novaDmg + absorbed }, { consumed := absorbed })
    else (w, {})
  | none =>
    let ids := recordChId w.unhandledChIds cid
    let w' :=
      if mId = mMana then { w with unhandledMana := w.unhandledMana + budget, unhandledChIds := ids }
      else if mId = mFire then { w with unhandledFire := w.unhandledFire + budget, unhandledChIds := ids }
      else { w with unhandledIce := w.unhandledIce + budget, unhandledChIds := ids }
    (w', {})

/-- Bandwidth-sliced World Adapter for Example 1 (`wetness = 7/10`, `heatResistCap = 14`, `novaCap = 3`).
    `outChannelOpen` sets `bandwidth := sensorBw` on `cSensorWet`; Core slices by `B_eff` and delivers the
    post-`FLOW` budget to `outChannelStream` / `outChannelPulse`. -/
def magicAdapter (inRate : Rat := 10) (sensorBw : Bandwidth Rat := .infinite)
    (discretePulse : Bool := true) : Adapter 3 4 MagicWorld String where
  inChannelOpen := fun w _ => (w, {})
  inChannelStep := fun w info =>
    if discretePulse then (w, { supply := 100, shouldClose := true })
    else (w, { supply := inRate * info.dTau })
  inChannelClose := fun w _ => w
  outChannelOpen := fun w info =>
    if info.conceptId = cSensorWet then
      ({ w with sensorOpens := w.sensorOpens + 1 }, { bandwidth := sensorBw })
    else if info.conceptId = cShock then
      ({ w with shockOpens := w.shockOpens + 1 }, {})
    else if info.conceptId = cHeat then
      ({ w with heatOpens := w.heatOpens + 1 }, {})
    else (w, {})
  outChannelPulse := fun w info => settleMagicOut w info.channelId info.measureId info.conceptId info.budget
  outChannelStream := fun w info => settleMagicOut w info.channelId info.measureId info.conceptId info.budget
  outChannelClose := fun w _ => w
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => "empty")

def runDiscrete (sensorRateCap : Option Rat := none) :=
  let bw : Bandwidth Rat := match sensorRateCap with | none => .infinite | some r => .finite r
  let adp := magicAdapter 10 bw true
  let vr0 := createRun clex graph ({} : MagicWorld) "caster" 0 1
  stepRun clex graph adp {} vr0 1

/-- A three-measure lexicon (`mana`, `fire`, `ice`) with indirect conversion `fire → mana → ice`
drives a five-node graph. The graph contains four unbounded internal edges ($B = +\infty$): its
`mana` entry feeds the world sensor directly, the sensor routes `MATCH` to `shock` and `REST` to
`heat`, and `heat` routes `REST` to `nova`. Throttling is applied solely via the sensor's effective
channel bandwidth $B_{\text{eff}}$ chosen in `outChannelOpen`. Because the automatic `IN` stream is
continuous and no threshold node intervenes, both unbounded and finite-bandwidth runs deliver
continuously via `outChannelStream`, where the sensor reports zero consumption and a `7/10` match
gain while the Core slices by $B_{\text{eff}}$.

Observed outcomes:
- Under a `100`-unit single-tick supply closing on Tick 1, unbounded bandwidth
  ($B_{\text{eff}} = +\infty$) and large finite bandwidth ($B_{\text{eff}} = 10^6/\text{s}$) both
  deliver via `outChannelStream` and produce identical world effects (`shock = 56`, `heat = 14`,
  `nova = 3`, unhandled losses `21/2 mana`, `3 fire`, `1 ice`, and `held = 0`).
- Under ongoing continuous supply ($10 \cdot \Delta\tau$), persistent stream keys keep
  `sensor_wet`, `shock`, and `heat` open across ticks with each channel opening only once.
- Throttling the sensor to $B_{\text{eff}} = 4/\text{s}$ under a $10/\text{s}$ supply yields
  identical world state (`shock = 56/25`, `heat = 24/25`, unhandled `2/5 mana`), `held = 6`
  buffered at the sensor, and two reused persistent `OUT(NONE)` stream IDs across $1 \times 1.0$,
  $2 \times 0.5$, $4 \times 0.25$, and interleaved $\Delta\tau = 0$ schedules. -/
@[ogmr_example runtimeScenarios 10 ex1 "Scenario 1: Conversion Diamond and Throttled Sensor"]
theorem ex1_inf_equals_bigB_and_exact :
    let resFull := runDiscrete none
    let resCap  := runDiscrete (some 1000000)
    resFull.world = resCap.world ∧
    resFull.run.status = .finished ∧
    resCap.run.status = .finished ∧
    resFull.world.shockDmg = 56 ∧
    resFull.world.heatDmg = 14 ∧
    resFull.world.novaDmg = 3 ∧
    resFull.world.unhandledMana = (21 : Rat) / 2 ∧
    resFull.world.unhandledFire = 3 ∧
    resFull.world.unhandledIce = 1 ∧
    (resFull.run.ledger mMana).inflow = 100 ∧
    (resFull.run.ledger mMana).convIn = 5 ∧
    (resFull.run.ledger mFire).convIn = 24 ∧
    (resFull.run.ledger mIce).convIn = 60 ∧
    resFull.held mMana = 0 ∧
    resFull.held mFire = 0 ∧
    resFull.held mIce = 0 := by
  decide +kernel

def runContinuous :=
  let adp := magicAdapter 10 .infinite false
  let vr0 := createRun clex graph ({} : MagicWorld) "caster" 0 1
  runSteps clex graph adp {} vr0 [(id, (1 : Rat) / 2), (id, (1 : Rat) / 2)]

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

def runThrottled (sched : List ((MagicWorld → MagicWorld) × Rat)) :=
  let adp := magicAdapter 10 (.finite 4) false
  let vr0 := createRun clex graph ({} : MagicWorld) "caster" 0 1
  runSteps clex graph adp {} vr0 sched

def runThrottled_1x1   := runThrottled [(id, 1)]
def runThrottled_2x05  := runThrottled (List.replicate 2 (id, (1:Rat)/2))
def runThrottled_4x025 := runThrottled (List.replicate 4 (id, (1:Rat)/4))

theorem ex1_throttled_sensor_p1_substep_invariant :
    runThrottled_1x1.world = runThrottled_2x05.world ∧
    runThrottled_2x05.world = runThrottled_4x025.world ∧
    runThrottled_1x1.world.sensorOpens = 1 ∧
    runThrottled_1x1.world.shockOpens = 1 ∧
    runThrottled_1x1.world.heatOpens = 1 ∧
    runThrottled_4x025.world.unhandledChIds.length = 2 ∧
    runThrottled_1x1.world.shockDmg = (56 : Rat) / 25 ∧
    runThrottled_1x1.world.heatDmg = (24 : Rat) / 25 ∧
    runThrottled_1x1.world.unhandledMana = (2 : Rat) / 5 ∧
    runThrottled_1x1.held mMana = 6 ∧
    runThrottled_2x05.held mMana = 6 ∧
    runThrottled_4x025.held mMana = 6 := by
  decide +kernel

def runThrottled_withZeroTick :=
  runThrottled [(id, (1:Rat)/2), (id, 0), (id, (1:Rat)/2)]

theorem ex1_dt_zero_preserves_continuous_channels :
    runThrottled_withZeroTick.world = runThrottled_1x1.world ∧
    runThrottled_withZeroTick.world.sensorOpens = 1 ∧
    runThrottled_withZeroTick.world.shockOpens = 1 ∧
    runThrottled_withZeroTick.world.heatOpens = 1 ∧
    runThrottled_withZeroTick.world.unhandledChIds.length = 2 ∧
    runThrottled_withZeroTick.held mMana = 6 := by
  decide +kernel

end Ex1

/-! ==========================================================================
    EXAMPLE 2: Ballistic Fireball Carrier (2A Bare / 2B Pierce / 2C Self-Loop / 2B MaxRange / Partial / FlowKind)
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
    | 0 => { name := "ballistic", allowedMeasures := [mFire], params := [{ lo := some 1, hi := some 100 }, { lo := some 1, hi := some 1000 }] }
    | 1 => { name := "heal_aura", allowedMeasures := [mFire] }
    | _ => { name := "boom",      allowedMeasures := [mFire] }

def clex : CompiledLexicon 1 3 := compileLexiconChecked lex

inductive BallTag where | flight | wall | enemy1 | enemy2 | maxRange deriving DecidableEq, Repr

structure BallLocus where
  pos  : Rat
  dist : Rat
  tag  : BallTag
  deriving DecidableEq

inductive Scenario2 where | bare2A | pierce2B | maxRange2B | partialThresh2B deriving DecidableEq

structure PhysicsWorld where
  propConsumed   : Rat := 0
  healTotal      : Rat := 0
  enemy1Dmg      : Rat := 0
  enemy2Dmg      : Rat := 0
  selfDetDmg     : Rat := 0
  sparksTrail    : Rat := 0
  wallExplosion  : Rat := 0
  flameJetDmg    : Rat := 0
  boomCount      : Nat := 0
  ballClosed     : Nat := 0
  sparksChIds    : List ChannelId := []
  healAuraOpens  : Nat := 0
  ballisticKinds : List FlowKind := []
  flameJetChIds  : List ChannelId := []
  lastCloseDist  : Rat := 0
  deriving DecidableEq

def graph2A : FlowGraph 1 3 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, threshold := 100, leak := 0, conceptId := none } -- Auto IN (.lif → PULSE(100))
    | _ => { measure := mFire, conceptId := some cBallistic, params := [20, 60] } -- Auto OUT
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

/-- Direct-fed variant of `graph2A` without a `.lif` threshold on Node 0: delivers
    `FlowKind.continuous` to the same `cBallistic` concept (opening a continuous flame jet
    instead of a discrete fireball carrier). -/
def graph2A_direct : FlowGraph 1 3 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, conceptId := none } -- Auto IN (router → CONTINUOUS)
    | _ => { measure := mFire, conceptId := some cBallistic, params := [20, 60] } -- Auto OUT
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .infinite }
  ]

def graph2B (boomTheta boomLeak : Rat) : FlowGraph 1 3 4 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, threshold := 100, leak := 0, conceptId := none }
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
    | 0 => { measure := mFire, threshold := 100, leak := 0, conceptId := none }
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
    | 0 => { measure := mFire, threshold := 100, leak := 0, conceptId := none }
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
    validateGraph clex graph2A_direct = true ∧
    validateGraph clex graph2B_pierce = true ∧
    validateGraph clex graph2C_selfLoopPierce = true ∧
    validateGraph clex (graph2B 0 0) = true ∧
    validateGraph clex (graph2B 50 ((1 : Rat) / 2)) = true := by decide +kernel

def physicsAdapter (sc : Scenario2) : Adapter 1 3 PhysicsWorld BallLocus where
  inChannelOpen := fun w _ => (w, {})
  inChannelStep := fun w _ => (w, { supply := 100, shouldClose := true })
  inChannelClose := fun w _ => w
  outChannelOpen := fun w info =>
    if info.conceptId = cBallistic then
      match info.flowKind with
      | .pulse =>
        ({ w with ballisticKinds := w.ballisticKinds ++ [.pulse] }, { bandwidth := .finite 10 })
      | .continuous =>
        ({ w with ballisticKinds := w.ballisticKinds ++ [.continuous],
                  flameJetChIds := recordChId w.flameJetChIds info.channelId }, { bandwidth := .infinite })
    else if info.conceptId = cHealAura then
      ({ w with healAuraOpens := w.healAuraOpens + 1 }, {})
    else (w, {})
  outChannelPulse := fun w info =>
    match info.conceptId with
    | some c =>
      if c = cBoom then
        let w1 := match info.inLocus.tag with
          | .enemy1 => { w with enemy1Dmg := w.enemy1Dmg + info.budget, boomCount := w.boomCount + 1 }
          | .enemy2 => { w with enemy2Dmg := w.enemy2Dmg + info.budget, boomCount := w.boomCount + 1 }
          | _       => { w with selfDetDmg := w.selfDetDmg + info.budget, boomCount := w.boomCount + 1 }
        (w1, { consumed := info.budget })
      else (w, {})
    | none =>
      let w' := match info.inLocus.tag with
        | .wall => { w with wallExplosion := w.wallExplosion + info.budget }
        | _     => { w with sparksTrail := w.sparksTrail + info.budget,
                            sparksChIds := recordChId w.sparksChIds info.channelId }
      (w', {})
  outChannelStream := fun w info =>
    match info.conceptId with
    | some c =>
      if c = cBallistic then
        if w.flameJetChIds.contains info.channelId then
          ({ w with flameJetDmg := w.flameJetDmg + info.budget }, { consumed := info.budget })
        else if info.dTau ≤ 0 then
          (w, { consumed := 0 })
        else
          let newPos := info.outLocus.pos + 20 * info.dTau
          let newDist := info.outLocus.dist + 20 * info.dTau
          let propRate : Rat := match sc with | .partialThresh2B => 2 | _ => 6
          let cons := fmin info.budget (propRate * info.dTau)
          let w1 := { w with propConsumed := w.propConsumed + cons }
          let locNew : BallLocus := { pos := newPos, dist := newDist, tag := .flight }
          match sc with
          | .bare2A =>
            if newDist ≥ 30 then
              let hitLoc : BallLocus := { pos := 30, dist := 30, tag := .wall }
              (w1, { consumed := cons, newOutLocus := some hitLoc,
                     matchList := [{ hitLocus := hitLoc, gain := 1 }], shouldClose := true })
            else (w1, { consumed := cons, newOutLocus := some locNew })
          | .pierce2B =>
            if newDist = 20 then
              let h1 : BallLocus := { pos := 20, dist := 20, tag := .enemy1 }
              (w1, { consumed := cons, newOutLocus := some locNew,
                     matchList := [{ hitLocus := h1, gain := (2 : Rat) / 5 }], shouldClose := true })
            else if newDist = 40 then
              let h2 : BallLocus := { pos := 40, dist := 40, tag := .enemy2 }
              (w1, { consumed := cons, newOutLocus := some h2,
                     matchList := [{ hitLocus := h2, gain := 1 }], shouldClose := true })
            else (w1, { consumed := cons, newOutLocus := some locNew })
          | .maxRange2B | .partialThresh2B =>
            if newDist ≥ 60 then
              let endLoc : BallLocus := { pos := 60, dist := 60, tag := .maxRange }
              (w1, { consumed := cons, newOutLocus := some endLoc, shouldClose := true })
            else (w1, { consumed := cons, newOutLocus := some locNew })
      else if c = cHealAura then
        ({ w with healTotal := w.healTotal + info.budget }, { consumed := info.budget })
      else (w, {})
    | none =>
      let w' := match info.inLocus.tag with
        | .wall => { w with wallExplosion := w.wallExplosion + info.budget }
        | _     => { w with sparksTrail := w.sparksTrail + info.budget,
                            sparksChIds := recordChId w.sparksChIds info.channelId }
      (w', {})
  outChannelClose := fun w info =>
    if info.conceptId = cBallistic then
      { w with ballClosed := w.ballClosed + 1, lastCloseDist := info.outLocus.dist }
    else w
  mergeLoci := fun w xs =>
    match xs.find? (fun p => p.1.tag = .maxRange) with
    | some p => (w, p.1)
    | none => (w, match xs with | (l, _) :: _ => l | [] => { pos := 0, dist := 0, tag := .flight })

def initLoc : BallLocus := { pos := 0, dist := 0, tag := .flight }

def run2A :=
  runTicks clex graph2A (physicsAdapter .bare2A) {} ({} : PhysicsWorld) initLoc 0 (List.replicate 3 ((1:Rat)/2))

def run2A_direct :=
  runTicks clex graph2A_direct (physicsAdapter .bare2A) {} ({} : PhysicsWorld) initLoc 0 [(1:Rat)/2]

theorem ex2a_bare_fireball_verified :
    let res := run2A
    res.run.status = .finished ∧
    res.world.ballClosed = 1 ∧
    res.world.lastCloseDist = 30 ∧
    res.world.sparksChIds.length = 1 ∧
    res.world.propConsumed = 9 ∧
    res.world.sparksTrail = 4 ∧
    res.world.wallExplosion = 87 ∧
    res.world.propConsumed + res.world.sparksTrail + res.world.wallExplosion = 100 := by
  decide +kernel

theorem ex2_same_concept_pulse_vs_continuous_verified :
    run2A.world.ballisticKinds = [.pulse] ∧
    run2A.world.wallExplosion = 87 ∧
    run2A.world.flameJetDmg = 0 ∧
    run2A_direct.run.status = .finished ∧
    run2A_direct.world.ballisticKinds = [.continuous] ∧
    run2A_direct.world.flameJetDmg = 100 ∧
    run2A_direct.world.propConsumed = 0 ∧
    run2A_direct.world.wallExplosion = 0 := by
  decide +kernel

def run2B_pierce :=
  runTicks clex graph2B_pierce (physicsAdapter .pierce2B) {} ({} : PhysicsWorld) initLoc 0 (List.replicate 4 ((1:Rat)/2))

/-- A ballistic fireball projectile receives a `PULSE(100)` quantum from its thresholded entry
node: `outChannelOpen` observes the `PULSE` flow kind and sets finite effective bandwidth
$B_{\text{eff}} = 10/\text{s}$. On each tick, the Core slices up to $10 \cdot \Delta\tau$ from the
buffer, pre-splits `FLOW` to a continuous healing aura, and passes the remaining budget to
`outChannelStream` while tracking live position on the persistent `outLocus` fiber
($x_{\text{in}} \perp x_{\text{out}}$). On wall, enemy, or max-range impact, requesting channel
closure closes the carrier and unseals remaining buffered measure as a `PULSE` into `boom`
(`outChannelPulse`), `OUT(NONE)` (`outChannelPulse`), or a fresh self-loop `ballistic` channel.

Observed outcomes:
- Both the cascaded and single-node self-loop pierce topologies sustain `8` healing and `12`
  propulsion, deal `36` damage to Enemy 1 and `44` to Enemy 2 via `outChannelPulse`
  ($8 + 12 + 36 + 44 = 100$), and close at distance `40`.
- The bare projectile consumes `9` for propulsion, emits `4` sparks across one reused persistent
  `OUT(NONE)` stream, releases `87` on wall impact via `outChannelPulse` ($9 + 4 + 87 = 100$), and
  finishes.
- Max-range and partial-detonation runs keep the flight buffer sealed while airborne and unseal
  the unspent pool upon channel closure.
- Feeding the `ballistic` concept directly without a LIF threshold delivers `CONTINUOUS` flow
  (a continuous flame jet dealing `100` damage), whereas feeding through a LIF threshold delivers
  `PULSE` flow (a discrete ballistic fireball). -/
@[ogmr_example runtimeScenarios 20 ex2 "Scenario 2: Ballistic Projectile, Multi-Target Pierce, and Detonation"]
theorem ex2b_piercing_verified :
    let res := run2B_pierce
    res.run.status = .finished ∧
    res.world.ballClosed = 2 ∧
    res.world.lastCloseDist = 40 ∧
    res.world.healTotal = 8 ∧
    res.world.propConsumed = 12 ∧
    res.world.enemy1Dmg = 36 ∧
    res.world.enemy2Dmg = 44 ∧
    res.world.healTotal + res.world.propConsumed + res.world.enemy1Dmg + res.world.enemy2Dmg = 100 := by
  decide +kernel

def run2C_selfLoop :=
  runTicks clex graph2C_selfLoopPierce (physicsAdapter .pierce2B) {} ({} : PhysicsWorld) initLoc 0 (List.replicate 4 ((1:Rat)/2))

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
  runTicks clex (graph2B 0 0) (physicsAdapter .maxRange2B) {} ({} : PhysicsWorld) initLoc 0 (List.replicate 6 ((1:Rat)/2))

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
  runTicks clex (graph2B 50 ((1 : Rat) / 2)) (physicsAdapter .partialThresh2B) {} ({} : PhysicsWorld) initLoc 0 (List.replicate 5 ((1:Rat)/2))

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
    EXAMPLE 3: Economy Escrow Contract (Held Control Volume & Deferred Settlement)
    ========================================================================== -/

namespace Ex3

def mGold : Fin 1 := ⟨0, by omega⟩
def cEscrow : Fin 2 := ⟨0, by omega⟩
def cPay    : Fin 2 := ⟨1, by omega⟩

def lex : Lexicon 1 2 where
  measureNames := fun _ => "gold"
  converts := []
  concepts := fun i => match i.val with
    | 0 => { name := "escrow", allowedMeasures := [mGold] }
    | _ => { name := "pay",    allowedMeasures := [mGold] }

def clex : CompiledLexicon 1 2 := compileLexiconChecked lex

def nBuyerA : Fin 5 := ⟨0, by omega⟩
def nBuyerB : Fin 5 := ⟨1, by omega⟩

/-- Two pure internal routers (`nBuyerA`, `nBuyerB`, `inDeg = 0`) automatically open 2 independent `gold` `IN` channels,
    bound graph-agnostically by `EconomyWorld` popping participant deposit seats in `inChannelOpen`. -/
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
  escrowCh        : Option ChannelId := none
  escrowStepCalls : Nat := 0
  mergeCalls      : Nat := 0
  pendingSeats    : List (EscrowLocus × Rat × Bool) := []
  activeDeposits  : List (ChannelId × Rat × Bool) := []
  escrowAction    : Option EscrowAction := none
  deriving DecidableEq

def emptyLoc : EscrowLocus := { shares := [] }
def locA : EscrowLocus := { shares := [("A", 60)] }
def locB : EscrowLocus := { shares := [("B", 40)] }
def locC : EscrowLocus := { shares := [("C", 100)] }

private def refundShares (w : EconomyWorld) (loc : EscrowLocus) (amt : Rat) : EconomyWorld :=
  let tot : Rat := loc.shares.foldl (fun a p => a + p.2) 0
  if tot > 0 then
    loc.shares.foldl (fun acc (who, wt) =>
      let share := amt * (wt / tot)
      if who = "A" then { acc with refundA := acc.refundA + share }
      else if who = "B" then { acc with refundB := acc.refundB + share }
      else acc) w
  else w

def economyAdapter : Adapter 1 2 EconomyWorld EscrowLocus where
  inChannelOpen := fun w info =>
    match w.pendingSeats with
    | (loc, dep, cls) :: rest =>
      ({ w with pendingSeats := rest, activeDeposits := (info.channelId, dep, cls) :: w.activeDeposits },
       { newOutLocus := some loc })
    | [] => (w, {})
  inChannelStep := fun w info =>
    match w.activeDeposits.find? (fun p => p.1 = info.channelId) with
    | some (_, dep, cls) =>
      let rest := w.activeDeposits.filter (fun p => p.1 ≠ info.channelId)
      ({ w with activeDeposits := rest }, { supply := dep, shouldClose := cls })
    | none => (w, {})
  inChannelClose := fun w _ => w
  outChannelOpen := fun w info =>
    if info.conceptId = cEscrow then
      ({ w with escrowCh := some info.channelId }, { bandwidth := .finite 0 })
    else (w, {})
  outChannelPulse := fun w info =>
    match info.conceptId with
    | some c =>
      if c = cPay then ({ w with paidC := w.paidC + info.budget }, { consumed := info.budget })
      else (w, {})
    | none => (refundShares w info.inLocus info.budget, {})
  outChannelStream := fun w info =>
    match info.conceptId with
    | some c =>
      if c = cEscrow then
        let w1 := { w with escrowStepCalls := w.escrowStepCalls + 1, escrowAction := none }
        match w.escrowAction with
        | some .deal   => (w1, { consumed := 0, matchList := [{ hitLocus := locC, gain := 1 }], shouldClose := true })
        | some .cancel => (w1, { consumed := 0, shouldClose := true })
        | none         => (w1, { consumed := 0 })
      else if c = cPay then ({ w with paidC := w.paidC + info.budget }, { consumed := info.budget })
      else (w, {})
    | none => (refundShares w info.inLocus info.budget, {})
  outChannelClose := fun w _ => w
  mergeLoci := fun w xs =>
    let combined := xs.foldl (fun acc (loc, _) => acc ++ loc.shares) []
    ({ w with mergeCalls := w.mergeCalls + 1 }, { shares := combined })

def runFunded :=
  let vr0 := createRun clex graph ({ pendingSeats := [(locA, 60, true), (locB, 40, true)] } : EconomyWorld) emptyLoc 0 1
  runSteps clex graph economyAdapter {} vr0 [(id, 1)]

def runDeal :=
  let vr1 := runFunded
  runSteps clex graph economyAdapter {} vr1 [(fun w => { w with escrowAction := some .deal }, 0)]

def runCancel :=
  let vr1 := runFunded
  runSteps clex graph economyAdapter {} vr1 [(fun w => { w with escrowAction := some .cancel }, 0)]

def runCrowdfundFail :=
  let vr0 := createRun clex graph ({ pendingSeats := [(locA, 60, true), (locB, 0, true)] } : EconomyWorld) emptyLoc 0 1
  runSteps clex graph economyAdapter {} vr0 [(id, 1)]

/-- Two independent depositor `IN` entries merge into a shared thresholded escrow pool
($\Theta = 100$) that fires `PULSE(100)` into `escrow`. In `outChannelOpen`, `escrow` sets
effective bandwidth $B_{\text{eff}} = 0$ to hold the `100` balance sealed (so the Core slices
`budget = 0` on every `outChannelStream`). When the world later decides either to settle or to
abort the escrow on a $\Delta\tau = 0$ tick, `outChannelStream` requests host-initiated channel
closure (`BY_WORLD`), unsealing the full `100` balance atomically as a `PULSE`: with a match it
routes through `MATCH` into `pay` (`outChannelPulse`), and without a match it routes through the
unconnected `REST` exit to `OUT(NONE)` (`outChannelPulse`) for proportional refund (without
invoking Execution cancellation).

Observed outcomes:
- Both depositors' weights merge in a single `mergeLoci` call, keeping `held = 100` sealed with
  no payout while waiting.
- Host-requested closure (`BY_WORLD`) with a match transfers all `100` to Recipient C via
  `outChannelPulse` and finishes the Execution.
- Host-requested closure (`BY_WORLD`) without a match routes the unsealed balance through `REST`
  to `OUT(NONE)` (`outChannelPulse`), refunding `(60, 40)` proportionally to Depositors A and B
  and finishing the Execution.
- Closing both entries below $\Theta$ flushes the unreachable `60` dead-state balance back to
  Depositor A as `OUT(NONE)` via `outChannelPulse`. -/
@[ogmr_example runtimeScenarios 30 ex3 "Scenario 3: Held Escrow and Deferred Settlement"]
theorem ex3_all_three_scenarios_verified :
    runFunded.world.mergeCalls = 1 ∧
    runFunded.run.status = .active ∧
    runFunded.held mGold = 100 ∧
    runFunded.world.paidC = 0 ∧ runFunded.world.refundA = 0 ∧ runFunded.world.refundB = 0 ∧
    runDeal.run.status = .finished ∧
    runDeal.world.paidC = 100 ∧ runDeal.world.refundA = 0 ∧ runDeal.world.refundB = 0 ∧
    runCancel.run.status = .finished ∧
    runCancel.world.paidC = 0 ∧ runCancel.world.refundA = 60 ∧ runCancel.world.refundB = 40 ∧
    runCrowdfundFail.run.status = .finished ∧
    runCrowdfundFail.world.refundA = 60 ∧ runCrowdfundFail.world.paidC = 0 := by
  decide +kernel

end Ex3

/-! ==========================================================================
    EXAMPLE 4: Open Continuous Stream (2-Node Graph, Derived `topoB = 10`, Zero-Thrash)
    ========================================================================== -/

namespace Ex4

def mFire : Fin 1 := ⟨0, by omega⟩
def cLaser : Fin 1 := ⟨0, by omega⟩

def lex : Lexicon 1 1 where
  measureNames := fun _ => "fire"
  converts := []
  concepts := fun _ => { name := "fire_laser", allowedMeasures := [mFire] }

def clex : CompiledLexicon 1 1 := compileLexiconChecked lex

/-- Only 2 nodes and 1 edge: `N_Charge` (`c = none, inDeg = 0`) is automatically the `IN` entry,
    and Core automatically derives `topologyBandwidth = 10` for both `IN` and `N_Laser`. -/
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

/-- Observes Core-derived `topologyBandwidth = 10` in `inChannelOpen` and `outChannelOpen`, supplies
    `inRate * info.dTau` in `inChannelStep`, and consumes `info.budget` in `outChannelStream`. -/
def laserAdapter (inRate : Rat := 15) : Adapter 1 1 LaserWorld String where
  inChannelOpen := fun w info => ({ w with seenInTopoB := some info.topologyBandwidth }, {})
  inChannelStep := fun w info =>
    if w.silenced then (w, { supply := 0, newOutLocus := some "silenced", shouldClose := true })
    else (w, { supply := inRate * info.dTau })
  inChannelClose := fun w _ => w
  outChannelOpen := fun w info =>
    ({ w with laserOpens := w.laserOpens + 1, seenLaserTopoB := some info.topologyBandwidth }, {})
  outChannelPulse := fun w info =>
    match info.conceptId with
    | some _ => ({ w with laserEmitted := w.laserEmitted + info.budget }, { consumed := info.budget })
    | none   => ({ w with leakedTotal := w.leakedTotal + info.budget }, {})
  outChannelStream := fun w info =>
    match info.conceptId with
    | some _ => ({ w with laserEmitted := w.laserEmitted + info.budget }, { consumed := info.budget })
    | none   => ({ w with leakedTotal := w.leakedTotal + info.budget }, {})
  outChannelClose := fun w _ => w
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => "beam")

def runEx4_t4 :=
  let vr0 := createRun clex graph ({} : LaserWorld) "caster" 0 1
  runSteps clex graph (laserAdapter 15) {} vr0
    [(id, 1), (id, 1), (id, 1), (fun w => { w with silenced := true }, 1)]

def runEx4_t7 :=
  runSteps clex graph (laserAdapter 15) {} runEx4_t4 [(id, 1), (id, 1), (id, 1)]

/-- A two-node graph (`N_Charge` with $\Theta = 30, \gamma = 0.1$ connected via a
finite-bandwidth internal pipe $B = 10$ to `N_Laser`) demonstrates automatic boundary derivation,
transitive topological bandwidth, stream persistence, and intra-step timing.

Observed outcomes:
- Compilation derives `topologyBandwidth = 10` for both `inChannelOpen` and `outChannelOpen`, while
  `inChannelStep` supplies `15/s` dynamically and `outChannelStream` consumes the full sliced budget.
- Silencing the caster at Tick 4 closes `IN` while keeping the Execution `ACTIVE` until the
  internal pipe drains all `30` units through one persistent laser channel (opened only once),
  and lossless drain-and-refill cycles preserve that same stream identity without reopening.
- In `EXACT_SUBSTEP` mode, an intra-step threshold crossing at $\tau_0 \in (0, 1)$ propagates
  the remaining tick duration $1 - \tau_0$ downstream ($0 < \text{emitted} < 10$), contrasting with
  `FIXED` mode ($\text{emitted} = 10$) while maintaining exact ledger conservation. -/
@[ogmr_example runtimeScenarios 40 ex4 "Scenario 4: Charge-and-Beam LIF Laser (FIXED vs EXACT_SUBSTEP)"]
theorem ex4_charge_laser_keepalive_verified :
    runEx4_t7.world.seenInTopoB = some (.finite 10) ∧
    runEx4_t7.world.seenLaserTopoB = some (.finite 10) ∧
    runEx4_t4.run.inChannels.head?.map (fun c => (c.topoB, c.closed)) = some (.finite 10, true) ∧
    runEx4_t4.run.status = .active ∧
    runEx4_t7.world.laserOpens = 1 ∧
    runEx4_t7.world.laserEmitted = 30 ∧
    (runEx4_t7.run.ledger mFire).inflow = 45 ∧
    (runEx4_t7.run.ledger mFire).absorbed = 30 := by
  decide +kernel

/-- Lossless `Θ = 30 → IntBuf(B = 10) → N_Laser` fed at `10/s` across an empty/refill boundary:
    at the end of Tick 5, `IntBuf` drains to `q = 0`; on Tick 6, `N_Charge` fires `30` again.
    Typed `StreamKey.intEdge 0` preserves stream identity with zero `OutCh` close/reopen thrashing (`laserOpens = 1`). -/
def losslessLaserGraph : FlowGraph 1 1 2 where
  nodes := fun i => match i.val with
    | 0 => { measure := mFire, threshold := 30, leak := 0, conceptId := none }
    | _ => { measure := mFire, threshold := 0,  leak := 0, conceptId := some cLaser }
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := 1, bandwidth := .finite 10 }
  ]

def runEx4_boundaryDrainRefill :=
  let vr0 := createRun clex losslessLaserGraph ({} : LaserWorld) "caster" 0 1
  runSteps clex losslessLaserGraph (laserAdapter 10) {} vr0 (List.replicate 7 (id, 1))

theorem ex4_intbuf_boundary_empty_refill_zero_thrash :
    validateGraph clex losslessLaserGraph = true ∧
    runEx4_boundaryDrainRefill.world.laserOpens = 1 ∧
    runEx4_boundaryDrainRefill.world.laserEmitted = 50 ∧
    (runEx4_boundaryDrainRefill.run.ledger mFire).inflow = 70 ∧
    runEx4_boundaryDrainRefill.held mFire = 20 := by
  decide +kernel

def runEx4_fixed_t3 :=
  let vr0 := createRun clex graph ({} : LaserWorld) "caster" 0 1
  runSteps clex graph (laserAdapter 15) { stepMode := .fixed } vr0
    [(id, 1), (id, 1), (id, 1)]

def runEx4_substep_t3 :=
  let vr0 := createRun clex graph ({} : LaserWorld) "caster" 0 1
  runSteps clex graph (laserAdapter 15) { stepMode := .exactSubstep } vr0
    [(id, 1), (id, 1), (id, 1)]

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
    EXAMPLE 5: Contractive Feedback Loop + Auto-IN Entry Router
    ========================================================================== -/

namespace Ex5

def mMana : Fin 1 := ⟨0, by omega⟩
def cPulse : Fin 1 := ⟨0, by omega⟩

def lex : Lexicon 1 1 where
  measureNames := fun _ => "mana"
  converts := []
  concepts := fun _ => { name := "pulse", allowedMeasures := [mMana] }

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
  inChannelOpen := fun w _ => (w, {})
  inChannelStep := fun w _ => (w, { supply := 100, shouldClose := true })
  inChannelClose := fun w _ => w
  outChannelOpen := fun w _ => (w, {})
  outChannelPulse := fun w info =>
    match info.conceptId with
    | some _ => ({ w with pulses := w.pulses ++ [info.budget] }, { consumed := info.budget })
    | none   => ({ w with flushed := w.flushed + info.budget }, {})
  outChannelStream := fun w info =>
    match info.conceptId with
    | some _ => ({ w with pulses := w.pulses ++ [info.budget] }, { consumed := info.budget })
    | none   => ({ w with flushed := w.flushed + info.budget }, {})
  outChannelClose := fun w _ => w
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => "echo")

def runEx5 :=
  let vr0 := createRun clex graph ({} : EchoWorld) "echo" 0 1
  runSteps clex graph echoAdapter {} vr0 (List.replicate 10 (id, (1:Rat)/2))

/-- An automatic `IN` router (`N_In`) feeds a contractive feedback splitter (`N_A`). Half of
`N_A`'s measure ($w = 1/2, B = +\infty$) routes to an action node (`N_Pulse`), while the other
half ($w = 1/2, B = 20$) flows through a finite-bandwidth pipe into a zero-leak LIF accumulator
(`N_B`, $\Theta = 10, \gamma = 0$) that feeds back ($w = 1, B = +\infty$) to `N_A`. Supplying
`100` on Tick 1 ($\Delta\tau = 1/2$, closing `BY_WORLD`) and stepping across ten ticks of
$\Delta\tau = 1/2$ produces an initial `50`-unit continuous delivery via `outChannelStream`
followed by nine `5`-unit discrete echoes from `N_B` via `outChannelPulse`.

Observed outcomes:
- The loop emits the sequence `[50, 5, 5, 5, 5, 5, 5, 5, 5, 5]` (`absorbed = 95`).
- Once the residual `5` units fall below $\Theta = 10$ with no live upstream source remaining,
  Stage 3 flushes the `5`-unit remainder to `OUT(NONE)` via `outChannelPulse` (`unhandled = 5`,
  `held = 0`) and finishes the Execution. -/
@[ogmr_example runtimeScenarios 50 ex5 "Scenario 5: Contractive Echo Loop and Dead-State Flush"]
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
    | 0 => { name := "arcane_shield", allowedMeasures := [mMana] }
    | _ => { name := "shatter_nova",  allowedMeasures := [mMana] }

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
  shieldActive    : Bool := false
  shieldCh        : Option ChannelId := none
  upkeepPaid      : Rat := 0
  bossRecoilDmg   : Rat := 0
  cancelledRefund : Rat := 0
  closeReasons    : List CloseReason := []
  shattered       : Bool := false
  deriving DecidableEq

def shieldAdapter : Adapter 1 2 ShieldWorld String where
  inChannelOpen := fun w _ => (w, {})
  inChannelStep := fun w _ => (w, { supply := 50, shouldClose := true })
  inChannelClose := fun w _ => w
  outChannelOpen := fun w info =>
    if info.conceptId = cShield then
      ({ w with shieldActive := true, shieldCh := some info.channelId }, { bandwidth := .finite 10 })
    else (w, {})
  outChannelPulse := fun w info =>
    match info.conceptId with
    | some c =>
      if c = cRecoil then
        ({ w with bossRecoilDmg := w.bossRecoilDmg + info.budget }, { consumed := info.budget })
      else (w, {})
    | none => (w, {})
  outChannelStream := fun w info =>
    match info.conceptId with
    | some c =>
      if c = cShield then
        if w.shattered then
          (w, { consumed := 0, newOutLocus := some "Boss_shatter", shouldClose := true })
        else
          ({ w with upkeepPaid := w.upkeepPaid + info.budget }, { consumed := info.budget })
      else if c = cRecoil then
        ({ w with bossRecoilDmg := w.bossRecoilDmg + info.budget }, { consumed := info.budget })
      else (w, {})
    | none => (w, {})
  outChannelClose := fun w info =>
    if info.conceptId = cShield then
      { w with shieldActive := false, closeReasons := w.closeReasons ++ [info.reason] }
    else w
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => "P1")
  cancelResidual := fun w info =>
    { w with cancelledRefund := w.cancelledRefund + info.amount }

def runEx6_t2 :=
  let vr0 := createRun clex graph ({} : ShieldWorld) "P1" 0 1
  runSteps clex graph shieldAdapter {} vr0 [(id, 1), (id, 1)]

def runEx6_naturalExpiry :=
  runSteps clex graph shieldAdapter {} runEx6_t2 [(id, 1), (id, 1), (id, 1)]

def runEx6_shattered :=
  runSteps clex graph shieldAdapter {} runEx6_t2 [(fun w => { w with shattered := true }, 0)]

def runEx6_shattered_dt1 :=
  runSteps clex graph shieldAdapter {} runEx6_t2 [(fun w => { w with shattered := true }, 1)]

def runEx6_cancelled :=
  cancelRun clex graph shieldAdapter runEx6_t2

/-- A reversible magical barrier (`arcane_shield`) chooses finite effective bandwidth
$B_{\text{eff}} = 10/\text{s}$ in `outChannelOpen`, so with $t_{\text{avail}} = \Delta\tau$ and
earlier current-tick discharge $D = 0$ on each single-step upkeep tick, the Core slices
$\min(Q, 10 \cdot \Delta\tau)$ from the `50`-mana pool while active, with a `REST` exit
connected to a recoil shock node (`shatter_nova`).

Observed outcomes:
- Natural expiry pays `50` total upkeep across `outChannelStream`, closes with
  `outChannelClose(DEPLETED)`, reverts the shield state to inactive, and deals `0` recoil damage.
- Shattering at $t = 2$ (under both $\Delta\tau = 0$ and $\Delta\tau = 1$) by reporting zero
  consumption and requesting closure pays `20` upkeep, closes with `outChannelClose(BY_WORLD)`,
  reverts the shield state, and unseals the remaining `30` as a `PULSE` into `shatter_nova`
  (`outChannelPulse` delivering `30` recoil damage).
- Explicit cancellation closes with `outChannelClose(CANCELLED)`, reverts the shield state,
  delivers the `30` held mana residual through `cancelResidual` (`cancelled = 30` in the ledger,
  `held = 0`), and deals `0` recoil with no `outChannelStream`/`outChannelPulse` calls or
  downstream cascades. -/
@[ogmr_example runtimeScenarios 60 ex6 "Scenario 6: Reversible Shield, Shatter Recoil, and Cancellation"]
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
    runEx6_cancelled.world.cancelledRefund = 30 ∧
    (runEx6_cancelled.run.ledger mMana).cancelled = 30 ∧
    runEx6_cancelled.held mMana = 0 ∧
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
  concepts := fun _ => { name := "summon", allowedMeasures := [mRitual] }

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
  inChannelOpen := fun w _ => (w, {})
  inChannelStep := fun w info =>
    if info.measureId = mSpirit then (w, { supply := 10 * info.dTau, newOutLocus := some ["spirit"] })
    else if info.measureId = mLife && supplyLife then (w, { supply := ((1 : Rat) / 5) * info.dTau, newOutLocus := some ["lifespan"] })
    else (w, { supply := 0 })
  inChannelClose := fun w _ => w
  outChannelOpen := fun w _ => (w, {})
  outChannelPulse := fun w info =>
    match info.conceptId with
    | some _ =>
      ({ w with summonCount := w.summonCount + 1
              , summonEnergy := w.summonEnergy + info.budget
              , summonTags := info.inLocus }, { consumed := info.budget })
    | none => (w, {})
  outChannelStream := fun w _ => (w, {})
  outChannelClose := fun w _ => w
  mergeLoci := fun w xs => (w, dedupTags xs)

def runSingleSourceSpam :=
  let adp := ritualAdapter false
  let vr0 := createRun clex graph ({} : RitualWorld) [] 0 1
  runSteps clex graph adp {} vr0 (List.replicate 15 (id, 1))

def runDualCoincidence :=
  let adp := ritualAdapter true
  let vr0 := createRun clex graph ({} : RitualWorld) [] 0 1
  runSteps clex graph adp {} vr0 (List.replicate 5 (id, 1))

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
  inChannelOpen := fun w _ => (w, {})
  inChannelStep := fun w info =>
    if info.measureId = mSpirit then
      (w, { supply := 50, newOutLocus := some ["spirit"], shouldClose := true })
    else if info.measureId = mLife && w.fireLife then
      (w, { supply := 1, newOutLocus := some ["lifespan"], shouldClose := true })
    else (w, { supply := 0 })
  inChannelClose := fun w _ => w
  outChannelOpen := fun w _ => (w, {})
  outChannelPulse := fun w info =>
    match info.conceptId with
    | some _ =>
      ({ w with summonCount := w.summonCount + 1
              , summonEnergy := w.summonEnergy + info.budget
              , summonTags := info.inLocus }, { consumed := info.budget })
    | none => (w, {})
  outChannelStream := fun w _ => (w, {})
  outChannelClose := fun w _ => w
  mergeLoci := fun w xs => (w, dedupTags xs)

def runStaggerWithinWindow :=
  let vr0 := createRun clex graph ({} : StaggerRitualWorld) [] 0 1
  runSteps clex graph staggerRitualAdapter {} vr0
    [(id, (1 : Rat) / 2), (fun w => { w with fireLife := true }, (1 : Rat) / 5)]

def runStaggerOutsideWindow :=
  let vr0 := createRun clex graph ({} : StaggerRitualWorld) [] 0 1
  runSteps clex graph staggerRitualAdapter {} vr0
    [(id, 5), (fun w => { w with fireLife := true }, 1)]

/-- Two distinct measure sources (`spirit` with $\Theta = 50$ converting at rate $1$, and
`lifespan` with $\Theta = 1$ converting at rate $50$) feed a shared leaky coincidence gate
(`ritual`, $\Theta = 90, \gamma = 0.5$) coupled to a `summon` action node. When the gate crosses
$\Theta$, it fires `PULSE(90)` into `summon`, which settles atomically via `outChannelPulse`.

Observed outcomes:
- Under `FIXED` stepping, supplying `spirit` on Tick 1 and `lifespan` on Tick 2 produces one
  `90`-unit `summon` via `outChannelPulse` (merged provenance `["spirit", "lifespan"]`) for the
  schedule `[0.5 s, 0.2 s]` and `0` summons for `[5 s, 1 s]`.
- Repeated single-source `50`-unit `spirit` pulses separated by `5` seconds remain bounded below
  threshold ($\le 59 < 90$ for arbitrarily many pulses), preventing a single source from
  activating `summon`. -/
@[ogmr_example runtimeScenarios 70 ex7 "Scenario 7: Coincidence Gate and Single-Source Rate Limiting"]
theorem ex7_coincidence_summon_verified :
    runStaggerWithinWindow.world.summonCount = 1 ∧
    runStaggerWithinWindow.world.summonEnergy = 90 ∧
    runStaggerWithinWindow.world.summonTags = ["spirit", "lifespan"] ∧
    runStaggerOutsideWindow.world.summonCount = 0 := by
  decide +kernel

end Ex7

/-! ==========================================================================
    CONTRACTIVE CYCLE WITH FINITE OUT BANDWIDTH (Aggregate Per-Tick Compliance)
    ========================================================================== -/

namespace ExBwCycle

def mMana : Fin 1 := ⟨0, by omega⟩
def cA    : Fin 2 := ⟨0, by omega⟩
def cB    : Fin 2 := ⟨1, by omega⟩

def lex : Lexicon 1 2 where
  measureNames := fun _ => "mana"
  converts := []
  concepts := fun i => match i.val with
    | 0 => { name := "node_a", allowedMeasures := [mMana] }
    | _ => { name := "node_b", allowedMeasures := [mMana] }

def clex : CompiledLexicon 1 2 := compileLexiconChecked lex

/-- `IN -> 0.5 A, 0.5 B`, `A <-> B` via `0.5 REST`, all internal edges `B = +∞`.
    Listing `(0 -> 2)` before `(0 -> 1)` places the `N_A` token at the head of `pendingTokens`,
    opening Channel A first (`channelId = 2`) and Channel B second (`channelId = 3`) so Stage 2
    drains Channel A (`1.0`) before Channel B refills Channel A (`0.5`) within the same tick. -/
def graph : FlowGraph 1 2 3 where
  nodes := fun i => match i.val with
    | 0 => { measure := mMana, conceptId := none }     -- N_In (Auto IN)
    | 1 => { measure := mMana, conceptId := some cA }  -- N_A (Auto OUT)
    | _ => { measure := mMana, conceptId := some cB }  -- N_B (Auto OUT)
  edges := [
    { fromNode := ⟨0, by omega⟩, toNode := ⟨2, by omega⟩, weight := (1:Rat)/2, bandwidth := .infinite },
    { fromNode := ⟨0, by omega⟩, toNode := ⟨1, by omega⟩, weight := (1:Rat)/2, bandwidth := .infinite },
    { fromNode := ⟨1, by omega⟩, toNode := ⟨2, by omega⟩, exit := some .rest, weight := (1:Rat)/2, bandwidth := .infinite },
    { fromNode := ⟨2, by omega⟩, toNode := ⟨1, by omega⟩, exit := some .rest, weight := (1:Rat)/2, bandwidth := .infinite }
  ]

theorem graph_valid : validateGraph clex graph = true := by decide +kernel

structure CycleWorld where
  aConsumed      : Rat := 0
  bConsumed      : Rat := 0
  unhandledTotal : Rat := 0
  aSteps         : Nat := 0
  bSteps         : Nat := 0
  aCloseReasons  : List CloseReason := []
  bCloseReasons  : List CloseReason := []
  deriving DecidableEq

def cycleAdapter : Adapter 1 2 CycleWorld String where
  inChannelOpen := fun w _ => (w, {})
  inChannelStep := fun w _ => (w, { supply := 2, shouldClose := true })
  inChannelClose := fun w _ => w
  outChannelOpen := fun w _ => (w, { bandwidth := .finite 1 })
  outChannelPulse := fun w info =>
    match info.conceptId with
    | some c =>
      if c = cA then
        ({ w with aConsumed := w.aConsumed + info.budget, aSteps := w.aSteps + 1 }, { consumed := info.budget })
      else
        ({ w with bSteps := w.bSteps + 1 }, { consumed := 0 })
    | none =>
      ({ w with unhandledTotal := w.unhandledTotal + info.budget }, {})
  outChannelStream := fun w info =>
    match info.conceptId with
    | some c =>
      if c = cA then
        ({ w with aConsumed := w.aConsumed + info.budget, aSteps := w.aSteps + 1 }, { consumed := info.budget })
      else
        ({ w with bSteps := w.bSteps + 1 }, { consumed := 0 })
    | none =>
      ({ w with unhandledTotal := w.unhandledTotal + info.budget }, {})
  outChannelClose := fun w info =>
    if info.conceptId = cA then { w with aCloseReasons := w.aCloseReasons ++ [info.reason] }
    else { w with bCloseReasons := w.bCloseReasons ++ [info.reason] }
  mergeLoci := fun w xs => (w, match xs with | (l, _) :: _ => l | [] => "cycle")

def runTick1 :=
  let vr0 := createRun clex graph ({} : CycleWorld) "cycle" 0 1
  stepRun clex graph cycleAdapter {} vr0 1

def runTick2 :=
  stepRun clex graph cycleAdapter {} runTick1 1

/-- Reproduces the 2-node contractive finite-bandwidth cycle:
    - Tick 1 (`step(1)`): Channel A (`channelId = 2`) drains `1.0` on visit 1 (`aSteps = 1`),
      Channel B (`channelId = 3`) consumes `0` and sends `0.5` back to Channel A plus `0.5` to
      `OUT(NONE)`. Because Channel A already discharged `1.0 = B_eff * dTau`, Stage 2 does not
      revisit it in Tick 1: Channel A retains `q = 0.5` buffered (`status = .active`,
      `dischargedThisTick = 1 <= 1`, `aConsumed = 1`, NOT `1.5`).
    - Tick 2 (`step(1)`): Channel A consumes the buffered `0.5`, both channels close `DEPLETED`,
      Execution finishes with ledger `2 = 1.5 + 0.5`. -/
theorem ex_contractive_finite_bw_cycle_verified :
    runTick1.run.status = .active ∧
    runTick1.world.aConsumed = 1 ∧
    runTick1.world.bConsumed = 0 ∧
    runTick1.world.aSteps = 1 ∧
    runTick1.world.bSteps = 1 ∧
    runTick1.world.unhandledTotal = (1 : Rat) / 2 ∧
    runTick1.held mMana = (1 : Rat) / 2 ∧
    (runTick1.run.outChannels.find? (fun c => c.conceptId = cA)).map (fun c => (c.channelId, c.q, c.dischargedThisTick, c.closed)) =
      some (2, (1 : Rat) / 2, 1, false) ∧
    (runTick1.run.outChannels.find? (fun c => c.conceptId = cB)).map (fun c => (c.channelId, c.q, c.dischargedThisTick, c.closed)) =
      some (3, 0, 1, false) ∧
    runTick2.run.status = .finished ∧
    runTick2.world.aConsumed = (3 : Rat) / 2 ∧
    runTick2.world.bConsumed = 0 ∧
    runTick2.world.aSteps = 2 ∧
    runTick2.world.unhandledTotal = (1 : Rat) / 2 ∧
    runTick2.world.aCloseReasons = [.depleted] ∧
    runTick2.world.bCloseReasons = [.depleted] ∧
    (runTick2.run.ledger mMana).inflow = 2 ∧
    (runTick2.run.ledger mMana).absorbed = (3 : Rat) / 2 ∧
    (runTick2.run.ledger mMana).unhandled = (1 : Rat) / 2 ∧
    runTick2.held mMana = 0 ∧
    (runTick2.run.ledger mMana).absorbed + (runTick2.run.ledger mMana).unhandled = (runTick2.run.ledger mMana).inflow := by
  decide +kernel

end ExBwCycle

end OGMR.Examples