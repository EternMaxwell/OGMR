/**
 * Flagship OGMR v1.0.0 showcase cases running on the native `ogmr.dll` engine
 * through ONE shared stateless 9-callback `Adapter<SimWorld>`.
 *
 * Showcases (8):
 * 1. `fireball`               - IN -> LIF -> projectile (`FlowKind.PULSE`, `B_eff = 10`), flight upkeep + wall `outChannelPulse` blast
 * 2. `flamethrower`           - IN -> projectile (`FlowKind.CONTINUOUS`, `B_eff = +Inf`), exact same `projectile` concept streaming a flame jet
 * 3. `orbiting-ice-fireball`  - fire projectile FLOW -> 2-hop fire->mana->ice APSP -> ice orbit (`x_in _|_ x_out`)
 * 4. `chain-lightning`        - piercing lightning projectile self-looping on REST, hitting 3 targets via MATCH
 * 5. `frostfire-wet-sensor`   - multi-measure conversion diamond mana -> wet_sensor -> ice / fire -> ice
 * 6. `healing-aura-bolt`      - mana projectile FLOW driving continuous emit(mana) healing aura
 * 7. `proximity-mine`         - LIF threshold + `B_eff = 0` sealed hold waiting until enemy enters range
 * 8. `reversible-arcane-shield` - natural expiry, mid-flight shatter recoil, and cancel(world) zero-recoil rollback
 */
import assert from "node:assert/strict";

import {
  Adapter,
  CloseReason,
  encodeJsonLocus,
  Execution,
  ExecutionState,
  ExitKind,
  FlowKind,
  PatternBuilder,
} from "../../bindings/node/src/index.ts";
import {
  emitParams,
  mineParams,
  orbitParams,
  projectileParams,
  shieldParams,
  type ShowcaseLexicon,
} from "./lexicon.ts";
import {
  runToCompletion,
  SimWorld,
  type PointLocus,
} from "./world.ts";

export interface ExampleReport {
  readonly suite: "gallery" | "composed" | "noita";
  readonly id: string;
  readonly summary: string;
  readonly ticks: number;
  readonly inflow: number;
  readonly absorbed: number;
  readonly unhandled: number;
  readonly damage: number;
  readonly healed: number;
}

function approxEqual(actual: number, expected: number, eps = 1e-6): void {
  assert.ok(
    Math.abs(actual - expected) <= eps,
    `expected ${actual} to be within ${eps} of ${expected}`,
  );
}

function originLocus(x = 0, y = 0, dirX = 1, dirY = 0, label = "caster"): Uint8Array {
  const loc: PointLocus = { kind: "point", x, y, dirX, dirY, label };
  return encodeJsonLocus(loc);
}

function assertLyapunovConserved(world: SimWorld, label: string): void {
  assert.equal(
    world.diagnostics.length,
    0,
    `${label}: unexpected clamping diagnostics: ${JSON.stringify(world.diagnostics)}`,
  );
  assert.ok(
    world.totalAbsorbed() + world.totalUnhandled() <= world.totalInflow() + 1e-6,
    `${label}: Lyapunov energy bound violated`,
  );
}

function assertExactSingleMeasureConserved(
  world: SimWorld,
  measureName: string,
  label: string,
): void {
  assertLyapunovConserved(world, label);
  // Execution is FINISHED -> held == 0, so inflow == absorbed + unhandled exactly
  approxEqual(
    world.getAbsorbed(measureName) + world.getUnhandled(measureName),
    world.getInflow(measureName),
    1e-6,
  );
}

/* ========================================================================= */
/* 1 & 2. Same-Concept Fireball (PULSE) vs Flamethrower (CONTINUOUS) Duality */
/* ========================================================================= */

function runFireballVsFlamethrower(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): [ExampleReport, ExampleReport] {
  const { measures, concepts } = lex;

  // Identical concept (`concepts.projectile`) and identical parameter vector used by BOTH graphs!
  const sharedProjParams = projectileParams({
    speed: 12,
    upkeepRate: 10, // B_eff = 10 when FlowKind.PULSE; ignored (B_eff = +Inf) when FlowKind.CONTINUOUS
    maxRange: 30,
    pierceCount: 0,
  });

  // --- Graph A: Fireball (IN -> LIF(100) -> projectile --REST--> emit) ---
  using pbFireball = new PatternBuilder(lex.lexicon);
  const fIn = pbFireball.addNode({ measureId: measures.fire });
  const fLif = pbFireball.addNode({ measureId: measures.fire, threshold: 100, leak: 0 });
  const fProj = pbFireball.addNode({
    measureId: measures.fire,
    conceptId: concepts.projectile,
    params: sharedProjParams,
  });
  const fBlast = pbFireball.addNode({
    measureId: measures.fire,
    conceptId: concepts.emit,
    params: emitParams(3.5),
  });
  pbFireball.addChannel({ fromNodeId: fIn, toNodeId: fLif, weight: 1, bandwidth: 0 });
  pbFireball.addChannel({ fromNodeId: fLif, toNodeId: fProj, weight: 1, bandwidth: 0 });
  pbFireball.addChannel({
    fromNodeId: fProj,
    toNodeId: fBlast,
    exitKind: ExitKind.REST,
    weight: 1,
    bandwidth: 0,
  });
  using graphFireball = pbFireball.buildGraph();

  // --- Graph B: Flamethrower (IN -> projectile, ZERO LIF threshold!) ---
  using pbFlame = new PatternBuilder(lex.lexicon);
  const flIn = pbFlame.addNode({ measureId: measures.fire });
  const flProj = pbFlame.addNode({
    measureId: measures.fire,
    conceptId: concepts.projectile,
    params: sharedProjParams,
  });
  pbFlame.addChannel({ fromNodeId: flIn, toNodeId: flProj, weight: 1, bandwidth: 0 });
  using graphFlamethrower = pbFlame.buildGraph();

  // Execute Fireball: outChannelOpen observes FlowKind.PULSE -> B_eff = 10 -> 5 ticks flight -> wall detonation
  const worldFireball = new SimWorld({
    name: "fireball",
    supplyRules: [{ measureId: measures.fire, pulses: [100], closeAfterLast: true }],
    wallX: 15,
    targets: [
      { id: "wall-guard", x: 16, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 200, maxHp: 200, wet: false, ally: false },
    ],
  });
  using execFireball = new Execution(graphFireball, adapter, { initialLocus: originLocus() });
  const ticksFireball = runToCompletion(execFireball, worldFireball, 0.25);

  assert.equal(execFireball.getState(), ExecutionState.FINISHED);
  assert.deepEqual(worldFireball.projectileFlowKinds, [FlowKind.PULSE]);
  assert.equal(worldFireball.entitiesSpawned, 1);
  assert.equal(worldFireball.flameJetsOpened, 0);
  assert.equal(worldFireball.pulseSteps, 1, "wall detonation settles instantaneously via outChannelPulse");
  // 5 flight ticks * (B_eff=10 * dt=0.25) = 12.5 upkeep; 87.5 unsealed into wall blast
  approxEqual(worldFireball.getDamage("fire"), 87.5);
  approxEqual(worldFireball.getAbsorbed("fire"), 100);
  approxEqual(worldFireball.getUnhandled("fire"), 0);
  assert.equal(worldFireball.fiberIsolationVerified, true);
  assertExactSingleMeasureConserved(worldFireball, "fire", "fireball");
  approxEqual(worldFireball.findTarget("wall-guard")!.damageTaken, 87.5);

  // Execute Flamethrower: outChannelOpen observes FlowKind.CONTINUOUS -> B_eff = +Infinity -> streams 4 ticks of flame jet
  const worldFlame = new SimWorld({
    name: "flamethrower",
    supplyRules: [{ measureId: measures.fire, pulses: [25, 25, 25, 25], closeAfterLast: true }],
    targets: [
      { id: "corridor-guard", x: 12, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 200, maxHp: 200, wet: false, ally: false },
    ],
  });
  using execFlame = new Execution(graphFlamethrower, adapter, { initialLocus: originLocus() });
  const ticksFlame = runToCompletion(execFlame, worldFlame, 0.25);

  assert.equal(execFlame.getState(), ExecutionState.FINISHED);
  assert.deepEqual(worldFlame.projectileFlowKinds, [FlowKind.CONTINUOUS]);
  assert.equal(worldFlame.flameJetsOpened, 1, "continuous stream reuses 1 projectile channel across ticks");
  assert.equal(worldFlame.flameJetTicks, 4);
  assert.equal(worldFlame.entitiesSpawned, 0);
  assert.equal(worldFlame.pulseSteps, 0);
  approxEqual(worldFlame.flameJetDamage, 100);
  approxEqual(worldFlame.getDamage("fire"), 100);
  approxEqual(worldFlame.getAbsorbed("fire"), 100);
  approxEqual(worldFlame.getUnhandled("fire"), 0);
  assert.equal(worldFlame.fiberIsolationVerified, true);
  assertExactSingleMeasureConserved(worldFlame, "fire", "flamethrower");
  approxEqual(worldFlame.findTarget("corridor-guard")!.damageTaken, 100);

  return [
    {
      suite: "gallery",
      id: "fireball (PULSE -> B_eff=10)",
      summary: `IN->LIF->projectile: FlowKind.PULSE, upkeep=12.5, outChannelPulse blast=87.5`,
      ticks: ticksFireball,
      inflow: worldFireball.totalInflow(),
      absorbed: worldFireball.totalAbsorbed(),
      unhandled: worldFireball.totalUnhandled(),
      damage: worldFireball.totalDamage(),
      healed: worldFireball.healed,
    },
    {
      suite: "gallery",
      id: "flamethrower (CONTINUOUS -> B_eff=+Inf)",
      summary: `IN->projectile: FlowKind.CONTINUOUS, 1 reused ch, outChannelStream jet=100.0`,
      ticks: ticksFlame,
      inflow: worldFlame.totalInflow(),
      absorbed: worldFlame.totalAbsorbed(),
      unhandled: worldFlame.totalUnhandled(),
      damage: worldFlame.totalDamage(),
      healed: worldFlame.healed,
    },
  ];
}

/* ========================================================================= */
/* 3. Orbiting Ice Fireball (2-hop fire->mana->ice APSP + EntityRefLocus)    */
/* ========================================================================= */

function runOrbitingIceFireball(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;
  using pb = new PatternBuilder(lex.lexicon);
  const nIn = pb.addNode({ measureId: measures.fire, threshold: 100, leak: 0 });
  const nProj = pb.addNode({
    measureId: measures.fire,
    conceptId: concepts.projectile,
    params: projectileParams({
      speed: 10,
      upkeepRate: 16,
      maxRange: 25,
      pierceCount: 0,
    }),
  });
  const nOrbit = pb.addNode({
    measureId: measures.ice,
    conceptId: concepts.orbit,
    params: orbitParams(2.0, 4.0, 5.0),
  });
  const nDetonate = pb.addNode({
    measureId: measures.fire,
    conceptId: concepts.emit,
    params: emitParams(3.5),
  });

  pb.addChannel({ fromNodeId: nIn, toNodeId: nProj, weight: 1, bandwidth: Infinity });
  pb.addChannel({
    fromNodeId: nProj,
    toNodeId: nOrbit,
    exitKind: ExitKind.FLOW,
    weight: 0.5,
    bandwidth: Infinity,
  });
  pb.addChannel({
    fromNodeId: nProj,
    toNodeId: nDetonate,
    exitKind: ExitKind.REST,
    weight: 1,
    bandwidth: Infinity,
  });
  using graph = pb.buildGraph();

  const world = new SimWorld({
    name: "orbiting-ice-fireball",
    supplyRules: [{ measureId: measures.fire, pulses: [100], closeAfterLast: true }],
    wallX: 15,
    targets: [
      { id: "flank-dummy", x: 7.5, y: 1.5, vx: 0, vy: 0, radius: 1.0, hp: 100, maxHp: 100, wet: false, ally: false },
      { id: "wall-boss", x: 16.0, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 200, maxHp: 200, wet: false, ally: false },
    ],
  });

  using exec = new Execution(graph, adapter, { initialLocus: originLocus() });
  const ticks = runToCompletion(exec, world, 0.25);

  assert.equal(exec.getState(), ExecutionState.FINISHED);
  assert.ok(world.orbitTicks >= 6, `expected >= 6 orbit ticks, got ${world.orbitTicks}`);
  assert.equal(world.orbitHostMatched, true);
  assert.equal(world.fiberIsolationVerified, true);
  assert.equal(world.outNoneSawNullCtx, true);
  // 6 ticks * 4 fire sliced (24 total): 12 fire propulsion, 12 fire FLOW -> 2-hop fire->mana->ice:
  // ice absorbed = 12 * 0.4 = 4.8; fire loss = 12 * 0.3 = 3.6; mana loss = (12 * 0.5) * 0.1 = 0.6; wall blast = 76
  approxEqual(world.getAbsorbed("ice"), 4.8);
  approxEqual(world.getUnhandled("fire"), 3.6);
  approxEqual(world.getUnhandled("mana"), 0.6);
  approxEqual(world.getDamage("fire"), 76);
  approxEqual(world.getAbsorbed("fire"), 88);
  assertLyapunovConserved(world, "orbiting-ice-fireball");

  return {
    suite: "gallery",
    id: "orbiting-ice-fireball",
    summary: `orbitTicks=${world.orbitTicks}, ice=${world.getAbsorbed("ice").toFixed(1)}, fireDmg=${world.getDamage("fire").toFixed(1)} (2-hop APSP)`,
    ticks,
    inflow: world.totalInflow(),
    absorbed: world.totalAbsorbed(),
    unhandled: world.totalUnhandled(),
    damage: world.totalDamage(),
    healed: world.healed,
  };
}

/* ========================================================================= */
/* 4. Chain Lightning (Piercing REST Self-Loop Hitting 3 Targets via MATCH)  */
/* ========================================================================= */

function runChainLightning(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;
  using pb = new PatternBuilder(lex.lexicon);
  const nIn = pb.addNode({ measureId: measures.lightning, threshold: 100, leak: 0 });
  const nBolt = pb.addNode({
    measureId: measures.lightning,
    conceptId: concepts.projectile,
    params: projectileParams({
      speed: 20,
      upkeepRate: 4,
      maxRange: 40,
      pierceCount: 3,
    }),
  });
  const nStrike = pb.addNode({
    measureId: measures.lightning,
    conceptId: concepts.emit,
    params: emitParams(1.5),
  });

  pb.addChannel({ fromNodeId: nIn, toNodeId: nBolt, weight: 1, bandwidth: Infinity });
  pb.addChannel({
    fromNodeId: nBolt,
    toNodeId: nStrike,
    exitKind: ExitKind.MATCH,
    weight: 1,
    bandwidth: Infinity,
  });
  // Piercing self-loop on REST carrying the live EntityRefLocus forward as PULSE
  pb.addChannel({
    fromNodeId: nBolt,
    toNodeId: nBolt,
    exitKind: ExitKind.REST,
    weight: 1,
    bandwidth: Infinity,
  });
  using graph = pb.buildGraph();

  const world = new SimWorld({
    name: "chain-lightning",
    supplyRules: [{ measureId: measures.lightning, pulses: [100], closeAfterLast: true }],
    targets: [
      { id: "raider-1", x: 5, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 100, maxHp: 100, wet: false, ally: false },
      { id: "raider-2", x: 10, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 100, maxHp: 100, wet: false, ally: false },
      { id: "raider-3", x: 15, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 100, maxHp: 100, wet: false, ally: false },
    ],
  });

  using exec = new Execution(graph, adapter, { initialLocus: originLocus() });
  const ticks = runToCompletion(exec, world, 0.25);

  assert.equal(exec.getState(), ExecutionState.FINISHED);
  assert.equal(world.hits, 3);
  assert.equal(world.entitiesSpawned, 1, "pierce continuation must reuse the same projectile entity");
  assert.ok(world.pulseSteps >= 3, "each lightning strike settles via outChannelPulse");
  for (const id of ["raider-1", "raider-2", "raider-3"]) {
    const t = world.findTarget(id)!;
    assert.ok(t.damageTaken > 15, `expected ${id} to take substantial lightning damage`);
  }
  approxEqual(world.getAbsorbed("lightning"), 100);
  approxEqual(world.getUnhandled("lightning"), 0);
  assertExactSingleMeasureConserved(world, "lightning", "chain-lightning");

  return {
    suite: "gallery",
    id: "chain-lightning",
    summary: `3/3 targets pierced via 1 entity REST self-loop, dmg=${world.getDamage("lightning").toFixed(1)}`,
    ticks,
    inflow: world.totalInflow(),
    absorbed: world.totalAbsorbed(),
    unhandled: world.totalUnhandled(),
    damage: world.totalDamage(),
    healed: world.healed,
  };
}

/* ========================================================================= */
/* 5. Frostfire Wet Sensor (Multi-Measure Conversion Diamond)                */
/* ========================================================================= */

function runFrostfireWetSensor(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;
  using pb = new PatternBuilder(lex.lexicon);
  const nIn = pb.addNode({ measureId: measures.mana });
  // wet_sensor has unique allowedMeasure [mana] -> auto-inherits mana!
  const nSensor = pb.addNode({ conceptId: concepts.wetSensor });
  const nIceShock = pb.addNode({
    measureId: measures.ice,
    conceptId: concepts.emit,
    params: emitParams(2.0),
  });
  const nFireSplit = pb.addNode({ measureId: measures.fire });
  const nFireBurn = pb.addNode({
    measureId: measures.fire,
    conceptId: concepts.emit,
    params: emitParams(2.0),
  });
  const nFrostNova = pb.addNode({
    measureId: measures.ice,
    conceptId: concepts.emit,
    params: emitParams(3.0),
  });

  pb.addChannel({ fromNodeId: nIn, toNodeId: nSensor, weight: 1, bandwidth: Infinity });
  pb.addChannel({
    fromNodeId: nSensor,
    toNodeId: nIceShock,
    exitKind: ExitKind.MATCH,
    weight: 1,
    bandwidth: Infinity,
  });
  pb.addChannel({
    fromNodeId: nSensor,
    toNodeId: nFireSplit,
    exitKind: ExitKind.REST,
    weight: 1,
    bandwidth: Infinity,
  });
  pb.addChannel({ fromNodeId: nFireSplit, toNodeId: nFireBurn, weight: 0.6, bandwidth: Infinity });
  pb.addChannel({ fromNodeId: nFireSplit, toNodeId: nFrostNova, weight: 0.4, bandwidth: Infinity });
  using graph = pb.buildGraph();

  const world = new SimWorld({
    name: "frostfire-wet-sensor",
    supplyRules: [{ measureId: measures.mana, pulses: [100], closeAfterLast: true }],
    targets: [
      { id: "wet-slime", x: 1, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 200, maxHp: 200, wet: true, ally: false },
    ],
  });

  using exec = new Execution(graph, adapter, { initialLocus: originLocus(1, 0) });
  const ticks = runToCompletion(exec, world, 0.25);

  assert.equal(exec.getState(), ExecutionState.FINISHED);
  assert.equal(world.wetSensorHits, 1);
  // Exact analytical diamond verification:
  // 70 mana -> ice: 56 ice dmg, 7 mana loss
  // 30 mana -> fire: 24 fire, 3 mana loss -> 0.6*24=14.4 fire dmg; 0.4*24=9.6 fire -> mana (4.8 mana, 2.88 fire loss) -> ice (3.84 ice dmg, 0.48 mana loss)
  approxEqual(world.getDamage("ice"), 59.84);
  approxEqual(world.getDamage("fire"), 14.4);
  approxEqual(world.getUnhandled("mana"), 10.48);
  approxEqual(world.getUnhandled("fire"), 2.88);
  approxEqual(world.getUnhandled("ice"), 0);
  assertLyapunovConserved(world, "frostfire-wet-sensor");

  return {
    suite: "gallery",
    id: "frostfire-wet-sensor",
    summary: `wet diamond: ice=${world.getDamage("ice").toFixed(2)}, fire=${world.getDamage("fire").toFixed(2)}`,
    ticks,
    inflow: world.totalInflow(),
    absorbed: world.totalAbsorbed(),
    unhandled: world.totalUnhandled(),
    damage: world.totalDamage(),
    healed: world.healed,
  };
}

/* ========================================================================= */
/* 6. Healing Aura Bolt (FLOW Driving Continuous emit(mana) Healing Aura)    */
/* ========================================================================= */

function runHealingAuraBolt(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;
  using pb = new PatternBuilder(lex.lexicon);
  const nIn = pb.addNode({ measureId: measures.mana, threshold: 80, leak: 0 });
  const nBolt = pb.addNode({
    measureId: measures.mana,
    conceptId: concepts.projectile,
    params: projectileParams({
      speed: 10,
      upkeepRate: 16,
      maxRange: 25,
      pierceCount: 0,
    }),
  });
  const nAura = pb.addNode({
    measureId: measures.mana,
    conceptId: concepts.emit,
    params: emitParams(4.0),
  });
  const nEndBurst = pb.addNode({
    measureId: measures.mana,
    conceptId: concepts.emit,
    params: emitParams(4.0),
  });

  pb.addChannel({ fromNodeId: nIn, toNodeId: nBolt, weight: 1, bandwidth: Infinity });
  pb.addChannel({
    fromNodeId: nBolt,
    toNodeId: nAura,
    exitKind: ExitKind.FLOW,
    weight: 0.5,
    bandwidth: Infinity,
  });
  pb.addChannel({
    fromNodeId: nBolt,
    toNodeId: nEndBurst,
    exitKind: ExitKind.REST,
    weight: 1,
    bandwidth: Infinity,
  });
  using graph = pb.buildGraph();

  const world = new SimWorld({
    name: "healing-aura-bolt",
    supplyRules: [{ measureId: measures.mana, pulses: [80], closeAfterLast: true }],
    wallX: 15,
    targets: [
      { id: "wounded-ally", x: 8, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 50, maxHp: 100, wet: false, ally: true },
    ],
  });

  using exec = new Execution(graph, adapter, { initialLocus: originLocus() });
  const ticks = runToCompletion(exec, world, 0.25);

  assert.equal(exec.getState(), ExecutionState.FINISHED);
  // 6 ticks * 4 mana sliced = 24 total (12 FLOW heal + 12 propulsion), 56 REST heal burst => 68 healed
  approxEqual(world.healed, 68);
  approxEqual(world.getAbsorbed("mana"), 80);
  approxEqual(world.getUnhandled("mana"), 0);
  const ally = world.findTarget("wounded-ally")!;
  assert.ok(ally.healingReceived > 0, "wounded ally should receive healing from passing aura");
  assertExactSingleMeasureConserved(world, "mana", "healing-aura-bolt");

  return {
    suite: "gallery",
    id: "healing-aura-bolt",
    summary: `continuous FLOW aura + end burst healed=${world.healed.toFixed(1)}, allyHp=${ally.hp.toFixed(1)}`,
    ticks,
    inflow: world.totalInflow(),
    absorbed: world.totalAbsorbed(),
    unhandled: world.totalUnhandled(),
    damage: world.totalDamage(),
    healed: world.healed,
  };
}

/* ========================================================================= */
/* 7. Proximity Mine (LIF Threshold + B_eff=0 Sealed Hold + Proximity Unseal)*/
/* ========================================================================= */

function runProximityMine(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;
  using pb = new PatternBuilder(lex.lexicon);
  const nIn = pb.addNode({ measureId: measures.kinetic });
  // Combined LIF threshold (50) + mine concept (lowered to .lif -> .worldOut by Core!)
  const nMine = pb.addNode({
    measureId: measures.kinetic,
    conceptId: concepts.mine,
    threshold: 50,
    leak: 0,
    params: mineParams(3.0),
  });
  const nBlast = pb.addNode({
    measureId: measures.kinetic,
    conceptId: concepts.emit,
    params: emitParams(4.5),
  });

  pb.addChannel({ fromNodeId: nIn, toNodeId: nMine, weight: 1, bandwidth: Infinity });
  pb.addChannel({
    fromNodeId: nMine,
    toNodeId: nBlast,
    exitKind: ExitKind.REST,
    weight: 1,
    bandwidth: Infinity,
  });
  using graph = pb.buildGraph();

  const world = new SimWorld({
    name: "proximity-mine",
    // Tick 0 supplies 20 (< threshold 50); Tick 1 supplies 30 (total 50 >= 50 -> arms mine!)
    supplyRules: [{ measureId: measures.kinetic, pulses: [20, 30], closeAfterLast: true }],
    targets: [
      { id: "patrol-1", x: 20, y: 0, vx: -2, vy: 0, radius: 0.5, hp: 100, maxHp: 100, wet: false, ally: false },
    ],
  });

  let verifiedHeldSealed = false;
  using exec = new Execution(graph, adapter, { initialLocus: originLocus(10, 0) });
  const ticks = runToCompletion(exec, world, 1.0, 20, (stepIdx, w) => {
    if (stepIdx === 1) {
      assert.equal(w.minesArmed, 0, "mine must not arm before LIF crosses threshold 50");
    }
    if (stepIdx === 2) {
      assert.equal(w.minesArmed, 1, "mine must be armed after crossing threshold");
      assert.equal(w.getDamage("kinetic"), 0, "sealed mine (B_eff=0) must emit zero premature damage");
      verifiedHeldSealed = true;
    }
  });

  assert.equal(verifiedHeldSealed, true);
  assert.equal(exec.getState(), ExecutionState.FINISHED);
  assert.equal(world.minesTriggered, 1);
  assert.equal(world.pulseSteps, 1, "triggered mine blast settles via outChannelPulse");
  approxEqual(world.getDamage("kinetic"), 50);
  approxEqual(world.getAbsorbed("kinetic"), 50);
  approxEqual(world.getUnhandled("kinetic"), 0);
  assertExactSingleMeasureConserved(world, "kinetic", "proximity-mine");

  return {
    suite: "gallery",
    id: "proximity-mine",
    summary: `LIF armed at tick 2, held sealed (B_eff=0), triggered -> 50 kinetic blast`,
    ticks,
    inflow: world.totalInflow(),
    absorbed: world.totalAbsorbed(),
    unhandled: world.totalUnhandled(),
    damage: world.totalDamage(),
    healed: world.healed,
  };
}

/* ========================================================================= */
/* 8. Reversible Arcane Shield (Natural Expiry / Shatter Recoil / Cancel)    */
/* ========================================================================= */

function runReversibleArcaneShield(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;
  using pb = new PatternBuilder(lex.lexicon);
  const nIn = pb.addNode({ measureId: measures.mana });
  // shield auto-inherits mana from its unique allowedMeasures: [mana]
  const nShield = pb.addNode({
    conceptId: concepts.shield,
    params: shieldParams(10),
  });
  const nRecoil = pb.addNode({
    measureId: measures.kinetic,
    conceptId: concepts.emit,
    params: emitParams(3.0),
  });

  pb.addChannel({ fromNodeId: nIn, toNodeId: nShield, weight: 1, bandwidth: Infinity });
  pb.addChannel({
    fromNodeId: nShield,
    toNodeId: nRecoil,
    exitKind: ExitKind.REST,
    weight: 1,
    bandwidth: Infinity,
  });
  using graph = pb.buildGraph();

  // Branch A: Natural expiry (50 mana at B_eff=10/s -> 5 ticks, DEPLETED, 0 recoil)
  const worldNatural = new SimWorld({
    name: "shield-natural",
    supplyRules: [{ measureId: measures.mana, pulses: [50], closeAfterLast: true }],
  });
  using execNatural = new Execution(graph, adapter, { initialLocus: originLocus() });
  const ticksNatural = runToCompletion(execNatural, worldNatural, 1.0);
  assert.equal(execNatural.getState(), ExecutionState.FINISHED);
  assert.equal(worldNatural.shieldActive, false);
  approxEqual(worldNatural.shieldUpkeepPaid, 50);
  approxEqual(worldNatural.getDamage("kinetic"), 0);
  assert.deepEqual(worldNatural.shieldCloseReasons, [CloseReason.DEPLETED]);
  assertExactSingleMeasureConserved(worldNatural, "mana", "shield-natural");

  // Branch B: Mid-flight shatter at t=2 (20 upkeep, 30 unsealed -> mana->kinetic 27.0 recoil via outChannelPulse)
  const worldShatter = new SimWorld({
    name: "shield-shatter",
    supplyRules: [{ measureId: measures.mana, pulses: [50], closeAfterLast: true }],
    targets: [
      { id: "attacker", x: 1, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 100, maxHp: 100, wet: false, ally: false },
    ],
  });
  using execShatter = new Execution(graph, adapter, { initialLocus: originLocus() });
  execShatter.step(1.0, worldShatter);
  execShatter.step(1.0, worldShatter);
  assert.equal(worldShatter.shieldActive, true);
  approxEqual(worldShatter.shieldUpkeepPaid, 20);
  worldShatter.shatterShield = true;
  execShatter.step(0.0, worldShatter); // zero-dt interrupt unseals 30 mana immediately!
  assert.equal(execShatter.getState(), ExecutionState.FINISHED);
  assert.equal(worldShatter.shieldActive, false);
  assert.equal(worldShatter.pulseSteps, 1, "unsealed shield recoil settles via outChannelPulse");
  approxEqual(worldShatter.shieldUpkeepPaid, 20);
  approxEqual(worldShatter.getDamage("kinetic"), 27.0); // 30 mana * 0.9 rate
  approxEqual(worldShatter.getUnhandled("mana"), 1.5); // 30 mana * 0.05 loss
  assert.deepEqual(worldShatter.shieldCloseReasons, [CloseReason.BY_WORLD]);
  assertLyapunovConserved(worldShatter, "shield-shatter");

  // Branch C: Explicit cancel(world) rollback (20 upkeep, 0 recoil, CANCELLED)
  const worldCancel = new SimWorld({
    name: "shield-cancel",
    supplyRules: [{ measureId: measures.mana, pulses: [50], closeAfterLast: true }],
  });
  using execCancel = new Execution(graph, adapter, { initialLocus: originLocus() });
  execCancel.step(1.0, worldCancel);
  execCancel.step(1.0, worldCancel);
  assert.equal(worldCancel.shieldActive, true);
  execCancel.cancel(worldCancel);
  assert.equal(execCancel.getState(), ExecutionState.CANCELLED);
  assert.equal(worldCancel.shieldActive, false);
  approxEqual(worldCancel.shieldUpkeepPaid, 20);
  approxEqual(worldCancel.getDamage("kinetic"), 0);
  assert.deepEqual(worldCancel.shieldCloseReasons, [CloseReason.CANCELLED]);

  return {
    suite: "gallery",
    id: "reversible-arcane-shield",
    summary: `natural=0 recoil, shatter=27.0 kinetic recoil, cancel=0 recoil (3/3 branches verified)`,
    ticks: ticksNatural,
    inflow: worldNatural.totalInflow() + worldShatter.totalInflow() + worldCancel.totalInflow(),
    absorbed:
      worldNatural.totalAbsorbed() + worldShatter.totalAbsorbed() + worldCancel.totalAbsorbed(),
    unhandled:
      worldNatural.totalUnhandled() + worldShatter.totalUnhandled() + worldCancel.totalUnhandled(),
    damage: worldShatter.totalDamage(),
    healed: 0,
  };
}

export function runGalleryExamples(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport[] {
  const [fireball, flamethrower] = runFireballVsFlamethrower(lex, adapter);
  return [
    fireball,
    flamethrower,
    runOrbitingIceFireball(lex, adapter),
    runChainLightning(lex, adapter),
    runFrostfireWetSensor(lex, adapter),
    runHealingAuraBolt(lex, adapter),
    runProximityMine(lex, adapter),
    runReversibleArcaneShield(lex, adapter),
  ];
}
