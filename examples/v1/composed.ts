/**
 * Migrated modular `Pattern` + `GraphBuilder` compositions from legacy `examples/composed.ts`
 * running on the native OGMR v1.0.0 engine (`ogmr.dll`).
 *
 * Compositions:
 * 1. `zigzag-chain`        - reuses ONE compiled hop Pattern across 6 instances wired via GraphBuilder
 * 2. `fractal-cascade`     - 1 -> 3 -> 9 branching tree reusing TWO compiled Patterns across 13 instances
 * 3. `coincidence-ritual`  - dual-source fire + ice -> mana leaky LIF gate (anti-spam vs window vs dual arrival)
 * 4. `json-composed-graph` - Pattern.dumpJson() round-trip + GraphBuilder.loadJson(..., NamedPattern[])
 */
import assert from "node:assert/strict";

import {
  Adapter,
  encodeJsonLocus,
  Execution,
  ExecutionState,
  ExitKind,
  GraphBuilder,
  PatternBuilder,
  type NamedPattern,
} from "../../bindings/node/src/index.ts";
import type { ExampleReport } from "./gallery.ts";
import {
  emitParams,
  projectileParams,
  type ShowcaseLexicon,
} from "./lexicon.ts";
import {
  runToCompletion,
  SimWorld,
  type PointLocus,
} from "./world.ts";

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

/* ========================================================================= */
/* 1. Zigzag Chain (1 Compiled Pattern Reused Across 6 Instances)            */
/* ========================================================================= */

function runZigzagChain(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;

  // Compile ONE hop Pattern once, instantiate 6 times in GraphBuilder
  using pbLaunch = new PatternBuilder(lex.lexicon);
  const launchNode = pbLaunch.addNode({ measureId: measures.fire, threshold: 120, leak: 0 });
  using launchPattern = pbLaunch.build();

  using pb = new PatternBuilder(lex.lexicon);
  const nIn = pb.addNode({ measureId: measures.fire });
  const nProj = pb.addNode({
    measureId: measures.fire,
    conceptId: concepts.projectile,
    params: projectileParams({
      speed: 12,
      upkeepRate: 4,
      maxRange: 6,
      pierceCount: 0,
    }),
  });
  const nSpark = pb.addNode({
    measureId: measures.fire,
    conceptId: concepts.emit,
    params: emitParams(1.5),
  });
  pb.addChannel({ fromNodeId: nIn, toNodeId: nProj, weight: 1, bandwidth: Infinity });
  pb.addChannel({
    fromNodeId: nProj,
    toNodeId: nSpark,
    exitKind: ExitKind.FLOW,
    weight: 0.25,
    bandwidth: Infinity,
  });
  using hopPattern = pb.build();

  using gb = new GraphBuilder(lex.lexicon);
  const launcher = gb.addInstance(launchPattern);
  const instances = Array.from({ length: 6 }, () => gb.addInstance(hopPattern));
  gb.addChannel({
    fromInstanceId: launcher,
    fromNodeId: launchNode,
    toInstanceId: instances[0]!,
    toNodeId: nIn,
    weight: 1,
    bandwidth: Infinity,
  });
  for (let i = 0; i < 5; i++) {
    gb.addChannel({
      fromInstanceId: instances[i]!,
      fromNodeId: nProj,
      exitKind: ExitKind.REST,
      toInstanceId: instances[i + 1]!,
      toNodeId: nIn,
      weight: 1,
      bandwidth: Infinity,
    });
  }
  // Final hop unseals remaining fire into its own spark emitter
  gb.addChannel({
    fromInstanceId: instances[5]!,
    fromNodeId: nProj,
    exitKind: ExitKind.REST,
    toInstanceId: instances[5]!,
    toNodeId: nSpark,
    weight: 1,
    bandwidth: Infinity,
  });
  using graph = gb.build();
  assert.equal(graph.getEntryCount(), 1);

  const world = new SimWorld({
    name: "zigzag-chain",
    supplyRules: [{ measureId: measures.fire, pulses: [120], closeAfterLast: true }],
    zigzagAngleRad: 0.55,
  });

  using exec = new Execution(graph, adapter, { initialLocus: originLocus() });
  const ticks = runToCompletion(exec, world, 0.25);

  assert.equal(exec.getState(), ExecutionState.FINISHED);
  assert.equal(world.entitiesSpawned, 6, "expected exactly 6 zigzag hop projectiles");
  assert.equal(world.diagnostics.length, 0);
  approxEqual(world.getAbsorbed("fire"), 120);
  approxEqual(world.getUnhandled("fire"), 0);
  assert.ok(world.getDamage("fire") > 100);

  return {
    suite: "composed",
    id: "zigzag-chain",
    summary: `1 Pattern x 6 instances -> 6 hops, fireDmg=${world.getDamage("fire").toFixed(1)}, unhandled=0`,
    ticks,
    inflow: world.totalInflow(),
    absorbed: world.totalAbsorbed(),
    unhandled: world.totalUnhandled(),
    damage: world.totalDamage(),
    healed: 0,
  };
}

/* ========================================================================= */
/* 2. Fractal Cascade (1 -> 3 -> 9 Tree Reusing 2 Patterns Across 13 Insts)  */
/* ========================================================================= */

function runFractalCascade(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;

  // Pulse launcher feeding the 1 -> 3 -> 9 ballistic cascade
  using pbLaunch = new PatternBuilder(lex.lexicon);
  const launchNode = pbLaunch.addNode({ measureId: measures.fire, threshold: 256, leak: 0 });
  using launchPattern = pbLaunch.build();

  // Pattern 1: Branching relay carrier
  using pbBranch = new PatternBuilder(lex.lexicon);
  const bIn = pbBranch.addNode({ measureId: measures.fire });
  const bProj = pbBranch.addNode({
    measureId: measures.fire,
    conceptId: concepts.projectile,
    params: projectileParams({
      speed: 12,
      upkeepRate: 2,
      maxRange: 6,
      pierceCount: 0,
    }),
  });
  pbBranch.addChannel({ fromNodeId: bIn, toNodeId: bProj, weight: 1, bandwidth: Infinity });
  using branchPattern = pbBranch.build();

  // Pattern 2: Terminal leaf carrier + burst
  using pbLeaf = new PatternBuilder(lex.lexicon);
  const lIn = pbLeaf.addNode({ measureId: measures.fire });
  const lProj = pbLeaf.addNode({
    measureId: measures.fire,
    conceptId: concepts.projectile,
    params: projectileParams({
      speed: 10,
      upkeepRate: 2,
      maxRange: 5,
      pierceCount: 0,
    }),
  });
  const lBurst = pbLeaf.addNode({
    measureId: measures.fire,
    conceptId: concepts.emit,
    params: emitParams(2.5),
  });
  pbLeaf.addChannel({ fromNodeId: lIn, toNodeId: lProj, weight: 1, bandwidth: Infinity });
  pbLeaf.addChannel({
    fromNodeId: lProj,
    toNodeId: lBurst,
    exitKind: ExitKind.REST,
    weight: 1,
    bandwidth: Infinity,
  });
  using leafPattern = pbLeaf.build();

  // Wire 1 -> 3 -> 9 tree (13 projectile instances sharing ONLY 2 compiled carrier Patterns!)
  using gb = new GraphBuilder(lex.lexicon);
  const launcher = gb.addInstance(launchPattern);
  const root = gb.addInstance(branchPattern);
  gb.addChannel({
    fromInstanceId: launcher,
    fromNodeId: launchNode,
    toInstanceId: root,
    toNodeId: bIn,
    weight: 1,
    bandwidth: Infinity,
  });
  const mids = [
    gb.addInstance(branchPattern),
    gb.addInstance(branchPattern),
    gb.addInstance(branchPattern),
  ];
  const leaves: number[] = [];
  for (let i = 0; i < 9; i++) {
    leaves.push(gb.addInstance(leafPattern));
  }

  // Exact dyadic weights summing to 1.0 (0.25 + 0.5 + 0.25) avoid any sub-Markovian rounding residue
  const splitWeights = [0.25, 0.5, 0.25] as const;
  for (let m = 0; m < 3; m++) {
    gb.addChannel({
      fromInstanceId: root,
      fromNodeId: bProj,
      exitKind: ExitKind.REST,
      toInstanceId: mids[m]!,
      toNodeId: bIn,
      weight: splitWeights[m]!,
      bandwidth: Infinity,
    });
    for (let k = 0; k < 3; k++) {
      gb.addChannel({
        fromInstanceId: mids[m]!,
        fromNodeId: bProj,
        exitKind: ExitKind.REST,
        toInstanceId: leaves[m * 3 + k]!,
        toNodeId: lIn,
        weight: splitWeights[k]!,
        bandwidth: Infinity,
      });
    }
  }

  using graph = gb.build();
  assert.equal(graph.getEntryCount(), 1);

  const world = new SimWorld({
    name: "fractal-cascade",
    supplyRules: [{ measureId: measures.fire, pulses: [256], closeAfterLast: true }],
    fanSpreadRad: 0.45,
  });

  using exec = new Execution(graph, adapter, { initialLocus: originLocus() });
  const ticks = runToCompletion(exec, world, 0.25);

  assert.equal(exec.getState(), ExecutionState.FINISHED);
  assert.equal(world.entitiesSpawned, 13, "1 + 3 + 9 = 13 fractal projectiles");
  assert.equal(world.emitCount, 9, "9 terminal leaf detonations");
  assert.equal(world.diagnostics.length, 0);
  approxEqual(world.getAbsorbed("fire"), 256);
  approxEqual(world.getUnhandled("fire"), 0);

  return {
    suite: "composed",
    id: "fractal-cascade",
    summary: `2 Patterns x 13 instances (1->3->9), 9 bursts, fireDmg=${world.getDamage("fire").toFixed(1)}`,
    ticks,
    inflow: world.totalInflow(),
    absorbed: world.totalAbsorbed(),
    unhandled: world.totalUnhandled(),
    damage: world.totalDamage(),
    healed: 0,
  };
}

/* ========================================================================= */
/* 3. Coincidence Ritual (Dual-Source fire + ice -> mana Leaky LIF Gate)     */
/* ========================================================================= */

function runCoincidenceRitual(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;

  using pbFire = new PatternBuilder(lex.lexicon);
  const fIn = pbFire.addNode({ measureId: measures.fire });
  using patFire = pbFire.build();

  using pbIce = new PatternBuilder(lex.lexicon);
  const iIn = pbIce.addNode({ measureId: measures.ice });
  using patIce = pbIce.build();

  using pbGate = new PatternBuilder(lex.lexicon);
  const gLif = pbGate.addNode({ measureId: measures.mana, threshold: 45, leak: 0.5 });
  const gEmit = pbGate.addNode({
    measureId: measures.kinetic,
    conceptId: concepts.emit,
    params: emitParams(5.0),
  });
  pbGate.addChannel({ fromNodeId: gLif, toNodeId: gEmit, weight: 1, bandwidth: Infinity });
  using patGate = pbGate.build();

  using gb = new GraphBuilder(lex.lexicon);
  const instFire = gb.addInstance(patFire);
  const instIce = gb.addInstance(patIce);
  const instGate = gb.addInstance(patGate);
  gb.addChannel({
    fromInstanceId: instFire,
    fromNodeId: fIn,
    toInstanceId: instGate,
    toNodeId: gLif,
    weight: 1,
    bandwidth: Infinity,
  });
  gb.addChannel({
    fromInstanceId: instIce,
    fromNodeId: iIn,
    toInstanceId: instGate,
    toNodeId: gLif,
    weight: 1,
    bandwidth: Infinity,
  });
  using graph = gb.build();
  assert.equal(graph.getEntryCount(), 2);

  // Case A: Single-source anti-spam (fire pulses 30 every 1.0s => 15 mana/s; steady state ~38.1 < 45!)
  const worldSpam = new SimWorld({
    name: "coincidence-spam",
    supplyRules: [
      { measureId: measures.fire, label: "fire-source", pulses: Array.from({ length: 10 }, () => 30), closeAfterLast: true },
      { measureId: measures.ice, label: "ice-source", pulses: [0], closeAfterLast: true },
    ],
  });
  using execSpam = new Execution(graph, adapter);
  runToCompletion(execSpam, worldSpam, 1.0, 80);
  assert.equal(execSpam.getState(), ExecutionState.FINISHED);
  assert.equal(worldSpam.emitCount, 0, "single-source fire spam must never cross LIF threshold 45");
  approxEqual(worldSpam.getDamage("kinetic"), 0);

  // Case B: Dual arrival outside window (ice arrives 5.0s after fire -> decayed below threshold!)
  const worldLate = new SimWorld({
    name: "coincidence-late",
    supplyRules: [
      { measureId: measures.fire, label: "fire-source", pulses: [60], closeAfterLast: true },
      { measureId: measures.ice, label: "ice-source", pulses: [0, 0, 0, 0, 0, 60], closeAfterLast: true },
    ],
  });
  using execLate = new Execution(graph, adapter);
  runToCompletion(execLate, worldLate, 1.0, 80);
  assert.equal(execLate.getState(), ExecutionState.FINISHED);
  assert.equal(worldLate.emitCount, 0, "staggered arrival outside leak window must not fire");

  // Case C: Dual arrival within coincidence window (dt = 0.5s -> 30*exp(-0.25) + 30 > 53 >= 45 -> FIRES!)
  const worldSync = new SimWorld({
    name: "coincidence-sync",
    supplyRules: [
      {
        measureId: measures.fire,
        label: "fire-source",
        origin: { x: 2, y: 0 },
        pulses: [60],
        closeAfterLast: true,
      },
      {
        measureId: measures.ice,
        label: "ice-source",
        origin: { x: 8, y: 0 },
        pulses: [0, 60],
        closeAfterLast: true,
      },
    ],
    targets: [
      { id: "ritual-target", x: 5, y: 0, vx: 0, vy: 0, radius: 1.0, hp: 200, maxHp: 200, wet: false, ally: false },
    ],
  });
  using execSync = new Execution(graph, adapter);
  const ticks = runToCompletion(execSync, worldSync, 0.5, 140);
  assert.equal(execSync.getState(), ExecutionState.FINISHED);
  assert.equal(worldSync.emitCount, 1, "dual arrival within window must fire ritual");
  assert.equal(worldSync.pulseSteps, 1, "coincidence ritual burst must settle via outChannelPulse");
  assert.ok(worldSync.mergeLociCalls >= 1, "LIF scalar merge must invoke custom mergeLoci");
  assert.deepEqual(worldSync.lastMergedSources, ["fire-source", "ice-source"]);
  // LIF threshold=45 mana converts to kinetic at rate 0.9 => exact 40.5 kinetic damage
  approxEqual(worldSync.getDamage("kinetic"), 40.5);
  assert.equal(worldSync.diagnostics.length, 0);

  return {
    suite: "composed",
    id: "coincidence-ritual",
    summary: `spam=0, late=0, synced=${worldSync.getDamage("kinetic").toFixed(1)} kinetic (merged [${worldSync.lastMergedSources.join("+")}])`,
    ticks,
    inflow: worldSync.totalInflow(),
    absorbed: worldSync.totalAbsorbed(),
    unhandled: worldSync.totalUnhandled(),
    damage: worldSync.totalDamage(),
    healed: 0,
  };
}

/* ========================================================================= */
/* 4. JSON Composed Graph (Pattern.dumpJson() RT + GraphBuilder.loadJson())  */
/* ========================================================================= */

function runJsonComposedGraph(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport {
  const { measures, concepts } = lex;

  // Build Patterns imperatively, dump to JSON, and verify lossless Pattern round-trip
  using pbRelay = new PatternBuilder(lex.lexicon);
  const rIn = pbRelay.addNode({ measureId: measures.mana, threshold: 100, leak: 0 });
  const rProj = pbRelay.addNode({
    measureId: measures.mana,
    conceptId: concepts.projectile,
    params: projectileParams({
      speed: 15,
      upkeepRate: 4,
      maxRange: 9,
      pierceCount: 0,
    }),
  });
  pbRelay.addChannel({ fromNodeId: rIn, toNodeId: rProj, weight: 1, bandwidth: Infinity });
  using patRelayOrig = pbRelay.build();

  using pbFirePayload = new PatternBuilder(lex.lexicon);
  pbFirePayload.addNode({
    measureId: measures.fire,
    conceptId: concepts.emit,
    params: emitParams(3.0),
  });
  using patFireOrig = pbFirePayload.build();

  using pbIcePayload = new PatternBuilder(lex.lexicon);
  pbIcePayload.addNode({
    measureId: measures.ice,
    conceptId: concepts.emit,
    params: emitParams(3.0),
  });
  using patIceOrig = pbIcePayload.build();

  // Lossless Pattern.dumpJson() -> PatternBuilder.loadJson() round-trip
  const relayJson = patRelayOrig.dumpJson();
  const fireJson = patFireOrig.dumpJson();
  const iceJson = patIceOrig.dumpJson();

  using pbRt = new PatternBuilder(lex.lexicon);
  pbRt.loadJson(relayJson);
  using patRelayRt = pbRt.build();
  assert.equal(patRelayRt.getNodeCount(), patRelayOrig.getNodeCount());
  assert.equal(patRelayRt.getChannelCount(), patRelayOrig.getChannelCount());
  assert.deepEqual(patRelayRt.getNodeInfo(2), patRelayOrig.getNodeInfo(2));

  pbRt.clear().loadJson(fireJson);
  using patFireRt = pbRt.build();
  assert.deepEqual(patFireRt.getNodeInfo(1), patFireOrig.getNodeInfo(1));

  pbRt.clear().loadJson(iceJson);
  using patIceRt = pbRt.build();
  assert.deepEqual(patIceRt.getNodeInfo(1), patIceOrig.getNodeInfo(1));

  // Assemble a 3-instance Graph via GraphBuilder.loadJson using external NamedPattern[]
  const graphJson = JSON.stringify({
    format: "ogmr-graph/1.0.0",
    lexicon: "showcase.v1",
    instances: [
      { pattern: "demo.relay", name: "carrier" },
      { pattern: "demo.fire_burst", name: "fire_wing" },
      { pattern: "demo.ice_burst", name: "ice_wing" },
    ],
    channels: [
      {
        fromInstance: "carrier",
        fromNode: 2,
        exit: "rest",
        toInstance: "fire_wing",
        toNode: 1,
        weight: 0.5,
      },
      {
        fromInstance: "carrier",
        fromNode: 2,
        exit: "rest",
        toInstance: "ice_wing",
        toNode: 1,
        weight: 0.5,
      },
    ],
  });

  const namedPatterns: readonly NamedPattern[] = [
    { name: "demo.relay", pattern: patRelayRt },
    { name: "demo.fire_burst", pattern: patFireRt },
    { name: "demo.ice_burst", pattern: patIceRt },
  ];

  using gb = new GraphBuilder(lex.lexicon);
  gb.loadJson(graphJson, namedPatterns);
  using graph = gb.build();
  assert.equal(graph.getEntryCount(), 1);

  const world = new SimWorld({
    name: "json-composed-graph",
    supplyRules: [{ measureId: measures.mana, pulses: [100], closeAfterLast: true }],
    targets: [
      { id: "json-dummy", x: 10, y: 0, vx: 0, vy: 0, radius: 0.5, hp: 200, maxHp: 200, wet: false, ally: false },
    ],
  });

  using exec = new Execution(graph, adapter, { initialLocus: originLocus() });
  const ticks = runToCompletion(exec, world, 0.2);

  assert.equal(exec.getState(), ExecutionState.FINISHED);
  assert.equal(world.diagnostics.length, 0);
  // Flight reaches maxRange=9 in 3 ticks (0.6s * 4 upkeep = 2.4 mana), unsealing 97.6 mana split 50/50:
  // 48.8 mana -> fire (0.8 rate => 39.04 fire dmg) + 48.8 mana -> ice (0.8 rate => 39.04 ice dmg)
  approxEqual(world.getDamage("fire"), 39.04);
  approxEqual(world.getDamage("ice"), 39.04);
  approxEqual(world.getUnhandled("mana"), 9.76);
  const dummy = world.findTarget("json-dummy")!;
  approxEqual(dummy.damageTaken, 78.08);

  return {
    suite: "composed",
    id: "json-composed-graph",
    summary: `Pattern dumpJson RT + GraphBuilder.loadJson -> fire=${world.getDamage("fire").toFixed(1)}, ice=${world.getDamage("ice").toFixed(1)}`,
    ticks,
    inflow: world.totalInflow(),
    absorbed: world.totalAbsorbed(),
    unhandled: world.totalUnhandled(),
    damage: world.totalDamage(),
    healed: 0,
  };
}

export function runComposedExamples(
  lex: ShowcaseLexicon,
  adapter: Adapter<SimWorld>,
): ExampleReport[] {
  return [
    runZigzagChain(lex, adapter),
    runFractalCascade(lex, adapter),
    runCoincidenceRitual(lex, adapter),
    runJsonComposedGraph(lex, adapter),
  ];
}
