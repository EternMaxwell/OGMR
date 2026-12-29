/**
 * High-Order OGMR v1.0.0 Multi-Subgraph Compositions (`examples/ts/presets/composed.ts`):
 * - All 13 migrated multi-instance compositions (shared subgraph reuse,
 *   2-level recursive nested subgraphs, fractal trees, coincidence LIF gates,
 *   live moving turrets, multi-domain chains, and 8-stage cascades);
 * - 12 brand-new high-order OGMR v1.0.0 compositions exercising finite-bandwidth
 *   internal pipes, `PULSE` vs `CONTINUOUS` dual-mode firing on one concept,
 *   mixed direct glue nodes + subgraph instances, exact dyadic prism splits,
 *   contractive cyclic `REST` echo loops (Theorem 2), chained sealed `B_eff=0`
 *   minefields, reversible shield shatter recoil, wet-sensor forked chain
 *   lightning, orbiting frost batteries, leaky LIF metronomes, 3-world
 *   alchemical APSP chains, dual-ritual `mergeLoci` coincidence, and
 *   gravity-well implosion cascades.
 *
 * Total: 25 modular `ogmr-graph/1.0.0` compositions over `ogmr.sandbox.v1`.
 */
import {
  chainSubgraphs,
  directGraph,
  dyadicBudgetPair,
  dyadicShare,
  dyadicWeights,
  eff,
  harmEff,
  instEnd,
  makeBoltSubgraph,
  makeCoincidenceGraph,
  makeCompositeSubgraph,
  makeConceptNode,
  makeEntryNode,
  makeSubgraph,
  multiInstanceGraph,
  type EmitEffect,
} from "./builders.ts";
import {
  CONTACT_MODE,
  DIR_MODE,
  MOD_KIND,
  SENSOR_KIND,
  SHAPE,
  THREAD_SCOPE,
  contactParams,
  delayParams,
  emitParams,
  modulateParams,
  periodicParams,
  projectileParams,
  sensorParams,
  threadParams,
  type SandboxMeasureName,
} from "./lexicon.ts";
import type {
  PresetEntry,
  V1ChannelDoc,
  V1GraphDoc,
  V1InstanceDoc,
  V1NodeDoc,
  V1SubgraphDoc,
} from "./types.ts";

/* ========================================================================= */
/* Helpers                                                                   */
/* ========================================================================= */

function makeEmitLeafSubgraph(
  id: string,
  entryMeasure: SandboxMeasureName,
  effects: readonly EmitEffect[],
  opts?: {
    radius?: number;
    shape?: number;
    length?: number;
    upkeepRate?: number;
    falloff?: number;
    dirMode?: number;
    threshold?: number;
    leak?: number;
  },
): V1SubgraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode(entryMeasure, {
      name: "in",
      threshold: opts?.threshold,
      leak: opts?.leak,
    }),
  ];
  const channels: V1ChannelDoc[] = [];
  const weights = dyadicWeights(
    effects.map((e) => e.weight ?? 1),
    1,
  );
  for (let i = 0; i < effects.length; i++) {
    const e = effects[i]!;
    const w = weights[i]!;
    if (w <= 0) continue;
    const name = effects.length === 1 ? "emit" : `emit_${i}`;
    nodes.push(
      makeConceptNode(
        name,
        e.measure,
        "emit",
        emitParams({
          radius: e.radius ?? opts?.radius ?? 2.2,
          shape: e.shape ?? opts?.shape ?? SHAPE.SPHERE,
          length: e.length ?? opts?.length ?? 0,
          upkeepRate: e.upkeepRate ?? opts?.upkeepRate ?? 0,
          falloff: e.falloff ?? opts?.falloff ?? 1,
          sign: e.sign ?? 1,
          dirMode: e.dirMode ?? opts?.dirMode ?? DIR_MODE.RADIAL,
        }),
      ),
    );
    channels.push({ from: "in", to: name, weight: w });
  }
  return makeSubgraph(nodes, channels, { id });
}

/* ========================================================================= */
/* A. 13 Migrated Legacy Multi-Instance Compositions                         */
/* ========================================================================= */

function buildZigzagChain(): V1GraphDoc {
  const [wSpark, wRelay] = dyadicBudgetPair(0.25, 1);
  const makeHop = (id: string, yaw: number): V1SubgraphDoc =>
    makeBoltSubgraph({
      subgraphName: id,
      carrierMeasure: "heat",
      speed: 12,
      duration: 0.22,
      gravity: 0,
      radius: 0.08,
      upkeepRate: 6,
      yaw,
      endBurst: {
        effects: [eff("kinetic", 0.6), eff("heat", 0.4)],
        weight: wSpark,
        radius: 0.9,
      },
    });

  // 12 hop instances reusing ONLY 4 canonical hop subgraphs + 1 terminal burst subgraph
  const subgraphs: Record<string, V1SubgraphDoc> = {
    hop_0: makeHop("hop_0", 0),
    hop_1: makeHop("hop_1", 0.45),
    hop_pos: makeHop("hop_pos", 0.9),
    hop_neg: makeHop("hop_neg", -0.9),
    finale: makeEmitLeafSubgraph("finale", "heat", [eff("heat", 0.5), eff("kinetic", 0.5)], {
      radius: 2.5,
      falloff: 1.2,
    }),
  };

  const instances: V1InstanceDoc[] = [];
  const channels: V1ChannelDoc[] = [];

  for (let k = 0; k < 12; k++) {
    const subKey = k === 0 ? "hop_0" : k === 1 ? "hop_1" : k % 2 === 1 ? "hop_pos" : "hop_neg";
    instances.push({ graph: subKey, name: `hop_${k}` });
    if (k > 0) {
      channels.push({
        from: instEnd(`hop_${k - 1}`, "proj"),
        to: instEnd(`hop_${k}`, "in"),
        exit: "rest",
        weight: wRelay,
      });
    }
  }
  instances.push({ graph: "finale", name: "finale" });
  channels.push({
    from: instEnd("hop_11", "proj"),
    to: instEnd("finale", "in"),
    exit: "rest",
    weight: wRelay,
  });

  return multiInstanceGraph({
    subgraphs,
    instances,
    channels,
    id: "composed:zigzag-chain",
    doc: "12-hop zig-zag chain sharing 4 canonical hop subgraphs",
  });
}

function buildCascade(): V1GraphDoc {
  // Showcases 2-level recursive nested subgraphs (root -> mid_m -> shell_k) mixed with
  // direct local root carrier nodes (exact 1 -> 3 -> 9 = 35-node flattened fractal tree).
  const yaws = [-0.55, 0, 0.55] as const;
  const third = dyadicShare(1, 3);

  const makeBranchNodes = (yaw: number): V1NodeDoc[] => [
    makeEntryNode("mana", { name: "in" }),
    makeConceptNode(
      "proj",
      "heat",
      "projectile",
      projectileParams({
        speed: 8,
        duration: 0.3,
        gravity: 0,
        radius: 0.08,
        upkeepRate: 4,
        yaw,
      }),
    ),
  ];

  const shellSub = (id: string, yaw: number): V1SubgraphDoc =>
    makeBoltSubgraph({
      subgraphName: id,
      carrierMeasure: "heat",
      speed: 7,
      duration: 0.35,
      gravity: 0.2,
      radius: 0.08,
      upkeepRate: 4,
      yaw,
      endBurst: { effects: [eff("heat", 1)], radius: 1.3 },
    });

  const makeMidStage = (id: string, yaw: number): V1SubgraphDoc =>
    makeCompositeSubgraph({
      id,
      subgraphs: {
        shell_0: shellSub("shell_0", -0.55),
        shell_1: shellSub("shell_1", 0),
        shell_2: shellSub("shell_2", 0.55),
      },
      nodes: makeBranchNodes(yaw),
      instances: [
        { graph: "shell_0", name: "leaf_0" },
        { graph: "shell_1", name: "leaf_1" },
        { graph: "shell_2", name: "leaf_2" },
      ],
      channels: [
        { from: "in", to: "proj", weight: 1 },
        { from: "proj", to: instEnd("leaf_0", "in"), exit: "rest", weight: third },
        { from: "proj", to: instEnd("leaf_1", "in"), exit: "rest", weight: third },
        { from: "proj", to: instEnd("leaf_2", "in"), exit: "rest", weight: third },
      ],
    });

  const subgraphs: Record<string, V1SubgraphDoc> = {
    mid_0: makeMidStage("mid_0", yaws[0]),
    mid_1: makeMidStage("mid_1", yaws[1]),
    mid_2: makeMidStage("mid_2", yaws[2]),
  };

  return multiInstanceGraph({
    subgraphs,
    nodes: makeBranchNodes(0),
    instances: [
      { graph: "mid_0", name: "mid_0" },
      { graph: "mid_1", name: "mid_1" },
      { graph: "mid_2", name: "mid_2" },
    ],
    channels: [
      { from: "in", to: "proj", weight: 1 },
      { from: "proj", to: instEnd("mid_0", "in"), exit: "rest", weight: third },
      { from: "proj", to: instEnd("mid_1", "in"), exit: "rest", weight: third },
      { from: "proj", to: instEnd("mid_2", "in"), exit: "rest", weight: third },
    ],
    id: "composed:cascade",
    doc: "1 -> 3 -> 9 fractal cascade via 2-level nested subgraphs and exact 1/3 dyadic splits",
  });
}

function buildPincer(): V1GraphDoc {
  return makeCoincidenceGraph({
    id: "composed:pincer",
    doc: "Two wide homing wings converging into one leaky LIF coincidence gate",
    sources: [
      {
        name: "wing_left",
        measure: "kinetic",
        carrier: {
          kind: "projectile",
          speed: 9,
          duration: 1.15,
          gravity: 0,
          homing: 3,
          yaw: 0.8,
          upkeepRate: 4,
        },
      },
      {
        name: "wing_right",
        measure: "heat",
        carrier: {
          kind: "projectile",
          speed: 9,
          duration: 1.15,
          gravity: 0,
          homing: 3,
          yaw: -0.8,
          upkeepRate: 4,
        },
      },
    ],
    gateMeasure: "mana",
    threshold: 40,
    leak: 0.45,
    effects: [eff("kinetic", 0.5), eff("heat", 0.5)],
    burstRadius: 2.8,
  });
}

function buildTwoFamilies(): V1GraphDoc {
  const [wBurst, wRelay] = dyadicBudgetPair(0.3, 1);
  const boltSub = makeBoltSubgraph({
    subgraphName: "heat_bolt",
    carrierMeasure: "heat",
    speed: 10,
    duration: 2.0,
    gravity: 0,
    upkeepRate: 6,
    endBurst: { effects: [eff("heat", 1)], weight: wBurst, radius: 1.5 },
  });
  const shardSub = makeBoltSubgraph({
    subgraphName: "voxel_shards",
    carrierMeasure: "kinetic",
    speed: 6,
    duration: 0.35,
    gravity: -0.2,
    count: 6,
    spread: 3.1,
    radius: 0.1,
    endBurst: { effects: [harmEff(0.7), eff("kinetic", 0.3)], radius: 1.5 },
  });
  return chainSubgraphs(
    [
      { subgraphName: "heat_bolt", subgraph: boltSub, instanceName: "bolt", exit: "rest", weight: wRelay },
      { subgraphName: "voxel_shards", subgraph: shardSub, instanceName: "shards" },
    ],
    {
      id: "composed:two-families",
      doc: "Thermal carrier triggering 6 structural rubble-breaking shards via Core APSP conversion",
    },
  );
}

function buildThreeFamilyRitual(): V1GraphDoc {
  const [wFlare, wRelay] = dyadicBudgetPair(0.35, 1);
  const flareSub = makeBoltSubgraph({
    subgraphName: "physical_flare",
    carrierMeasure: "heat",
    speed: 10,
    duration: 0.5,
    gravity: 0,
    endBurst: {
      effects: [eff("radiance", 0.6), eff("heat", 0.4)],
      weight: wFlare,
      radius: 2.0,
    },
  });

  const [wOmen, wRes] = dyadicWeights([0.55, 0.45], 1);
  const riteSub = makeSubgraph(
    [
      makeEntryNode("spirit", { name: "in" }),
      makeConceptNode(
        "thread",
        "omen",
        "thread",
        threadParams({
          hops: 2,
          hopDelay: 0.4,
          minWeight: 0.2,
          echo: 0.4,
          scopeMode: THREAD_SCOPE.BLOODLINE,
        }),
      ),
      makeConceptNode("omen_hop", "omen", "emit", emitParams({ radius: 1.0, shape: SHAPE.POINT })),
      makeConceptNode("res_hop", "resonance", "emit", emitParams({ radius: 1.0, shape: SHAPE.POINT })),
    ],
    [
      { from: "in", to: "thread", weight: 1 },
      { from: "thread", to: "omen_hop", exit: "match", weight: wOmen! },
      { from: "thread", to: "res_hop", exit: "match", weight: wRes! },
    ],
    { id: "occult_rite" },
  );

  const panicSub = makeEmitLeafSubgraph(
    "social_panic",
    "rumor",
    [eff("rumor", 0.5), eff("fear", 0.35), eff("attention", 0.15)],
    { radius: 2.5, falloff: 0.65 },
  );

  return chainSubgraphs(
    [
      { subgraphName: "physical_flare", subgraph: flareSub, instanceName: "flare", exit: "rest", weight: wRelay },
      { subgraphName: "occult_rite", subgraph: riteSub, instanceName: "rite", exitNode: "thread", exit: "rest", weight: 1 },
      { subgraphName: "social_panic", subgraph: panicSub, instanceName: "panic" },
    ],
    {
      id: "composed:three-family-ritual",
      doc: "3-domain APSP chain: physical flare -> occult bloodline thread -> social panic wave",
    },
  );
}

function buildFractalReuse(): V1GraphDoc {
  // 1 subgraph instantiated 7 times into a depth-3 binary tree (0 -> 1,2 -> 3,4,5,6)
  const [wBurst, wLeft, wRight] = dyadicWeights([0.3, 0.35, 0.35], 1);
  const nodeSub = makeBoltSubgraph({
    subgraphName: "fractal_node",
    carrierMeasure: "heat",
    speed: 10,
    duration: 0.28,
    gravity: 0,
    radius: 0.08,
    upkeepRate: 4,
    spread: 0.35,
    endBurst: {
      effects: [eff("heat", 0.5), eff("kinetic", 0.5)],
      weight: wBurst!,
      radius: 1.0,
    },
  });

  const instances: V1InstanceDoc[] = Array.from({ length: 7 }, (_, i) => ({
    graph: "fractal_node",
    name: `n_${i}`,
  }));
  const channels: V1ChannelDoc[] = [
    { from: instEnd("n_0", "proj"), to: instEnd("n_1", "in"), exit: "rest", weight: wLeft! },
    { from: instEnd("n_0", "proj"), to: instEnd("n_2", "in"), exit: "rest", weight: wRight! },
    { from: instEnd("n_1", "proj"), to: instEnd("n_3", "in"), exit: "rest", weight: wLeft! },
    { from: instEnd("n_1", "proj"), to: instEnd("n_4", "in"), exit: "rest", weight: wRight! },
    { from: instEnd("n_2", "proj"), to: instEnd("n_5", "in"), exit: "rest", weight: wLeft! },
    { from: instEnd("n_2", "proj"), to: instEnd("n_6", "in"), exit: "rest", weight: wRight! },
  ];

  return multiInstanceGraph({
    subgraphs: { fractal_node: nodeSub },
    instances,
    channels,
    id: "composed:fractal-reuse",
    doc: "7-instance depth-3 binary tree instantiated from ONE shared subgraph",
  });
}

function buildParametricFamilyCanister(): V1GraphDoc {
  const canisterSub = makeBoltSubgraph({
    subgraphName: "canister",
    carrierMeasure: "mana",
    speed: 8,
    duration: 0.6,
    gravity: 0.3,
    radius: 0.2,
    suppressDefaultBurst: true,
  });

  // 4 parametric family interpolations across (heat burst, kinetic ring, liquid deluge, solid ring)
  const ts = [0.2, 0.45, 0.7, 0.9] as const;
  const lerp = (a: number, b: number, t: number): number => a + (b - a) * t;

  const subgraphs: Record<string, V1SubgraphDoc> = {
    canister: canisterSub,
    fam_heat: makeEmitLeafSubgraph(
      "fam_heat",
      "heat",
      [eff("heat", 0.75), eff("radiance", 0.25)],
      { radius: lerp(2.0, 1.2, ts[0]), upkeepRate: lerp(0, 30, ts[0]) },
    ),
    fam_kinetic: makeBoltSubgraph({
      subgraphName: "fam_kinetic",
      carrierMeasure: "kinetic",
      speed: lerp(7, 10, ts[1]),
      duration: 0.35,
      gravity: 0,
      count: Math.round(lerp(8, 3, ts[1])),
      spread: lerp(3.1, 1.2, ts[1]),
      endBurst: { effects: [eff("kinetic", 1)], radius: 0.7 },
    }),
    fam_liquid: makeEmitLeafSubgraph(
      "fam_liquid",
      "liquid",
      [eff("liquid", 0.8), eff("frost", 0.2)],
      { radius: lerp(2.0, 3.0, ts[2]), upkeepRate: lerp(35, 15, ts[2]) },
    ),
    fam_solid: makeBoltSubgraph({
      subgraphName: "fam_solid",
      carrierMeasure: "solid",
      speed: lerp(4, 5, ts[3]),
      duration: 0.35,
      gravity: 0,
      count: Math.round(lerp(6, 4, ts[3])),
      spread: lerp(3.1, 1.6, ts[3]),
      endBurst: { effects: [eff("solid", 1)], radius: 0.65 },
    }),
  };

  const share = dyadicShare(1, 4);
  const instances: V1InstanceDoc[] = [
    { graph: "canister", name: "canister" },
    { graph: "fam_heat", name: "p_heat" },
    { graph: "fam_kinetic", name: "p_kinetic" },
    { graph: "fam_liquid", name: "p_liquid" },
    { graph: "fam_solid", name: "p_solid" },
  ];
  const channels: V1ChannelDoc[] = ["p_heat", "p_kinetic", "p_liquid", "p_solid"].map(
    (dst) => ({
      from: instEnd("canister", "proj"),
      to: instEnd(dst, "in"),
      exit: "rest",
      weight: share,
    }),
  );

  return multiInstanceGraph({
    subgraphs,
    instances,
    channels,
    id: "composed:generated-payloads",
    doc: "Lobbed canister fanning out into 4 parametric family-interpolated payload subgraphs",
  });
}

function buildOrbitingTurretCarrier(): V1GraphDoc {
  const carrierSub = makeBoltSubgraph({
    subgraphName: "turret_carrier",
    carrierMeasure: "mana",
    speed: 8,
    duration: 2.6,
    gravity: 0,
    homing: 2.2,
    radius: 0.18,
    upkeepRate: 24,
    endBurst: { effects: [eff("heat", 0.5), eff("kinetic", 0.5)], radius: 2.2 },
  });
  const turretSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "turret",
        "mana",
        "periodic",
        periodicParams({ rate: 32, cooldown: 0.25, radius: 1.0, sweepRate: 2.8, orbitMode: 0 }),
      ),
    ],
    [{ from: "in", to: "turret", weight: 1 }],
    { id: "sweeping_turret" },
  );
  const shotSub = makeBoltSubgraph({
    subgraphName: "plasma_shot",
    carrierMeasure: "heat",
    speed: 15,
    duration: 0.65,
    gravity: 0,
    count: 3,
    spread: 1.2,
    radius: 0.08,
    endBurst: {
      effects: [eff("heat", 0.5), harmEff(0.3), eff("kinetic", 0.2)],
      radius: 1.4,
    },
  });

  return multiInstanceGraph({
    subgraphs: { turret_carrier: carrierSub, sweeping_turret: turretSub, plasma_shot: shotSub },
    instances: [
      { graph: "turret_carrier", name: "carrier" },
      { graph: "sweeping_turret", name: "turret" },
      { graph: "plasma_shot", name: "shot" },
    ],
    channels: [
      { from: instEnd("carrier", "proj"), to: instEnd("turret", "in"), exit: "flow", weight: 0.75 },
      { from: instEnd("turret", "turret"), to: instEnd("shot", "in"), exit: "match", weight: 1 },
      { from: instEnd("turret", "turret"), to: instEnd("shot", "in"), exit: "rest", weight: 1 },
    ],
    id: "composed:orbiting-turret-carrier",
    doc: "Homing carrier towing a FLOW periodic sweeping turret firing 3-shot plasma bursts",
  });
}

function buildQuadFamilyConvergence(): V1GraphDoc {
  const [wBurst, wArm] = dyadicBudgetPair(0.35, 1);
  const armShare = dyadicShare(wArm, 2);

  const wandSub = makeBoltSubgraph({
    subgraphName: "wand_stage",
    carrierMeasure: "mana",
    speed: 14,
    duration: 0.6,
    gravity: 0,
    endBurst: { effects: [eff("frost", 0.5), eff("lava", 0.5)], weight: wBurst, radius: 2.0 },
  });

  const [wVoxBurst, wVoxRelay] = dyadicBudgetPair(0.35, 1);
  const voxelSub = makeBoltSubgraph({
    subgraphName: "voxel_stage",
    carrierMeasure: "kinetic",
    speed: 10,
    duration: 0.45,
    gravity: 0,
    count: 2,
    spread: 0.35,
    endBurst: { effects: [harmEff(0.6), eff("heat", 0.4)], weight: wVoxBurst, radius: 2.5 },
  });

  const [wOccCorr, wOccOmen] = dyadicWeights([0.5, 0.5], 1);
  const occultSub = makeSubgraph(
    [
      makeEntryNode("spirit", { name: "in" }),
      makeConceptNode(
        "thread",
        "omen",
        "thread",
        threadParams({ hops: 2, hopDelay: 0.25, minWeight: 0.2, scopeMode: THREAD_SCOPE.BLOODLINE }),
      ),
      makeConceptNode("corr", "corruption", "emit", emitParams({ radius: 1.5, shape: SHAPE.POINT })),
      makeConceptNode("omen", "omen", "emit", emitParams({ radius: 1.5, shape: SHAPE.POINT })),
    ],
    [
      { from: "in", to: "thread", weight: 1 },
      { from: "thread", to: "corr", exit: "match", weight: wOccCorr! },
      { from: "thread", to: "omen", exit: "match", weight: wOccOmen! },
    ],
    { id: "occult_stage" },
  );

  const socialGateSub = makeEmitLeafSubgraph(
    "social_gate",
    "rumor",
    [eff("rumor", 0.5), eff("fear", 0.5)],
    { radius: 2.5, threshold: 20, leak: 0.35 },
  );

  return multiInstanceGraph({
    subgraphs: {
      wand_stage: wandSub,
      voxel_stage: voxelSub,
      occult_stage: occultSub,
      social_gate: socialGateSub,
    },
    instances: [
      { graph: "wand_stage", name: "wand" },
      { graph: "voxel_stage", name: "voxel" },
      { graph: "occult_stage", name: "occult" },
      { graph: "social_gate", name: "social" },
    ],
    channels: [
      { from: instEnd("wand", "proj"), to: instEnd("voxel", "in"), exit: "rest", weight: armShare },
      { from: instEnd("wand", "proj"), to: instEnd("occult", "in"), exit: "rest", weight: armShare },
      { from: instEnd("voxel", "proj"), to: instEnd("social", "in"), exit: "rest", weight: wVoxRelay },
      { from: instEnd("occult", "thread"), to: instEnd("social", "in"), exit: "rest", weight: 1 },
    ],
    id: "composed:quad-family-convergence",
    doc: "4-domain APSP diamond converging onto a leaky LIF social shockwave",
  });
}

function buildMultiWaveResonance(): V1GraphDoc {
  const beaconA = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "p",
        "mana",
        "periodic",
        periodicParams({ rate: 30, cooldown: 0.5, radius: 1.0 }),
      ),
    ],
    [{ from: "in", to: "p", weight: 1 }],
    { id: "beacon_a" },
  );
  const beaconB = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode("shift", "mana", "delay", delayParams({ duration: 0.18, radius: 0.5 })),
      makeConceptNode(
        "p",
        "mana",
        "periodic",
        periodicParams({ rate: 30, cooldown: 0.5, radius: 1.0 }),
      ),
    ],
    [
      { from: "in", to: "shift", weight: 1 },
      { from: "shift", to: "p", exit: "rest", weight: 1 },
    ],
    { id: "beacon_b" },
  );
  const barrier = makeEmitLeafSubgraph(
    "wave_barrier",
    "mana",
    [eff("kinetic", 0.45), eff("heat", 0.35), eff("radiance", 0.2)],
    { radius: 4.5, threshold: 25, leak: 0.6 },
  );

  return multiInstanceGraph({
    subgraphs: { beacon_a: beaconA, beacon_b: beaconB, wave_barrier: barrier },
    instances: [
      { graph: "beacon_a", name: "a" },
      { graph: "beacon_b", name: "b" },
      { graph: "wave_barrier", name: "barrier" },
    ],
    channels: [
      { from: instEnd("a", "p"), to: instEnd("barrier", "in"), exit: "match", weight: 1 },
      { from: instEnd("a", "p"), to: instEnd("barrier", "in"), exit: "rest", weight: 1 },
      { from: instEnd("b", "p"), to: instEnd("barrier", "in"), exit: "match", weight: 1 },
      { from: instEnd("b", "p"), to: instEnd("barrier", "in"), exit: "rest", weight: 1 },
    ],
    id: "composed:multi-wave-resonance",
    doc: "Two phase-shifted periodic beacons synchronizing repeatedly across a leaky LIF barrier",
  });
}

function buildLivingBlackHoleCascade(): V1GraphDoc {
  const [wGravFlow, wVortexFlow] = dyadicWeights([0.3, 0.7], 0.85);
  const singularitySub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "proj",
        "mana",
        "projectile",
        projectileParams({
          speed: 4.5,
          upkeepRate: 24,
          duration: 2.8,
          gravity: 0,
          radius: 0.35,
          pierce: 8,
        }),
      ),
      makeConceptNode(
        "antigrav",
        "mana",
        "modulate",
        modulateParams({
          kind: MOD_KIND.GRAVITY,
          radius: 3.5,
          strength: -0.75,
          upkeepRate: 16,
        }),
      ),
    ],
    [
      { from: "in", to: "proj", weight: 1 },
      { from: "proj", to: "antigrav", exit: "flow", weight: wGravFlow! },
    ],
    { id: "singularity_carrier" },
  );

  const [wHarm, wKin] = dyadicWeights([0.55, 0.45], 1);
  const vortexSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "pulse",
        "mana",
        "periodic",
        periodicParams({ rate: 28, cooldown: 0.35, radius: 2.8 }),
      ),
      makeConceptNode("pull_h_m", "cohesion", "emit", emitParams({ radius: 2.8, falloff: 0.5, sign: -1 })),
      makeConceptNode("pull_k_m", "kinetic", "emit", emitParams({ radius: 2.8, falloff: 0.5, sign: -1 })),
      makeConceptNode("pull_h_r", "cohesion", "emit", emitParams({ radius: 2.8, falloff: 0.5, sign: -1 })),
      makeConceptNode("pull_k_r", "kinetic", "emit", emitParams({ radius: 2.8, falloff: 0.5, sign: -1 })),
    ],
    [
      { from: "in", to: "pulse", weight: 1 },
      { from: "pulse", to: "pull_h_m", exit: "match", weight: wHarm! },
      { from: "pulse", to: "pull_k_m", exit: "match", weight: wKin! },
      { from: "pulse", to: "pull_h_r", exit: "rest", weight: wHarm! },
      { from: "pulse", to: "pull_k_r", exit: "rest", weight: wKin! },
    ],
    { id: "vortex_pulse" },
  );

  const [wTelegraph, wDelay] = dyadicBudgetPair(0.15, 1);
  const [wHeat, wCoh, wKin2] = dyadicWeights([0.45, 0.35, 0.2], 1);
  const supernovaSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode("warn", "radiance", "emit", emitParams({ radius: 1.5, upkeepRate: 20 })),
      makeConceptNode("delay", "mana", "delay", delayParams({ duration: 0.25, radius: 2.0 })),
      makeConceptNode("nova_heat", "heat", "emit", emitParams({ radius: 4.5, falloff: 1.4 })),
      makeConceptNode("nova_harm", "cohesion", "emit", emitParams({ radius: 4.5, falloff: 1.4, sign: -1 })),
      makeConceptNode("nova_kin", "kinetic", "emit", emitParams({ radius: 4.5, falloff: 1.4 })),
    ],
    [
      { from: "in", to: "warn", weight: wTelegraph },
      { from: "in", to: "delay", weight: wDelay },
      { from: "delay", to: "nova_heat", exit: "rest", weight: wHeat! },
      { from: "delay", to: "nova_harm", exit: "rest", weight: wCoh! },
      { from: "delay", to: "nova_kin", exit: "rest", weight: wKin2! },
    ],
    { id: "supernova" },
  );

  return multiInstanceGraph({
    subgraphs: {
      singularity_carrier: singularitySub,
      vortex_pulse: vortexSub,
      supernova: supernovaSub,
    },
    instances: [
      { graph: "singularity_carrier", name: "singularity" },
      { graph: "vortex_pulse", name: "vortex" },
      { graph: "supernova", name: "supernova" },
    ],
    channels: [
      { from: instEnd("singularity", "proj"), to: instEnd("vortex", "in"), exit: "flow", weight: wVortexFlow! },
      { from: instEnd("singularity", "proj"), to: instEnd("supernova", "in"), exit: "rest", weight: 1 },
    ],
    id: "composed:living-black-hole-cascade",
    doc: "Slow piercing singularity carrying FLOW anti-gravity + periodic vortex pulses ending in a delayed supernova",
  });
}

function buildBouncingCritRelayStorm(): V1GraphDoc {
  const [wSplash, wSense] = dyadicBudgetPair(0.4, 1);
  const carrierSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "proj",
        "mana",
        "projectile",
        projectileParams({
          speed: 20,
          duration: 2.2,
          gravity: 0.15,
          bounce: 3,
          radius: 0.12,
          upkeepRate: 12,
        }),
      ),
      makeConceptNode(
        "contact",
        "mana",
        "contact",
        contactParams({ mode: CONTACT_MODE.BOUNCE, gain: 1 }),
      ),
      makeConceptNode(
        "splash",
        "liquid",
        "emit",
        emitParams({ radius: 1.8, falloff: 0.5 }),
      ),
    ],
    [
      { from: "in", to: "proj", weight: 1 },
      { from: "proj", to: "contact", exit: "flow", weight: 0.75 },
      { from: "contact", to: "splash", exit: "match", weight: wSplash },
    ],
    { id: "bounce_prime" },
  );

  const [wElec, wHarm] = dyadicWeights([0.65, 0.35], 1);
  const wetCritSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "wet",
        "mana",
        "sensor",
        sensorParams({ kind: SENSOR_KIND.WET, radius: 1.8, threshold: 0.5, holdMode: 0, gain: 0.85 }),
      ),
      makeConceptNode("crit_e", "electricity", "emit", emitParams({ radius: 2.2, falloff: 1.1 })),
      makeConceptNode("crit_h", "cohesion", "emit", emitParams({ radius: 2.2, falloff: 1.1, sign: -1 })),
    ],
    [
      { from: "in", to: "wet", weight: 1 },
      { from: "wet", to: "crit_e", exit: "match", weight: wElec! },
      { from: "wet", to: "crit_h", exit: "match", weight: wHarm! },
    ],
    { id: "wet_crit" },
  );

  const wingPos = makeBoltSubgraph({
    subgraphName: "wing_pos",
    carrierMeasure: "electricity",
    speed: 12,
    duration: 0.45,
    gravity: 0,
    homing: 3.5,
    yaw: 0.55,
    suppressDefaultBurst: true,
  });
  const wingNeg = makeBoltSubgraph({
    subgraphName: "wing_neg",
    carrierMeasure: "electricity",
    speed: 12,
    duration: 0.45,
    gravity: 0,
    homing: 3.5,
    yaw: -0.55,
    suppressDefaultBurst: true,
  });

  const finaleSub = makeEmitLeafSubgraph(
    "storm_finale",
    "electricity",
    [eff("electricity", 0.5), eff("heat", 0.3), eff("kinetic", 0.2)],
    { radius: 3.5, falloff: 1.2, threshold: 30, leak: 0.4 },
  );

  return multiInstanceGraph({
    subgraphs: {
      bounce_prime: carrierSub,
      wet_crit: wetCritSub,
      wing_pos: wingPos,
      wing_neg: wingNeg,
      storm_finale: finaleSub,
    },
    instances: [
      { graph: "bounce_prime", name: "carrier" },
      { graph: "wet_crit", name: "crit" },
      { graph: "wing_pos", name: "wing_l" },
      { graph: "wing_neg", name: "wing_r" },
      { graph: "storm_finale", name: "finale" },
    ],
    channels: [
      { from: instEnd("carrier", "contact"), to: instEnd("crit", "in"), exit: "match", weight: wSense },
      { from: instEnd("carrier", "proj"), to: instEnd("wing_l", "in"), exit: "rest", weight: 0.5 },
      { from: instEnd("carrier", "proj"), to: instEnd("wing_r", "in"), exit: "rest", weight: 0.5 },
      { from: instEnd("wing_l", "proj"), to: instEnd("finale", "in"), exit: "rest", weight: 1 },
      { from: instEnd("wing_r", "proj"), to: instEnd("finale", "in"), exit: "rest", weight: 1 },
    ],
    id: "composed:bouncing-crit-relay-storm",
    doc: "5-stage stateful combo: bounce wet-prime + MATCH sensor(WET) crit + REST twin homing convergence",
  });
}

function buildAbyssal8StageCascade(): V1GraphDoc {
  const stageSpecs = [
    { count: 4, spread: 0.6 },
    { count: 4, spread: 0.8 },
    { count: 4, spread: 1.0 },
    { count: 4, spread: 1.2 },
    { count: 2, spread: 0.6 },
    { count: 2, spread: 0.6 },
    { count: 2, spread: 0.6 },
  ] as const;

  const subgraphs: Record<string, V1SubgraphDoc> = {};
  const instances: V1InstanceDoc[] = [];
  const channels: V1ChannelDoc[] = [];

  for (let i = 0; i < stageSpecs.length; i++) {
    const s = stageSpecs[i]!;
    const subKey = `fan_${s.count}_${Math.round(s.spread * 10)}`;
    if (!(subKey in subgraphs)) {
      subgraphs[subKey] = makeBoltSubgraph({
        subgraphName: subKey,
        carrierMeasure: "mana",
        speed: 14,
        duration: 0.16,
        gravity: 0,
        count: s.count,
        spread: s.spread,
        radius: 0.08,
        upkeepRate: 4,
        suppressDefaultBurst: true,
      });
    }
    instances.push({ graph: subKey, name: `stage_${i}` });
    if (i > 0) {
      channels.push({
        from: instEnd(`stage_${i - 1}`, "proj"),
        to: instEnd(`stage_${i}`, "in"),
        exit: "rest",
        weight: 1,
      });
    }
  }

  subgraphs.terminal_blast = makeEmitLeafSubgraph(
    "terminal_blast",
    "mana",
    [eff("kinetic", 0.5), eff("heat", 0.5)],
    { radius: 2.2 },
  );
  instances.push({ graph: "terminal_blast", name: "stage_7" });
  channels.push({
    from: instEnd("stage_6", "proj"),
    to: instEnd("stage_7", "in"),
    exit: "rest",
    weight: 1,
  });

  return multiInstanceGraph({
    subgraphs,
    instances,
    channels,
    id: "composed:abyssal-8-stage-cascade",
    doc: "8-stage fan-out cascade testing bounded limits and exact flux conservation",
  });
}

/* ========================================================================= */
/* B. 12 Brand-New High-Order OGMR v1.0.0 Compositions                       */
/* ========================================================================= */

/** 1. Finite internal bandwidth pipe (B=25) smoothing impulsive LIF bursts into a steady beam. */
function buildFinitePipeCapacitor(): V1GraphDoc {
  const [wHeat, wRad] = dyadicWeights([0.7, 0.3], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("heat", { name: "in" }),
    makeEntryNode("heat", { name: "lif_cap", threshold: 80 }),
    makeEntryNode("heat", { name: "pipe_out" }),
    makeConceptNode(
      "beam_heat",
      "heat",
      "emit",
      emitParams({
        radius: 0.55,
        shape: SHAPE.LINE,
        length: 14,
        upkeepRate: 0,
        falloff: 0.35,
        dirMode: DIR_MODE.FORWARD,
      }),
    ),
    makeConceptNode(
      "beam_rad",
      "radiance",
      "emit",
      emitParams({
        radius: 0.55,
        shape: SHAPE.LINE,
        length: 14,
        upkeepRate: 0,
        falloff: 0.35,
        dirMode: DIR_MODE.FORWARD,
      }),
    ),
  ];
  const channels: V1ChannelDoc[] = [
    { from: "in", to: "lif_cap", weight: 1 },
    // Finite internal bandwidth pipe (B = 25 units/s) converts impulsive LIF burst into steady beam!
    { from: "lif_cap", to: "pipe_out", weight: 1, bandwidth: 25 },
    { from: "pipe_out", to: "beam_heat", weight: wHeat! },
    { from: "pipe_out", to: "beam_rad", weight: wRad! },
  ];
  return directGraph(nodes, channels, {
    id: "composed:finite-pipe-capacitor",
    doc: "Finite internal bandwidth pipe (B=25) smoothing impulsive LIF(80) pulses into a steady continuous beam",
  });
}

/** 2. Single graph pairing a CONTINUOUS jet branch and a LIF-gated PULSE finisher on the same projectile concept. */
function buildDualModeFireLance(): V1GraphDoc {
  const [wJet, wLance] = dyadicBudgetPair(0.45, 1);
  const [wHeat, wKin] = dyadicWeights([0.65, 0.35], 1);

  const jetSub = makeSubgraph(
    [
      makeEntryNode("heat", { name: "in" }),
      makeConceptNode(
        "proj",
        "heat",
        "projectile",
        projectileParams({
          speed: 14,
          upkeepRate: 0, // CONTINUOUS mode (B_eff = +Inf)
          duration: 1.8,
          gravity: 0,
          radius: 0.32,
        }),
      ),
    ],
    [{ from: "in", to: "proj", weight: 1 }],
    { id: "continuous_jet" },
  );
  const lanceSub = makeSubgraph(
    [
      makeEntryNode("heat", { name: "in" }),
      makeEntryNode("heat", { name: "lif", threshold: 45 }),
      makeConceptNode(
        "proj",
        "heat",
        "projectile",
        projectileParams({
          speed: 30,
          upkeepRate: 10, // PULSE mode (B_eff = 10)
          duration: 1.5,
          gravity: 0.05,
          radius: 0.16,
        }),
      ),
      makeConceptNode("blast_heat", "heat", "emit", emitParams({ radius: 3.6, falloff: 1.1 })),
      makeConceptNode("blast_kin", "kinetic", "emit", emitParams({ radius: 3.6, falloff: 1.1 })),
    ],
    [
      { from: "in", to: "lif", weight: 1 },
      { from: "lif", to: "proj", weight: 1 },
      { from: "proj", to: "blast_heat", exit: "rest", weight: wHeat! },
      { from: "proj", to: "blast_kin", exit: "rest", weight: wKin! },
    ],
    { id: "pulse_lance" },
  );

  return multiInstanceGraph({
    subgraphs: { continuous_jet: jetSub, pulse_lance: lanceSub },
    nodes: [makeEntryNode("heat", { name: "in" })],
    instances: [
      { graph: "continuous_jet", name: "jet" },
      { graph: "pulse_lance", name: "lance" },
    ],
    channels: [
      { from: "in", to: instEnd("jet", "in"), weight: wJet },
      { from: "in", to: instEnd("lance", "in"), weight: wLance },
    ],
    id: "composed:dual-mode-fire-lance",
    doc: "Single graph pairing CONTINUOUS jet + LIF(45) PULSE finisher on the identical projectile concept via mixed glue node",
  });
}

/** 3. Beam splitter prism: mana -> 4-way exact dyadic split + Core APSP into heat/frost/electricity/radiance. */
function buildBeamSplitterPrism(): V1GraphDoc {
  const share = dyadicShare(1, 4);
  const measures = ["heat", "frost", "electricity", "radiance"] as const;
  const subgraphs: Record<string, V1SubgraphDoc> = {};
  const instances: V1InstanceDoc[] = [];
  const channels: V1ChannelDoc[] = [];

  for (const m of measures) {
    const subKey = `ray_${m}`;
    subgraphs[subKey] = makeSubgraph(
      [
        makeEntryNode(m, { name: "in" }),
        makeConceptNode(
          "ray",
          m,
          "emit",
          emitParams({
            radius: 0.45,
            shape: SHAPE.LINE,
            length: 13,
            upkeepRate: 30,
            falloff: 0.3,
            dirMode: DIR_MODE.FORWARD,
          }),
        ),
      ],
      [{ from: "in", to: "ray", weight: 1 }],
      { id: subKey },
    );
    instances.push({ graph: subKey, name: subKey });
    channels.push({
      from: "in",
      to: instEnd(subKey, "in"),
      weight: share,
    });
  }

  return multiInstanceGraph({
    subgraphs,
    nodes: [makeEntryNode("mana", { name: "in" })],
    instances,
    channels,
    id: "composed:beam-splitter-prism",
    doc: "Mana routed from a direct glue node through exact 1/4 dyadic split + Core APSP into 4 elemental spectral beams",
  });
}

/** 4. Contractive cyclic REST feedback loop (A <-> B, weight 0.45 each, finite B_eff) verified by Theorem 2. */
function buildContractiveEchoResonator(): V1GraphDoc {
  const [wEcho, wEmit] = dyadicBudgetPair(0.45, 1);

  const makeEchoSubgraph = (
    id: string,
    measure: "electricity" | "radiance",
    yaw: number,
  ): V1SubgraphDoc =>
    makeSubgraph(
      [
        makeEntryNode(measure, { name: "in" }),
        makeConceptNode(
          "echo",
          measure,
          "projectile",
          projectileParams({
            speed: 14,
            upkeepRate: 12,
            duration: 0.42,
            gravity: 0,
            radius: 0.12,
            yaw,
          }),
        ),
        makeConceptNode(
          "ring",
          measure,
          "emit",
          emitParams({ radius: 2.2, shape: SHAPE.SHELL, falloff: 0.6 }),
        ),
      ],
      [
        { from: "in", to: "echo", weight: 1 },
        { from: "echo", to: "ring", exit: "rest", weight: wEmit },
      ],
      { id },
    );

  const subgraphs: Record<string, V1SubgraphDoc> = {
    echo_a: makeEchoSubgraph("echo_a", "electricity", 0.35),
    echo_b: makeEchoSubgraph("echo_b", "radiance", -0.35),
  };

  return multiInstanceGraph({
    subgraphs,
    nodes: [makeEntryNode("mana", { name: "in" })],
    instances: [
      { graph: "echo_a", name: "a" },
      { graph: "echo_b", name: "b" },
    ],
    channels: [
      { from: "in", to: instEnd("a", "in"), weight: 1 },
      { from: instEnd("a", "echo"), to: instEnd("b", "in"), exit: "rest", weight: wEcho },
      { from: instEnd("b", "echo"), to: instEnd("a", "in"), exit: "rest", weight: wEcho },
    ],
    id: "composed:contractive-echo-resonator",
    doc: "Contractive cyclic REST feedback loop (A <-> B, weight 0.45 each, finite B_eff) verified by Core Theorem 2",
  });
}

/** 5. Sealed minefield network: 3 chained sensor(PROXIMITY, holdMode=1) B_eff=0 mines linked via MATCH cascade. */
function buildSealedMinefieldNetwork(): V1GraphDoc {
  const share = dyadicShare(1, 3);
  const [wBlastM, wChainM] = dyadicBudgetPair(0.5, 1);
  const [wKin, wHarm] = dyadicWeights([0.6, 0.4], wBlastM);
  const [wKinFull, wHarmFull] = dyadicWeights([0.6, 0.4], 1);

  const makeLob = (id: string, yaw: number): V1SubgraphDoc =>
    makeBoltSubgraph({
      subgraphName: id,
      carrierMeasure: "kinetic",
      speed: 8,
      duration: 0.55,
      gravity: 0.35,
      radius: 0.16,
      yaw,
      suppressDefaultBurst: true,
    });

  const makeMine = (id: string, isTail: boolean): V1SubgraphDoc =>
    makeSubgraph(
      [
        makeEntryNode("kinetic", { name: "in" }),
        makeConceptNode(
          "mine",
          "kinetic",
          "sensor",
          sensorParams({
            kind: SENSOR_KIND.PROXIMITY,
            radius: 3.0,
            threshold: 1,
            holdMode: 1, // B_eff = 0 sealed hold
            gain: 1,
          }),
        ),
        makeConceptNode("blast_k_m", "kinetic", "emit", emitParams({ radius: 3.4, falloff: 1.2 })),
        makeConceptNode("blast_h_m", "cohesion", "emit", emitParams({ radius: 3.4, falloff: 1.2, sign: -1 })),
        makeConceptNode("blast_k_r", "kinetic", "emit", emitParams({ radius: 3.4, falloff: 1.2 })),
        makeConceptNode("blast_h_r", "cohesion", "emit", emitParams({ radius: 3.4, falloff: 1.2, sign: -1 })),
      ],
      [
        { from: "in", to: "mine", weight: 1 },
        { from: "mine", to: "blast_k_m", exit: "match", weight: isTail ? wKinFull! : wKin! },
        { from: "mine", to: "blast_h_m", exit: "match", weight: isTail ? wHarmFull! : wHarm! },
        { from: "mine", to: "blast_k_r", exit: "rest", weight: wKinFull! },
        { from: "mine", to: "blast_h_r", exit: "rest", weight: wHarmFull! },
      ],
      { id },
    );

  const subgraphs: Record<string, V1SubgraphDoc> = {
    lob_l: makeLob("lob_l", -0.35),
    lob_c: makeLob("lob_c", 0),
    lob_r: makeLob("lob_r", 0.35),
    mine_relay: makeMine("mine_relay", false),
    mine_tail: makeMine("mine_tail", true),
  };

  return multiInstanceGraph({
    subgraphs,
    nodes: [makeEntryNode("kinetic", { name: "in" })],
    instances: [
      { graph: "lob_l", name: "lob_0" },
      { graph: "lob_c", name: "lob_1" },
      { graph: "lob_r", name: "lob_2" },
      { graph: "mine_relay", name: "mine_0" },
      { graph: "mine_relay", name: "mine_1" },
      { graph: "mine_tail", name: "mine_2" },
    ],
    channels: [
      { from: "in", to: instEnd("lob_0", "in"), weight: share },
      { from: "in", to: instEnd("lob_1", "in"), weight: share },
      { from: "in", to: instEnd("lob_2", "in"), weight: share },
      { from: instEnd("lob_0", "proj"), to: instEnd("mine_0", "in"), exit: "rest", weight: 1 },
      { from: instEnd("lob_1", "proj"), to: instEnd("mine_1", "in"), exit: "rest", weight: 1 },
      { from: instEnd("lob_2", "proj"), to: instEnd("mine_2", "in"), exit: "rest", weight: 1 },
      { from: instEnd("mine_0", "mine"), to: instEnd("mine_1", "in"), exit: "match", weight: wChainM },
      { from: instEnd("mine_1", "mine"), to: instEnd("mine_2", "in"), exit: "match", weight: wChainM },
    ],
    id: "composed:sealed-minefield-network",
    doc: "3 chained sensor(PROXIMITY, holdMode=1) sealed B_eff=0 mines linked via MATCH cascading detonation",
  });
}

/** 6. Shatter recoil aegis: modulate(shield) + FLOW healing trickle + REST kinetic counter-shockwave. */
function buildShatterRecoilAegis(): V1GraphDoc {
  const [wKin, wHarm] = dyadicWeights([0.7, 0.3], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("mana", { name: "in" }),
    makeConceptNode(
      "aegis",
      "shield",
      "modulate",
      modulateParams({
        kind: MOD_KIND.SHIELD,
        radius: 3.2,
        strength: 1.0,
        upkeepRate: 14,
        shatterRatio: 0.6,
      }),
    ),
    makeConceptNode(
      "heal_trickle",
      "healing",
      "emit",
      emitParams({ radius: 3.2, shape: SHAPE.SPHERE, upkeepRate: 0, falloff: 0.3 }),
    ),
    makeConceptNode(
      "recoil_kin",
      "kinetic",
      "emit",
      emitParams({ radius: 4.0, shape: SHAPE.SHELL, falloff: 1.1, dirMode: DIR_MODE.RADIAL }),
    ),
    makeConceptNode(
      "recoil_harm",
      "cohesion",
      "emit",
      emitParams({ radius: 4.0, shape: SHAPE.SHELL, falloff: 1.1, sign: -1, dirMode: DIR_MODE.RADIAL }),
    ),
  ];
  const channels: V1ChannelDoc[] = [
    { from: "in", to: "aegis", weight: 1 },
    { from: "aegis", to: "heal_trickle", exit: "flow", weight: 0.4 },
    { from: "aegis", to: "recoil_kin", exit: "rest", weight: wKin! },
    { from: "aegis", to: "recoil_harm", exit: "rest", weight: wHarm! },
  ];
  return directGraph(nodes, channels, {
    id: "composed:shatter-recoil-aegis",
    doc: "modulate(shield) with FLOW healing trickle and REST kinetic shatter counter-shockwave",
  });
}

/** 7. Wet-crit lightning storm: fast water-dousing projectile -> douse + delay(0.15) -> sensor(WET) -> MATCH forked chain lightning + REST splash. */
function buildWetCritLightningStorm(): V1GraphDoc {
  const [wDouse, wTrigger] = dyadicBudgetPair(0.35, 1);

  const lobSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "proj",
        "liquid",
        "projectile",
        projectileParams({
          speed: 22,
          duration: 0.7,
          gravity: 0.08,
          radius: 0.14,
          upkeepRate: 4,
        }),
      ),
      makeConceptNode(
        "douse",
        "liquid",
        "emit",
        emitParams({ radius: 5.0, falloff: 0.4 }),
      ),
    ],
    [
      { from: "in", to: "proj", weight: 1 },
      { from: "proj", to: "douse", exit: "rest", weight: wDouse },
    ],
    { id: "water_lob" },
  );

  const sensorSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode("settle", "mana", "delay", delayParams({ duration: 0.15, radius: 1.0 })),
      makeConceptNode(
        "wet",
        "mana",
        "sensor",
        sensorParams({ kind: SENSOR_KIND.WET, radius: 5.5, threshold: 0.5, holdMode: 0, gain: 0.85 }),
      ),
      makeConceptNode("splash", "kinetic", "emit", emitParams({ radius: 3.5, falloff: 0.6 })),
    ],
    [
      { from: "in", to: "settle", weight: 1 },
      { from: "settle", to: "wet", exit: "rest", weight: 1 },
      { from: "wet", to: "splash", exit: "rest", weight: 1 },
    ],
    { id: "wet_trigger" },
  );

  const boltLeft = makeBoltSubgraph({
    subgraphName: "chain_bolt_l",
    carrierMeasure: "electricity",
    speed: 34,
    duration: 1.4,
    gravity: 0,
    pierce: 3,
    homing: 4,
    yaw: -0.25,
    contactHit: { effects: [eff("electricity", 0.75), eff("kinetic", 0.25)], radius: 1.4 },
    pierceSelfLoop: { weight: 0.8 },
    endBurst: { effects: [eff("electricity", 1)], radius: 1.5 },
  });
  const boltRight = makeBoltSubgraph({
    subgraphName: "chain_bolt_r",
    carrierMeasure: "electricity",
    speed: 34,
    duration: 1.4,
    gravity: 0,
    pierce: 3,
    homing: 4,
    yaw: 0.25,
    contactHit: { effects: [eff("electricity", 0.75), eff("kinetic", 0.25)], radius: 1.4 },
    pierceSelfLoop: { weight: 0.8 },
    endBurst: { effects: [eff("electricity", 1)], radius: 1.5 },
  });

  return multiInstanceGraph({
    subgraphs: {
      water_lob: lobSub,
      wet_trigger: sensorSub,
      chain_bolt_l: boltLeft,
      chain_bolt_r: boltRight,
    },
    instances: [
      { graph: "water_lob", name: "lob" },
      { graph: "wet_trigger", name: "sensor" },
      { graph: "chain_bolt_l", name: "fork_l" },
      { graph: "chain_bolt_r", name: "fork_r" },
    ],
    channels: [
      { from: instEnd("lob", "proj"), to: instEnd("sensor", "in"), exit: "rest", weight: wTrigger },
      { from: instEnd("sensor", "wet"), to: instEnd("fork_l", "in"), exit: "match", weight: 0.5 },
      { from: instEnd("sensor", "wet"), to: instEnd("fork_r", "in"), exit: "match", weight: 0.5 },
    ],
    id: "composed:wet-crit-lightning-storm",
    doc: "Fast water-dousing lob -> liquid splash + delay(0.15) -> sensor(WET) -> MATCH forked chain lightning + REST kinetic splash",
  });
}

/** 8. Orbiting frost battery: slow fire carrier -> FLOW orbiting frost + finite-bandwidth LIF thermal nova. */
function buildOrbitingFrostBattery(): V1GraphDoc {
  const [wHeat, wKin] = dyadicWeights([0.7, 0.3], 1);
  const carrierSub = makeSubgraph(
    [
      makeEntryNode("heat", { name: "in" }),
      makeConceptNode(
        "proj",
        "heat",
        "projectile",
        projectileParams({
          speed: 7,
          upkeepRate: 18,
          duration: 3.4,
          gravity: 0.02,
          radius: 0.22,
        }),
      ),
      makeConceptNode(
        "orbit",
        "frost",
        "periodic",
        periodicParams({ rate: 28, cooldown: 0.25, radius: 2.2, sweepRate: 4.2, orbitMode: 1 }),
      ),
      makeConceptNode("sat_m", "frost", "emit", emitParams({ radius: 1.3, falloff: 0.9 })),
      makeConceptNode("sat_r", "frost", "emit", emitParams({ radius: 1.3, falloff: 0.9 })),
    ],
    [
      { from: "in", to: "proj", weight: 1 },
      { from: "proj", to: "orbit", exit: "flow", weight: 0.5 },
      { from: "orbit", to: "sat_m", exit: "match", weight: 1 },
      { from: "orbit", to: "sat_r", exit: "rest", weight: 1 },
    ],
    { id: "frost_orbit_carrier" },
  );

  const novaSub = makeSubgraph(
    [
      makeEntryNode("heat", { name: "lif_nova", threshold: 50 }),
      makeConceptNode("nova_heat", "heat", "emit", emitParams({ radius: 4.4, falloff: 1.0 })),
      makeConceptNode("nova_kin", "kinetic", "emit", emitParams({ radius: 4.4, falloff: 1.0 })),
    ],
    [
      { from: "lif_nova", to: "nova_heat", weight: wHeat! },
      { from: "lif_nova", to: "nova_kin", weight: wKin! },
    ],
    { id: "thermal_nova" },
  );

  return multiInstanceGraph({
    subgraphs: { frost_orbit_carrier: carrierSub, thermal_nova: novaSub },
    instances: [
      { graph: "frost_orbit_carrier", name: "carrier" },
      { graph: "thermal_nova", name: "nova" },
    ],
    channels: [
      {
        from: instEnd("carrier", "proj"),
        to: instEnd("nova", "lif_nova"),
        exit: "rest",
        weight: 1,
        bandwidth: 20, // Finite bandwidth choke metering thermal discharge into the LIF nova
      },
    ],
    id: "composed:orbiting-frost-battery",
    doc: "Slow fire carrier feeding a FLOW orbiting frost satellite + finite-bandwidth (B=20) LIF thermal nova",
  });
}

/** 9. Leaky LIF metronome: finite-bandwidth trickle feeding LIF(threshold=40, leak=2) rhythmic forward beam pulses. */
function buildLeakyLifMetronome(): V1GraphDoc {
  // Steady-state LIF equilibrium is B / leak; B=100 > leak*threshold = 2*40 = 80 produces rhythmic pulses every ~0.805s!
  const [wKin, wRad] = dyadicWeights([0.6, 0.4], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("mana", { name: "in" }),
    makeEntryNode("mana", { name: "metronome_lif", threshold: 40, leak: 2 }),
    makeConceptNode(
      "pulse_kin",
      "kinetic",
      "emit",
      emitParams({
        radius: 0.85,
        shape: SHAPE.LINE,
        length: 15,
        falloff: 0.4,
        dirMode: DIR_MODE.FORWARD,
      }),
    ),
    makeConceptNode(
      "pulse_rad",
      "radiance",
      "emit",
      emitParams({
        radius: 0.85,
        shape: SHAPE.LINE,
        length: 15,
        falloff: 0.4,
        dirMode: DIR_MODE.FORWARD,
      }),
    ),
  ];
  const channels: V1ChannelDoc[] = [
    { from: "in", to: "metronome_lif", weight: 1, bandwidth: 100 },
    { from: "metronome_lif", to: "pulse_kin", weight: wKin! },
    { from: "metronome_lif", to: "pulse_rad", weight: wRad! },
  ];
  return directGraph(nodes, channels, {
    id: "composed:leaky-lif-metronome",
    doc: "Finite-bandwidth pipe (B=100) feeding leaky LIF(theta=40, lambda=2) rhythmic 15m LINE beam pulses",
  });
}

/** 10. Three-world alchemical chain: heat (physical) -> spirit/omen (occult) -> rumor/fear (social). */
function buildThreeWorldAlchemicalChain(): V1GraphDoc {
  const [wPhysBurst, wToOccult] = dyadicBudgetPair(0.3, 1);
  const physSub = makeBoltSubgraph({
    subgraphName: "alch_physical",
    entryMeasure: "heat",
    carrierMeasure: "heat",
    speed: 14,
    duration: 0.65,
    gravity: 0.08,
    endBurst: { effects: [eff("heat", 0.7), eff("radiance", 0.3)], weight: wPhysBurst, radius: 2.0 },
  });

  const [wSpirit, wOmen] = dyadicWeights([0.5, 0.5], 1);
  const occSub = makeSubgraph(
    [
      makeEntryNode("spirit", { name: "in" }),
      makeConceptNode(
        "rite",
        "omen",
        "thread",
        threadParams({ hops: 3, hopDelay: 0.35, minWeight: 0.2, stealth: 0.4, echo: 0.45, scopeMode: THREAD_SCOPE.BLOODLINE }),
      ),
      makeConceptNode("s_emit", "spirit", "emit", emitParams({ radius: 1.2, shape: SHAPE.POINT })),
      makeConceptNode("o_emit", "omen", "emit", emitParams({ radius: 1.2, shape: SHAPE.POINT })),
    ],
    [
      { from: "in", to: "rite", weight: 1 },
      { from: "rite", to: "s_emit", exit: "match", weight: wSpirit! },
      { from: "rite", to: "o_emit", exit: "match", weight: wOmen! },
    ],
    { id: "alch_occult" },
  );

  const [wRumor, wFear] = dyadicWeights([0.55, 0.45], 1);
  const socSub = makeSubgraph(
    [
      makeEntryNode("rumor", { name: "in" }),
      makeConceptNode(
        "gossip",
        "rumor",
        "thread",
        threadParams({ hops: 4, hopDelay: 0.4, minWeight: 0.25, echo: 0.35, scopeMode: THREAD_SCOPE.HOPS }),
      ),
      makeConceptNode("r_hop", "rumor", "emit", emitParams({ radius: 1.0, shape: SHAPE.POINT })),
      makeConceptNode("f_hop", "fear", "emit", emitParams({ radius: 1.0, shape: SHAPE.POINT })),
      makeConceptNode("r_end", "rumor", "emit", emitParams({ radius: 2.2, shape: SHAPE.SPHERE })),
      makeConceptNode("f_end", "fear", "emit", emitParams({ radius: 2.2, shape: SHAPE.SPHERE })),
    ],
    [
      { from: "in", to: "gossip", weight: 1 },
      { from: "gossip", to: "r_hop", exit: "match", weight: wRumor! },
      { from: "gossip", to: "f_hop", exit: "match", weight: wFear! },
      { from: "gossip", to: "r_end", exit: "rest", weight: wRumor! },
      { from: "gossip", to: "f_end", exit: "rest", weight: wFear! },
    ],
    { id: "alch_social" },
  );

  return chainSubgraphs(
    [
      { subgraphName: "alch_physical", subgraph: physSub, instanceName: "physical", exit: "rest", weight: wToOccult },
      { subgraphName: "alch_occult", subgraph: occSub, instanceName: "occult", exitNode: "rite", exit: "rest", weight: 1 },
      { subgraphName: "alch_social", subgraph: socSub, instanceName: "social" },
    ],
    {
      id: "composed:three-world-alchemical-chain",
      doc: "Cross-domain APSP chain: heat (physical) -> spirit/omen (occult) -> rumor/fear (social)",
    },
  );
}

/** 11. Coincidence dual ritual: 2-source leaky LIF coincidence gate exercising mergeLoci on synchronized arrival. */
function buildCoincidenceDualRitual(): V1GraphDoc {
  return makeCoincidenceGraph({
    id: "composed:coincidence-dual-ritual",
    doc: "2-source leaky LIF(50, leak=0.5) coincidence gate requiring synchronized heat + frost arrival (mergeLoci)",
    sources: [
      {
        name: "ritual_heat",
        measure: "heat",
        carrier: {
          kind: "projectile",
          speed: 14,
          duration: 0.9,
          gravity: 0,
          homing: 3.5,
          yaw: 0.55,
          upkeepRate: 4,
        },
      },
      {
        name: "ritual_frost",
        measure: "frost",
        carrier: {
          kind: "projectile",
          speed: 14,
          duration: 0.9,
          gravity: 0,
          homing: 3.5,
          yaw: -0.55,
          upkeepRate: 4,
        },
      },
    ],
    gateMeasure: "mana",
    threshold: 50,
    leak: 0.5,
    effects: [eff("kinetic", 0.5), eff("radiance", 0.3), harmEff(0.2)],
    burstRadius: 4.5,
  });
}

/** 12. Vortex implosion cascade: inward modulate(gravity) pull + delay(0.6) sealed hold + radial implosion burst. */
function buildVortexImplosionCascade(): V1GraphDoc {
  const [wGrav, wDelay] = dyadicBudgetPair(0.35, 1);
  const [wKin, wHeat] = dyadicWeights([0.55, 0.45], 1);

  const nodes: V1NodeDoc[] = [
    makeEntryNode("mana", { name: "in" }),
    makeConceptNode(
      "lob",
      "mana",
      "projectile",
      projectileParams({ speed: 12, duration: 0.55, gravity: 0.25, radius: 0.16, upkeepRate: 6 }),
    ),
    makeConceptNode(
      "gravity_pull",
      "mana",
      "modulate",
      modulateParams({ kind: MOD_KIND.GRAVITY, radius: 5.0, strength: 1.5, upkeepRate: 24 }),
    ),
    makeConceptNode(
      "hold",
      "mana",
      "delay",
      delayParams({ duration: 0.6, radius: 4.5 }),
    ),
    makeConceptNode(
      "implode_kin",
      "kinetic",
      "emit",
      emitParams({ radius: 4.8, shape: SHAPE.SPHERE, falloff: 1.1, dirMode: DIR_MODE.RADIAL }),
    ),
    makeConceptNode(
      "implode_heat",
      "heat",
      "emit",
      emitParams({ radius: 4.8, shape: SHAPE.SPHERE, falloff: 1.1, dirMode: DIR_MODE.RADIAL }),
    ),
  ];

  const channels: V1ChannelDoc[] = [
    { from: "in", to: "lob", weight: 1 },
    { from: "lob", to: "gravity_pull", exit: "rest", weight: wGrav },
    { from: "lob", to: "hold", exit: "rest", weight: wDelay },
    { from: "hold", to: "implode_kin", exit: "rest", weight: wKin! },
    { from: "hold", to: "implode_heat", exit: "rest", weight: wHeat! },
  ];

  return directGraph(nodes, channels, {
    id: "composed:vortex-implosion-cascade",
    doc: "Inward modulate(GRAVITY) pull + delay(0.6) sealed hold + radial kinetic+heat implosion burst",
  });
}

/* ========================================================================= */
/* Exported 25 Multi-Subgraph Compositions                                   */
/* ========================================================================= */

export const COMPOSED_PRESETS: readonly PresetEntry[] = [
  // ---- 12 Brand-New High-Order OGMR v1.0.0 Compositions ----
  {
    id: "composed:finite-pipe-capacitor",
    kind: "composed",
    title: "finite-pipe-capacitor",
    what: "Finite internal bandwidth pipe (B=25) smoothing impulsive LIF(80) bursts into a steady continuous beam",
    domain: "spatial",
    group: "composed",
    technique: "IN -> LIF(80) --B=25--> emit(LINE, heat+radiance)",
    featured: true,
    graph: buildFinitePipeCapacitor,
  },
  {
    id: "composed:dual-mode-fire-lance",
    kind: "composed",
    title: "dual-mode-fire-lance",
    what: "Single graph pairing a CONTINUOUS jet branch and a LIF-gated PULSE finisher on the identical projectile concept",
    domain: "spatial",
    group: "composed",
    technique: "FlowKind.CONTINUOUS jet + LIF(45) FlowKind.PULSE lance on 1 concept",
    featured: true,
    graph: buildDualModeFireLance,
  },
  {
    id: "composed:beam-splitter-prism",
    kind: "composed",
    title: "beam-splitter-prism",
    what: "Mana routed through a 4-way exact dyadic split + Core APSP conversions into heat, frost, electricity, and radiance beams",
    domain: "spatial",
    group: "composed",
    technique: "dyadicShare(1,4) + Core APSP into 4 spectral line beams",
    featured: true,
    graph: buildBeamSplitterPrism,
  },
  {
    id: "composed:contractive-echo-resonator",
    kind: "composed",
    title: "contractive-echo-resonator",
    what: "Genuine contractive cyclic REST feedback loop (A <-> B, weight 0.45 each, finite B_eff) verified by Core Theorem 2",
    domain: "spatial",
    group: "composed",
    technique: "Cyclic REST echo A <-> B (w=0.45) + 0.55 spectral ring release",
    featured: true,
    graph: buildContractiveEchoResonator,
  },
  {
    id: "composed:sealed-minefield-network",
    kind: "composed",
    title: "sealed-minefield-network",
    what: "Three chained sensor(PROXIMITY, holdMode=1) sealed B_eff=0 mines linked via MATCH cascading detonation",
    domain: "spatial",
    group: "composed",
    technique: "3x sealed sensor(holdMode=1) chained via MATCH cascade",
    featured: true,
    graph: buildSealedMinefieldNetwork,
  },
  {
    id: "composed:shatter-recoil-aegis",
    kind: "composed",
    title: "shatter-recoil-aegis",
    what: "modulate(shield) with continuous FLOW healing trickle plus REST kinetic counter-shockwave upon shatter",
    domain: "spatial",
    group: "composed",
    technique: "modulate(SHIELD) --FLOW--> healing + --REST--> kinetic shatter nova",
    featured: true,
    graph: buildShatterRecoilAegis,
  },
  {
    id: "composed:wet-crit-lightning-storm",
    kind: "composed",
    title: "wet-crit-lightning-storm",
    what: "Fast water-dousing lob -> liquid splash + delay(0.15) -> sensor(WET) -> MATCH forked chain lightning + REST kinetic splash",
    domain: "spatial",
    group: "composed",
    technique: "water lob -> douse + delay(0.15) -> sensor(WET) -> MATCH 2x piercing chain lightning",
    featured: true,
    graph: buildWetCritLightningStorm,
  },
  {
    id: "composed:orbiting-frost-battery",
    kind: "composed",
    title: "orbiting-frost-battery",
    what: "Slow high-inertia fire carrier feeding a FLOW orbiting frost satellite + finite-bandwidth (B=20) LIF thermal nova",
    domain: "spatial",
    group: "composed",
    technique: "FLOW orbitMode=1 frost satellite + REST(B=20) -> LIF(50) thermal nova",
    featured: true,
    graph: buildOrbitingFrostBattery,
  },
  {
    id: "composed:leaky-lif-metronome",
    kind: "composed",
    title: "leaky-lif-metronome",
    what: "Finite-bandwidth pipe (B=100) feeding a leaky LIF(threshold=40, leak=2) rhythmic 15m beam pulse generator",
    domain: "spatial",
    group: "composed",
    technique: "B=100 pipe -> LIF(theta=40, lambda=2) rhythmic 15m LINE beam pulses",
    featured: true,
    graph: buildLeakyLifMetronome,
  },
  {
    id: "composed:three-world-alchemical-chain",
    kind: "composed",
    title: "three-world-alchemical-chain",
    what: "Cross-domain heat (physical) -> spirit/omen (occult) -> rumor/fear (social) chained natively via Core APSP",
    domain: "cross",
    group: "composed",
    technique: "3-domain native APSP chain (physical -> occult -> social)",
    featured: true,
    graph: buildThreeWorldAlchemicalChain,
  },
  {
    id: "composed:coincidence-dual-ritual",
    kind: "composed",
    title: "coincidence-dual-ritual",
    what: "2-source leaky LIF(50, leak=0.5) coincidence gate requiring synchronized dual heat + frost arrival (mergeLoci)",
    domain: "spatial",
    group: "composed",
    technique: "2-entry homing heat + frost wings -> leaky LIF mergeLoci surge",
    featured: true,
    graph: buildCoincidenceDualRitual,
  },
  {
    id: "composed:vortex-implosion-cascade",
    kind: "composed",
    title: "vortex-implosion-cascade",
    what: "Inward modulate(gravity) pull paired with a delay(0.6) sealed hold and radial kinetic + heat implosion burst",
    domain: "spatial",
    group: "composed",
    technique: "modulate(GRAVITY, +1.5) + delay(0.6) -> REST radial implosion",
    featured: true,
    graph: buildVortexImplosionCascade,
  },

  // ---- 13 Migrated Legacy Multi-Instance Compositions ----
  {
    id: "composed:zigzag-chain",
    kind: "composed",
    title: "zigzag-chain",
    what: "A bolt that zig-zags through 12 turns sparking at each, sharing only 4 canonical hop subgraphs across 12 instances",
    domain: "spatial",
    group: "composed",
    technique: "12 instances reusing 4 hop subgraphs + terminal finale burst",
    graph: buildZigzagChain,
  },
  {
    id: "composed:cascade",
    kind: "composed",
    title: "cascade",
    what: "A shot that splits in three and each branch in three again (1 -> 3 -> 9 via 2-level nested subgraphs)",
    domain: "spatial",
    group: "composed",
    technique: "2-level recursive nested subgraphs with exact dyadicShare(1,3) splits",
    graph: buildCascade,
  },
  {
    id: "composed:pincer",
    kind: "composed",
    title: "pincer",
    what: "Two wide homing wings curve around targets and converge onto a leaky LIF coincidence gate for one pooled blast",
    domain: "spatial",
    group: "composed",
    technique: "2 homing wings -> leaky LIF coincidence convergence",
    graph: buildPincer,
  },
  {
    id: "composed:two-families",
    kind: "composed",
    title: "two-families",
    what: "A heat bolt whose REST impact unleashes a 6-shard rubble-breaking kinetic/cohesion fragmentation volley",
    domain: "spatial",
    group: "composed",
    technique: "2-instance heat -> kinetic/cohesion APSP fragmentation relay",
    graph: buildTwoFamilies,
  },
  {
    id: "composed:three-family-ritual",
    kind: "composed",
    title: "three-family-ritual",
    what: "A physical flare awakens an occult bloodline omen thread that erupts into a 0D social panic wave",
    domain: "cross",
    group: "composed",
    technique: "3-stage cross-domain chain running across spatial and 0D worlds",
    graph: buildThreeFamilyRitual,
  },
  {
    id: "composed:fractal-reuse",
    kind: "composed",
    title: "fractal-reuse",
    what: "A 7-instance depth-3 binary branching tree instantiated entirely from ONE shared subgraph",
    domain: "spatial",
    group: "composed",
    technique: "1 subgraph instantiated 7 times into a binary tree",
    graph: buildFractalReuse,
  },
  {
    id: "composed:generated-payloads",
    kind: "composed",
    title: "generated-payloads",
    what: "A lobbed canister fanning out into 4 parametric family-interpolated payload subgraphs across heat, kinetic, liquid, and solid",
    domain: "spatial",
    group: "composed",
    technique: "Lobbed canister -> 4 parametric family-interpolated subgraphs",
    graph: buildParametricFamilyCanister,
  },
  {
    id: "composed:orbiting-turret-carrier",
    kind: "composed",
    title: "orbiting-turret-carrier",
    what: "A flying homing carrier towing a live FLOW periodic sweeping turret that fires 3-shot radial plasma bolts along its flight",
    domain: "spatial",
    group: "composed",
    technique: "carrier --FLOW--> periodic(sweepRate=2.8) --MATCH/REST--> 3-shot plasma",
    graph: buildOrbitingTurretCarrier,
  },
  {
    id: "composed:quad-family-convergence",
    kind: "composed",
    title: "quad-family-convergence",
    what: "4-domain diamond (elemental wand -> structural shards + occult bloodline thread -> leaky LIF -> social rumor/fear wave)",
    domain: "cross",
    group: "composed",
    technique: "4-domain diamond with APSP conversions and LIF convergence",
    graph: buildQuadFamilyConvergence,
  },
  {
    id: "composed:multi-wave-resonance",
    kind: "composed",
    title: "multi-wave-resonance",
    what: "Two phase-shifted periodic beacons synchronizing repeatedly across a leaky LIF barrier into pulsing shockwaves",
    domain: "spatial",
    group: "composed",
    technique: "2 phase-shifted periodic beacons -> leaky LIF resonance barrier",
    graph: buildMultiWaveResonance,
  },
  {
    id: "composed:living-black-hole-cascade",
    kind: "composed",
    title: "living-black-hole-cascade",
    what: "A slow piercing singularity carrying a live FLOW anti-gravity field and periodic vortex pulses, ending in a delayed supernova",
    domain: "spatial",
    group: "composed",
    technique: "singularity FLOW (anti-gravity + periodic vortex) + REST delayed supernova",
    graph: buildLivingBlackHoleCascade,
  },
  {
    id: "composed:bouncing-crit-relay-storm",
    kind: "composed",
    title: "bouncing-crit-relay-storm",
    what: "A bouncing carrier splashing water and triggering sensor(WET) shock crits on MATCH, splitting on REST into a converging finale",
    domain: "spatial",
    group: "composed",
    technique: "5-stage stateful bounce wet-prime + sensor(WET) crit + twin homing LIF finale",
    graph: buildBouncingCritRelayStorm,
  },
  {
    id: "composed:abyssal-8-stage-cascade",
    kind: "composed",
    title: "abyssal-8-stage-cascade",
    what: "8-stage exponential fan-out stress cascade (4 -> 16 -> 64 -> 256 carriers) verifying bounded limits and exact conservation",
    domain: "spatial",
    group: "composed",
    technique: "8-stage multi-instance REST cascade with subgraph deduplication",
    graph: buildAbyssal8StageCascade,
  },
];
