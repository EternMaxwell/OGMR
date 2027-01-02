/**
 * High-Order Composed OGMR v1.0.0 Presets (`examples/ts/presets/composed.ts`).
 *
 * 28 modular multi-subgraph architectures over the layered `ogmr.physical.v1`
 * and `ogmr.alchemy.v1` lexicons exercising OGMR v1.0.0's deepest structural
 * capabilities:
 * - Recursive 2-level and 3-level nested `subgraphs` and multi-instance reuse;
 * - Finite-bandwidth internal pipes (`bandwidth`) smoothing impulsive or
 *   continuous streams into leaky integrate-and-fire (`LIF`) metronomes and
 *   capacitors;
 * - `FlowKind.PULSE` vs `FlowKind.CONTINUOUS` duality sharing a nested subgraph;
 * - Contractive cyclic `REST` feedback resonators verified by Core Theorem 2;
 * - Sealed `B_eff = 0` sensor networks (`sense_hostile`, `sense_substance`,
 *   `sense_ally`, `sense_vitality`, `sense_motion`) with clean `Cancel` refunds;
 * - Reversible `barrier` shatter recoil (`BY_WORLD` unsealing to `REST`);
 * - Multi-entry dual-measure coincidence `mergeLoci` gates (`entryCount = 2`);
 * - Full `FLOW` + `MATCH` + `REST` conservation across `orbit`, `boomerang`,
 *   `chain`, `wave`, `scatter`, `raycast`, `bind_caster`, `bind_surface`,
 *   `tether`, `teleport`, `swap`, `excavate`, `dispel`, and alchemical
 *   `imbue` / `catalyze` / `transmute` / `distill` / `alloy` pipelines.
 */
import {
  composedGraph,
  dyadicBudgetPair,
  dyadicShare,
  dyadicWeights,
  instEnd,
  makeChannel,
  makeConceptNode,
  makeEntryNode,
  makeLifNode,
  makeSubgraph,
} from "./builders.ts";
import { ALCHEMY_LEXICON_ID, PHYSICAL_LEXICON_ID } from "./lexicon.ts";
import type {
  PresetEntry,
  V1ChannelDoc,
  V1GraphDoc,
  V1InstanceDoc,
  V1NodeDoc,
  V1SubgraphDoc,
} from "./types.ts";

/* ========================================================================= */
/* A. 16 Flagship High-Order OGMR v1.0.0 Composed Architectures              */
/* ========================================================================= */

/** 1. Finite internal bandwidth pipe (B=450) charging a fast-draining LIF capacitor into piercing kinetic lances. */
function buildFinitePipeCapacitor(): V1GraphDoc {
  const [wKin, wDmg] = dyadicBudgetPair(0.55, 1);
  const lanceCap = makeSubgraph(
    [
      makeLifNode("lif", "kinetic", 18, 7.5),
      makeConceptNode(
        "proj",
        "projectile",
        { speed: 44, gravity: 0, pierce: 3, radius: 0.18 },
        "kinetic",
      ),
      makeConceptNode("wake", "manifest", { rate: 18 }, "kinetic"),
      makeConceptNode("impact", "area_polygon", { sides: 0, radius: 2.4 }, "kinetic"),
      makeConceptNode("hit_kin", "manifest", { rate: 0 }, "kinetic"),
      makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("end_shock", "manifest", { rate: 0 }, "kinetic"),
    ],
    [
      makeChannel("lif", "proj", { weight: 1 }),
      makeChannel("proj", "wake", { exit: "flow", weight: 0.2 }),
      makeChannel("proj", "impact", { exit: "match", weight: 1 }),
      makeChannel("impact", "hit_kin", { exit: "flow", weight: wKin }),
      makeChannel("impact", "hit_dmg", { exit: "flow", weight: wDmg }),
      makeChannel("proj", "end_shock", { exit: "rest", weight: 1 }),
    ],
    { id: "lance_capacitor" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { lance_capacitor: lanceCap },
    [makeEntryNode("in", "mana")],
    [{ graph: "lance_capacitor", name: "cap" }],
    [makeChannel("in", instEnd("cap", "lif"), { weight: 1, bandwidth: 450 })],
    "composed:finite-pipe-capacitor",
    "Finite internal bandwidth pipe (B=450) charging a fast-draining LIF(18, leak=7.5) capacitor into piercing kinetic lances",
  );
}

/** 2. PULSE fireball + CONTINUOUS flame beam instantiated from ONE nested carrier subgraph. */
function buildDualModeFireLance(): V1GraphDoc {
  const [wStream, wPulse] = dyadicBudgetPair(0.45, 1);
  const [wHeat, wDmg] = dyadicBudgetPair(0.7, 1);

  const firePayload = makeSubgraph(
    [
      makeEntryNode("in", "heat"),
      makeConceptNode("zone", "area_polygon", { sides: 0, radius: 2.8 }, "heat"),
      makeConceptNode("burn", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("scorch", "manifest", { rate: 0 }, "damage"),
    ],
    [
      makeChannel("in", "zone", { weight: 1 }),
      makeChannel("zone", "burn", { exit: "flow", weight: wHeat }),
      makeChannel("zone", "scorch", { exit: "flow", weight: wDmg }),
    ],
    { id: "fire_payload" },
  );

  const fireCarrier = makeSubgraph(
    [
      makeEntryNode("in", "heat"),
      makeConceptNode("proj", "projectile", { speed: 26, gravity: 0, radius: 0.22 }, "heat"),
      makeConceptNode("glow", "manifest", { rate: 16 }, "radiance"),
      makeConceptNode("ember", "manifest", { rate: 0 }, "heat"),
    ],
    [
      makeChannel("in", "proj", { weight: 1 }),
      makeChannel("proj", "glow", { exit: "flow", weight: 0.25 }),
      makeChannel("proj", instEnd("pay", "in"), { exit: "match", weight: 1 }),
      makeChannel("proj", "ember", { exit: "rest", weight: 1 }),
    ],
    {
      id: "fire_carrier",
      subgraphs: { fire_payload: firePayload },
      instances: [{ graph: "fire_payload", name: "pay" }],
    },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { fire_carrier: fireCarrier },
    [makeEntryNode("in", "heat"), makeLifNode("pulse_lif", "heat", 52, 0)],
    [
      { graph: "fire_carrier", name: "stream_lance" },
      { graph: "fire_carrier", name: "pulse_ball" },
    ],
    [
      makeChannel("in", instEnd("stream_lance", "in"), { weight: wStream }),
      makeChannel("in", "pulse_lif", { weight: wPulse }),
      makeChannel("pulse_lif", instEnd("pulse_ball", "in"), { weight: 1 }),
    ],
    "composed:dual-mode-fire-lance",
    "CONTINUOUS flame stream and LIF-pulsed fireball sharing one nested projectile-payload subgraph",
  );
}

/** 3. scatter(3) beam-splitter prism driving 1 shared nested bouncing prism_arm instance. */
function buildBeamSplitterPrism(): V1GraphDoc {
  const third = dyadicShare(1, 3);
  const spectralTip = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("ring", "area_ring", { innerRadius: 0.5, outerRadius: 2.4 }, "mana"),
      makeConceptNode("hit_heat", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("hit_frost", "manifest", { rate: 0 }, "frost"),
      makeConceptNode("hit_elec", "manifest", { rate: 0 }, "electric"),
    ],
    [
      makeChannel("in", "ring", { weight: 1 }),
      makeChannel("ring", "hit_heat", { exit: "flow", weight: third }),
      makeChannel("ring", "hit_frost", { exit: "flow", weight: third }),
      makeChannel("ring", "hit_elec", { exit: "flow", weight: third }),
    ],
    { id: "spectral_tip" },
  );

  const prismArm = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode(
        "beam",
        "projectile",
        { speed: 34, gravity: 0, bounce: 2, radius: 0.18 },
        "mana",
      ),
      makeConceptNode("trail", "manifest", { rate: 14 }, "radiance"),
      makeConceptNode("end", "manifest", { rate: 0 }, "radiance"),
    ],
    [
      makeChannel("in", "beam", { weight: 1 }),
      makeChannel("beam", "trail", { exit: "flow", weight: 0.2 }),
      makeChannel("beam", instEnd("tip", "in"), { exit: "match", weight: 1 }),
      makeChannel("beam", "end", { exit: "rest", weight: 1 }),
    ],
    {
      id: "prism_arm",
      subgraphs: { spectral_tip: spectralTip },
      instances: [{ graph: "spectral_tip", name: "tip" }],
    },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { prism_arm: prismArm },
    [
      makeEntryNode("in", "mana"),
      makeLifNode("lif", "mana", 90, 8.0),
      makeConceptNode("prism", "scatter", { count: 3, spreadAngle: 0.85, forwardDist: 0.5 }, "mana"),
      makeConceptNode("core_glow", "manifest", { rate: 0 }, "radiance"),
    ],
    [{ graph: "prism_arm", name: "arm" }],
    [
      makeChannel("in", "lif", { weight: 1 }),
      makeChannel("lif", "prism", { weight: 1 }),
      makeChannel("prism", instEnd("arm", "in"), { exit: "match", weight: 1 }),
      makeChannel("prism", "core_glow", { exit: "rest", weight: 1 }),
    ],
    "composed:beam-splitter-prism",
    "LIF-pulsed scatter(3) prism fanning into 1 shared nested bouncing prism_arm splitting into heat, frost, and electric rings",
  );
}

/** 4. True contractive feedback resonator (stage_a <-> stage_b, w=0.45 each) via hold + finite feedback pipes + LIF cutoff. */
function buildContractiveEchoResonator(): V1GraphDoc {
  const [wBack, wEmit] = dyadicBudgetPair(0.45, 1);
  const [wKin, wRad] = dyadicBudgetPair(0.65, 1);

  const echoStage = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("delay", "hold", { duration: 0.24 }, "mana"),
      makeConceptNode("echo", "split_echo", { count: 2, decay: 0.65 }, "mana"),
      makeConceptNode("pulse", "wave", { expandSpeed: 14, maxRadius: 7.5 }, "kinetic"),
      makeConceptNode("hit_kin", "manifest", { rate: 0 }, "kinetic"),
      makeConceptNode("hit_rad", "manifest", { rate: 0 }, "radiance"),
      makeConceptNode("rim", "manifest", { rate: 0 }, "radiance"),
    ],
    [
      makeChannel("in", "delay", { weight: 1 }),
      makeChannel("delay", "echo", { exit: "rest", weight: wEmit }),
      makeChannel("echo", "pulse", { exit: "match", weight: 1 }),
      makeChannel("pulse", "hit_kin", { exit: "match", weight: wKin }),
      makeChannel("pulse", "hit_rad", { exit: "match", weight: wRad }),
      makeChannel("pulse", "rim", { exit: "rest", weight: 1 }),
    ],
    { id: "echo_stage" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { echo_stage: echoStage },
    [
      makeEntryNode("in", "mana"),
      makeLifNode("gate_a", "mana", 10, 8.0),
      makeLifNode("gate_b", "mana", 10, 8.0),
      makeConceptNode("release_a", "manifest", { rate: 0 }, "radiance"),
      makeConceptNode("release_b", "manifest", { rate: 0 }, "kinetic"),
    ],
    [
      { graph: "echo_stage", name: "stage_a" },
      { graph: "echo_stage", name: "stage_b" },
    ],
    [
      makeChannel("in", instEnd("stage_a", "in"), { weight: 1 }),
      makeChannel(instEnd("stage_a", "delay"), "gate_b", {
        exit: "rest",
        weight: wBack,
        bandwidth: 280,
      }),
      makeChannel("gate_b", instEnd("stage_b", "in"), { weight: 1 }),
      makeChannel(instEnd("stage_a", "echo"), "release_a", { exit: "rest", weight: 1 }),
      makeChannel(instEnd("stage_b", "delay"), "gate_a", {
        exit: "rest",
        weight: wBack,
        bandwidth: 280,
      }),
      makeChannel("gate_a", instEnd("stage_a", "in"), { weight: 1 }),
      makeChannel(instEnd("stage_b", "echo"), "release_b", { exit: "rest", weight: 1 }),
    ],
    "composed:contractive-echo-resonator",
    "Contractive cyclic REST feedback resonator (loop gain 0.45^2 = 0.2025 < 1) re-opening hold cycles across LIF gates",
  );
}

/** 5. scatter(4) deploying 4 sealed sense_hostile(timeout=6) mines via 1 shared mine_cell instance. */
function buildSealedMinefieldNetwork(): V1GraphDoc {
  const [wLocal, wCascade] = dyadicBudgetPair(0.7, 1);
  const [wDmg, wKin] = dyadicBudgetPair(0.55, 1);

  const mineBlast = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("blast", "area_polygon", { sides: 0, radius: 3.2 }, "mana"),
      makeConceptNode("dmg", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("kin", "manifest", { rate: 0 }, "kinetic"),
    ],
    [
      makeChannel("in", "blast", { weight: 1 }),
      makeChannel("blast", "dmg", { exit: "flow", weight: wDmg }),
      makeChannel("blast", "kin", { exit: "flow", weight: wKin }),
    ],
    { id: "mine_blast" },
  );

  const mineCell = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("zone", "area_polygon", { sides: 4, radius: 3.2 }, "mana"),
      makeConceptNode("sensor", "sense_hostile", { minCount: 1, timeout: 6 }, "mana"),
      makeConceptNode("disarm", "manifest", { rate: 0 }, "radiance"),
    ],
    [
      makeChannel("in", "zone", { weight: 1 }),
      makeChannel("zone", "sensor", { exit: "flow", weight: 1 }),
      makeChannel("sensor", instEnd("payload", "in"), { exit: "match", weight: wLocal }),
      makeChannel("sensor", "disarm", { exit: "rest", weight: 1 }),
    ],
    {
      id: "mine_cell",
      subgraphs: { mine_blast: mineBlast },
      instances: [{ graph: "mine_blast", name: "payload" }],
    },
  );

  const channels: V1ChannelDoc[] = [
    makeChannel("in", "deploy", { weight: 1 }),
    makeChannel("deploy", instEnd("cell", "in"), { exit: "match", weight: 1 }),
    makeChannel("deploy", "deploy_glow", { exit: "rest", weight: 1 }),
    makeChannel(instEnd("cell", "sensor"), "finale_wave", { exit: "match", weight: wCascade }),
    makeChannel("finale_wave", "finale_hit", { exit: "match", weight: 1 }),
    makeChannel("finale_wave", "finale_end", { exit: "rest", weight: 1 }),
  ];

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { mine_cell: mineCell },
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("deploy", "scatter", { count: 4, spreadAngle: 1.3, forwardDist: 7.5 }, "mana"),
      makeConceptNode("deploy_glow", "manifest", { rate: 0 }, "radiance"),
      makeConceptNode("finale_wave", "wave", { expandSpeed: 14, maxRadius: 5.2 }, "kinetic"),
      makeConceptNode("finale_hit", "manifest", { rate: 0 }, "kinetic"),
      makeConceptNode("finale_end", "manifest", { rate: 0 }, "damage"),
    ],
    [{ graph: "mine_cell", name: "cell" }],
    channels,
    "composed:sealed-minefield-network",
    "Downrange scatter(4, forwardDist=7.5) deploying 4 sealed sense_hostile(timeout=6) mines through 1 shared nested mine_cell instance safely clear of the caster",
  );
}

/** 6. barrier(mana) whose REST on BY_WORLD shatter unleashes repel + heat shockwave. */
function buildShatterRecoilAegis(): V1GraphDoc {
  const [wRepel, wWave] = dyadicBudgetPair(0.45, 1);
  const [wHeat, wDmg] = dyadicBudgetPair(0.65, 1);

  const shatterCounter = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("ring", "area_ring", { innerRadius: 1.2, outerRadius: 5.2 }, "mana"),
      makeConceptNode("knockback", "repel", { strength: 36, upkeep: 10 }, "mana"),
      makeConceptNode("flare_wave", "wave", { expandSpeed: 15, maxRadius: 8.0 }, "heat"),
      makeConceptNode("scorch_h", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("scorch_d", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("ember", "manifest", { rate: 0 }, "heat"),
    ],
    [
      makeChannel("in", "ring", { weight: 1 }),
      makeChannel("ring", "knockback", { exit: "flow", weight: wRepel }),
      makeChannel("ring", "flare_wave", { exit: "flow", weight: wWave }),
      makeChannel("flare_wave", "scorch_h", { exit: "match", weight: wHeat }),
      makeChannel("flare_wave", "scorch_d", { exit: "match", weight: wDmg }),
      makeChannel("flare_wave", "ember", { exit: "rest", weight: 1 }),
    ],
    { id: "shatter_counter" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { shatter_counter: shatterCounter },
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("self", "bind_caster", undefined, "mana"),
      makeConceptNode("hex", "area_polygon", { sides: 6, radius: 3.2 }, "mana"),
      makeConceptNode("aegis", "barrier", { strength: 85, upkeep: 12 }, "mana"),
      makeConceptNode("mend", "manifest", { rate: 10 }, "cohesion"),
    ],
    [{ graph: "shatter_counter", name: "counter" }],
    [
      makeChannel("in", "self", { weight: 1 }),
      makeChannel("self", "hex", { exit: "flow", weight: 1 }),
      makeChannel("hex", "aegis", { exit: "flow", weight: 1 }),
      makeChannel("aegis", "mend", { exit: "flow", weight: 0.3 }),
      makeChannel("aegis", instEnd("counter", "in"), { exit: "rest", weight: 1 }),
    ],
    "composed:shatter-recoil-aegis",
    "Hexagonal barrier(mana) sustaining FLOW cohesion regen and unsealing REST repel + heat wave on shatter",
  );
}

/** 7. Downrange raycast(9) wet-crit sensor paired with delayed water douse & chain(electric) storm. */
function buildWetCritLightningStorm(): V1GraphDoc {
  const [wSense, wDouse, wArc] = dyadicWeights([0.42, 0.25, 0.33], 1);
  const [wBoltE, wBoltD] = dyadicBudgetPair(0.65, 1);

  const rainDouse = makeSubgraph(
    [
      makeEntryNode("in", "water"),
      makeConceptNode("delay", "hold", { duration: 0.12 }, "water"),
      makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.4 }, "water"),
      makeConceptNode("pour", "manifest", { rate: 0 }, "water"),
    ],
    [
      makeChannel("in", "delay", { weight: 1 }),
      makeChannel("delay", "zone", { exit: "rest", weight: 1 }),
      makeChannel("zone", "pour", { exit: "flow", weight: 1 }),
    ],
    { id: "rain_douse" },
  );

  const wetMonitor = makeSubgraph(
    [
      makeEntryNode("in", "water"),
      makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.4 }, "water"),
      makeConceptNode("wet", "sense_substance", { threshold: 0.5, timeout: 0 }, "water"),
      makeConceptNode("dry_frost", "manifest", { rate: 0 }, "frost"),
    ],
    [
      makeChannel("in", "zone", { weight: 1 }),
      makeChannel("zone", "wet", { exit: "flow", weight: 1 }),
      makeChannel("wet", "dry_frost", { exit: "rest", weight: 1 }),
    ],
    { id: "wet_monitor" },
  );

  const lightningArc = makeSubgraph(
    [
      makeEntryNode("in", "electric"),
      makeConceptNode("delay", "hold", { duration: 0.18 }, "electric"),
      makeConceptNode("arc", "chain", { maxHops: 5, jumpRange: 7.5 }, "electric"),
      makeConceptNode("bolt_e", "manifest", { rate: 0 }, "electric"),
      makeConceptNode("bolt_d", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("ground_e", "manifest", { rate: 0 }, "electric"),
    ],
    [
      makeChannel("in", "delay", { weight: 1 }),
      makeChannel("delay", "arc", { exit: "rest", weight: 1 }),
      makeChannel("arc", "bolt_e", { exit: "match", weight: wBoltE }),
      makeChannel("arc", "bolt_d", { exit: "match", weight: wBoltD }),
      makeChannel("arc", "ground_e", { exit: "rest", weight: 1 }),
    ],
    { id: "lightning_arc" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    {
      rain_douse: rainDouse,
      wet_monitor: wetMonitor,
      lightning_arc: lightningArc,
    },
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("aim", "raycast", { maxRange: 9.0 }, "mana"),
      makeEntryNode("focus", "mana"),
      makeLifNode("crit_lif", "damage", 10, 6.0),
      makeConceptNode("crit_chain", "chain", { maxHops: 6, jumpRange: 8.0 }, "damage"),
      makeConceptNode("crit_hit", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("crit_end", "manifest", { rate: 0 }, "damage"),
    ],
    [
      { graph: "rain_douse", name: "douse" },
      { graph: "wet_monitor", name: "monitor" },
      { graph: "lightning_arc", name: "storm" },
    ],
    [
      makeChannel("in", "aim", { weight: 1 }),
      makeChannel("aim", "focus", { exit: "match", weight: 1 }),
      makeChannel("aim", "focus", { exit: "rest", weight: 1 }),
      makeChannel("focus", instEnd("monitor", "in"), { weight: wSense! }),
      makeChannel("focus", instEnd("douse", "in"), { weight: wDouse! }),
      makeChannel("focus", instEnd("storm", "in"), { weight: wArc! }),
      makeChannel(instEnd("monitor", "wet"), "crit_lif", { exit: "match", weight: 1 }),
      makeChannel("crit_lif", "crit_chain", { weight: 1 }),
      makeChannel("crit_chain", "crit_hit", { exit: "match", weight: 1 }),
      makeChannel("crit_chain", "crit_end", { exit: "rest", weight: 1 }),
    ],
    "composed:wet-crit-lightning-storm",
    "Downrange raycast(9) sense_substance(water) strictly gating the wet-crit LIF surge on already-wet targets, followed by water douse and a delayed chain(electric) storm",
  );
}

/** 8. orbit carrying FLOW area_polygon(frost) + pulse_repeat firing icicle shard projectiles. */
function buildOrbitingFrostBattery(): V1GraphDoc {
  const [wAura, wTurret] = dyadicBudgetPair(0.35, 0.75);
  const [wFrost, wDmg] = dyadicBudgetPair(0.65, 1);

  const icicleShard = makeSubgraph(
    [
      makeEntryNode("in", "frost"),
      makeConceptNode(
        "proj",
        "projectile",
        { speed: 26, gravity: 0.5, pierce: 1, radius: 0.14 },
        "frost",
      ),
      makeConceptNode("hit_f", "manifest", { rate: 0 }, "frost"),
      makeConceptNode("hit_d", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("shatter", "manifest", { rate: 0 }, "frost"),
    ],
    [
      makeChannel("in", "proj", { weight: 1 }),
      makeChannel("proj", "hit_f", { exit: "match", weight: wFrost }),
      makeChannel("proj", "hit_d", { exit: "match", weight: wDmg }),
      makeChannel("proj", "shatter", { exit: "rest", weight: 1 }),
    ],
    { id: "icicle_shard" },
  );

  const frostOrbiter = makeSubgraph(
    [
      makeEntryNode("in", "frost"),
      makeConceptNode("self", "bind_caster", undefined, "frost"),
      makeConceptNode(
        "orb",
        "orbit",
        { radius: 3.0, angularSpeed: 3.8, phaseOffset: 0, duration: 3.2 },
        "frost",
      ),
      makeConceptNode("aura", "area_polygon", { sides: 6, radius: 1.8 }, "frost"),
      makeConceptNode("chill", "manifest", { rate: 14 }, "frost"),
      makeConceptNode("turret", "pulse_repeat", { count: 4, interval: 0.45 }, "frost"),
      makeConceptNode("bump", "manifest", { rate: 0 }, "frost"),
      makeConceptNode("end_wave", "wave", { expandSpeed: 10, maxRadius: 6.0 }, "frost"),
      makeConceptNode("end_hit", "manifest", { rate: 0 }, "frost"),
      makeConceptNode("end_rim", "manifest", { rate: 0 }, "frost"),
    ],
    [
      makeChannel("in", "self", { weight: 1 }),
      makeChannel("self", "orb", { exit: "flow", weight: 1 }),
      makeChannel("orb", "aura", { exit: "flow", weight: wAura }),
      makeChannel("aura", "chill", { exit: "flow", weight: 1 }),
      makeChannel("orb", "turret", { exit: "flow", weight: wTurret }),
      makeChannel("orb", "bump", { exit: "match", weight: 1 }),
      makeChannel("orb", "end_wave", { exit: "rest", weight: 1 }),
      makeChannel("end_wave", "end_hit", { exit: "match", weight: 1 }),
      makeChannel("end_wave", "end_rim", { exit: "rest", weight: 1 }),
    ],
    { id: "frost_orbiter" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { frost_orbiter: frostOrbiter, icicle_shard: icicleShard },
    [makeEntryNode("in", "frost")],
    [
      { graph: "frost_orbiter", name: "orbiter" },
      { graph: "icicle_shard", name: "shard" },
    ],
    [
      makeChannel("in", instEnd("orbiter", "in"), { weight: 1 }),
      makeChannel(instEnd("orbiter", "turret"), instEnd("shard", "in"), {
        exit: "match",
        weight: 1,
      }),
      makeChannel(instEnd("orbiter", "turret"), instEnd("shard", "in"), {
        exit: "rest",
        weight: 1,
      }),
    ],
    "composed:orbiting-frost-battery",
    "Caster-bound orbit(3.2s) carrying a FLOW hexagonal frost aura and pulse_repeat icicle shard battery",
  );
}

/** 9. Continuous IN -> finite B=450 -> leaky LIF(theta=20, leak=7.5) metronome driving pulse_repeat + projectile. */
function buildLeakyLifMetronome(): V1GraphDoc {
  const [wElec, wKin] = dyadicBudgetPair(0.65, 1);

  const metronomeBurst = makeSubgraph(
    [
      makeEntryNode("in", "electric"),
      makeConceptNode("rep", "pulse_repeat", { count: 3, interval: 0.14 }, "electric"),
      makeConceptNode("bolt", "projectile", { speed: 34, gravity: 0, radius: 0.15 }, "electric"),
      makeConceptNode("hit_e", "manifest", { rate: 0 }, "electric"),
      makeConceptNode("hit_k", "manifest", { rate: 0 }, "kinetic"),
      makeConceptNode("spark", "manifest", { rate: 0 }, "electric"),
      makeConceptNode("tail_rad", "manifest", { rate: 0 }, "radiance"),
    ],
    [
      makeChannel("in", "rep", { weight: 1 }),
      makeChannel("rep", "bolt", { exit: "match", weight: 1 }),
      makeChannel("bolt", "hit_e", { exit: "match", weight: wElec }),
      makeChannel("bolt", "hit_k", { exit: "match", weight: wKin }),
      makeChannel("bolt", "spark", { exit: "rest", weight: 1 }),
      makeChannel("rep", "tail_rad", { exit: "rest", weight: 1 }),
    ],
    { id: "metronome_burst" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { metronome_burst: metronomeBurst },
    [makeEntryNode("in", "mana"), makeLifNode("metro_lif", "mana", 20, 7.5)],
    [{ graph: "metronome_burst", name: "burst" }],
    [
      makeChannel("in", "metro_lif", { weight: 1, bandwidth: 450 }),
      makeChannel("metro_lif", instEnd("burst", "in"), { weight: 1 }),
    ],
    "composed:leaky-lif-metronome",
    "Finite pipe (B=450) driving leaky LIF(20, leak=7.5) metronome firing pulse_repeat electric salvos",
  );
}

/** 10. vortex + attract pulling targets inward while hold timer detonates damage + heat. */
function buildVortexImplosionCascade(): V1GraphDoc {
  const [wWell, wCore] = dyadicBudgetPair(0.45, 1);
  const [wSwirl, wPull] = dyadicBudgetPair(0.5, 1);
  const [wDmg, wHeat] = dyadicBudgetPair(0.55, 1);

  const pullWell = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("zone", "area_polygon", { sides: 0, radius: 5.4 }, "mana"),
      makeConceptNode("swirl", "vortex", { strength: 28, upkeep: 12 }, "mana"),
      makeConceptNode("pull", "attract", { strength: 34, upkeep: 12 }, "mana"),
    ],
    [
      makeChannel("in", "zone", { weight: 1 }),
      makeChannel("zone", "swirl", { exit: "flow", weight: wSwirl }),
      makeChannel("zone", "pull", { exit: "flow", weight: wPull }),
    ],
    { id: "pull_well" },
  );

  const implosionCore = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("timer", "hold", { duration: 0.85 }, "mana"),
      makeConceptNode("blast", "area_polygon", { sides: 0, radius: 4.6 }, "mana"),
      makeConceptNode("blast_dmg", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("blast_heat", "manifest", { rate: 0 }, "heat"),
    ],
    [
      makeChannel("in", "timer", { weight: 1 }),
      makeChannel("timer", "blast", { exit: "rest", weight: 1 }),
      makeChannel("blast", "blast_dmg", { exit: "flow", weight: wDmg }),
      makeChannel("blast", "blast_heat", { exit: "flow", weight: wHeat }),
    ],
    { id: "implosion_core" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { pull_well: pullWell, implosion_core: implosionCore },
    [
      makeEntryNode("in", "mana"),
      makeLifNode("lif", "mana", 80, 8.0),
      makeConceptNode("lob", "projectile", { speed: 16, gravity: 2, radius: 0.2 }, "mana"),
    ],
    [
      { graph: "pull_well", name: "well" },
      { graph: "implosion_core", name: "core" },
    ],
    [
      makeChannel("in", "lif", { weight: 1 }),
      makeChannel("lif", "lob", { weight: 1 }),
      makeChannel("lob", instEnd("well", "in"), { exit: "match", weight: wWell }),
      makeChannel("lob", instEnd("core", "in"), { exit: "match", weight: wCore }),
      makeChannel("lob", instEnd("well", "in"), { exit: "rest", weight: wWell }),
      makeChannel("lob", instEnd("core", "in"), { exit: "rest", weight: wCore }),
    ],
    "composed:vortex-implosion-cascade",
    "LIF-pulsed lobbed singularity combining vortex + attract pull with a timed hold(0.85s) damage-heat implosion",
  );
}

/** 11. Nested 2-stage alchemical oil imbue + hold + heat catalyze explosion. */
function buildAlchemicalOilCatalysis(): V1GraphDoc {
  const [wCoat, wFuse] = dyadicBudgetPair(0.45, 1);
  const [wImbue, wPool] = dyadicBudgetPair(0.65, 1);
  const [wHeat, wDmg, wCat] = dyadicWeights([0.35, 0.25, 0.4], 1);

  const ignitionCore = makeSubgraph(
    [
      makeEntryNode("in", "heat"),
      makeConceptNode("ring", "area_polygon", { sides: 0, radius: 4.4 }, "heat"),
      makeConceptNode("blaze", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("dmg", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("cat_hold", "hold", { duration: 0.06 }, "heat"),
      makeConceptNode("cat", "catalyze", { boost: 4.0 }, "heat"),
    ],
    [
      makeChannel("in", "ring", { weight: 1 }),
      makeChannel("ring", "blaze", { exit: "flow", weight: wHeat! }),
      makeChannel("ring", "dmg", { exit: "flow", weight: wDmg! }),
      makeChannel("ring", "cat_hold", { exit: "flow", weight: wCat! }),
      makeChannel("cat_hold", "cat", { exit: "rest", weight: 1 }),
    ],
    { id: "ignition_core" },
  );

  const oilStage = makeSubgraph(
    [
      makeEntryNode("in", "oil"),
      makeConceptNode("coat_zone", "area_polygon", { sides: 0, radius: 4.0 }, "oil"),
      makeConceptNode("coat", "imbue", { duration: 9.0 }, "oil"),
      makeConceptNode("pool", "manifest", { rate: 0 }, "oil"),
      makeConceptNode("fuse", "hold", { duration: 0.5 }, "oil"),
    ],
    [
      makeChannel("in", "coat_zone", { weight: wCoat }),
      makeChannel("coat_zone", "coat", { exit: "flow", weight: wImbue }),
      makeChannel("coat_zone", "pool", { exit: "flow", weight: wPool }),
      makeChannel("in", "fuse", { weight: wFuse }),
      makeChannel("fuse", instEnd("ignite", "in"), { exit: "rest", weight: 1 }),
    ],
    {
      id: "oil_stage",
      subgraphs: { ignition_core: ignitionCore },
      instances: [{ graph: "ignition_core", name: "ignite" }],
    },
  );

  return composedGraph(
    ALCHEMY_LEXICON_ID,
    { oil_stage: oilStage },
    [
      makeEntryNode("in", "oil"),
      makeLifNode("lif", "oil", 80, 8.0),
      makeConceptNode("lob", "projectile", { speed: 18, gravity: 3, radius: 0.22 }, "oil"),
    ],
    [{ graph: "oil_stage", name: "stage" }],
    [
      makeChannel("in", "lif", { weight: 1 }),
      makeChannel("lif", "lob", { weight: 1 }),
      makeChannel("lob", instEnd("stage", "in"), { exit: "match", weight: 1 }),
      makeChannel("lob", instEnd("stage", "in"), { exit: "rest", weight: 1 }),
    ],
    "composed:alchemical-oil-catalysis",
    "LIF-pulsed nested 2-stage alchemical flask coating oil via imbue then catalyzing oil->heat combustion after hold",
  );
}

/** 12. raycast -> teleport -> area_cone(electric/damage) + bind_caster -> barrier + hold cloak escape. */
function buildRaycastBlinkBackstab(): V1GraphDoc {
  const [wJolt, wStrike, wEscape] = dyadicWeights([0.25, 0.45, 0.3], 1);
  const [wDmg, wKin] = dyadicBudgetPair(0.65, 1);
  const [wBarrier, wCloak] = dyadicBudgetPair(0.55, 1);

  const assassinStrike = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("cone", "area_cone", { angle: 1.1, range: 5.5 }, "mana"),
      makeConceptNode("slash_d", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("slash_k", "manifest", { rate: 0 }, "kinetic"),
    ],
    [
      makeChannel("in", "cone", { weight: 1 }),
      makeChannel("cone", "slash_d", { exit: "flow", weight: wDmg }),
      makeChannel("cone", "slash_k", { exit: "flow", weight: wKin }),
    ],
    { id: "assassin_strike" },
  );

  const escapeWard = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("self", "bind_caster", undefined, "mana"),
      makeConceptNode("hex", "area_polygon", { sides: 6, radius: 2.8 }, "mana"),
      makeConceptNode("ward", "barrier", { strength: 85, upkeep: 5 }, "mana"),
      makeConceptNode("delay", "hold", { duration: 0.2 }, "mana"),
      makeConceptNode("stealth", "cloak", { opacity: 0.2, upkeep: 4 }, "mana"),
    ],
    [
      makeChannel("in", "self", { weight: 1 }),
      makeChannel("self", "hex", { exit: "flow", weight: 1 }),
      makeChannel("hex", "ward", { exit: "flow", weight: wBarrier }),
      makeChannel("hex", "delay", { exit: "flow", weight: wCloak }),
      makeChannel("delay", "stealth", { exit: "rest", weight: 1 }),
    ],
    { id: "escape_ward" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { assassin_strike: assassinStrike, escape_ward: escapeWard },
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("sight", "raycast", { maxRange: 20 }, "mana"),
      makeConceptNode("warp", "teleport", { maxRange: 20 }, "mana"),
      makeConceptNode("warp_arc", "area_cone", { angle: 1.0, range: 5.5 }, "electric"),
      makeConceptNode("warp_jolt", "manifest", { rate: 0 }, "electric"),
      makeConceptNode("fallback_warp", "teleport", { maxRange: 20 }, "mana"),
    ],
    [
      { graph: "assassin_strike", name: "strike" },
      { graph: "escape_ward", name: "escape" },
    ],
    [
      makeChannel("in", "sight", { weight: 1 }),
      makeChannel("sight", "warp", { exit: "match", weight: 1 }),
      makeChannel("warp", instEnd("escape", "in"), { exit: "match", weight: wEscape! }),
      makeChannel("warp", "warp_arc", { exit: "match", weight: wJolt! }),
      makeChannel("warp_arc", "warp_jolt", { exit: "flow", weight: 1 }),
      makeChannel("warp", instEnd("strike", "in"), { exit: "match", weight: wStrike! }),
      makeChannel("warp", instEnd("strike", "in"), { exit: "rest", weight: 1 }),
      makeChannel("sight", "fallback_warp", { exit: "rest", weight: 1 }),
    ],
    "composed:raycast-blink-backstab",
    "Raycast target lock triggering teleport, forward electric and damage backstab cones, immediate caster barrier, and delayed cloak escape",
  );
}

/** 13. area_polygon + sense_hostile -> swap hostile into acid + anchor trap zone with caster veil. */
function buildSwapTrapAmbush(): V1GraphDoc {
  const [wJolt, wPit, wVeil] = dyadicWeights([0.25, 0.55, 0.2], 1);
  const [wMelt, wCoat, wPin] = dyadicWeights([0.4, 0.25, 0.35], 1);
  const [wGuard, wHide] = dyadicBudgetPair(0.65, 1);

  const acidPit = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("pit", "area_polygon", { sides: 6, radius: 2.4 }, "mana"),
      makeConceptNode("melt", "manifest", { rate: 0 }, "acid"),
      makeConceptNode("coat", "imbue", { duration: 7.0 }, "acid"),
      makeConceptNode("pin", "anchor", { strength: 48, upkeep: 10 }, "mana"),
    ],
    [
      makeChannel("in", "pit", { weight: 1 }),
      makeChannel("pit", "melt", { exit: "flow", weight: wMelt! }),
      makeChannel("pit", "coat", { exit: "flow", weight: wCoat! }),
      makeChannel("pit", "pin", { exit: "flow", weight: wPin! }),
    ],
    { id: "acid_pit" },
  );

  const ambushSnare = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("scan", "area_polygon", { sides: 0, radius: 5.5 }, "mana"),
      makeConceptNode("watch", "sense_hostile", { minCount: 1, timeout: 8 }, "mana"),
      makeConceptNode("timeout_acid", "manifest", { rate: 0 }, "acid"),
    ],
    [
      makeChannel("in", "scan", { weight: 1 }),
      makeChannel("scan", "watch", { exit: "flow", weight: 1 }),
      makeChannel("watch", "timeout_acid", { exit: "rest", weight: 1 }),
    ],
    { id: "ambush_snare" },
  );

  const swapVeil = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("self", "bind_caster", undefined, "mana"),
      makeConceptNode("hex", "area_polygon", { sides: 6, radius: 2.6 }, "mana"),
      makeConceptNode("ward", "barrier", { strength: 85, upkeep: 5 }, "mana"),
      makeConceptNode("hide", "cloak", { opacity: 0.18, upkeep: 4 }, "mana"),
    ],
    [
      makeChannel("in", "self", { weight: 1 }),
      makeChannel("self", "hex", { exit: "flow", weight: 1 }),
      makeChannel("hex", "ward", { exit: "flow", weight: wGuard }),
      makeChannel("hex", "hide", { exit: "flow", weight: wHide }),
    ],
    { id: "swap_veil" },
  );

  return composedGraph(
    ALCHEMY_LEXICON_ID,
    { acid_pit: acidPit, ambush_snare: ambushSnare, swap_veil: swapVeil },
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("exchange", "swap", { maxRange: 18 }, "mana"),
      makeConceptNode("swap_jolt", "manifest", { rate: 0 }, "electric"),
    ],
    [
      { graph: "ambush_snare", name: "snare" },
      { graph: "acid_pit", name: "pit" },
      { graph: "swap_veil", name: "veil" },
    ],
    [
      makeChannel("in", instEnd("snare", "in"), { weight: 1 }),
      makeChannel(instEnd("snare", "watch"), "exchange", { exit: "match", weight: 1 }),
      makeChannel("exchange", "swap_jolt", { exit: "match", weight: wJolt! }),
      makeChannel("exchange", instEnd("pit", "in"), { exit: "match", weight: wPit! }),
      makeChannel("exchange", instEnd("veil", "in"), { exit: "match", weight: wVeil! }),
      makeChannel("exchange", instEnd("pit", "in"), { exit: "rest", weight: 1 }),
    ],
    "composed:swap-trap-ambush",
    "Hostile sensor swapping intruder into a hexagonal corrosive acid and anchor immobilization pit on swap MATCH while veiling the caster",
  );
}

/** 14. bind_caster -> area_polygon(sides=6) -> barrier(cohesion) + bind_caster -> manifest(cohesion) + dispel. */
function buildHexagramSanctuary(): V1GraphDoc {
  const [wHex, wCleanse] = dyadicBudgetPair(0.55, 1);
  const [wHeal, wDispel] = dyadicBudgetPair(0.55, 1);

  const hexBarrier = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("self", "bind_caster", undefined, "mana"),
      makeConceptNode("hex", "area_polygon", { sides: 6, radius: 4.2 }, "mana"),
      makeConceptNode("shield", "barrier", { strength: 110, upkeep: 10 }, "cohesion"),
      makeConceptNode("wall_mend", "manifest", { rate: 10 }, "cohesion"),
      makeConceptNode("wall_rest", "manifest", { rate: 0 }, "cohesion"),
    ],
    [
      makeChannel("in", "self", { weight: 1 }),
      makeChannel("self", "hex", { exit: "flow", weight: 1 }),
      makeChannel("hex", "shield", { exit: "flow", weight: 1 }),
      makeChannel("shield", "wall_mend", { exit: "flow", weight: 0.3 }),
      makeChannel("shield", "wall_rest", { exit: "rest", weight: 1 }),
    ],
    { id: "hex_barrier" },
  );

  const sanctuaryCleansing = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("self", "bind_caster", undefined, "mana"),
      makeConceptNode("inner", "area_polygon", { sides: 6, radius: 3.4 }, "mana"),
      makeConceptNode("heal", "manifest", { rate: 18 }, "cohesion"),
      makeConceptNode("cleanse", "dispel", { strength: 40 }, "radiance"),
    ],
    [
      makeChannel("in", "self", { weight: 1 }),
      makeChannel("self", "inner", { exit: "flow", weight: 1 }),
      makeChannel("inner", "heal", { exit: "flow", weight: wHeal }),
      makeChannel("inner", "cleanse", { exit: "flow", weight: wDispel }),
    ],
    { id: "sanctuary_cleansing" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { hex_barrier: hexBarrier, sanctuary_cleansing: sanctuaryCleansing },
    [makeEntryNode("in", "mana")],
    [
      { graph: "hex_barrier", name: "hex" },
      { graph: "sanctuary_cleansing", name: "cleanse" },
    ],
    [
      makeChannel("in", instEnd("hex", "in"), { weight: wHex }),
      makeChannel("in", instEnd("cleanse", "in"), { weight: wCleanse }),
    ],
    "composed:hexagram-sanctuary",
    "Hexagonal cohesion barrier paired with a caster-bound cohesion healing and radiance dispel sanctuary",
  );
}

/** 15. raycast -> tether + launch + piercing kinetic projectile slingshot. */
function buildTetherSlingshot(): V1GraphDoc {
  const [wHook, wVolley] = dyadicBudgetPair(0.45, 1);
  const [wLaunch, wShot] = dyadicBudgetPair(0.4, 1);
  const [wKin, wDmg] = dyadicBudgetPair(0.55, 1);

  const grappleHook = makeSubgraph(
    [
      makeEntryNode("in", "kinetic"),
      makeConceptNode("line", "tether", { stiffness: 32, maxLength: 11, upkeep: 8 }, "kinetic"),
      makeConceptNode("snap_launch", "launch", { impulseScale: 12 }, "kinetic"),
    ],
    [
      makeChannel("in", "line", { weight: 1 }),
      makeChannel("line", "snap_launch", { exit: "rest", weight: 1 }),
    ],
    { id: "grapple_hook" },
  );

  const slingshotVolley = makeSubgraph(
    [
      makeEntryNode("in", "kinetic"),
      makeConceptNode("delay", "hold", { duration: 0.22 }, "kinetic"),
      makeConceptNode("boost", "launch", { impulseScale: 14 }, "kinetic"),
      makeConceptNode(
        "shot",
        "projectile",
        { speed: 36, gravity: 1, pierce: 2, radius: 0.18 },
        "kinetic",
      ),
      makeConceptNode("hit_k", "manifest", { rate: 0 }, "kinetic"),
      makeConceptNode("hit_d", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("end_k", "manifest", { rate: 0 }, "kinetic"),
    ],
    [
      makeChannel("in", "delay", { weight: 1 }),
      makeChannel("delay", "boost", { exit: "rest", weight: wLaunch }),
      makeChannel("delay", "shot", { exit: "rest", weight: wShot }),
      makeChannel("shot", "hit_k", { exit: "match", weight: wKin }),
      makeChannel("shot", "hit_d", { exit: "match", weight: wDmg }),
      makeChannel("shot", "end_k", { exit: "rest", weight: 1 }),
    ],
    { id: "slingshot_volley" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { grapple_hook: grappleHook, slingshot_volley: slingshotVolley },
    [
      makeEntryNode("in", "kinetic"),
      makeConceptNode("aim", "raycast", { maxRange: 18 }, "kinetic"),
    ],
    [
      { graph: "grapple_hook", name: "hook" },
      { graph: "slingshot_volley", name: "volley" },
    ],
    [
      makeChannel("in", "aim", { weight: 1 }),
      makeChannel("aim", instEnd("hook", "in"), { exit: "match", weight: wHook }),
      makeChannel("aim", instEnd("volley", "in"), { exit: "match", weight: wVolley }),
      makeChannel("aim", instEnd("volley", "in"), { exit: "rest", weight: 1 }),
    ],
    "composed:tether-slingshot",
    "Raycast grapple linking tether pull with a timed kinetic launch and piercing follow-up bolt",
  );
}

/** 16. excavate carving pocket -> MATCH pours lava -> hold -> water quenches to tempered stone. */
function buildExcavateLavaFlood(): V1GraphDoc {
  const [wDig, wLava, wQuench] = dyadicWeights([0.3, 0.35, 0.35], 1);
  const [wPour, wCoat] = dyadicBudgetPair(0.7, 1);
  const [wWater, wStone] = dyadicBudgetPair(0.55, 1);
  const [wAlloy, wCap] = dyadicBudgetPair(0.6, 1);

  const lavaPour = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("pocket", "area_polygon", { sides: 0, radius: 3.4 }, "lava"),
      makeConceptNode("flood", "manifest", { rate: 0 }, "lava"),
      makeConceptNode("coat", "imbue", { duration: 6.0 }, "lava"),
    ],
    [
      makeChannel("in", "pocket", { weight: 1 }),
      makeChannel("pocket", "flood", { exit: "flow", weight: wPour }),
      makeChannel("pocket", "coat", { exit: "flow", weight: wCoat }),
    ],
    { id: "lava_pour" },
  );

  const quenchSeal = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("wait", "hold", { duration: 0.85 }, "mana"),
      makeConceptNode("douse_zone", "area_polygon", { sides: 0, radius: 3.8 }, "water"),
      makeConceptNode("douse", "manifest", { rate: 0 }, "water"),
      makeConceptNode("crust_zone", "area_polygon", { sides: 6, radius: 3.6 }, "stone"),
      makeConceptNode("harden", "alloy", { temper: 3.5 }, "stone"),
      makeConceptNode("cap", "manifest", { rate: 0 }, "stone"),
    ],
    [
      makeChannel("in", "wait", { weight: 1 }),
      makeChannel("wait", "douse_zone", { exit: "rest", weight: wWater }),
      makeChannel("douse_zone", "douse", { exit: "flow", weight: 1 }),
      makeChannel("wait", "crust_zone", { exit: "rest", weight: wStone }),
      makeChannel("crust_zone", "harden", { exit: "flow", weight: wAlloy }),
      makeChannel("crust_zone", "cap", { exit: "flow", weight: wCap }),
    ],
    { id: "quench_seal" },
  );

  return composedGraph(
    ALCHEMY_LEXICON_ID,
    { lava_pour: lavaPour, quench_seal: quenchSeal },
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("ray", "raycast", { maxRange: 16 }, "mana"),
      makeConceptNode("carve_area", "area_polygon", { sides: 0, radius: 3.2 }, "mana"),
      makeConceptNode("dig", "excavate", { hardness: 6.0 }, "kinetic"),
      makeConceptNode("extra_lava", "manifest", { rate: 0 }, "lava"),
      makeConceptNode("end_dig", "excavate", { hardness: 4.0 }, "kinetic"),
    ],
    [
      { graph: "lava_pour", name: "lava" },
      { graph: "quench_seal", name: "quench" },
    ],
    [
      makeChannel("in", "ray", { weight: 1 }),
      makeChannel("ray", "carve_area", { exit: "match", weight: 1 }),
      makeChannel("carve_area", "dig", { exit: "flow", weight: wDig! }),
      makeChannel("dig", "extra_lava", { exit: "match", weight: 1 }),
      makeChannel("carve_area", instEnd("lava", "in"), { exit: "flow", weight: wLava! }),
      makeChannel("carve_area", instEnd("quench", "in"), { exit: "flow", weight: wQuench! }),
      makeChannel("ray", "end_dig", { exit: "rest", weight: 1 }),
    ],
    "composed:excavate-lava-flood",
    "Excavates a rock basin, floods it with lava via MATCH, then holds before quenching with water into alloyed stone",
  );
}

/* ========================================================================= */
/* B. 12 Additional High-Order Multi-Subgraph & Multi-Entry Architectures    */
/* ========================================================================= */

/** 17. True 3-level recursive nested subgraphs (root -> tier1_branch -> tier2_cluster -> tier3_leaf). */
function buildThreeTierFractalCascade(): V1GraphDoc {
  const [wHeat, wDmg] = dyadicBudgetPair(0.7, 1);

  const tier3Leaf = makeSubgraph(
    [
      makeEntryNode("in", "heat"),
      makeConceptNode("proj", "projectile", { speed: 14, gravity: 3, radius: 0.12 }, "heat"),
      makeConceptNode("burst", "area_polygon", { sides: 0, radius: 1.8 }, "heat"),
      makeConceptNode("hit_h", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("hit_d", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("ember", "manifest", { rate: 0 }, "heat"),
    ],
    [
      makeChannel("in", "proj", { weight: 1 }),
      makeChannel("proj", "burst", { exit: "match", weight: 1 }),
      makeChannel("burst", "hit_h", { exit: "flow", weight: wHeat }),
      makeChannel("burst", "hit_d", { exit: "flow", weight: wDmg }),
      makeChannel("proj", "ember", { exit: "rest", weight: 1 }),
    ],
    { id: "tier3_leaf" },
  );

  const tier2Cluster = makeSubgraph(
    [
      makeEntryNode("in", "heat"),
      makeLifNode("lif2", "heat", 26, 8.0),
      makeConceptNode("fan", "scatter", { count: 3, spreadAngle: 0.9, forwardDist: 0.3 }, "heat"),
    ],
    [
      makeChannel("in", "lif2", { weight: 1 }),
      makeChannel("lif2", "fan", { weight: 1 }),
      makeChannel("fan", instEnd("leaf", "in"), { exit: "match", weight: 1 }),
    ],
    {
      id: "tier2_cluster",
      subgraphs: { tier3_leaf: tier3Leaf },
      instances: [{ graph: "tier3_leaf", name: "leaf" }],
    },
  );

  const tier1Branch = makeSubgraph(
    [
      makeEntryNode("in", "heat"),
      makeConceptNode("carrier", "projectile", { speed: 18, gravity: 1, radius: 0.18 }, "heat"),
    ],
    [
      makeChannel("in", "carrier", { weight: 1 }),
      makeChannel("carrier", instEnd("cluster", "in"), { exit: "match", weight: 1 }),
      makeChannel("carrier", instEnd("cluster", "in"), { exit: "rest", weight: 1 }),
    ],
    {
      id: "tier1_branch",
      subgraphs: { tier2_cluster: tier2Cluster },
      instances: [{ graph: "tier2_cluster", name: "cluster" }],
    },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { tier1_branch: tier1Branch },
    [
      makeEntryNode("in", "heat"),
      makeLifNode("root_lif", "heat", 100, 8.0),
      makeConceptNode("split", "scatter", { count: 2, spreadAngle: 0.45, forwardDist: 0.3 }, "heat"),
    ],
    [{ graph: "tier1_branch", name: "tier1" }],
    [
      makeChannel("in", "root_lif", { weight: 1 }),
      makeChannel("root_lif", "split", { weight: 1 }),
      makeChannel("split", instEnd("tier1", "in"), { exit: "match", weight: 1 }),
    ],
    "composed:three-tier-fractal-cascade",
    "LIF-pulsed 3-level recursive nested subgraph tree (root -> 1 shared tier1 -> tier2_cluster -> tier3_leaf)",
  );
}

/** 18. Multi-entry dual-measure coincidence graph (heat + frost -> leaky LIF mergeLoci gate). */
function buildDualEntryThermalCoincidence(): V1GraphDoc {
  const novaSub = makeSubgraph(
    [
      makeEntryNode("in", "damage"),
      makeConceptNode("shock", "wave", { expandSpeed: 14, maxRadius: 8.5 }, "damage"),
      makeConceptNode("blast", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("rim", "manifest", { rate: 0 }, "damage"),
    ],
    [
      makeChannel("in", "shock", { weight: 1 }),
      makeChannel("shock", "blast", { exit: "match", weight: 1 }),
      makeChannel("shock", "rim", { exit: "rest", weight: 1 }),
    ],
    { id: "coincidence_nova" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { coincidence_nova: novaSub },
    [
      makeEntryNode("in_heat", "heat"),
      makeEntryNode("in_frost", "frost"),
      makeLifNode("lif_heat", "heat", 50, 8.0),
      makeLifNode("lif_frost", "frost", 50, 8.0),
      makeConceptNode(
        "wing_heat",
        "projectile",
        { speed: 18, gravity: 0, homing: 10, radius: 0.18 },
        "heat",
      ),
      makeConceptNode(
        "wing_frost",
        "projectile",
        { speed: 18, gravity: 0, homing: 10, radius: 0.18 },
        "frost",
      ),
      makeLifNode("coinc_lif", "damage", 45, 7.0),
    ],
    [{ graph: "coincidence_nova", name: "nova" }],
    [
      makeChannel("in_heat", "lif_heat", { weight: 1 }),
      makeChannel("lif_heat", "wing_heat", { weight: 1 }),
      makeChannel("in_frost", "lif_frost", { weight: 1 }),
      makeChannel("lif_frost", "wing_frost", { weight: 1 }),
      makeChannel("wing_heat", "coinc_lif", { exit: "match", weight: 1 }),
      makeChannel("wing_heat", "coinc_lif", { exit: "rest", weight: 1 }),
      makeChannel("wing_frost", "coinc_lif", { exit: "match", weight: 1 }),
      makeChannel("wing_frost", "coinc_lif", { exit: "rest", weight: 1 }),
      makeChannel("coinc_lif", instEnd("nova", "in"), { weight: 1 }),
    ],
    "composed:dual-entry-thermal-coincidence",
    "Dual-entry LIF-pulsed (heat + frost) homing wings converging onto a fast-draining LIF(45, 7.0) coincidence gate",
  );
}

/** 19. Alchemical Forge Anvil: forward-offset stone wall -> hold(0.08) -> metal alloy + molten lava ring barrier. */
function buildAlchemicalForgeAnvil(): V1GraphDoc {
  const [wBase, wMoat] = dyadicBudgetPair(0.65, 1);
  const [wStone, wMetal] = dyadicBudgetPair(0.65, 1);
  const [wLava, wShield] = dyadicBudgetPair(0.65, 1);

  const stoneBase = makeSubgraph(
    [
      makeEntryNode("in", "stone"),
      makeConceptNode("offset", "scatter", { count: 1, spreadAngle: 0, forwardDist: 3.0 }, "stone"),
      makeConceptNode("surf", "bind_surface", { maxDrop: 12 }, "stone"),
      makeConceptNode("wall", "area_wall", { width: 5.5, thickness: 1.3 }, "stone"),
      makeConceptNode("place", "manifest", { rate: 0 }, "stone"),
      makeConceptNode("forge_hold", "hold", { duration: 0.08 }, "stone"),
      makeConceptNode("fortify", "alloy", { temper: 4.5 }, "metal"),
    ],
    [
      makeChannel("in", "offset", { weight: 1 }),
      makeChannel("offset", "surf", { exit: "match", weight: 1 }),
      makeChannel("surf", "wall", { exit: "flow", weight: 1 }),
      makeChannel("wall", "place", { exit: "flow", weight: wStone }),
      makeChannel("wall", "forge_hold", { exit: "flow", weight: wMetal }),
      makeChannel("forge_hold", "fortify", { exit: "rest", weight: 1 }),
    ],
    { id: "stone_base" },
  );

  const moltenMoat = makeSubgraph(
    [
      makeEntryNode("in", "lava"),
      makeConceptNode("ring", "area_ring", { innerRadius: 2.4, outerRadius: 5.0 }, "lava"),
      makeConceptNode("moat", "manifest", { rate: 0 }, "lava"),
      makeConceptNode("heat_shield", "barrier", { strength: 70, upkeep: 10 }, "lava"),
    ],
    [
      makeChannel("in", "ring", { weight: 1 }),
      makeChannel("ring", "moat", { exit: "flow", weight: wLava }),
      makeChannel("ring", "heat_shield", { exit: "flow", weight: wShield }),
    ],
    { id: "molten_moat" },
  );

  return composedGraph(
    ALCHEMY_LEXICON_ID,
    { stone_base: stoneBase, molten_moat: moltenMoat },
    [makeEntryNode("in", "mana")],
    [
      { graph: "stone_base", name: "base" },
      { graph: "molten_moat", name: "moat" },
    ],
    [
      makeChannel("in", instEnd("base", "in"), { weight: wBase }),
      makeChannel("in", instEnd("moat", "in"), { weight: wMoat }),
    ],
    "composed:alchemical-forge-anvil",
    "Forward-offset stone wall tempered via hold(0.08) + metal alloy and ringed by a molten lava moat and barrier",
  );
}

/** 20. Staggered 3-keg downrange gunpowder chain detonator (7.0m / 9.5m / 12.0m) wired to 1 shared keg_unit instance. */
function buildGunpowderChainDetonator(): V1GraphDoc {
  const third = dyadicShare(1, 3);
  const [wPile, wFuse] = dyadicBudgetPair(0.45, 1);
  const [wCat, wWave] = dyadicBudgetPair(0.45, 1);
  const [wKin, wHeat] = dyadicBudgetPair(0.55, 1);

  const kegUnit = makeSubgraph(
    [
      makeEntryNode("in", "gunpowder"),
      makeConceptNode("pile", "area_polygon", { sides: 0, radius: 2.0 }, "gunpowder"),
      makeConceptNode("deposit", "manifest", { rate: 0 }, "gunpowder"),
      makeConceptNode("fuse", "hold", { duration: 0.45 }, "gunpowder"),
      makeConceptNode("blast", "area_polygon", { sides: 0, radius: 3.4 }, "gunpowder"),
      makeConceptNode("cat", "catalyze", { boost: 4.5 }, "gunpowder"),
      makeConceptNode("shock", "wave", { expandSpeed: 16, maxRadius: 5.0 }, "kinetic"),
      makeConceptNode("hit_k", "manifest", { rate: 0 }, "kinetic"),
      makeConceptNode("hit_h", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("rim", "manifest", { rate: 0 }, "kinetic"),
    ],
    [
      makeChannel("in", "pile", { weight: wPile }),
      makeChannel("pile", "deposit", { exit: "flow", weight: 1 }),
      makeChannel("in", "fuse", { weight: wFuse }),
      makeChannel("fuse", "blast", { exit: "rest", weight: 1 }),
      makeChannel("blast", "cat", { exit: "flow", weight: wCat }),
      makeChannel("blast", "shock", { exit: "flow", weight: wWave }),
      makeChannel("shock", "hit_k", { exit: "match", weight: wKin }),
      makeChannel("shock", "hit_h", { exit: "match", weight: wHeat }),
      makeChannel("shock", "rim", { exit: "rest", weight: 1 }),
    ],
    { id: "keg_unit" },
  );

  return composedGraph(
    ALCHEMY_LEXICON_ID,
    { keg_unit: kegUnit },
    [
      makeEntryNode("in", "gunpowder"),
      makeConceptNode(
        "keg_near",
        "scatter",
        { count: 1, spreadAngle: 0, forwardDist: 7.0 },
        "gunpowder",
      ),
      makeConceptNode(
        "keg_mid",
        "scatter",
        { count: 1, spreadAngle: 0, forwardDist: 9.5 },
        "gunpowder",
      ),
      makeConceptNode(
        "keg_far",
        "scatter",
        { count: 1, spreadAngle: 0, forwardDist: 12.0 },
        "gunpowder",
      ),
    ],
    [{ graph: "keg_unit", name: "keg" }],
    [
      makeChannel("in", "keg_near", { weight: third }),
      makeChannel("in", "keg_mid", { weight: third }),
      makeChannel("in", "keg_far", { weight: third }),
      makeChannel("keg_near", instEnd("keg", "in"), { exit: "match", weight: 1 }),
      makeChannel("keg_mid", instEnd("keg", "in"), { exit: "match", weight: 1 }),
      makeChannel("keg_far", instEnd("keg", "in"), { exit: "match", weight: 1 }),
    ],
    "composed:gunpowder-chain-detonator",
    "Staggered downrange line (7.0m / 9.5m / 12.0m) deploying 3 gunpowder kegs through 1 shared keg_unit instance catalyzing overlapping kinetic-heat waves safely clear of the caster",
  );
}

/** 21. Boomerang towing FLOW vortex, triggering MATCH electric chain, and healing caster on REST catch. */
function buildBoomerangVortexHarvester(): V1GraphDoc {
  const [wElec, wKin] = dyadicBudgetPair(0.65, 1);

  const arcHarvest = makeSubgraph(
    [
      makeEntryNode("in", "electric"),
      makeConceptNode("arc", "chain", { maxHops: 4, jumpRange: 6.5 }, "electric"),
      makeConceptNode("zap", "manifest", { rate: 0 }, "electric"),
      makeConceptNode("kin", "manifest", { rate: 0 }, "kinetic"),
    ],
    [
      makeChannel("in", "arc", { weight: 1 }),
      makeChannel("arc", "zap", { exit: "match", weight: wElec }),
      makeChannel("arc", "kin", { exit: "match", weight: wKin }),
    ],
    { id: "arc_harvest" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { arc_harvest: arcHarvest },
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("rang", "boomerang", { speed: 20, returnDist: 10, radius: 0.4 }, "mana"),
      makeConceptNode("pull_area", "area_polygon", { sides: 0, radius: 3.0 }, "mana"),
      makeConceptNode("swirl", "vortex", { strength: 24, upkeep: 10 }, "mana"),
      makeConceptNode("self", "bind_caster", undefined, "mana"),
      makeConceptNode("heal_ring", "area_polygon", { sides: 0, radius: 2.6 }, "cohesion"),
      makeConceptNode("mend", "manifest", { rate: 0 }, "cohesion"),
    ],
    [{ graph: "arc_harvest", name: "harvest" }],
    [
      makeChannel("in", "rang", { weight: 1 }),
      makeChannel("rang", "pull_area", { exit: "flow", weight: 0.45 }),
      makeChannel("pull_area", "swirl", { exit: "flow", weight: 1 }),
      makeChannel("rang", instEnd("harvest", "in"), { exit: "match", weight: 1 }),
      makeChannel("rang", "self", { exit: "rest", weight: 1 }),
      makeChannel("self", "heal_ring", { exit: "flow", weight: 1 }),
      makeChannel("heal_ring", "mend", { exit: "flow", weight: 1 }),
    ],
    "composed:boomerang-vortex-harvester",
    "Returning boomerang towing FLOW vortex, arcing MATCH chain lightning, and restoring caster cohesion on catch",
  );
}

/** 22. Depth-3 binary fractal tree instantiating ONE shared bolt subgraph 7 times. */
function buildBinaryFractalReuse(): V1GraphDoc {
  const [wEnd, wLeft, wRight] = dyadicWeights([0.3, 0.35, 0.35], 1);
  const wLeaf = dyadicShare(7, 10);

  const fractalBolt = makeSubgraph(
    [
      makeEntryNode("in", "electric"),
      makeConceptNode(
        "proj",
        "projectile",
        { speed: 22, gravity: 0, bounce: 0, radius: 0.14 },
        "electric",
      ),
      makeConceptNode("spark", "manifest", { rate: 0 }, "electric"),
      makeConceptNode("end_spark", "manifest", { rate: 0 }, "radiance"),
    ],
    [
      makeChannel("in", "proj", { weight: 1 }),
      makeChannel("proj", "spark", { exit: "match", weight: wEnd! }),
      makeChannel("proj", "end_spark", { exit: "rest", weight: wEnd! }),
    ],
    { id: "fractal_bolt" },
  );

  const instances: V1InstanceDoc[] = Array.from({ length: 7 }, (_, i) => ({
    graph: "fractal_bolt",
    name: `n_${i}`,
  }));

  const channels: V1ChannelDoc[] = [
    makeChannel("in", "lif", { weight: 1 }),
    makeChannel("lif", instEnd("n_0", "in"), { weight: 1 }),
    makeChannel(instEnd("n_0", "proj"), instEnd("n_1", "in"), { exit: "match", weight: wLeft! }),
    makeChannel(instEnd("n_0", "proj"), instEnd("n_2", "in"), { exit: "match", weight: wRight! }),
    makeChannel(instEnd("n_0", "proj"), instEnd("n_1", "in"), { exit: "rest", weight: wLeft! }),
    makeChannel(instEnd("n_0", "proj"), instEnd("n_2", "in"), { exit: "rest", weight: wRight! }),
    makeChannel(instEnd("n_1", "proj"), instEnd("n_3", "in"), { exit: "match", weight: wLeft! }),
    makeChannel(instEnd("n_1", "proj"), instEnd("n_4", "in"), { exit: "match", weight: wRight! }),
    makeChannel(instEnd("n_1", "proj"), instEnd("n_3", "in"), { exit: "rest", weight: wLeft! }),
    makeChannel(instEnd("n_1", "proj"), instEnd("n_4", "in"), { exit: "rest", weight: wRight! }),
    makeChannel(instEnd("n_2", "proj"), instEnd("n_5", "in"), { exit: "match", weight: wLeft! }),
    makeChannel(instEnd("n_2", "proj"), instEnd("n_6", "in"), { exit: "match", weight: wRight! }),
    makeChannel(instEnd("n_2", "proj"), instEnd("n_5", "in"), { exit: "rest", weight: wLeft! }),
    makeChannel(instEnd("n_2", "proj"), instEnd("n_6", "in"), { exit: "rest", weight: wRight! }),
    makeChannel(instEnd("n_3", "proj"), "leaf_arc", { exit: "match", weight: wLeaf }),
    makeChannel(instEnd("n_3", "proj"), "leaf_arc", { exit: "rest", weight: wLeaf }),
    makeChannel(instEnd("n_4", "proj"), "leaf_arc", { exit: "match", weight: wLeaf }),
    makeChannel(instEnd("n_4", "proj"), "leaf_arc", { exit: "rest", weight: wLeaf }),
    makeChannel(instEnd("n_5", "proj"), "leaf_arc", { exit: "match", weight: wLeaf }),
    makeChannel(instEnd("n_5", "proj"), "leaf_arc", { exit: "rest", weight: wLeaf }),
    makeChannel(instEnd("n_6", "proj"), "leaf_arc", { exit: "match", weight: wLeaf }),
    makeChannel(instEnd("n_6", "proj"), "leaf_arc", { exit: "rest", weight: wLeaf }),
  ];

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { fractal_bolt: fractalBolt },
    [
      makeEntryNode("in", "electric"),
      makeLifNode("lif", "electric", 100, 8.0),
      makeConceptNode("leaf_arc", "manifest", { rate: 0 }, "electric"),
    ],
    instances,
    channels,
    "composed:binary-fractal-reuse",
    "LIF-pulsed 7-instance depth-3 binary branching tree compiled from ONE shared electric projectile subgraph",
  );
}

/** 23. Alchemical Transmute Distillery aiming downrange onto puddles and sequencing manifest/imbue -> hold(0.08) -> distill/catalyze. */
function buildAlchemicalTransmuteDistillery(): V1GraphDoc {
  const [wVat, wCat] = dyadicBudgetPair(0.55, 1);
  const [wWood, wBloodPool, wBloodDistill] = dyadicWeights([0.35, 0.3, 0.35], 1);
  const [wPoison, wAcidSpill, wAcidCat] = dyadicWeights([0.35, 0.25, 0.4], 1);

  const organicVat = makeSubgraph(
    [
      makeEntryNode("in", "cohesion"),
      makeConceptNode("vat", "area_polygon", { sides: 6, radius: 4.2 }, "cohesion"),
      makeConceptNode("timber", "transmute", { rate: 0 }, "wood"),
      makeConceptNode("bleed", "manifest", { rate: 0 }, "blood"),
      makeConceptNode("steep", "hold", { duration: 0.08 }, "blood"),
      makeConceptNode("sanguine", "distill", { purity: 2.8 }, "blood"),
    ],
    [
      makeChannel("in", "vat", { weight: 1 }),
      makeChannel("vat", "timber", { exit: "flow", weight: wWood! }),
      makeChannel("vat", "bleed", { exit: "flow", weight: wBloodPool! }),
      makeChannel("vat", "steep", { exit: "flow", weight: wBloodDistill! }),
      makeChannel("steep", "sanguine", { exit: "rest", weight: 1 }),
    ],
    { id: "organic_vat" },
  );

  const acidCatalyst = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("wait", "hold", { duration: 0.25 }, "mana"),
      makeConceptNode("ring", "area_polygon", { sides: 0, radius: 4.2 }, "mana"),
      makeConceptNode("tox", "imbue", { duration: 8.0 }, "poison"),
      makeConceptNode("spill", "manifest", { rate: 0 }, "acid"),
      makeConceptNode("cat_wait", "hold", { duration: 0.08 }, "acid"),
      makeConceptNode("react", "catalyze", { boost: 3.0 }, "acid"),
    ],
    [
      makeChannel("in", "wait", { weight: 1 }),
      makeChannel("wait", "ring", { exit: "rest", weight: 1 }),
      makeChannel("ring", "tox", { exit: "flow", weight: wPoison! }),
      makeChannel("ring", "spill", { exit: "flow", weight: wAcidSpill! }),
      makeChannel("ring", "cat_wait", { exit: "flow", weight: wAcidCat! }),
      makeChannel("cat_wait", "react", { exit: "rest", weight: 1 }),
    ],
    { id: "acid_catalyst" },
  );

  return composedGraph(
    ALCHEMY_LEXICON_ID,
    { organic_vat: organicVat, acid_catalyst: acidCatalyst },
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("aim", "raycast", { maxRange: 9.0 }, "mana"),
    ],
    [
      { graph: "organic_vat", name: "vat" },
      { graph: "acid_catalyst", name: "cat" },
    ],
    [
      makeChannel("in", "aim", { weight: 1 }),
      makeChannel("aim", instEnd("vat", "in"), { exit: "match", weight: wVat }),
      makeChannel("aim", instEnd("cat", "in"), { exit: "match", weight: wCat }),
      makeChannel("aim", instEnd("vat", "in"), { exit: "rest", weight: wVat }),
      makeChannel("aim", instEnd("cat", "in"), { exit: "rest", weight: wCat }),
    ],
    "composed:alchemical-transmute-distillery",
    "Raycast-aimed alchemical distillery transmuting mid-field puddles, depositing and distilling blood, then imbuing and catalyzing acid",
  );
}

/** 24. Two phase-shifted pulse_repeat beacons locking onto a fast-draining leaky LIF wave resonance core. */
function buildTwinBeaconLifResonance(): V1GraphDoc {
  const [wA, wB] = dyadicBudgetPair(0.5, 1);
  const [wRad, wHeat] = dyadicBudgetPair(0.5, 1);

  const beacon = makeSubgraph(
    [
      makeEntryNode("in", "radiance"),
      makeConceptNode("rep", "pulse_repeat", { count: 4, interval: 0.12 }, "radiance"),
    ],
    [makeChannel("in", "rep", { weight: 1 })],
    { id: "beacon" },
  );

  const resonanceCore = makeSubgraph(
    [
      makeLifNode("in_lif", "radiance", 30, 7.5),
      makeConceptNode("nova", "wave", { expandSpeed: 14, maxRadius: 9.0 }, "radiance"),
      makeConceptNode("burn_r", "manifest", { rate: 0 }, "radiance"),
      makeConceptNode("burn_h", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("glow", "manifest", { rate: 0 }, "cohesion"),
    ],
    [
      makeChannel("in_lif", "nova", { weight: 1 }),
      makeChannel("nova", "burn_r", { exit: "match", weight: wRad }),
      makeChannel("nova", "burn_h", { exit: "match", weight: wHeat }),
      makeChannel("nova", "glow", { exit: "rest", weight: 1 }),
    ],
    { id: "resonance_core" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { beacon, resonance_core: resonanceCore },
    [
      makeEntryNode("in", "radiance"),
      makeConceptNode("shift", "hold", { duration: 0.06 }, "radiance"),
    ],
    [
      { graph: "beacon", name: "beacon_a" },
      { graph: "beacon", name: "beacon_b" },
      { graph: "resonance_core", name: "core" },
    ],
    [
      makeChannel("in", instEnd("beacon_a", "in"), { weight: wA }),
      makeChannel("in", "shift", { weight: wB }),
      makeChannel("shift", instEnd("beacon_b", "in"), { exit: "rest", weight: 1 }),
      makeChannel(instEnd("beacon_a", "rep"), instEnd("core", "in_lif"), {
        exit: "match",
        weight: 1,
      }),
      makeChannel(instEnd("beacon_a", "rep"), instEnd("core", "in_lif"), {
        exit: "rest",
        weight: 1,
      }),
      makeChannel(instEnd("beacon_b", "rep"), instEnd("core", "in_lif"), {
        exit: "match",
        weight: 1,
      }),
      makeChannel(instEnd("beacon_b", "rep"), instEnd("core", "in_lif"), {
        exit: "rest",
        weight: 1,
      }),
    ],
    "composed:twin-beacon-lif-resonance",
    "Two phase-shifted pulse_repeat beacons synchronizing repeatedly across a fast-draining LIF(30, 7.5) wave core",
  );
}

/** 25. Glacial Slime Bastion: ice wall -> hold(0.08) -> alloy + slime damp/anchor moat + sense_motion repulsor. */
function buildGlacialSlimeBastion(): V1GraphDoc {
  const [wWall, wMoat, wRep] = dyadicWeights([0.45, 0.3, 0.25], 1);
  const [wBuild, wAlloy, wBarrier] = dyadicWeights([0.5, 0.3, 0.2], 1);
  const [wDrag, wPin, wCoat] = dyadicWeights([0.4, 0.35, 0.25], 1);

  const iceRampart = makeSubgraph(
    [
      makeEntryNode("in", "ice"),
      makeConceptNode("offset", "scatter", { count: 1, spreadAngle: 0, forwardDist: 3.0 }, "ice"),
      makeConceptNode("surf", "bind_surface", { maxDrop: 12 }, "ice"),
      makeConceptNode("wall", "area_wall", { width: 6.5, thickness: 1.5 }, "ice"),
      makeConceptNode("build", "manifest", { rate: 0 }, "ice"),
      makeConceptNode("cure", "hold", { duration: 0.08 }, "ice"),
      makeConceptNode("temper", "alloy", { temper: 4.0 }, "ice"),
      makeConceptNode("aegis", "barrier", { strength: 100, upkeep: 10 }, "ice"),
    ],
    [
      makeChannel("in", "offset", { weight: 1 }),
      makeChannel("offset", "surf", { exit: "match", weight: 1 }),
      makeChannel("surf", "wall", { exit: "flow", weight: 1 }),
      makeChannel("wall", "build", { exit: "flow", weight: wBuild! }),
      makeChannel("wall", "cure", { exit: "flow", weight: wAlloy! }),
      makeChannel("cure", "temper", { exit: "rest", weight: 1 }),
      makeChannel("wall", "aegis", { exit: "flow", weight: wBarrier! }),
    ],
    { id: "ice_rampart" },
  );

  const slimeMoat = makeSubgraph(
    [
      makeEntryNode("in", "water"),
      makeConceptNode("ring", "area_ring", { innerRadius: 1.6, outerRadius: 5.0 }, "slime"),
      makeConceptNode("drag", "damp", { factor: 0.22, upkeep: 10 }, "slime"),
      makeConceptNode("snare", "anchor", { strength: 36, upkeep: 10 }, "slime"),
      makeConceptNode("coat", "imbue", { duration: 8.0 }, "slime"),
    ],
    [
      makeChannel("in", "ring", { weight: 1 }),
      makeChannel("ring", "drag", { exit: "flow", weight: wDrag! }),
      makeChannel("ring", "snare", { exit: "flow", weight: wPin! }),
      makeChannel("ring", "coat", { exit: "flow", weight: wCoat! }),
    ],
    { id: "slime_moat" },
  );

  const motionRepulsor = makeSubgraph(
    [
      makeEntryNode("in", "kinetic"),
      makeConceptNode("offset", "scatter", { count: 1, spreadAngle: 0, forwardDist: 4.0 }, "kinetic"),
      makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.5 }, "kinetic"),
      makeConceptNode("trip", "sense_motion", { minSpeed: 1.0, timeout: 6 }, "kinetic"),
      makeConceptNode("shove", "repel", { strength: 38, upkeep: 16 }, "kinetic"),
      makeConceptNode("pulse", "manifest", { rate: 0 }, "kinetic"),
    ],
    [
      makeChannel("in", "offset", { weight: 1 }),
      makeChannel("offset", "zone", { exit: "match", weight: 1 }),
      makeChannel("zone", "trip", { exit: "flow", weight: 1 }),
      makeChannel("trip", "shove", { exit: "match", weight: 1 }),
      makeChannel("trip", "pulse", { exit: "rest", weight: 1 }),
    ],
    { id: "motion_repulsor" },
  );

  return composedGraph(
    ALCHEMY_LEXICON_ID,
    {
      ice_rampart: iceRampart,
      slime_moat: slimeMoat,
      motion_repulsor: motionRepulsor,
    },
    [makeEntryNode("in", "mana")],
    [
      { graph: "ice_rampart", name: "rampart" },
      { graph: "slime_moat", name: "moat" },
      { graph: "motion_repulsor", name: "repulsor" },
    ],
    [
      makeChannel("in", instEnd("rampart", "in"), { weight: wWall! }),
      makeChannel("in", instEnd("moat", "in"), { weight: wMoat! }),
      makeChannel("in", instEnd("repulsor", "in"), { weight: wRep! }),
    ],
    "composed:glacial-slime-bastion",
    "3-layer fortification: manifested and alloyed ice rampart, adhesive slime moat, and forward motion repulsor",
  );
}

/** 26. LIF-pulsed homing carrier deploying an orbiting pulse_repeat turret firing scatter(3) plasma volleys + end_wave. */
function buildOrbitalTurretCarrier(): V1GraphDoc {
  const [wTurret, wImpact] = dyadicBudgetPair(0.55, 1);
  const [wHitH, wHitD] = dyadicBudgetPair(0.65, 1);
  const [wImpH, wImpD] = dyadicBudgetPair(0.6, 1);

  const volleySub = makeSubgraph(
    [
      makeEntryNode("in", "heat"),
      makeConceptNode("fan", "scatter", { count: 3, spreadAngle: 1.0, forwardDist: 0.3 }, "heat"),
      makeConceptNode("bolt", "projectile", { speed: 24, gravity: 0, radius: 0.14 }, "heat"),
      makeConceptNode("hit_h", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("hit_d", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("ember", "manifest", { rate: 0 }, "heat"),
    ],
    [
      makeChannel("in", "fan", { weight: 1 }),
      makeChannel("fan", "bolt", { exit: "match", weight: 1 }),
      makeChannel("bolt", "hit_h", { exit: "match", weight: wHitH }),
      makeChannel("bolt", "hit_d", { exit: "match", weight: wHitD }),
      makeChannel("bolt", "ember", { exit: "rest", weight: 1 }),
    ],
    { id: "plasma_volley" },
  );

  const orbTurret = makeSubgraph(
    [
      makeEntryNode("in", "heat"),
      makeConceptNode(
        "orb",
        "orbit",
        { radius: 2.4, angularSpeed: 4.2, phaseOffset: 0, duration: 1.8 },
        "heat",
      ),
      makeConceptNode("rep", "pulse_repeat", { count: 3, interval: 0.45 }, "heat"),
    ],
    [
      makeChannel("in", "orb", { weight: 1 }),
      makeChannel("orb", "rep", { exit: "flow", weight: 0.7 }),
    ],
    { id: "orb_turret" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { orb_turret: orbTurret, plasma_volley: volleySub },
    [
      makeEntryNode("in", "heat"),
      makeLifNode("lif", "heat", 95, 8.0),
      makeConceptNode(
        "carrier",
        "projectile",
        { speed: 12, gravity: 0, homing: 8, pierce: 2, radius: 0.24 },
        "heat",
      ),
      makeConceptNode("impact_zone", "area_polygon", { sides: 0, radius: 3.5 }, "heat"),
      makeConceptNode("imp_h", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("imp_d", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("end_wave", "wave", { expandSpeed: 12, maxRadius: 6.5 }, "heat"),
      makeConceptNode("end_h", "manifest", { rate: 0 }, "heat"),
      makeConceptNode("end_rim", "manifest", { rate: 0 }, "heat"),
    ],
    [
      { graph: "orb_turret", name: "turret" },
      { graph: "plasma_volley", name: "volley" },
    ],
    [
      makeChannel("in", "lif", { weight: 1 }),
      makeChannel("lif", "carrier", { weight: 1 }),
      makeChannel("carrier", instEnd("turret", "in"), { exit: "match", weight: wTurret }),
      makeChannel("carrier", "impact_zone", { exit: "match", weight: wImpact }),
      makeChannel("impact_zone", "imp_h", { exit: "flow", weight: wImpH }),
      makeChannel("impact_zone", "imp_d", { exit: "flow", weight: wImpD }),
      makeChannel("carrier", instEnd("turret", "in"), { exit: "rest", weight: wTurret }),
      makeChannel("carrier", "end_wave", { exit: "rest", weight: wImpact }),
      makeChannel(instEnd("turret", "orb"), "end_wave", { exit: "rest", weight: 1 }),
      makeChannel("end_wave", "end_h", { exit: "match", weight: 1 }),
      makeChannel("end_wave", "end_rim", { exit: "rest", weight: 1 }),
      makeChannel(instEnd("turret", "rep"), instEnd("volley", "in"), {
        exit: "match",
        weight: 1,
      }),
      makeChannel(instEnd("turret", "rep"), instEnd("volley", "in"), {
        exit: "rest",
        weight: 1,
      }),
    ],
    "composed:orbital-turret-carrier",
    "LIF-pulsed homing carrier deploying an orbiting pulse_repeat turret firing 3-way plasma volleys and terminal wave",
  );
}

/** 27. Adaptive triage matrix routing wounded allies to heal+barrier+cloak and healthy allies to haste+dispel. */
function buildTriageWardSanctuary(): V1GraphDoc {
  const [wMend, wGuard, wHide] = dyadicWeights([0.45, 0.35, 0.2], 1);
  const [wHaste, wCleanse] = dyadicBudgetPair(0.5, 1);

  const emergencyTriage = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.2 }, "mana"),
      makeConceptNode("mend", "manifest", { rate: 0 }, "cohesion"),
      makeConceptNode("guard", "barrier", { strength: 80, upkeep: 10 }, "cohesion"),
      makeConceptNode("hide", "cloak", { opacity: 0.2, upkeep: 8 }, "mana"),
    ],
    [
      makeChannel("in", "zone", { weight: 1 }),
      makeChannel("zone", "mend", { exit: "flow", weight: wMend! }),
      makeChannel("zone", "guard", { exit: "flow", weight: wGuard! }),
      makeChannel("zone", "hide", { exit: "flow", weight: wHide! }),
    ],
    { id: "emergency_triage" },
  );

  const ambientBlessing = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("zone", "area_polygon", { sides: 6, radius: 4.8 }, "mana"),
      makeConceptNode("haste", "accelerate", { factor: 1.8, upkeep: 10 }, "radiance"),
      makeConceptNode("cleanse", "dispel", { strength: 35 }, "radiance"),
    ],
    [
      makeChannel("in", "zone", { weight: 1 }),
      makeChannel("zone", "haste", { exit: "flow", weight: wHaste }),
      makeChannel("zone", "cleanse", { exit: "flow", weight: wCleanse }),
    ],
    { id: "ambient_blessing" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { emergency_triage: emergencyTriage, ambient_blessing: ambientBlessing },
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("scan", "area_polygon", { sides: 0, radius: 5.5 }, "mana"),
      makeConceptNode("ally", "sense_ally", { minCount: 1, timeout: 5 }, "mana"),
      makeConceptNode("vit", "sense_vitality", { hpRatio: 0.65, timeout: 5 }, "mana"),
    ],
    [
      { graph: "emergency_triage", name: "triage" },
      { graph: "ambient_blessing", name: "blessing" },
    ],
    [
      makeChannel("in", "scan", { weight: 1 }),
      makeChannel("scan", "ally", { exit: "flow", weight: 1 }),
      makeChannel("ally", "vit", { exit: "match", weight: 1 }),
      makeChannel("vit", instEnd("triage", "in"), { exit: "match", weight: 1 }),
      makeChannel("vit", instEnd("blessing", "in"), { exit: "rest", weight: 1 }),
      makeChannel("ally", instEnd("blessing", "in"), { exit: "rest", weight: 1 }),
    ],
    "composed:triage-ward-sanctuary",
    "Dual-sensor triage matrix (sense_ally -> sense_vitality) branching low-HP allies to heal+barrier+cloak and healthy allies to haste+dispel",
  );
}

/** 28. Dual-entry (acid + water) alchemical coincidence reactor driving a nested split_echo shockwave. */
function buildAlchemicalCryoAcidReactor(): V1GraphDoc {
  const [wAcidField, wAcidFeed] = dyadicBudgetPair(0.45, 1);
  const [wWaterField, wWaterFeed] = dyadicBudgetPair(0.45, 1);
  const [wCoat, wCat] = dyadicBudgetPair(0.55, 1);
  const [wIceCoat, wDamp] = dyadicBudgetPair(0.55, 1);

  const echoWave = makeSubgraph(
    [
      makeEntryNode("in", "damage"),
      makeConceptNode("shock", "wave", { expandSpeed: 14, maxRadius: 8.0 }, "damage"),
      makeConceptNode("burst", "manifest", { rate: 0 }, "damage"),
      makeConceptNode("rim", "manifest", { rate: 0 }, "damage"),
    ],
    [
      makeChannel("in", "shock", { weight: 1 }),
      makeChannel("shock", "burst", { exit: "match", weight: 1 }),
      makeChannel("shock", "rim", { exit: "rest", weight: 1 }),
    ],
    { id: "echo_wave" },
  );

  const detonatorShell = makeSubgraph(
    [
      makeEntryNode("in", "damage"),
      makeConceptNode("echo", "split_echo", { count: 3, decay: 0.7 }, "damage"),
      makeConceptNode("tail", "manifest", { rate: 0 }, "damage"),
    ],
    [
      makeChannel("in", "echo", { weight: 1 }),
      makeChannel("echo", instEnd("wave", "in"), { exit: "match", weight: 1 }),
      makeChannel("echo", "tail", { exit: "rest", weight: 1 }),
    ],
    {
      id: "detonator_shell",
      subgraphs: { echo_wave: echoWave },
      instances: [{ graph: "echo_wave", name: "wave" }],
    },
  );

  const nodes: V1NodeDoc[] = [
    makeEntryNode("in_acid", "acid"),
    makeEntryNode("in_water", "water"),
    makeConceptNode("acid_cone", "area_cone", { angle: 0.9, range: 6.5 }, "acid"),
    makeConceptNode("acid_coat", "imbue", { duration: 7.0 }, "acid"),
    makeConceptNode("acid_cat_hold", "hold", { duration: 0.06 }, "acid"),
    makeConceptNode("acid_cat", "catalyze", { boost: 3.0 }, "acid"),
    makeConceptNode("acid_feed", "hold", { duration: 0.35 }, "acid"),
    makeConceptNode("cryo_ring", "area_ring", { innerRadius: 1.2, outerRadius: 4.6 }, "ice"),
    makeConceptNode("cryo_imbue", "imbue", { duration: 7.0 }, "ice"),
    makeConceptNode("cryo_damp", "damp", { factor: 0.3, upkeep: 10 }, "frost"),
    makeConceptNode("cryo_feed", "hold", { duration: 0.35 }, "frost"),
    makeLifNode("reactor_lif", "damage", 42, 7.5),
  ];

  const channels: V1ChannelDoc[] = [
    makeChannel("in_acid", "acid_cone", { weight: wAcidField }),
    makeChannel("acid_cone", "acid_coat", { exit: "flow", weight: wCoat }),
    makeChannel("acid_cone", "acid_cat_hold", { exit: "flow", weight: wCat }),
    makeChannel("acid_cat_hold", "acid_cat", { exit: "rest", weight: 1 }),
    makeChannel("in_acid", "acid_feed", { weight: wAcidFeed }),
    makeChannel("acid_feed", "reactor_lif", { exit: "rest", weight: 1 }),
    makeChannel("in_water", "cryo_ring", { weight: wWaterField }),
    makeChannel("cryo_ring", "cryo_imbue", { exit: "flow", weight: wIceCoat }),
    makeChannel("cryo_ring", "cryo_damp", { exit: "flow", weight: wDamp }),
    makeChannel("in_water", "cryo_feed", { weight: wWaterFeed }),
    makeChannel("cryo_feed", "reactor_lif", { exit: "rest", weight: 1 }),
    makeChannel("reactor_lif", instEnd("detonator", "in"), { weight: 1 }),
  ];

  return composedGraph(
    ALCHEMY_LEXICON_ID,
    { detonator_shell: detonatorShell },
    nodes,
    [{ graph: "detonator_shell", name: "detonator" }],
    channels,
    "composed:alchemical-cryo-acid-reactor",
    "Dual-entry (acid + water) alchemical coincidence reactor driving a nested split_echo damage wave",
  );
}

/* ========================================================================= */
/* Exported High-Order Composed Presets (28)                                 */
/* ========================================================================= */

export const COMPOSED_PRESETS: readonly PresetEntry[] = [
  // ---- 16 Flagship High-Order OGMR v1.0.0 Composed Architectures ----
  {
    id: "composed:finite-pipe-capacitor",
    kind: "composed",
    title: "Finite Pipe Capacitor",
    what: "Finite internal bandwidth pipe (B=450) charging a fast-draining LIF(18, 7.5) capacitor into piercing kinetic lances",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "IN(mana) --B=450--> LIF(18, leak=7.5, kinetic) -> projectile(pierce=3) + FLOW wake",
    featured: true,
    budget: 140,
    graph: buildFinitePipeCapacitor,
  },
  {
    id: "composed:dual-mode-fire-lance",
    kind: "composed",
    title: "Dual-Mode Fire Lance",
    what: "CONTINUOUS flame beam and LIF-pulsed fireball instantiated from one nested projectile-payload subgraph",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "2x nested fire_carrier: direct CONTINUOUS stream + LIF(52) PULSE fireball",
    featured: true,
    budget: 140,
    graph: buildDualModeFireLance,
  },
  {
    id: "composed:beam-splitter-prism",
    kind: "composed",
    title: "Beam Splitter Prism",
    what: "LIF-pulsed scatter(3) prism fanning into 1 shared nested bouncing prism_arm splitting into heat, frost, and electric rings",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "LIF(90, 8.0) -> scatter(3) --MATCH--> 1 shared nested prism_arm -> 1/3 spectral ring",
    featured: true,
    budget: 140,
    graph: buildBeamSplitterPrism,
  },
  {
    id: "composed:contractive-echo-resonator",
    kind: "composed",
    title: "Contractive Echo Resonator",
    what: "True contractive cyclic REST feedback resonator (stage_a <-> stage_b, w=0.45) re-opening hold cycles across LIF gates",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "hold(0.24) --REST(0.45, B=280)--> LIF(10, 8.0) cyclic resonator + split_echo wave release",
    featured: true,
    budget: 140,
    graph: buildContractiveEchoResonator,
  },
  {
    id: "composed:sealed-minefield-network",
    kind: "composed",
    title: "Sealed Minefield Network",
    what: "Downrange scatter(4, forwardDist=7.5) deploying 4 sealed sense_hostile(timeout=6) mines through 1 shared nested mine_cell instance",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "scatter(4, 7.5m) -> 1 shared nested mine_cell(sense_hostile timeout=6) + finale wave",
    featured: true,
    budget: 140,
    graph: buildSealedMinefieldNetwork,
  },
  {
    id: "composed:shatter-recoil-aegis",
    kind: "composed",
    title: "Shatter Recoil Aegis",
    what: "Hexagonal barrier(mana) sustaining FLOW cohesion regen and unsealing REST repel + heat shockwave on shatter",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "bind_caster -> area_polygon(6) -> barrier --REST--> repel + heat wave",
    featured: true,
    budget: 140,
    graph: buildShatterRecoilAegis,
  },
  {
    id: "composed:wet-crit-lightning-storm",
    kind: "composed",
    title: "Wet Crit Lightning Storm",
    what: "Downrange raycast(9) sense_substance(water) strictly gating a wet-crit LIF surge paired with delayed water douse and chain(electric) storm",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "raycast(9) -> sense_substance(water) -> LIF wet-crit chain + delayed water douse + chain(electric)",
    featured: true,
    budget: 140,
    graph: buildWetCritLightningStorm,
  },
  {
    id: "composed:orbiting-frost-battery",
    kind: "composed",
    title: "Orbiting Frost Battery",
    what: "Caster-bound orbit carrying a FLOW hexagonal frost aura and pulse_repeat battery firing icicle shards",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "bind_caster -> orbit --FLOW--> area_polygon(frost) + pulse_repeat -> icicle_shard",
    featured: true,
    budget: 140,
    graph: buildOrbitingFrostBattery,
  },
  {
    id: "composed:leaky-lif-metronome",
    kind: "composed",
    title: "Leaky LIF Metronome",
    what: "Continuous IN throttled through finite B=450 into leaky LIF(20, 7.5) metronome driving pulse_repeat + projectile",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "IN(mana) --B=450--> LIF(20, leak=7.5) -> pulse_repeat(3) -> electric bolts",
    featured: true,
    budget: 160,
    graph: buildLeakyLifMetronome,
  },
  {
    id: "composed:vortex-implosion-cascade",
    kind: "composed",
    title: "Vortex Implosion Cascade",
    what: "Lobbed gravitational trap pairing vortex + attract pull with a timed hold(0.85s) damage + heat detonation",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "projectile -> vortex + attract well + hold(0.85) --REST--> damage + heat",
    featured: true,
    budget: 140,
    graph: buildVortexImplosionCascade,
  },
  {
    id: "composed:alchemical-oil-catalysis",
    kind: "composed",
    title: "Alchemical Oil Catalysis",
    what: "Nested 2-stage alchemical oil imbue + hold(0.5s) + oil->heat catalyze detonation",
    domain: "spatial",
    group: "composed",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "projectile -> nested oil_stage(imbue + hold -> ignition_core catalyze(heat))",
    featured: true,
    budget: 140,
    graph: buildAlchemicalOilCatalysis,
  },
  {
    id: "composed:raycast-blink-backstab",
    kind: "composed",
    title: "Raycast Blink Backstab",
    what: "Hitscan raycast triggering teleport, forward electric and damage backstab cones, immediate caster barrier, and delayed cloak escape",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "raycast --MATCH--> teleport --MATCH--> area_cone(electric/damage) + bind_caster(barrier + hold -> cloak)",
    featured: true,
    budget: 140,
    graph: buildRaycastBlinkBackstab,
  },
  {
    id: "composed:swap-trap-ambush",
    kind: "composed",
    title: "Swap Trap Ambush",
    what: "Sealed sense_hostile ward swapping an approaching target into a hexagonal acid + anchor pit on swap MATCH while veiling the caster",
    domain: "spatial",
    group: "composed",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "area_polygon -> sense_hostile --MATCH--> swap --MATCH--> jolt + acid/imbue/anchor pit + bind_caster veil",
    featured: true,
    budget: 140,
    graph: buildSwapTrapAmbush,
  },
  {
    id: "composed:hexagram-sanctuary",
    kind: "composed",
    title: "Hexagram Sanctuary",
    what: "Caster-bound hexagonal cohesion barrier paired with a caster-bound cohesion healing and radiance dispel sanctuary",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "bind_caster -> area_polygon(6) -> barrier(cohesion) + bind_caster -> manifest(cohesion) + dispel",
    featured: true,
    budget: 140,
    graph: buildHexagramSanctuary,
  },
  {
    id: "composed:tether-slingshot",
    kind: "composed",
    title: "Tether Slingshot",
    what: "Raycast grapple linking elastic tether tension with a timed kinetic launch and piercing follow-up bolt",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "raycast --MATCH--> tether + hold(0.22) -> launch + projectile(pierce=2)",
    featured: true,
    budget: 140,
    graph: buildTetherSlingshot,
  },
  {
    id: "composed:excavate-lava-flood",
    kind: "composed",
    title: "Excavate Lava Flood",
    what: "Carves a rock basin via excavate, pours lava on MATCH, and holds before quenching with water into alloyed stone",
    domain: "spatial",
    group: "composed",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "raycast -> excavate --MATCH--> lava + hold(0.85) -> water quench + stone alloy",
    featured: true,
    budget: 160,
    graph: buildExcavateLavaFlood,
  },

  // ---- 12 Additional High-Order Multi-Subgraph & Multi-Entry Architectures ----
  {
    id: "composed:three-tier-fractal-cascade",
    kind: "composed",
    title: "Three-Tier Fractal Cascade",
    what: "3-level recursive nested subgraph tree (root -> tier1_branch -> tier2_cluster -> tier3_leaf)",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "3-level recursive nested subgraphs with scatter + projectile fanning",
    featured: true,
    budget: 160,
    graph: buildThreeTierFractalCascade,
  },
  {
    id: "composed:dual-entry-thermal-coincidence",
    kind: "composed",
    title: "Dual-Entry Thermal Coincidence",
    what: "Two LIF-pulsed root entries (heat + frost) converging via homing wings onto a fast-draining LIF(45, 7.0) mergeLoci gate",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "entryCount=2 (LIF heat + LIF frost) -> homing wings -> LIF(45, 7.0) mergeLoci wave",
    featured: true,
    budget: 140,
    graph: buildDualEntryThermalCoincidence,
  },
  {
    id: "composed:alchemical-forge-anvil",
    kind: "composed",
    title: "Alchemical Forge Anvil",
    what: "Forward-offset stone wall tempered into metal via hold(0.08) + alloy and ringed by a molten lava moat and barrier",
    domain: "spatial",
    group: "composed",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "scatter(1, 0, 3) -> area_wall(stone -> hold(0.08) -> alloy metal) + area_ring(lava + barrier)",
    budget: 200,
    graph: buildAlchemicalForgeAnvil,
  },
  {
    id: "composed:gunpowder-chain-detonator",
    kind: "composed",
    title: "Gunpowder Chain Detonator",
    what: "Staggered downrange line (7.0m / 9.5m / 12.0m) deploying 3 gunpowder kegs through 1 shared keg_unit instance catalyzing overlapping kinetic-heat shockwaves",
    domain: "spatial",
    group: "composed",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "3x staggered scatter(1, 0, 7/9.5/12m) -> 1 shared keg_unit(manifest + hold -> catalyze(gunpowder) + wave(kinetic))",
    budget: 150,
    graph: buildGunpowderChainDetonator,
  },
  {
    id: "composed:boomerang-vortex-harvester",
    kind: "composed",
    title: "Boomerang Vortex Harvester",
    what: "Returning boomerang towing a FLOW vortex, arcing MATCH chain lightning, and restoring caster cohesion on catch",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "boomerang --FLOW--> vortex, --MATCH--> chain(electric), --REST--> bind_caster heal",
    budget: 140,
    graph: buildBoomerangVortexHarvester,
  },
  {
    id: "composed:binary-fractal-reuse",
    kind: "composed",
    title: "Binary Fractal Reuse",
    what: "7-instance depth-3 binary branching tree instantiated from ONE shared electric bolt subgraph branching on MATCH and REST",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "1 subgraph (fractal_bolt) instantiated 7 times into a depth-3 MATCH/REST binary tree",
    budget: 160,
    graph: buildBinaryFractalReuse,
  },
  {
    id: "composed:alchemical-transmute-distillery",
    kind: "composed",
    title: "Alchemical Transmute Distillery",
    what: "Raycast-aimed alchemical distillery transmuting mid-field puddles, depositing and distilling blood, then imbuing and catalyzing acid",
    domain: "spatial",
    group: "composed",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "raycast(9) -> transmute(wood) + manifest/hold/distill(blood) + imbue(poison) + hold/catalyze(acid)",
    budget: 150,
    graph: buildAlchemicalTransmuteDistillery,
  },
  {
    id: "composed:twin-beacon-lif-resonance",
    kind: "composed",
    title: "Twin Beacon LIF Resonance",
    what: "Two phase-shifted pulse_repeat beacons synchronizing repeatedly across a fast-draining LIF(30, 7.5) wave core",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "2x pulse_repeat beacons (phase shift via hold(0.06)) -> LIF(30, 7.5) -> wave",
    budget: 160,
    graph: buildTwinBeaconLifResonance,
  },
  {
    id: "composed:glacial-slime-bastion",
    kind: "composed",
    title: "Glacial Slime Bastion",
    what: "3-layer defensive fortification combining manifested and alloyed ice rampart, adhesive slime moat, and forward motion repulsor",
    domain: "spatial",
    group: "composed",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "manifest(ice) + hold(0.08) + alloy(ice) wall + slime damp/anchor/imbue ring + sense_motion -> repel",
    budget: 180,
    graph: buildGlacialSlimeBastion,
  },
  {
    id: "composed:orbital-turret-carrier",
    kind: "composed",
    title: "Orbital Turret Carrier",
    what: "Homing carrier deploying an orbiting pulse_repeat turret on MATCH/REST firing 3-way plasma scatter volleys and a terminal wave",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "projectile --MATCH/REST--> orbit --FLOW--> pulse_repeat -> scatter(3) plasma bolts + end_wave",
    budget: 160,
    graph: buildOrbitalTurretCarrier,
  },
  {
    id: "composed:triage-ward-sanctuary",
    kind: "composed",
    title: "Triage Ward Sanctuary",
    what: "Dual-sensor support matrix routing wounded allies to heal + barrier + cloak and healthy allies to haste + dispel",
    domain: "spatial",
    group: "composed",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "sense_ally -> sense_vitality(0.65) branching emergency_triage vs ambient_blessing",
    budget: 150,
    graph: buildTriageWardSanctuary,
  },
  {
    id: "composed:alchemical-cryo-acid-reactor",
    kind: "composed",
    title: "Alchemical Cryo-Acid Reactor",
    what: "Dual-entry (acid + water) alchemical coincidence reactor driving a nested split_echo damage shockwave",
    domain: "spatial",
    group: "composed",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "entryCount=2 (acid + water) -> imbue/catalyze/damp + hold -> LIF -> nested split_echo wave",
    featured: true,
    budget: 160,
    graph: buildAlchemicalCryoAcidReactor,
  },
];
