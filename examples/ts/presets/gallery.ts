/**
 * Pure Spatial & Alchemical OGMR v1.0.0 Spell Gallery (`examples/ts/presets/gallery.ts`).
 *
 * Showcases every concept and measure across the layered spatial lexicons:
 * - `ogmr.physical.v1` (40 presets): `PULSE` vs `CONTINUOUS` projectile duality,
 *   bounce/pierce/homing ballistics, distinct carriers (`boomerang`, `orbit`,
 *   `chain`, `wave`), spatial kinematics (`teleport`, `swap`, `tether`, `launch`),
 *   typed locus geometry shapers (`area_polygon` sides 3/4/5/6/0, `area_cone`,
 *   `area_wall`, `area_ring`, `scatter`, `raycast`, `bind_caster`, `bind_surface`),
 *   all 10 reversible persistent fields (`barrier`, `attract`, `repel`, `vortex`,
 *   `levitate`, `accelerate`, `damp`, `weaken`, `anchor`, `cloak`), all 6 world
 *   sensors (`sense_entity`, `sense_hostile`, `sense_ally`, `sense_substance`,
 *   `sense_vitality`, `sense_motion`), `excavate`, `dispel`, `hold`, `pulse_repeat`,
 *   and `split_echo`.
 * - `ogmr.alchemy.v1` (9 presets): reagent coating (`imbue`), reaction catalysis
 *   (`catalyze`), phase transmutation (`transmute`), extraction (`distill`), and
 *   structural tempering (`alloy`) across `oil`, `gunpowder`, `acid`, `lava`,
 *   `poison`, `slime`, `blood`, `ice`, `water`, and `stone`.
 *
 * Zero legacy concepts, zero enum mode-dispatch parameters, 100% reachable
 * conversions, and exact dyadic sub-Markov channel weights.
 */
import {
  directGraph,
  dyadicBudgetPair,
  dyadicShare,
  dyadicWeights,
  makeAreaGraph,
  makeBeamGraph,
  makeBoltGraph,
  makeChannel,
  makeConceptNode,
  makeEntryNode,
  makeLifNode,
  type BoltGraphOptions,
  type EffectSpec,
} from "./builders.ts";
import { ALCHEMY_LEXICON_ID, PHYSICAL_LEXICON_ID } from "./lexicon.ts";
import type { PresetEntry, V1ChannelDoc, V1GraphDoc, V1NodeDoc } from "./types.ts";

/** Single-shot ballistic bolt gated by hold(0.02s) so one click fires one crisp volley at any budget. */
function makeSingleShotBoltGraph(opts: BoltGraphOptions): V1GraphDoc {
  const entryMeasure = opts.entryMeasure ?? "mana";
  const carrierMeasure = opts.carrierMeasure ?? entryMeasure;
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", entryMeasure),
    makeConceptNode("gate", "hold", { duration: 0.02 }, entryMeasure),
  ];
  const channels: V1ChannelDoc[] = [makeChannel("in", "gate", { weight: 1 })];
  let cursor = "gate";
  let cursorExit: "rest" | "match" = "rest";

  if (opts.scatter) {
    nodes.push(makeConceptNode("scatter", "scatter", opts.scatter as Record<string, number>, carrierMeasure));
    channels.push(makeChannel(cursor, "scatter", { exit: cursorExit, weight: 1 }));
    cursor = "scatter";
    cursorExit = "match";
  }

  nodes.push(
    makeConceptNode("proj", "projectile", opts.projectile as Record<string, number> | undefined, carrierMeasure),
  );
  channels.push(makeChannel(cursor, "proj", { exit: cursorExit, weight: 1 }));

  if (opts.trail) {
    const trailW = dyadicShare(Math.min(0.25, opts.trail.weight ?? 0.2), 1);
    nodes.push(makeConceptNode("trail", opts.trail.concept ?? "manifest", opts.trail.params, opts.trail.measure));
    channels.push(makeChannel("proj", "trail", { exit: "flow", weight: trailW }));
  }

  const payloads: readonly EffectSpec[] =
    opts.payloads && opts.payloads.length > 0
      ? opts.payloads
      : [{ concept: opts.payloadConcept ?? "manifest", measure: opts.payloadMeasure ?? "damage", params: opts.payloadParams, weight: 1 }];

  const wireTarget = opts.impactArea ? "area" : "proj";
  const wireExit = opts.impactArea ? "flow" : "match";
  if (opts.impactArea) {
    nodes.push(
      makeConceptNode("area", opts.impactArea.concept, opts.impactArea.params, opts.impactArea.measure ?? carrierMeasure),
    );
    channels.push(makeChannel("proj", "area", { exit: "match", weight: 1 }));
  }
  const pWeights = dyadicWeights(payloads.map((e) => e.weight ?? 1), 1);
  for (let i = 0; i < payloads.length; i++) {
    const e = payloads[i]!;
    const w = pWeights[i]!;
    if (w <= 0) continue;
    const name = payloads.length === 1 ? "hit" : `hit_${i}`;
    nodes.push(makeConceptNode(name, e.concept ?? "manifest", e.params, e.measure));
    channels.push(makeChannel(wireTarget, name, { exit: wireExit, weight: w }));
  }

  if (opts.onExpire) {
    const expW = dyadicShare(opts.onExpire.weight ?? 1, 1);
    nodes.push(makeConceptNode("expire", opts.onExpire.concept ?? "manifest", opts.onExpire.params, opts.onExpire.measure));
    channels.push(makeChannel("proj", "expire", { exit: "rest", weight: expW }));
  }

  return directGraph(opts.lexicon ?? PHYSICAL_LEXICON_ID, nodes, channels, opts.id, opts.doc);
}

/* ========================================================================= */
/* Multi-Branch & Specialized Gallery Graph Builders                         */
/* ========================================================================= */

function buildFrostBoomerangGraph(): V1GraphDoc {
  const [wFrost, wDmg] = dyadicWeights([0.65, 0.35], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
    makeConceptNode("rang", "boomerang", { speed: 20, returnDist: 10, radius: 0.35 }, "mana"),
    makeConceptNode("trail", "manifest", { rate: 14 }, "radiance"),
    makeConceptNode("hit_frost", "manifest", { rate: 0 }, "frost"),
    makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
    makeConceptNode("catch_self", "bind_caster", undefined, "frost"),
    makeConceptNode("catch_ring", "area_ring", { innerRadius: 1.6, outerRadius: 3.4 }, "frost"),
    makeConceptNode("catch_burst", "manifest", { rate: 0 }, "frost"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "gate", { weight: 1 }),
    makeChannel("gate", "rang", { exit: "rest", weight: 1 }),
    makeChannel("rang", "trail", { exit: "flow", weight: 0.25 }),
    makeChannel("rang", "hit_frost", { exit: "match", weight: wFrost! }),
    makeChannel("rang", "hit_dmg", { exit: "match", weight: wDmg! }),
    makeChannel("rang", "catch_self", { exit: "rest", weight: 1 }),
    makeChannel("catch_self", "catch_ring", { exit: "flow", weight: 1 }),
    makeChannel("catch_ring", "catch_burst", { exit: "flow", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:frost-boomerang",
    "Single-shot curved returning frost boomerang slicing targets on MATCH and catching into a caster-safe hollow frost ring on REST",
  );
}

function buildOrbitalFlameRingGraph(): V1GraphDoc {
  const [wFlowHeat, wFlowRad] = dyadicWeights([0.75, 0.25], 1);
  const [wHitDmg, wHitHeat] = dyadicWeights([0.6, 0.4], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "heat"),
    makeConceptNode("anchor", "bind_caster", undefined, "heat"),
    makeConceptNode(
      "orb",
      "orbit",
      { radius: 3.0, angularSpeed: 4.5, phaseOffset: 0, duration: 3.5 },
      "heat",
    ),
    makeConceptNode("orb_zone", "area_polygon", { sides: 0, radius: 1.1 }, "heat"),
    makeConceptNode("orb_burn", "manifest", { rate: 18 }, "heat"),
    makeConceptNode("orb_glow", "manifest", { rate: 12 }, "radiance"),
    makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
    makeConceptNode("hit_heat", "manifest", { rate: 0 }, "heat"),
    makeConceptNode("end_center", "bind_caster", undefined, "heat"),
    makeConceptNode("end_ring", "area_ring", { innerRadius: 1.8, outerRadius: 4.8 }, "heat"),
    makeConceptNode("end_nova", "manifest", { rate: 0 }, "heat"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "anchor", { weight: 1 }),
    makeChannel("anchor", "orb", { exit: "flow", weight: 1 }),
    makeChannel("orb", "orb_zone", { exit: "flow", weight: 0.65 }),
    makeChannel("orb_zone", "orb_burn", { exit: "flow", weight: wFlowHeat! }),
    makeChannel("orb_zone", "orb_glow", { exit: "flow", weight: wFlowRad! }),
    makeChannel("orb", "hit_dmg", { exit: "match", weight: wHitDmg! }),
    makeChannel("orb", "hit_heat", { exit: "match", weight: wHitHeat! }),
    makeChannel("orb", "end_center", { exit: "rest", weight: 1 }),
    makeChannel("end_center", "end_ring", { exit: "flow", weight: 1 }),
    makeChannel("end_ring", "end_nova", { exit: "flow", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:orbital-flame-ring",
    "Caster-bound orbiting flame ring emitting continuous FLOW heat, MATCH impact scorch, and a caster-centered hollow REST ring nova",
  );
}

function buildChainLightningGraph(): V1GraphDoc {
  const [wElec, wDmg] = dyadicWeights([0.7, 0.3], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "electric"),
    makeConceptNode("gate", "hold", { duration: 0.02 }, "electric"),
    makeConceptNode("arc", "chain", { maxHops: 5, jumpRange: 7.5 }, "electric"),
    makeConceptNode("hit_elec", "manifest", { rate: 0 }, "electric"),
    makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
    makeConceptNode("ground", "manifest", { rate: 0 }, "electric"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "gate", { weight: 1 }),
    makeChannel("gate", "arc", { exit: "rest", weight: 1 }),
    makeChannel("arc", "hit_elec", { exit: "match", weight: wElec! }),
    makeChannel("arc", "hit_dmg", { exit: "match", weight: wDmg! }),
    makeChannel("arc", "ground", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:chain-lightning",
    "Single-shot electric chain arcing across up to 5 nearby targets via MATCH",
  );
}

function buildKineticShockwaveGraph(): V1GraphDoc {
  const [wPush, wHit] = dyadicBudgetPair(0.55, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "kinetic"),
    makeConceptNode("gate", "hold", { duration: 0.02 }, "kinetic"),
    makeConceptNode("shock", "wave", { expandSpeed: 14, maxRadius: 9.0 }, "kinetic"),
    makeConceptNode("push", "launch", { impulseScale: 10 }, "kinetic"),
    makeConceptNode("strike", "manifest", { rate: 0 }, "kinetic"),
    makeConceptNode("rim", "manifest", { rate: 0 }, "damage"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "gate", { weight: 1 }),
    makeChannel("gate", "shock", { exit: "rest", weight: 1 }),
    makeChannel("shock", "push", { exit: "match", weight: wPush }),
    makeChannel("shock", "strike", { exit: "match", weight: wHit }),
    makeChannel("shock", "rim", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:kinetic-shockwave",
    "Single-shot expanding kinetic radial wave launching targets outward on MATCH and snapping on REST",
  );
}

function buildFrostNovaWaveGraph(): V1GraphDoc {
  const [wChill, wSlow] = dyadicBudgetPair(0.6, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "frost"),
    makeConceptNode("gate", "hold", { duration: 0.02 }, "frost"),
    makeConceptNode("nova", "wave", { expandSpeed: 11, maxRadius: 8.5 }, "frost"),
    makeConceptNode("chill", "manifest", { rate: 0 }, "frost"),
    makeConceptNode("slow", "damp", { factor: 0.35, upkeep: 12 }, "frost"),
    makeConceptNode("shatter", "manifest", { rate: 0 }, "damage"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "gate", { weight: 1 }),
    makeChannel("gate", "nova", { exit: "rest", weight: 1 }),
    makeChannel("nova", "chill", { exit: "match", weight: wChill }),
    makeChannel("nova", "slow", { exit: "match", weight: wSlow }),
    makeChannel("nova", "shatter", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:frost-nova-wave",
    "Single-shot cryogenic expanding wave chilling and damping targets crossed by the wavefront",
  );
}

function buildBlinkStepGraph(): V1GraphDoc {
  const [wSigil, wArc] = dyadicBudgetPair(0.45, 1);
  const [wRad, wWard] = dyadicBudgetPair(0.35, 1);
  const [wKin, wPush] = dyadicBudgetPair(0.6, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
    makeConceptNode("aim", "raycast", { maxRange: 9.0 }, "mana"),
    makeConceptNode("blink", "teleport", { maxRange: 9.0 }, "mana"),
    makeConceptNode("tri", "area_polygon", { sides: 3, radius: 2.6 }, "mana"),
    makeConceptNode("flash_rad", "manifest", { rate: 0 }, "radiance"),
    makeConceptNode("ward", "barrier", { strength: 160, upkeep: 4 }, "mana"),
    makeConceptNode("arc", "area_cone", { angle: 1.1, range: 5.5 }, "kinetic"),
    makeConceptNode("flash_kin", "manifest", { rate: 0 }, "kinetic"),
    makeConceptNode("shove", "launch", { impulseScale: 10 }, "kinetic"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "gate", { weight: 1 }),
    makeChannel("gate", "aim", { exit: "rest", weight: 1 }),
    makeChannel("aim", "blink", { exit: "match", weight: 1 }),
    makeChannel("aim", "blink", { exit: "rest", weight: 1 }),
    makeChannel("blink", "tri", { exit: "match", weight: wSigil }),
    makeChannel("tri", "flash_rad", { exit: "flow", weight: wRad }),
    makeChannel("tri", "ward", { exit: "flow", weight: wWard }),
    makeChannel("blink", "arc", { exit: "match", weight: wArc }),
    makeChannel("arc", "flash_kin", { exit: "flow", weight: wKin }),
    makeChannel("arc", "shove", { exit: "flow", weight: wPush }),
    makeChannel("blink", "arc", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:blink-step",
    "Single-shot 9m forward raycast blink teleporting into a triangular radiance ward sigil and forward kinetic knockback cone",
  );
}

function buildRaycastBlinkGraph(): V1GraphDoc {
  const [wWarp, wStrike] = dyadicBudgetPair(0.6, 1);
  const [wArc, wWard] = dyadicBudgetPair(0.7, 1);
  const [wZap, wPush] = dyadicBudgetPair(0.55, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "electric"),
    makeConceptNode("ray", "raycast", { maxRange: 20 }, "electric"),
    makeConceptNode("warp_hit", "teleport", { maxRange: 20 }, "electric"),
    makeConceptNode("arrival_arc", "area_cone", { angle: 1.1, range: 5.5 }, "electric"),
    makeConceptNode("arrival", "manifest", { rate: 0 }, "electric"),
    makeConceptNode("arrival_shove", "launch", { impulseScale: 12 }, "kinetic"),
    makeConceptNode("arrival_ring", "area_polygon", { sides: 0, radius: 2.6 }, "electric"),
    makeConceptNode("arrival_ward", "barrier", { strength: 140, upkeep: 5 }, "electric"),
    makeConceptNode("target_jolt", "manifest", { rate: 0 }, "electric"),
    makeConceptNode("warp_max", "teleport", { maxRange: 20 }, "electric"),
    makeConceptNode("far_arc", "area_cone", { angle: 1.0, range: 5.0 }, "electric"),
    makeConceptNode("far_spark", "manifest", { rate: 0 }, "electric"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "ray", { weight: 1 }),
    makeChannel("ray", "warp_hit", { exit: "match", weight: wWarp }),
    makeChannel("warp_hit", "arrival_arc", { exit: "match", weight: wArc }),
    makeChannel("arrival_arc", "arrival", { exit: "flow", weight: wZap }),
    makeChannel("arrival_arc", "arrival_shove", { exit: "flow", weight: wPush }),
    makeChannel("warp_hit", "arrival_ring", { exit: "match", weight: wWard }),
    makeChannel("arrival_ring", "arrival_ward", { exit: "flow", weight: 1 }),
    makeChannel("ray", "target_jolt", { exit: "match", weight: wStrike }),
    makeChannel("ray", "warp_max", { exit: "rest", weight: 1 }),
    makeChannel("warp_max", "far_arc", { exit: "match", weight: 1 }),
    makeChannel("warp_max", "far_arc", { exit: "rest", weight: 1 }),
    makeChannel("far_arc", "far_spark", { exit: "flow", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:raycast-blink",
    "Hitscan 20m raycast blinking the caster all the way to the hit point with an electric arrival shock cone, knockback, and protective ward",
  );
}

function buildPositionSwapGraph(): V1GraphDoc {
  const [wElec, wKin] = dyadicBudgetPair(0.5, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("ray", "raycast", { maxRange: 18 }, "mana"),
    makeConceptNode("exchange", "swap", { maxRange: 18 }, "mana"),
    makeConceptNode("jolt_e", "manifest", { rate: 0 }, "electric"),
    makeConceptNode("jolt_k", "manifest", { rate: 0 }, "kinetic"),
    makeConceptNode("miss_glow", "manifest", { rate: 0 }, "radiance"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "ray", { weight: 1 }),
    makeChannel("ray", "exchange", { exit: "match", weight: 1 }),
    makeChannel("exchange", "jolt_e", { exit: "match", weight: wElec }),
    makeChannel("exchange", "jolt_k", { exit: "match", weight: wKin }),
    makeChannel("ray", "miss_glow", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:position-swap",
    "Raycast targeting a body to swap spatial coordinates with the caster",
  );
}

function buildElasticGrappleGraph(): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "kinetic"),
    makeConceptNode("ray", "raycast", { maxRange: 16 }, "kinetic"),
    makeConceptNode("rope", "tether", { stiffness: 28, maxLength: 10, upkeep: 8 }, "kinetic"),
    makeConceptNode("snap", "manifest", { rate: 0 }, "kinetic"),
    makeConceptNode("whiff", "manifest", { rate: 0 }, "kinetic"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "ray", { weight: 1 }),
    makeChannel("ray", "rope", { exit: "match", weight: 1 }),
    makeChannel("rope", "snap", { exit: "rest", weight: 1 }),
    makeChannel("ray", "whiff", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:elastic-grapple",
    "Raycast-anchored reversible elastic tether binding two bodies while upkeep flows",
  );
}

function buildUpwardImpulseDashGraph(): V1GraphDoc {
  const [wWake, wGust] = dyadicBudgetPair(0.6, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "kinetic"),
    makeConceptNode("self", "bind_caster", undefined, "kinetic"),
    makeConceptNode("boost", "launch", { impulseScale: 2.8 }, "kinetic"),
    makeConceptNode("wake_cone", "area_cone", { angle: 1.2, range: 5.5 }, "kinetic"),
    makeConceptNode("wake", "manifest", { rate: 0 }, "kinetic"),
    makeConceptNode("gust", "repel", { strength: 30, upkeep: 12 }, "kinetic"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "self", { weight: 1 }),
    makeChannel("self", "boost", { exit: "flow", weight: 1 }),
    makeChannel("boost", "wake_cone", { exit: "rest", weight: 1 }),
    makeChannel("wake_cone", "wake", { exit: "flow", weight: wWake }),
    makeChannel("wake_cone", "gust", { exit: "flow", weight: wGust }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:upward-impulse-dash",
    "Caster-bound single kinetic dash impulse emitting a forward kinetic slipstream wake and repulsor cone",
  );
}

function buildStoneWallGraph(): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "stone"),
    makeConceptNode("offset", "scatter", { count: 1, spreadAngle: 0, forwardDist: 2.9 }, "stone"),
    makeConceptNode("surf", "bind_surface", { maxDrop: 12 }, "stone"),
    makeConceptNode("wall", "area_wall", { width: 5.0, thickness: 0.8 }, "stone"),
    makeConceptNode("place", "manifest", { rate: 0 }, "stone"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "offset", { weight: 1 }),
    makeChannel("offset", "surf", { exit: "match", weight: 1 }),
    makeChannel("surf", "wall", { exit: "flow", weight: 1 }),
    makeChannel("wall", "place", { exit: "flow", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:stone-wall",
    "Forward-offset surface-grounded transverse stone slab wall blocking the lane ahead of caster",
  );
}

function buildPentagramFrostSealGraph(): V1GraphDoc {
  const [wFrost, wDmg] = dyadicBudgetPair(0.65, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "frost"),
    makeConceptNode("aim", "raycast", { maxRange: 8.0 }, "frost"),
    makeConceptNode("pent", "area_polygon", { sides: 5, radius: 4.2 }, "frost"),
    makeConceptNode("seal", "hold", { duration: 1.4 }, "frost"),
    makeConceptNode("burst_f", "manifest", { rate: 0 }, "frost"),
    makeConceptNode("burst_d", "manifest", { rate: 0 }, "damage"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "aim", { weight: 1 }),
    makeChannel("aim", "pent", { exit: "match", weight: 1 }),
    makeChannel("aim", "pent", { exit: "rest", weight: 1 }),
    makeChannel("pent", "seal", { exit: "flow", weight: 1 }),
    makeChannel("seal", "burst_f", { exit: "rest", weight: wFrost }),
    makeChannel("seal", "burst_d", { exit: "rest", weight: wDmg }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:pentagram-frost-seal",
    "Raycast-targeted 5-sided pentagonal locus held sealed for 1.4s before unsealing a cryogenic burst",
  );
}

function buildHexAegisBarrierGraph(): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("self", "bind_caster", undefined, "mana"),
    makeConceptNode("hex", "area_polygon", { sides: 6, radius: 3.4 }, "mana"),
    makeConceptNode("ward", "barrier", { strength: 90, upkeep: 10 }, "mana"),
    makeConceptNode("recoil", "repel", { strength: 22, upkeep: 12 }, "mana"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "self", { weight: 1 }),
    makeChannel("self", "hex", { exit: "flow", weight: 1 }),
    makeChannel("hex", "ward", { exit: "flow", weight: 1 }),
    makeChannel("ward", "recoil", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:hex-aegis-barrier",
    "Hexagonal caster-bound arcane barrier unsealing into a repulsion wave on collapse",
  );
}

function buildFlameThornBarrierGraph(): V1GraphDoc {
  const [wHeat, wDmg] = dyadicBudgetPair(0.65, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "heat"),
    makeConceptNode("self", "bind_caster", undefined, "heat"),
    makeConceptNode("hex", "area_polygon", { sides: 6, radius: 2.8 }, "heat"),
    makeConceptNode("shield", "barrier", { strength: 80, upkeep: 12 }, "heat"),
    makeConceptNode("thorns", "manifest", { rate: 22 }, "heat"),
    makeConceptNode("nova_ring", "area_ring", { innerRadius: 1.0, outerRadius: 4.5 }, "heat"),
    makeConceptNode("nova_heat", "manifest", { rate: 0 }, "heat"),
    makeConceptNode("nova_dmg", "manifest", { rate: 0 }, "damage"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "self", { weight: 1 }),
    makeChannel("self", "hex", { exit: "flow", weight: 1 }),
    makeChannel("hex", "shield", { exit: "flow", weight: 1 }),
    makeChannel("shield", "thorns", { exit: "flow", weight: 0.35 }),
    makeChannel("shield", "nova_ring", { exit: "rest", weight: 1 }),
    makeChannel("nova_ring", "nova_heat", { exit: "flow", weight: wHeat }),
    makeChannel("nova_ring", "nova_dmg", { exit: "flow", weight: wDmg }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:flame-thorn-barrier",
    "Thermal barrier radiating continuous FLOW flame thorns and erupting into a heat ring on shatter",
  );
}

function buildProximityMineGraph(): V1GraphDoc {
  const [wDmg, wKin] = dyadicBudgetPair(0.6, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("zone", "area_polygon", { sides: 4, radius: 3.4 }, "mana"),
    makeConceptNode("mine", "sense_hostile", { minCount: 1, timeout: 8 }, "mana"),
    makeConceptNode("blast_dmg", "manifest", { rate: 0 }, "damage"),
    makeConceptNode("blast_kin", "manifest", { rate: 0 }, "kinetic"),
    makeConceptNode("disarm", "manifest", { rate: 0 }, "radiance"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "zone", { weight: 1 }),
    makeChannel("zone", "mine", { exit: "flow", weight: 1 }),
    makeChannel("mine", "blast_dmg", { exit: "match", weight: wDmg }),
    makeChannel("mine", "blast_kin", { exit: "match", weight: wKin }),
    makeChannel("mine", "disarm", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:proximity-mine",
    "Sealed square hostile-proximity mine waiting up to 8s before detonating on MATCH or disarming on REST",
  );
}

function buildWetLightningTrapGraph(): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
    makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.2 }, "mana"),
    makeConceptNode("wet_sensor", "sense_substance", { threshold: 0.5, timeout: 2.5 }, "water"),
    makeConceptNode("shock_arc", "chain", { maxHops: 5, jumpRange: 7.5 }, "damage"),
    makeConceptNode("shock_hit", "manifest", { rate: 0 }, "damage"),
    makeConceptNode("shock_end", "manifest", { rate: 0 }, "damage"),
    makeConceptNode("dry_mist", "manifest", { rate: 0 }, "water"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "aim", { weight: 1 }),
    makeChannel("aim", "zone", { exit: "match", weight: 1 }),
    makeChannel("aim", "zone", { exit: "rest", weight: 1 }),
    makeChannel("zone", "wet_sensor", { exit: "flow", weight: 1 }),
    makeChannel("wet_sensor", "shock_arc", { exit: "match", weight: 1 }),
    makeChannel("wet_sensor", "dry_mist", { exit: "rest", weight: 1 }),
    makeChannel("shock_arc", "shock_hit", { exit: "match", weight: 1 }),
    makeChannel("shock_arc", "shock_end", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:wet-lightning-trap",
    "Downrange raycast(10) wet-substance trap strictly gated behind sense_substance(water, timeout=2.5s) MATCH before discharging a high-voltage shock chain",
  );
}

function buildLowHpTriageHealGraph(): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "cohesion"),
    makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.8 }, "cohesion"),
    makeConceptNode("vit", "sense_vitality", { hpRatio: 0.6, timeout: 4 }, "cohesion"),
    makeConceptNode("ally", "sense_ally", { minCount: 1, timeout: 4 }, "cohesion"),
    makeConceptNode("surge_heal", "manifest", { rate: 0 }, "cohesion"),
    makeConceptNode("steady_heal", "manifest", { rate: 16 }, "cohesion"),
    makeConceptNode("ambient_heal", "manifest", { rate: 12 }, "cohesion"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "zone", { weight: 1 }),
    makeChannel("zone", "vit", { exit: "flow", weight: 1 }),
    makeChannel("vit", "ally", { exit: "match", weight: 1 }),
    makeChannel("ally", "surge_heal", { exit: "match", weight: 1 }),
    makeChannel("ally", "steady_heal", { exit: "rest", weight: 1 }),
    makeChannel("vit", "ambient_heal", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:low-hp-triage-heal",
    "Allied triage ward sensing wounded allies below 60% vitality for emergency cohesion restoration",
  );
}

function buildTunnelBoreGraph(): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "kinetic"),
    makeConceptNode("ray", "raycast", { maxRange: 18 }, "kinetic"),
    makeConceptNode("bore", "area_polygon", { sides: 0, radius: 1.8 }, "kinetic"),
    makeConceptNode("dig", "excavate", { hardness: 6.0 }, "kinetic"),
    makeConceptNode("rubble", "manifest", { rate: 0 }, "kinetic"),
    makeConceptNode("end_dig", "excavate", { hardness: 4.0 }, "kinetic"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "ray", { weight: 1 }),
    makeChannel("ray", "bore", { exit: "match", weight: 1 }),
    makeChannel("bore", "dig", { exit: "flow", weight: 1 }),
    makeChannel("dig", "rubble", { exit: "rest", weight: 1 }),
    makeChannel("ray", "end_dig", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:tunnel-bore",
    "Raycast-targeted kinetic excavation bore carving solid terrain along the aim line",
  );
}

function buildMotionTripwireSnareGraph(): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "kinetic"),
    makeConceptNode("offset", "scatter", { count: 1, spreadAngle: 0, forwardDist: 3.5 }, "kinetic"),
    makeConceptNode("trip", "area_wall", { width: 6.0, thickness: 1.6 }, "kinetic"),
    makeConceptNode("hostile", "sense_hostile", { minCount: 1, timeout: 8 }, "kinetic"),
    makeConceptNode("motion", "sense_motion", { minSpeed: 1.0, timeout: 8 }, "kinetic"),
    makeConceptNode("snare", "anchor", { strength: 50, upkeep: 10 }, "kinetic"),
    makeConceptNode("pulse", "manifest", { rate: 0 }, "kinetic"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "offset", { weight: 1 }),
    makeChannel("offset", "trip", { exit: "match", weight: 1 }),
    makeChannel("trip", "hostile", { exit: "flow", weight: 1 }),
    makeChannel("hostile", "motion", { exit: "match", weight: 1 }),
    makeChannel("motion", "snare", { exit: "match", weight: 1 }),
    makeChannel("hostile", "pulse", { exit: "rest", weight: 1 }),
    makeChannel("motion", "pulse", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:motion-tripwire-snare",
    "Forward wall-shaped hostile motion tripwire locking moving intruders in a reversible anchor field without tripping on allies",
  );
}

function buildSentinelPulseWardGraph(): V1GraphDoc {
  const [wRad, wHeat] = dyadicBudgetPair(0.6, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "radiance"),
    makeConceptNode("offset", "scatter", { count: 1, spreadAngle: 0, forwardDist: 4.0 }, "radiance"),
    makeConceptNode("tri", "area_polygon", { sides: 3, radius: 4.5 }, "radiance"),
    makeConceptNode("detect", "sense_entity", { minCount: 1, timeout: 6 }, "radiance"),
    makeConceptNode("bursts", "pulse_repeat", { count: 4, interval: 0.35 }, "radiance"),
    makeConceptNode("flash", "manifest", { rate: 0 }, "radiance"),
    makeConceptNode("warm", "manifest", { rate: 0 }, "heat"),
    makeConceptNode("tail", "manifest", { rate: 0 }, "radiance"),
    makeConceptNode("dim", "manifest", { rate: 0 }, "radiance"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "offset", { weight: 1 }),
    makeChannel("offset", "tri", { exit: "match", weight: 1 }),
    makeChannel("tri", "detect", { exit: "flow", weight: 1 }),
    makeChannel("detect", "bursts", { exit: "match", weight: 1 }),
    makeChannel("bursts", "flash", { exit: "match", weight: wRad }),
    makeChannel("bursts", "warm", { exit: "match", weight: wHeat }),
    makeChannel("bursts", "tail", { exit: "rest", weight: 1 }),
    makeChannel("detect", "dim", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:sentinel-pulse-ward",
    "Forward triangular entity sensor firing 4 timed radiance-heat bursts onto live target positions via pulse_repeat",
  );
}

function buildResonantEchoChimeGraph(): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
    makeConceptNode("echo", "split_echo", { count: 4, decay: 0.7 }, "mana"),
    makeConceptNode("ring", "wave", { expandSpeed: 12, maxRadius: 7.0 }, "kinetic"),
    makeConceptNode("hit", "manifest", { rate: 0 }, "kinetic"),
    makeConceptNode("glow", "manifest", { rate: 0 }, "radiance"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "gate", { weight: 1 }),
    makeChannel("gate", "echo", { exit: "rest", weight: 1 }),
    makeChannel("echo", "ring", { exit: "match", weight: 1 }),
    makeChannel("ring", "hit", { exit: "match", weight: 1 }),
    makeChannel("echo", "glow", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    PHYSICAL_LEXICON_ID,
    nodes,
    channels,
    "gallery:resonant-echo-chime",
    "Single-shot attenuated split_echo emitting 4 decaying kinetic shockwaves and a radiant residual chime",
  );
}

function buildOilFireIgnitionGraph(): V1GraphDoc {
  const [wCoat, wIgnite] = dyadicBudgetPair(0.5, 1);
  const [wBlaze, wCat] = dyadicBudgetPair(0.55, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "oil"),
    makeConceptNode("aim", "raycast", { maxRange: 8.0 }, "oil"),
    makeConceptNode("coat_zone", "area_polygon", { sides: 0, radius: 3.6 }, "oil"),
    makeConceptNode("coat", "imbue", { duration: 8.0 }, "oil"),
    makeConceptNode("delay", "hold", { duration: 0.25 }, "oil"),
    makeConceptNode("ignite_zone", "area_polygon", { sides: 0, radius: 3.8 }, "heat"),
    makeConceptNode("blaze", "manifest", { rate: 0 }, "heat"),
    makeConceptNode("cat_hold", "hold", { duration: 0.06 }, "heat"),
    makeConceptNode("spark", "catalyze", { boost: 3.2 }, "heat"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "aim", { weight: 1 }),
    makeChannel("aim", "coat_zone", { exit: "match", weight: wCoat }),
    makeChannel("aim", "delay", { exit: "match", weight: wIgnite }),
    makeChannel("aim", "coat_zone", { exit: "rest", weight: wCoat }),
    makeChannel("aim", "delay", { exit: "rest", weight: wIgnite }),
    makeChannel("coat_zone", "coat", { exit: "flow", weight: 1 }),
    makeChannel("delay", "ignite_zone", { exit: "rest", weight: 1 }),
    makeChannel("ignite_zone", "blaze", { exit: "flow", weight: wBlaze }),
    makeChannel("ignite_zone", "cat_hold", { exit: "flow", weight: wCat }),
    makeChannel("cat_hold", "spark", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    ALCHEMY_LEXICON_ID,
    nodes,
    channels,
    "gallery:oil-fire-ignition",
    "Raycast-aimed oil imbue coating targets downrange then converting oil to heat after hold to ignite and catalyze",
  );
}

function buildGunpowderKegDetonationGraph(): V1GraphDoc {
  const [wKeg, wFuse] = dyadicBudgetPair(0.55, 1);
  const [wCat, wHeat, wKin] = dyadicWeights([0.5, 0.25, 0.25], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "gunpowder"),
    makeConceptNode("aim", "raycast", { maxRange: 8.0 }, "gunpowder"),
    makeConceptNode("keg_zone", "area_polygon", { sides: 0, radius: 2.6 }, "gunpowder"),
    makeConceptNode("keg", "manifest", { rate: 0 }, "gunpowder"),
    makeConceptNode("fuse", "hold", { duration: 0.6 }, "gunpowder"),
    makeConceptNode("blast_zone", "area_polygon", { sides: 0, radius: 4.2 }, "gunpowder"),
    makeConceptNode("detonate", "catalyze", { boost: 4.0 }, "heat"),
    makeConceptNode("blast_heat", "manifest", { rate: 0 }, "heat"),
    makeConceptNode("blast_kin", "manifest", { rate: 0 }, "kinetic"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "aim", { weight: 1 }),
    makeChannel("aim", "keg_zone", { exit: "match", weight: wKeg }),
    makeChannel("aim", "fuse", { exit: "match", weight: wFuse }),
    makeChannel("aim", "keg_zone", { exit: "rest", weight: wKeg }),
    makeChannel("aim", "fuse", { exit: "rest", weight: wFuse }),
    makeChannel("keg_zone", "keg", { exit: "flow", weight: 1 }),
    makeChannel("fuse", "blast_zone", { exit: "rest", weight: 1 }),
    makeChannel("blast_zone", "detonate", { exit: "flow", weight: wCat! }),
    makeChannel("blast_zone", "blast_heat", { exit: "flow", weight: wHeat! }),
    makeChannel("blast_zone", "blast_kin", { exit: "flow", weight: wKin! }),
  ];
  return directGraph(
    ALCHEMY_LEXICON_ID,
    nodes,
    channels,
    "gallery:gunpowder-keg-detonation",
    "Raycast-aimed gunpowder keg deposited downrange then ignited via timed fuse catalyzing a heat-kinetic blast",
  );
}

function buildLavaToStoneQuenchGraph(): V1GraphDoc {
  const [wLava, wWater, wAlloy] = dyadicWeights([0.35, 0.35, 0.3], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("offset", "scatter", { count: 1, spreadAngle: 0, forwardDist: 3.5 }, "mana"),
    makeConceptNode("pour_zone", "area_polygon", { sides: 0, radius: 2.8 }, "lava"),
    makeConceptNode("magma", "manifest", { rate: 0 }, "lava"),
    makeConceptNode("quench_zone", "area_polygon", { sides: 0, radius: 3.0 }, "water"),
    makeConceptNode("douse", "manifest", { rate: 0 }, "water"),
    makeConceptNode("cool", "hold", { duration: 0.08 }, "stone"),
    makeConceptNode("forge_zone", "area_polygon", { sides: 4, radius: 3.4 }, "stone"),
    makeConceptNode("temper", "alloy", { temper: 3.5 }, "stone"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "offset", { weight: 1 }),
    makeChannel("offset", "pour_zone", { exit: "match", weight: wLava! }),
    makeChannel("pour_zone", "magma", { exit: "flow", weight: 1 }),
    makeChannel("offset", "quench_zone", { exit: "match", weight: wWater! }),
    makeChannel("quench_zone", "douse", { exit: "flow", weight: 1 }),
    makeChannel("offset", "cool", { exit: "match", weight: wAlloy! }),
    makeChannel("cool", "forge_zone", { exit: "rest", weight: 1 }),
    makeChannel("forge_zone", "temper", { exit: "flow", weight: 1 }),
  ];
  return directGraph(
    ALCHEMY_LEXICON_ID,
    nodes,
    channels,
    "gallery:lava-to-stone-quench",
    "Forward-offset lava and water quench building solid stone walls then tempering them via hold + alloy",
  );
}

function buildBloodAlchemicalDistillGraph(): V1GraphDoc {
  const [wPool, wCoat, wDistill] = dyadicWeights([0.3, 0.25, 0.45], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "blood"),
    makeConceptNode("aim", "raycast", { maxRange: 9.0 }, "blood"),
    makeConceptNode("basin", "area_polygon", { sides: 6, radius: 3.4 }, "blood"),
    makeConceptNode("pool", "manifest", { rate: 0 }, "blood"),
    makeConceptNode("coat", "imbue", { duration: 6.0 }, "blood"),
    makeConceptNode("steep", "hold", { duration: 0.08 }, "blood"),
    makeConceptNode("refine", "distill", { purity: 2.6 }, "blood"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "aim", { weight: 1 }),
    makeChannel("aim", "basin", { exit: "match", weight: 1 }),
    makeChannel("aim", "basin", { exit: "rest", weight: 1 }),
    makeChannel("basin", "pool", { exit: "flow", weight: wPool! }),
    makeChannel("basin", "coat", { exit: "flow", weight: wCoat! }),
    makeChannel("basin", "steep", { exit: "flow", weight: wDistill! }),
    makeChannel("steep", "refine", { exit: "rest", weight: 1 }),
  ];
  return directGraph(
    ALCHEMY_LEXICON_ID,
    nodes,
    channels,
    "gallery:blood-alchemical-distill",
    "Downrange raycast(9) hexagonal blood basin depositing and imbuing blood safely away from the caster before refining purity via hold(0.08) + distill",
  );
}

function buildIceFortressAlloyGraph(): V1GraphDoc {
  const [wBuild, wAlloy, wBarrier] = dyadicWeights([0.45, 0.35, 0.2], 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "ice"),
    makeConceptNode("offset", "scatter", { count: 1, spreadAngle: 0, forwardDist: 3.0 }, "ice"),
    makeConceptNode("surf", "bind_surface", { maxDrop: 12 }, "ice"),
    makeConceptNode("wall", "area_wall", { width: 6.0, thickness: 1.4 }, "ice"),
    makeConceptNode("build", "manifest", { rate: 0 }, "ice"),
    makeConceptNode("cure", "hold", { duration: 0.08 }, "ice"),
    makeConceptNode("temper", "alloy", { temper: 3.8 }, "ice"),
    makeConceptNode("ward", "barrier", { strength: 95, upkeep: 10 }, "ice"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "offset", { weight: 1 }),
    makeChannel("offset", "surf", { exit: "match", weight: 1 }),
    makeChannel("surf", "wall", { exit: "flow", weight: 1 }),
    makeChannel("wall", "build", { exit: "flow", weight: wBuild! }),
    makeChannel("wall", "cure", { exit: "flow", weight: wAlloy! }),
    makeChannel("cure", "temper", { exit: "rest", weight: 1 }),
    makeChannel("wall", "ward", { exit: "flow", weight: wBarrier! }),
  ];
  return directGraph(
    ALCHEMY_LEXICON_ID,
    nodes,
    channels,
    "gallery:ice-fortress-alloy",
    "Forward-offset glacial rampart manifesting ice wall tiles, tempering via hold(0.08) + alloy, and projecting barrier",
  );
}

/* ========================================================================= */
/* Exported Spatial & Alchemical Gallery Presets (49)                        */
/* ========================================================================= */

export const GALLERY_PRESETS: readonly PresetEntry[] = [
  // ---- Ballistic PULSE vs Continuous Beam Duality (ogmr.physical.v1) ----
  {
    id: "gallery:firebolt-pulse",
    kind: "gallery",
    title: "Firebolt (PULSE)",
    what: "LIF-gated ballistic fireball demonstrating FlowKind.PULSE on projectile with radial heat impact",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "IN(heat) -> LIF(110) -> projectile(PULSE) --MATCH--> area_polygon -> manifest(heat)",
    featured: true,
    budget: 150,
    graph: () =>
      makeBoltGraph({
        lexicon: PHYSICAL_LEXICON_ID,
        id: "gallery:firebolt-pulse",
        doc: "LIF-gated ballistic fireball demonstrating FlowKind.PULSE on projectile",
        entryMeasure: "heat",
        carrierMeasure: "heat",
        lif: { threshold: 110, leak: 6.0 },
        projectile: { speed: 24, gravity: 2, radius: 0.2 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 3.0 }, measure: "heat" },
        payloads: [
          { concept: "manifest", measure: "heat", weight: 0.7 },
          { concept: "manifest", measure: "damage", weight: 0.3 },
        ],
        onExpire: { concept: "manifest", measure: "heat", weight: 1 },
      }),
  },
  {
    id: "gallery:plasma-beam-stream",
    kind: "gallery",
    title: "Plasma Beam (CONTINUOUS)",
    what: "Pure FlowKind.CONTINUOUS plasma stream on the exact same projectile concept with zero LIF gate",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "IN(heat) -> projectile(CONTINUOUS) --MATCH--> manifest(heat + radiance)",
    featured: true,
    budget: 100,
    graph: () =>
      makeBeamGraph({
        lexicon: PHYSICAL_LEXICON_ID,
        id: "gallery:plasma-beam-stream",
        doc: "Continuous plasma stream demonstrating FlowKind.CONTINUOUS on projectile",
        mode: "projectile",
        entryMeasure: "heat",
        carrierMeasure: "heat",
        projectile: { speed: 36, gravity: 0, radius: 0.28 },
        trail: { concept: "manifest", measure: "radiance", params: { rate: 16 }, weight: 0.25 },
        payloads: [
          { concept: "manifest", measure: "heat", weight: 0.7 },
          { concept: "manifest", measure: "radiance", weight: 0.3 },
        ],
      }),
  },

  // ---- Bouncing, Piercing & Homing Ballistics (ogmr.physical.v1) ----
  {
    id: "gallery:ricochet-rail",
    kind: "gallery",
    title: "Ricochet Rail",
    what: "Single-shot high-velocity kinetic bolt bouncing up to 5 times off solid surfaces via floor(bounce)",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeSingleShotBoltGraph({
        lexicon: PHYSICAL_LEXICON_ID,
        id: "gallery:ricochet-rail",
        doc: "Single-shot kinetic rail bolt ricocheting up to 5 times across surfaces",
        entryMeasure: "kinetic",
        carrierMeasure: "kinetic",
        projectile: { speed: 38, gravity: 0, bounce: 5, radius: 0.14 },
        payloads: [
          { concept: "manifest", measure: "kinetic", weight: 0.65 },
          { concept: "manifest", measure: "damage", weight: 0.35 },
        ],
        onExpire: { concept: "manifest", measure: "kinetic", weight: 1 },
      }),
  },
  {
    id: "gallery:piercing-lance",
    kind: "gallery",
    title: "Piercing Lance",
    what: "Single-shot hyper-velocity kinetic lance skewering up to 4 targets in line via floor(pierce)",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeSingleShotBoltGraph({
        lexicon: PHYSICAL_LEXICON_ID,
        id: "gallery:piercing-lance",
        doc: "Single-shot piercing kinetic lance penetrating up to 4 bodies along its trajectory",
        entryMeasure: "kinetic",
        carrierMeasure: "kinetic",
        projectile: { speed: 46, gravity: 0, pierce: 4, radius: 0.16 },
        trail: { concept: "manifest", measure: "kinetic", params: { rate: 16 }, weight: 0.2 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.7 },
          { concept: "manifest", measure: "kinetic", weight: 0.3 },
        ],
      }),
  },
  {
    id: "gallery:seeker-missile",
    kind: "gallery",
    title: "Seeker Missile",
    what: "Single-shot homing arcane missile steering tightly onto nearby targets before detonating",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeSingleShotBoltGraph({
        lexicon: PHYSICAL_LEXICON_ID,
        id: "gallery:seeker-missile",
        doc: "Single-shot homing missile steering toward targets and bursting into damage + heat",
        entryMeasure: "mana",
        carrierMeasure: "mana",
        projectile: { speed: 20, gravity: 0, homing: 14, radius: 0.2 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 2.6 }, measure: "mana" },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "heat", weight: 0.4 },
        ],
        onExpire: { concept: "manifest", measure: "kinetic", weight: 1 },
      }),
  },

  // ---- Distinct Trajectory Carriers (ogmr.physical.v1) ----
  {
    id: "gallery:frost-boomerang",
    kind: "gallery",
    title: "Frost Boomerang",
    what: "Curved returning frost boomerang striking along its arc and bursting on return catch",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: buildFrostBoomerangGraph,
  },
  {
    id: "gallery:orbital-flame-ring",
    kind: "gallery",
    title: "Orbital Flame Ring",
    what: "Caster-bound orbiting heat satellite emitting FLOW fire, MATCH scorch, and a REST ring nova",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "bind_caster --FLOW--> orbit --FLOW/MATCH/REST--> flame ring",
    featured: true,
    budget: 110,
    graph: buildOrbitalFlameRingGraph,
  },
  {
    id: "gallery:chain-lightning",
    kind: "gallery",
    title: "Chain Lightning",
    what: "Single-shot high-voltage chain carrier arcing across up to 5 distinct targets within 7.5m hops",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "hold(0.02s) -> chain(maxHops=5, jumpRange=7.5) --MATCH--> electric + damage",
    featured: true,
    budget: 100,
    graph: buildChainLightningGraph,
  },
  {
    id: "gallery:kinetic-shockwave",
    kind: "gallery",
    title: "Kinetic Shockwave",
    what: "Expanding radial shockfront imparting launch impulse as entities cross the wave",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: buildKineticShockwaveGraph,
  },
  {
    id: "gallery:frost-nova-wave",
    kind: "gallery",
    title: "Frost Nova Wave",
    what: "Expanding cryogenic wavefront chilling and damping every body inside the sweeping ring",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: buildFrostNovaWaveGraph,
  },

  // ---- Spatial Kinematics & Entity Operations (ogmr.physical.v1) ----
  {
    id: "gallery:blink-step",
    kind: "gallery",
    title: "Blink Step",
    what: "Single-shot forward teleport discharging a triangular radiance ward sigil and forward kinetic shock cone",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 90,
    graph: buildBlinkStepGraph,
  },
  {
    id: "gallery:raycast-blink",
    kind: "gallery",
    title: "Raycast Blink",
    what: "Hitscan raycast striking the target downrange while blinking caster to safe standoff with a forward electric cone",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 90,
    graph: buildRaycastBlinkGraph,
  },
  {
    id: "gallery:position-swap",
    kind: "gallery",
    title: "Position Swap",
    what: "Raycast target lock exchanging spatial coordinates between caster and targeted body",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 90,
    graph: buildPositionSwapGraph,
  },
  {
    id: "gallery:elastic-grapple",
    kind: "gallery",
    title: "Elastic Grapple",
    what: "Raycast-anchored reversible spring tether pulling linked bodies together while sustained",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: buildElasticGrappleGraph,
  },
  {
    id: "gallery:upward-impulse-dash",
    kind: "gallery",
    title: "Upward Impulse Dash",
    what: "Caster-bound kinetic launch delivering a single directional dash impulse with a forward repulsor wake",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 90,
    graph: buildUpwardImpulseDashGraph,
  },

  // ---- Locus Geometry Shapers & Aiming Operators (ogmr.physical.v1) ----
  {
    id: "gallery:flame-cone",
    kind: "gallery",
    title: "Flame Cone",
    what: "Forward directional cone locus discharging searing heat and scorch damage",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeAreaGraph({
        lexicon: PHYSICAL_LEXICON_ID,
        id: "gallery:flame-cone",
        doc: "Forward cone thermal discharge",
        entryMeasure: "heat",
        shaper: "area_cone",
        shaperParams: { angle: 1.05, range: 8.5 },
        effects: [
          { concept: "manifest", measure: "heat", weight: 0.75 },
          { concept: "manifest", measure: "damage", weight: 0.25 },
        ],
      }),
  },
  {
    id: "gallery:stone-wall",
    kind: "gallery",
    title: "Stone Wall",
    what: "Forward-offset surface-projected transverse slab raising a solid multi-tile defensive stone wall",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 180,
    graph: buildStoneWallGraph,
  },
  {
    id: "gallery:pentagram-frost-seal",
    kind: "gallery",
    title: "Pentagram Frost Seal",
    what: "Raycast-targeted 5-sided pentagonal frost locus sealed by hold(1.4s) before detonating on expiry",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "raycast(8) -> area_polygon(sides=5) --FLOW--> hold(1.4) --REST--> frost + damage",
    featured: true,
    budget: 100,
    graph: buildPentagramFrostSealGraph,
  },
  {
    id: "gallery:hex-aegis-barrier",
    kind: "gallery",
    title: "Hex Aegis Barrier",
    what: "Caster-bound hexagonal arcane barrier unsealing into a repulsion dome when broken",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "bind_caster -> area_polygon(sides=6) -> barrier --REST--> repel",
    featured: true,
    budget: 110,
    graph: buildHexAegisBarrierGraph,
  },
  {
    id: "gallery:ring-of-fire",
    kind: "gallery",
    title: "Ring of Fire",
    what: "Hollow annular flame ring around the caster keeping the interior safe while burning the perimeter",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeAreaGraph({
        lexicon: PHYSICAL_LEXICON_ID,
        id: "gallery:ring-of-fire",
        doc: "Hollow caster-centered fire ring sparing the inner radius",
        entryMeasure: "heat",
        aim: { concept: "bind_caster", measure: "heat" },
        shaper: "area_ring",
        shaperParams: { innerRadius: 2.2, outerRadius: 5.0 },
        effects: [
          { concept: "manifest", measure: "heat", weight: 0.8 },
          { concept: "manifest", measure: "radiance", weight: 0.2 },
        ],
      }),
  },
  {
    id: "gallery:shotgun-scatter",
    kind: "gallery",
    title: "Shotgun Scatter",
    what: "Single-shot 5-way angular scatter fan launching kinetic pellets in a tight spread",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeSingleShotBoltGraph({
        lexicon: PHYSICAL_LEXICON_ID,
        id: "gallery:shotgun-scatter",
        doc: "Single-shot 5-pellet kinetic scatter volley",
        entryMeasure: "kinetic",
        carrierMeasure: "kinetic",
        scatter: { count: 5, spreadAngle: 0.7, forwardDist: 0.5 },
        projectile: { speed: 30, gravity: 1.5, radius: 0.12 },
        payloads: [
          { concept: "manifest", measure: "kinetic", weight: 0.55 },
          { concept: "manifest", measure: "damage", weight: 0.45 },
        ],
      }),
  },

  // ---- Reversible Persistent Fields & Modifiers (ogmr.physical.v1) ----
  {
    id: "gallery:arcane-aegis",
    kind: "gallery",
    title: "Arcane Aegis",
    what: "Reversible circular mana barrier bound to the caster absorbing incoming hazards while sustained",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "bind_caster -> area_polygon(sides=0) -> barrier(mana) --REST--> kinetic",
    featured: true,
    budget: 110,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("self", "bind_caster", undefined, "mana"),
          makeConceptNode("dome", "area_polygon", { sides: 0, radius: 3.0 }, "mana"),
          makeConceptNode("shield", "barrier", { strength: 120, upkeep: 12 }, "mana"),
          makeConceptNode("recoil", "manifest", { rate: 0 }, "kinetic"),
        ],
        [
          makeChannel("in", "self", { weight: 1 }),
          makeChannel("self", "dome", { exit: "flow", weight: 1 }),
          makeChannel("dome", "shield", { exit: "flow", weight: 1 }),
          makeChannel("shield", "recoil", { exit: "rest", weight: 1 }),
        ],
        "gallery:arcane-aegis",
        "Caster-bound reversible arcane barrier discharging kinetic recoil on collapse",
      ),
  },
  {
    id: "gallery:flame-thorn-barrier",
    kind: "gallery",
    title: "Flame Thorn Barrier",
    what: "Thermal barrier radiating FLOW heat thorns while active and shattering into an annular fire nova",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 110,
    graph: buildFlameThornBarrierGraph,
  },
  {
    id: "gallery:gravity-singularity",
    kind: "gallery",
    title: "Gravity Singularity",
    what: "Downrange raycast-aimed reversible inward attraction well pulling nearby bodies toward the locus center",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("aim", "raycast", { maxRange: 11 }, "mana"),
          makeConceptNode("well", "area_polygon", { sides: 0, radius: 5.2 }, "mana"),
          makeConceptNode("pull", "attract", { strength: 34, upkeep: 12 }, "mana"),
          makeConceptNode("collapse", "manifest", { rate: 0 }, "kinetic"),
        ],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", "well", { exit: "match", weight: 1 }),
          makeChannel("aim", "well", { exit: "rest", weight: 1 }),
          makeChannel("well", "pull", { exit: "flow", weight: 1 }),
          makeChannel("pull", "collapse", { exit: "rest", weight: 1 }),
        ],
        "gallery:gravity-singularity",
        "Raycast-aimed reversible inward attract field collapsing into a kinetic pulse on expiry",
      ),
  },
  {
    id: "gallery:repulsion-dome",
    kind: "gallery",
    title: "Repulsion Dome",
    what: "Reversible outward repulsion field thrusting approaching bodies away from the zone",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "kinetic"),
          makeConceptNode("dome", "area_polygon", { sides: 0, radius: 4.6 }, "kinetic"),
          makeConceptNode("push", "repel", { strength: 32, upkeep: 12 }, "kinetic"),
          makeConceptNode("pulse", "manifest", { rate: 0 }, "kinetic"),
        ],
        [
          makeChannel("in", "dome", { weight: 1 }),
          makeChannel("dome", "push", { exit: "flow", weight: 1 }),
          makeChannel("push", "pulse", { exit: "rest", weight: 1 }),
        ],
        "gallery:repulsion-dome",
        "Reversible outward kinetic repulsion dome",
      ),
  },
  {
    id: "gallery:cyclone-vortex",
    kind: "gallery",
    title: "Cyclone Vortex",
    what: "Downrange raycast-aimed reversible tangential swirl vortex entraining bodies and particles around the eye",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "kinetic"),
          makeConceptNode("aim", "raycast", { maxRange: 11 }, "kinetic"),
          makeConceptNode("eye", "area_polygon", { sides: 0, radius: 5.0 }, "kinetic"),
          makeConceptNode("swirl", "vortex", { strength: 28, upkeep: 12 }, "kinetic"),
          makeConceptNode("gust", "manifest", { rate: 18 }, "kinetic"),
        ],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", "eye", { exit: "match", weight: 1 }),
          makeChannel("aim", "eye", { exit: "rest", weight: 1 }),
          makeChannel("eye", "swirl", { exit: "flow", weight: 1 }),
          makeChannel("swirl", "gust", { exit: "flow", weight: 0.3 }),
        ],
        "gallery:cyclone-vortex",
        "Raycast-aimed reversible cyclonic vortex with sustained kinetic gale flow",
      ),
  },
  {
    id: "gallery:anti-gravity-lift",
    kind: "gallery",
    title: "Anti-Gravity Lift",
    what: "Downrange raycast-aimed square buoyant lift zone counteracting gravity to suspend bodies in mid-air",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("aim", "raycast", { maxRange: 11 }, "mana"),
          makeConceptNode("zone", "area_polygon", { sides: 4, radius: 4.2 }, "mana"),
          makeConceptNode("lift", "levitate", { lift: 22, upkeep: 10 }, "mana"),
          makeConceptNode("glow", "manifest", { rate: 0 }, "radiance"),
        ],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", "zone", { exit: "match", weight: 1 }),
          makeChannel("aim", "zone", { exit: "rest", weight: 1 }),
          makeChannel("zone", "lift", { exit: "flow", weight: 1 }),
          makeChannel("lift", "glow", { exit: "rest", weight: 1 }),
        ],
        "gallery:anti-gravity-lift",
        "Raycast-aimed square levitation zone reversing downward gravity while sustained",
      ),
  },
  {
    id: "gallery:haste-slipstream",
    kind: "gallery",
    title: "Haste Slipstream",
    what: "Electric corridor accelerating entities and projectiles passing through the wall slab",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "electric"),
          makeConceptNode("lane", "area_wall", { width: 4.0, thickness: 7.0 }, "electric"),
          makeConceptNode("speed", "accelerate", { factor: 2.2, upkeep: 10 }, "electric"),
          makeConceptNode("spark", "manifest", { rate: 0 }, "electric"),
        ],
        [
          makeChannel("in", "lane", { weight: 1 }),
          makeChannel("lane", "speed", { exit: "flow", weight: 1 }),
          makeChannel("speed", "spark", { exit: "rest", weight: 1 }),
        ],
        "gallery:haste-slipstream",
        "Electric acceleration lane boosting velocity inside the corridor",
      ),
  },
  {
    id: "gallery:cryo-damp-field",
    kind: "gallery",
    title: "Cryo Damp Field",
    what: "Viscous cryogenic drag field sharply decelerating motion while radiating rime frost",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "frost"),
          makeConceptNode("patch", "area_polygon", { sides: 0, radius: 4.5 }, "frost"),
          makeConceptNode("slow", "damp", { factor: 0.3, upkeep: 10 }, "frost"),
          makeConceptNode("rime", "manifest", { rate: 14 }, "frost"),
        ],
        [
          makeChannel("in", "patch", { weight: 1 }),
          makeChannel("patch", "slow", { exit: "flow", weight: 1 }),
          makeChannel("slow", "rime", { exit: "flow", weight: 0.35 }),
        ],
        "gallery:cryo-damp-field",
        "Cryogenic damping field slowing bodies and coating the zone in frost",
      ),
  },
  {
    id: "gallery:entropy-weaken-aura",
    kind: "gallery",
    title: "Entropy Weaken Aura",
    what: "Pentagonal fragility aura amplifying incoming damage against targets within the field",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("zone", "area_polygon", { sides: 5, radius: 4.0 }, "mana"),
          makeConceptNode("vuln", "weaken", { factor: 1.85, upkeep: 10 }, "mana"),
          makeConceptNode("decay", "manifest", { rate: 0 }, "damage"),
        ],
        [
          makeChannel("in", "zone", { weight: 1 }),
          makeChannel("zone", "vuln", { exit: "flow", weight: 1 }),
          makeChannel("vuln", "decay", { exit: "rest", weight: 1 }),
        ],
        "gallery:entropy-weaken-aura",
        "Pentagonal reversible weaken aura amplifying vulnerability",
      ),
  },
  {
    id: "gallery:stone-anchor-pin",
    kind: "gallery",
    title: "Stone Anchor Pin",
    what: "Surface-grounded square lock pinning entities in place via a reversible anchor field",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "stone"),
          makeConceptNode("surf", "bind_surface", { maxDrop: 12 }, "stone"),
          makeConceptNode("pad", "area_polygon", { sides: 4, radius: 3.5 }, "stone"),
          makeConceptNode("pin", "anchor", { strength: 45, upkeep: 10 }, "stone"),
          makeConceptNode("lock", "manifest", { rate: 0 }, "stone"),
        ],
        [
          makeChannel("in", "surf", { weight: 1 }),
          makeChannel("surf", "pad", { exit: "flow", weight: 1 }),
          makeChannel("pad", "pin", { exit: "flow", weight: 1 }),
          makeChannel("pin", "lock", { exit: "rest", weight: 1 }),
        ],
        "gallery:stone-anchor-pin",
        "Surface-bound stone anchor field immobilizing targets inside the square",
      ),
  },
  {
    id: "gallery:shadow-cloak",
    kind: "gallery",
    title: "Shadow Cloak",
    what: "Caster-bound reversible concealment shroud hiding entities inside from hostile sensors",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 90,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("self", "bind_caster", undefined, "mana"),
          makeConceptNode("aura", "area_polygon", { sides: 0, radius: 2.8 }, "mana"),
          makeConceptNode("veil", "cloak", { opacity: 0.18, upkeep: 8 }, "mana"),
          makeConceptNode("shimmer", "manifest", { rate: 0 }, "radiance"),
        ],
        [
          makeChannel("in", "self", { weight: 1 }),
          makeChannel("self", "aura", { exit: "flow", weight: 1 }),
          makeChannel("aura", "veil", { exit: "flow", weight: 1 }),
          makeChannel("veil", "shimmer", { exit: "rest", weight: 1 }),
        ],
        "gallery:shadow-cloak",
        "Caster-bound concealment cloak masking presence from hostile detection",
      ),
  },

  // ---- World Sensors, Timing, Echo, Excavate & Dispel (ogmr.physical.v1) ----
  {
    id: "gallery:proximity-mine",
    kind: "gallery",
    title: "Proximity Mine",
    what: "Sealed square hostile sensor waiting up to 8s to detonate on MATCH or disarm cleanly on REST",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "area_polygon(sides=4) -> sense_hostile(timeout=8) --MATCH--> damage + kinetic",
    featured: true,
    budget: 100,
    graph: buildProximityMineGraph,
  },
  {
    id: "gallery:wet-lightning-trap",
    kind: "gallery",
    title: "Wet Lightning Trap",
    what: "Downrange raycast(10) wet-substance trap strictly gated behind sense_substance(water, timeout=2.5s) MATCH before discharging a high-voltage shock chain",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: PHYSICAL_LEXICON_ID,
    technique: "raycast(10) -> area_polygon -> sense_substance(water, timeout=2.5s) --MATCH--> chain(damage)",
    featured: true,
    budget: 100,
    graph: buildWetLightningTrapGraph,
  },
  {
    id: "gallery:low-hp-triage-heal",
    kind: "gallery",
    title: "Low-HP Triage Heal",
    what: "Chained ally and vitality sensors detecting wounded allies at or below 60% HP for surge healing",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: buildLowHpTriageHealGraph,
  },
  {
    id: "gallery:tunnel-bore",
    kind: "gallery",
    title: "Tunnel Bore",
    what: "Hitscan raycast aiming a circular kinetic excavate bore that carves solid rock",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: buildTunnelBoreGraph,
  },
  {
    id: "gallery:arcane-purge",
    kind: "gallery",
    title: "Arcane Purge",
    what: "Hexagonal radiance zone dispelling active barriers and hostile persistent fields",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: () =>
      directGraph(
        PHYSICAL_LEXICON_ID,
        [
          makeEntryNode("in", "radiance"),
          makeConceptNode("zone", "area_polygon", { sides: 6, radius: 4.8 }, "radiance"),
          makeConceptNode("purge", "dispel", { strength: 45 }, "radiance"),
          makeConceptNode("flash", "manifest", { rate: 0 }, "radiance"),
        ],
        [
          makeChannel("in", "zone", { weight: 1 }),
          makeChannel("zone", "purge", { exit: "flow", weight: 1 }),
          makeChannel("purge", "flash", { exit: "rest", weight: 1 }),
        ],
        "gallery:arcane-purge",
        "Hexagonal radiance dispel clearing persistent fields and shields",
      ),
  },
  {
    id: "gallery:motion-tripwire-snare",
    kind: "gallery",
    title: "Motion Tripwire Snare",
    what: "Forward wall-shaped hostile motion sensor locking moving intruders inside a reversible anchor field",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: buildMotionTripwireSnareGraph,
  },
  {
    id: "gallery:sentinel-pulse-ward",
    kind: "gallery",
    title: "Sentinel Pulse Ward",
    what: "Forward triangular entity sensor triggering 4 timed radiance-heat pulses onto live target positions via pulse_repeat",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: buildSentinelPulseWardGraph,
  },
  {
    id: "gallery:resonant-echo-chime",
    kind: "gallery",
    title: "Resonant Echo Chime",
    what: "LIF-pulsed split_echo emitting 4 decaying kinetic shockwaves and a radiant residual chime",
    domain: "spatial",
    group: "spatial",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 100,
    graph: buildResonantEchoChimeGraph,
  },

  // ---- Alchemy Showcase (ogmr.alchemy.v1) ----
  {
    id: "gallery:oil-fire-ignition",
    kind: "gallery",
    title: "Oil Fire Ignition",
    what: "Aims downrange via raycast(8), coats targets in oil via imbue, then converts oil to heat after hold to ignite and catalyze",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "raycast(8) -> oil imbue + hold(0.25) --REST--> manifest(heat) + catalyze(heat)",
    featured: true,
    budget: 110,
    graph: buildOilFireIgnitionGraph,
  },
  {
    id: "gallery:gunpowder-keg-detonation",
    kind: "gallery",
    title: "Gunpowder Keg Detonation",
    what: "Aims downrange via raycast(8), deposits granular gunpowder, then unseals a 0.6s hold fuse catalyzing a heat-kinetic blast",
    domain: "spatial",
    group: "spatial-v1",
    lexicon: ALCHEMY_LEXICON_ID,
    technique: "raycast(8) -> manifest(gunpowder) + hold(0.6) --REST--> catalyze(heat) + manifest(heat, kinetic)",
    featured: true,
    budget: 110,
    graph: buildGunpowderKegDetonationGraph,
  },
  {
    id: "gallery:acid-terrain-melt",
    kind: "gallery",
    title: "Acid Terrain Melt",
    what: "Forward acid cone dissolving solid terrain via paired manifest(acid) and excavate(acid)",
    domain: "spatial",
    group: "spatial",
    lexicon: ALCHEMY_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeAreaGraph({
        lexicon: ALCHEMY_LEXICON_ID,
        id: "gallery:acid-terrain-melt",
        doc: "Corrosive acid cone melting and excavating forward terrain",
        entryMeasure: "acid",
        shaper: "area_cone",
        shaperParams: { angle: 0.95, range: 7.5 },
        effects: [
          { concept: "manifest", measure: "acid", weight: 0.65 },
          { concept: "excavate", measure: "acid", params: { hardness: 4.5 }, weight: 0.35 },
        ],
      }),
  },
  {
    id: "gallery:water-to-oil-transmute",
    kind: "gallery",
    title: "Water-to-Oil Transmute",
    what: "Raycast-targeted circular alchemical zone transmuting mid-field aqueous puddles directly into flammable oil",
    domain: "spatial",
    group: "spatial",
    lexicon: ALCHEMY_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeAreaGraph({
        lexicon: ALCHEMY_LEXICON_ID,
        id: "gallery:water-to-oil-transmute",
        doc: "Raycast-targeted circular transmutation converting mid-field water into oil",
        entryMeasure: "oil",
        aim: { concept: "raycast", params: { maxRange: 10 }, measure: "oil" },
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.5 },
        effectConcept: "transmute",
        effectMeasure: "oil",
      }),
  },
  {
    id: "gallery:lava-to-stone-quench",
    kind: "gallery",
    title: "Lava-to-Stone Quench",
    what: "Offsets forward via scatter, pours lava and water to quench solid stone walls, then tempers via hold + alloy",
    domain: "spatial",
    group: "spatial",
    lexicon: ALCHEMY_LEXICON_ID,
    budget: 140,
    graph: buildLavaToStoneQuenchGraph,
  },
  {
    id: "gallery:poison-cloud-weaken",
    kind: "gallery",
    title: "Poison Cloud Weaken",
    what: "Raycast-aimed lingering toxic cloud downrange applying weaken, poison imbue coating, and miasma",
    domain: "spatial",
    group: "spatial",
    lexicon: ALCHEMY_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeAreaGraph({
        lexicon: ALCHEMY_LEXICON_ID,
        id: "gallery:poison-cloud-weaken",
        doc: "Raycast-aimed toxic cloud combining weaken aura, poison coating, and lingering miasma downrange",
        entryMeasure: "poison",
        aim: { concept: "raycast", params: { maxRange: 10 }, measure: "poison" },
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.2 },
        effects: [
          { concept: "weaken", measure: "poison", params: { factor: 1.8, upkeep: 10 }, weight: 0.45 },
          { concept: "imbue", measure: "poison", params: { duration: 8.0 }, weight: 0.35 },
          { concept: "manifest", measure: "poison", params: { rate: 20 }, weight: 0.2 },
        ],
      }),
  },
  {
    id: "gallery:slime-snare-trap",
    kind: "gallery",
    title: "Slime Snare Trap",
    what: "Annular adhesive slime ring layering viscous damp drag, anchor immobilization, and goo coating",
    domain: "spatial",
    group: "spatial",
    lexicon: ALCHEMY_LEXICON_ID,
    budget: 100,
    graph: () =>
      makeAreaGraph({
        lexicon: ALCHEMY_LEXICON_ID,
        id: "gallery:slime-snare-trap",
        doc: "Annular slime snare combining damp drag, anchor pin, and slime imbue",
        entryMeasure: "slime",
        shaper: "area_ring",
        shaperParams: { innerRadius: 1.0, outerRadius: 4.4 },
        effects: [
          { concept: "damp", measure: "slime", params: { factor: 0.25, upkeep: 10 }, weight: 0.4 },
          { concept: "anchor", measure: "slime", params: { strength: 38, upkeep: 10 }, weight: 0.35 },
          { concept: "imbue", measure: "slime", params: { duration: 7.0 }, weight: 0.25 },
        ],
      }),
  },
  {
    id: "gallery:blood-alchemical-distill",
    kind: "gallery",
    title: "Blood Alchemical Distill",
    what: "Downrange raycast(9) hexagonal basin depositing and imbuing blood safely away from caster before concentrating purity via hold(0.08) + distill",
    domain: "spatial",
    group: "spatial",
    lexicon: ALCHEMY_LEXICON_ID,
    budget: 100,
    graph: buildBloodAlchemicalDistillGraph,
  },
  {
    id: "gallery:ice-fortress-alloy",
    kind: "gallery",
    title: "Ice Fortress Alloy",
    what: "Forward-offset surface-anchored glacial wall manifesting ice, tempering hardness via hold(0.08) + alloy, and projecting a barrier",
    domain: "spatial",
    group: "spatial",
    lexicon: ALCHEMY_LEXICON_ID,
    budget: 140,
    graph: buildIceFortressAlloyGraph,
  },
];
