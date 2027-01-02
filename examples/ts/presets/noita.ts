/**
 * OGMR v1.0.0 Flagship Noita Spells & Multi-Subgraph God-Wands
 * (`examples/ts/presets/noita.ts`).
 *
 * Exports:
 * - `FLAGSHIP_NOITA_PRESETS`: 45 iconic featured Noita spells across all 8 Noita
 *   groups (`projectile`, `static`, `modifier`, `material`, `multicast`,
 *   `utility`, `passive`, `other`), built exclusively on genuine
 *   `ogmr.physical.v1` and `ogmr.alchemy.v1` concepts with zero legacy wrappers
 *   and zero enum mode-dispatch parameters.
 * - `GOD_WAND_PRESETS`: 18 multi-subgraph God-Wands showcasing nested subgraphs,
 *   multi-instance `FLOW`/`MATCH`/`REST` relays, leaky LIF gates, finite
 *   bandwidth pipes, and multi-stage alchemical catalysis.
 * - `NOITA_PRESETS`: unified `[...FLAGSHIP_NOITA_PRESETS, ...GOD_WAND_PRESETS]`.
 */
import {
  composedGraph,
  directGraph,
  dyadicBudgetPair,
  dyadicShare,
  dyadicWeights,
  instEnd,
  makeBeamGraph,
  makeBoltGraph,
  makeChannel,
  makeConceptNode,
  makeEntryNode,
  makeLifNode,
  makeSubgraph,
  type AreaShaperConcept,
  type BoltGraphOptions,
  type EffectSpec,
} from "./builders.ts";
import { ALCHEMY_LEXICON_ID, PHYSICAL_LEXICON_ID } from "./lexicon.ts";
import type {
  LexiconId,
  NoitaGroup,
  NoitaType,
  PresetEntry,
  V1ChannelDoc,
  V1GraphDoc,
  V1InstanceDoc,
  V1NodeDoc,
  V1SubgraphDoc,
} from "./types.ts";

export type { NoitaGroup, NoitaType };

/* ========================================================================= */
/* Local Compositional Helpers                                               */
/* ========================================================================= */

/** Single-shot ballistic bolt gated by hold(0.02s) so one cast emits one crisp volley at any budget. */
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

  if (opts.impactArea) {
    nodes.push(
      makeConceptNode("area", opts.impactArea.concept, opts.impactArea.params, opts.impactArea.measure ?? carrierMeasure),
    );
    channels.push(makeChannel("proj", "area", { exit: "match", weight: 1 }));
    wireEffects(nodes, channels, "area", "flow", payloads, "hit", 1);
  } else {
    wireEffects(nodes, channels, "proj", "match", payloads, "hit", 1);
  }

  if (opts.onExpire) {
    const expW = dyadicShare(opts.onExpire.weight ?? 1, 1);
    nodes.push(makeConceptNode("expire", opts.onExpire.concept ?? "manifest", opts.onExpire.params, opts.onExpire.measure));
    channels.push(makeChannel("proj", "expire", { exit: "rest", weight: expW }));
  }

  return directGraph(opts.lexicon ?? PHYSICAL_LEXICON_ID, nodes, channels, opts.id, opts.doc);
}

function wireEffects(
  nodes: V1NodeDoc[],
  channels: V1ChannelDoc[],
  from: string,
  exit: "none" | "flow" | "match" | "rest",
  effects: readonly EffectSpec[],
  prefix: string,
  budget = 1,
): void {
  const weights = dyadicWeights(
    effects.map((e) => e.weight ?? 1),
    budget,
  );
  for (let i = 0; i < effects.length; i++) {
    const e = effects[i]!;
    const w = weights[i]!;
    if (w <= 0) continue;
    const name = effects.length === 1 ? prefix : `${prefix}_${i}`;
    nodes.push(makeConceptNode(name, e.concept ?? "manifest", e.params, e.measure));
    channels.push(
      makeChannel(from, name, {
        exit: exit === "none" ? undefined : exit,
        weight: w,
      }),
    );
  }
}

function makeAimedAreaGraph(opts: {
  id: string;
  lexicon: LexiconId;
  doc: string;
  maxRange: number;
  bindSurface?: number;
  shaper: AreaShaperConcept;
  shaperParams: Record<string, number>;
  effects: readonly EffectSpec[];
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("aim", "raycast", { maxRange: opts.maxRange }, "mana"),
  ];
  const channels: V1ChannelDoc[] = [makeChannel("in", "aim", { weight: 1 })];

  let nextTarget = "area";
  if (opts.bindSurface !== undefined && opts.bindSurface > 0) {
    nodes.push(makeConceptNode("ground", "bind_surface", { maxDrop: opts.bindSurface }, "mana"));
    channels.push(makeChannel("aim", "ground", { exit: "match", weight: 1 }));
    channels.push(makeChannel("aim", "ground", { exit: "rest", weight: 1 }));
    nodes.push(makeConceptNode("area", opts.shaper, opts.shaperParams, "mana"));
    channels.push(makeChannel("ground", "area", { exit: "flow", weight: 1 }));
  } else {
    nodes.push(makeConceptNode("area", opts.shaper, opts.shaperParams, "mana"));
    channels.push(makeChannel("aim", nextTarget, { exit: "match", weight: 1 }));
    channels.push(makeChannel("aim", nextTarget, { exit: "rest", weight: 1 }));
  }

  wireEffects(nodes, channels, "area", "flow", opts.effects, "effect", 1);
  return directGraph(opts.lexicon, nodes, channels, opts.id, opts.doc);
}

function makeTouchOfGraph(
  id: string,
  targetMeasure: string,
  secondary: EffectSpec,
  doc: string,
): V1GraphDoc {
  const [wTrans, wSec] = dyadicBudgetPair(0.75, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("ray", "raycast", { maxRange: 14 }, "mana"),
    makeConceptNode("zone", "area_polygon", { sides: 0, radius: 2.6 }, "mana"),
    makeConceptNode("transmute", "transmute", { rate: 0 }, targetMeasure),
    makeConceptNode(
      "secondary",
      secondary.concept ?? "imbue",
      secondary.params,
      secondary.measure,
    ),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "ray", { weight: 1 }),
    makeChannel("ray", "zone", { exit: "match", weight: 1 }),
    makeChannel("ray", "zone", { exit: "rest", weight: 1 }),
    makeChannel("zone", "transmute", { exit: "flow", weight: wTrans }),
    makeChannel("zone", "secondary", { exit: "flow", weight: wSec }),
  ];
  return directGraph(ALCHEMY_LEXICON_ID, nodes, channels, id, doc);
}

function makeShieldWithShatterGraph(opts: {
  id: string;
  lexicon: LexiconId;
  doc: string;
  bindCaster?: boolean;
  shaper: "area_polygon" | "area_ring" | "area_cone" | "area_wall";
  shaperParams: Record<string, number>;
  barrierMeasure: string;
  strength: number;
  upkeep: number;
  shatterEffects: readonly EffectSpec[];
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorExit: "none" | "flow" = "none";

  if (opts.bindCaster) {
    nodes.push(makeConceptNode("self", "bind_caster", undefined, "mana"));
    channels.push(makeChannel(cursor, "self", { weight: 1 }));
    cursor = "self";
    cursorExit = "flow";
  }

  nodes.push(makeConceptNode("shape", opts.shaper, opts.shaperParams, "mana"));
  channels.push(
    makeChannel(cursor, "shape", {
      exit: cursorExit === "none" ? undefined : cursorExit,
      weight: 1,
    }),
  );

  nodes.push(
    makeConceptNode(
      "shield",
      "barrier",
      { strength: opts.strength, upkeep: opts.upkeep },
      opts.barrierMeasure,
    ),
  );
  channels.push(makeChannel("shape", "shield", { exit: "flow", weight: 1 }));

  wireEffects(nodes, channels, "shield", "rest", opts.shatterEffects, "shatter", 1);

  return directGraph(opts.lexicon, nodes, channels, opts.id, opts.doc);
}

/* ========================================================================= */
/* 1. 45 Handcrafted Flagship Noita Spells (All 8 Groups, All Featured)      */
/* ========================================================================= */

export const FLAGSHIP_NOITA_PRESETS: readonly PresetEntry[] = [
  /* ---- Projectile (14) ---- */
  {
    id: "noita:spark-bolt",
    kind: "noita:projectile",
    title: "Spark Bolt",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Spark Bolt"],
    technique: "hold(0.02s) single pulse -> fast ballistic projectile -> MATCH damage + kinetic",
    what: "Noita's signature starter bolt: crisp single-shot ballistic spark with kinetic knockback.",
    graph: () =>
      makeSingleShotBoltGraph({
        id: "noita:spark-bolt",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Starter Spark Bolt with crisp single-shot pulse trigger and kinetic/damage strike.",
        projectile: { speed: 44, gravity: 1.5, radius: 0.12 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.65 },
          { concept: "manifest", measure: "kinetic", weight: 0.35 },
        ],
      }),
  },
  {
    id: "noita:triplicate-bolt",
    kind: "noita:projectile",
    title: "Triplicate Bolt",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Triplicate Bolt"],
    technique: "hold(0.02s) single pulse -> scatter(3, 0.24 rad) -> short-range ricochet pellets(lifetime=0.48s) -> damage + launch(kinetic)",
    what: "Fires three tight, short-range ricocheting pellets packing crisp kinetic knockback.",
    graph: () =>
      makeSingleShotBoltGraph({
        id: "noita:triplicate-bolt",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Three-pellet short-range ricochet scatter volley (lifetime=0.48s) with kinetic launch.",
        scatter: { count: 3, spreadAngle: 0.24, forwardDist: 0.15 },
        projectile: { speed: 38, gravity: 1.2, bounce: 1, radius: 0.1, lifetime: 0.48 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 12 }, weight: 0.45 },
        ],
      }),
  },
  {
    id: "noita:bouncing-burst",
    kind: "noita:projectile",
    title: "Bouncing Burst",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Bouncing Burst"],
    technique: "hold(0.02s) single pulse -> projectile(bounce=8, gravity=6) -> MATCH ricochet + REST expiry pop",
    what: "High-elasticity energy bead ricocheting up to 8 times off walls and floors.",
    graph: () =>
      makeSingleShotBoltGraph({
        id: "noita:bouncing-burst",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Multi-bounce ballistic bolt discharging on contacts and final expiry.",
        projectile: { speed: 34, gravity: 6, bounce: 8, radius: 0.14 },
        payloads: [
          { concept: "manifest", measure: "kinetic", weight: 0.55 },
          { concept: "manifest", measure: "damage", weight: 0.45 },
        ],
        onExpire: { concept: "manifest", measure: "radiance", weight: 1 },
      }),
  },
  {
    id: "noita:luminous-drill",
    kind: "noita:projectile",
    title: "Luminous Drill",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Luminous Drill"],
    technique: "FlowKind.CONTINUOUS raycast(5.0m) -> excavate(hardness=18) + radiance + damage",
    what: "Zero-LIF short-range continuous pinpoint laser beam slicing straight through targets and hard terrain.",
    graph: () =>
      makeBeamGraph({
        id: "noita:luminous-drill",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Short-range continuous high-hardness excavating laser beam (5.0m).",
        mode: "raycast",
        maxRange: 5.0,
        payloads: [
          { concept: "excavate", measure: "mana", params: { hardness: 18 }, weight: 0.55 },
          { concept: "manifest", measure: "radiance", weight: 0.25 },
          { concept: "manifest", measure: "damage", weight: 0.2 },
        ],
      }),
  },
  {
    id: "noita:plasma-cutter",
    kind: "noita:projectile",
    title: "Plasma Cutter",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Plasma Cutter"],
    technique: "FlowKind.CONTINUOUS raycast(6.0m) -> FLOW radiance trail(0.20) + MATCH excavate + heat",
    what: "Short-range sustained superheated plasma torch carving dense stone and searing everything in its path.",
    graph: () =>
      makeBeamGraph({
        id: "noita:plasma-cutter",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Short-range continuous plasma cutting ray (6.0m) with glowing trail and thermal excavation.",
        mode: "raycast",
        maxRange: 6.0,
        trail: { concept: "manifest", measure: "radiance", weight: 0.2 },
        payloads: [
          { concept: "excavate", measure: "heat", params: { hardness: 16 }, weight: 0.45 },
          { concept: "manifest", measure: "heat", weight: 0.35 },
          { concept: "manifest", measure: "damage", weight: 0.2 },
        ],
      }),
  },
  {
    id: "noita:chainsaw",
    kind: "noita:projectile",
    title: "Chainsaw",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Chainsaw"],
    technique: "raycast(2.5m) -> area_cone(2.8m) -> pulse_repeat(8x0.10s) -> excavate + damage + kinetic",
    what: "Rapid-cycle close-quarters shredding arc carving soft stone and chewing through nearby foes.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 2.5 }, "mana"),
        makeConceptNode("arc", "area_cone", { angle: 1.15, range: 2.8 }, "mana"),
        makeConceptNode("teeth", "pulse_repeat", { count: 8, interval: 0.1 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "arc", { exit: "match", weight: 1 }),
        makeChannel("aim", "arc", { exit: "rest", weight: 1 }),
        makeChannel("arc", "teeth", { exit: "flow", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "teeth",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.45 },
          { concept: "excavate", measure: "kinetic", params: { hardness: 6 }, weight: 0.35 },
          { concept: "manifest", measure: "kinetic", weight: 0.2 },
        ],
        "bite",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:chainsaw",
        "Close-quarters rapid-pulsing shredding cone (raycast 2.5m + cone 2.8m).",
      );
    },
  },
  {
    id: "noita:lightning-bolt",
    kind: "noita:projectile",
    title: "Lightning Bolt",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Lightning Bolt"],
    technique: "hold(0.02s) single pulse -> high-speed electric projectile -> MATCH area_polygon -> electric + launch + heat",
    what: "Blistering high-voltage thunderbolt detonating in a concussive electrical shockwave.",
    graph: () =>
      makeSingleShotBoltGraph({
        id: "noita:lightning-bolt",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Single-shot high-velocity lightning bolt triggering a radial electric concussive blast.",
        carrierMeasure: "electric",
        projectile: { speed: 72, gravity: 0, radius: 0.18 },
        trail: { concept: "manifest", measure: "radiance", weight: 0.15 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 3.4 }, measure: "electric" },
        payloads: [
          { concept: "manifest", measure: "electric", weight: 0.45 },
          { concept: "launch", measure: "electric", params: { impulseScale: 18 }, weight: 0.3 },
          { concept: "manifest", measure: "heat", weight: 0.25 },
        ],
      }),
  },
  {
    id: "noita:chain-bolt",
    kind: "noita:projectile",
    title: "Chain Bolt",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Chain Bolt"],
    technique: "chain(electric, maxHops=5, jumpRange=7.5) -> MATCH electric + damage",
    what: "Self-guiding voltaic arc jumping across up to 5 distinct nearby enemies.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("arc", "chain", { maxHops: 5, jumpRange: 7.5 }, "electric"),
      ];
      const channels: V1ChannelDoc[] = [makeChannel("in", "arc", { weight: 1 })];
      wireEffects(
        nodes,
        channels,
        "arc",
        "match",
        [
          { concept: "manifest", measure: "electric", weight: 0.55 },
          { concept: "manifest", measure: "damage", weight: 0.45 },
        ],
        "zap",
      );
      nodes.push(makeConceptNode("spark", "manifest", { rate: 0 }, "radiance"));
      channels.push(makeChannel("arc", "spark", { exit: "rest", weight: 1 }));
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:chain-bolt",
        "Multi-hop voltaic chain arcing between distinct targets.",
      );
    },
  },
  {
    id: "noita:black-hole",
    kind: "noita:projectile",
    title: "Black Hole",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Black Hole"],
    technique: "hold(0.02s) single pulse -> slow piercing orb -> MATCH/FLOW(0.25) attract+excavate + REST collapse wave",
    what: "Slow drifting gravitational void pulling debris inward and boring cleanly through all terrain.",
    graph: () => {
      const [wPull, wDig] = dyadicBudgetPair(0.45, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode(
          "void_orb",
          "projectile",
          { speed: 8.5, gravity: 0, bounce: 0, pierce: 16, homing: 0, radius: 0.95 },
          "mana",
        ),
        makeConceptNode("well_zone", "area_polygon", { sides: 0, radius: 3.4 }, "mana"),
        makeConceptNode("pull", "attract", { strength: 68, upkeep: 18 }, "mana"),
        makeConceptNode("bore", "excavate", { hardness: 20 }, "mana"),
        makeConceptNode("collapse", "wave", { expandSpeed: 10, maxRadius: 4.0 }, "kinetic"),
        makeConceptNode("collapse_hit", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "void_orb", { exit: "rest", weight: 1 }),
        makeChannel("void_orb", "well_zone", { exit: "flow", weight: 0.25 }),
        makeChannel("void_orb", "well_zone", { exit: "match", weight: 1 }),
        makeChannel("well_zone", "pull", { exit: "flow", weight: wPull }),
        makeChannel("well_zone", "bore", { exit: "flow", weight: wDig }),
        makeChannel("void_orb", "collapse", { exit: "rest", weight: 1 }),
        makeChannel("collapse", "collapse_hit", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:black-hole",
        "Single-shot gravitational Black Hole combining continuous attract pull and hardness-20 excavation.",
      );
    },
  },
  {
    id: "noita:giga-disc-projectile",
    kind: "noita:projectile",
    title: "Giga Disc Projectile",
    domain: "spatial",
    group: "projectile",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Giga Disc Projectile"],
    technique: "hold(0.02s) single pulse -> boomerang(returnDist=11) -> FLOW(0.25) excavate + MATCH damage + imbue(blood)",
    what: "Razor-edged giant sawblade curving back toward the caster and chewing through terrain and flesh.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("saw", "boomerang", { speed: 26, returnDist: 11, radius: 0.45 }, "mana"),
        makeConceptNode("spin_cut", "excavate", { hardness: 7 }, "kinetic"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "saw", { exit: "rest", weight: 1 }),
        makeChannel("saw", "spin_cut", { exit: "flow", weight: 0.25 }),
      ];
      wireEffects(
        nodes,
        channels,
        "saw",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 12 }, weight: 0.25 },
          { concept: "imbue", measure: "blood", params: { duration: 6 }, weight: 0.2 },
        ],
        "slash",
      );
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        "noita:giga-disc-projectile",
        "Single-shot returning giant sawblade on a real boomerang trajectory.",
      );
    },
  },
  {
    id: "noita:teleport-bolt",
    kind: "noita:projectile",
    title: "Teleport Bolt",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Teleport Bolt"],
    technique: "hold(0.02s) single pulse -> projectile(mana, lifetime=0.55) --MATCH/REST--> teleport(36m) + landing radiance flash",
    what: "Fires a clean single-shot spatial warp bolt relocating the caster to the bolt's exact landing or expiry point with a landing radiance flash.",
    graph: () => {
      const [wWarp, wFlash] = dyadicBudgetPair(0.75, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("bolt", "projectile", { speed: 40, gravity: 0, radius: 0.16, lifetime: 0.55 }, "mana"),
        makeConceptNode("warp_hit", "teleport", { maxRange: 36 }, "mana"),
        makeConceptNode("flash_hit", "manifest", { rate: 0 }, "radiance"),
        makeConceptNode("warp_end", "teleport", { maxRange: 36 }, "mana"),
        makeConceptNode("flash_end", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "bolt", { exit: "rest", weight: 1 }),
        makeChannel("bolt", "warp_hit", { exit: "match", weight: wWarp }),
        makeChannel("bolt", "flash_hit", { exit: "match", weight: wFlash }),
        makeChannel("bolt", "warp_end", { exit: "rest", weight: wWarp }),
        makeChannel("bolt", "flash_end", { exit: "rest", weight: wFlash }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:teleport-bolt",
        "Single-shot ballistic Teleport Bolt relocating the caster to the bolt's exact impact or mid-air expiry point with a landing radiance flash.",
      );
    },
  },
  {
    id: "noita:swapper",
    kind: "noita:projectile",
    title: "Swapper",
    domain: "spatial",
    group: "projectile",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Swapper"],
    technique: "hold(0.02s) single pulse -> projectile(electric) --MATCH--> swap(maxRange=32) / REST radiance",
    what: "Fires a resonant bolt that instantaneously exchanges positions between caster and hit target.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("dart", "projectile", { speed: 44, gravity: 0, radius: 0.16 }, "electric"),
        makeConceptNode("exchange", "swap", { maxRange: 32 }, "electric"),
        makeConceptNode("miss_flash", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "dart", { exit: "rest", weight: 1 }),
        makeChannel("dart", "exchange", { exit: "match", weight: 1 }),
        makeChannel("dart", "miss_flash", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:swapper",
        "Genuine position-exchanging Swapper bolt.",
      );
    },
  },
  {
    id: "noita:pollen",
    kind: "noita:projectile",
    title: "Pollen",
    domain: "spatial",
    group: "projectile",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Pollen"],
    technique: "hold(0.02s) single pulse -> scatter(4) -> homing spores -> FLOW(0.20) micro-barrier + MATCH damage + poison",
    what: "Drifting cloud of homing pollen spores that intercept hostile shots and sting nearby foes.",
    graph: () =>
      makeSingleShotBoltGraph({
        id: "noita:pollen",
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Single-shot homing pollen cluster with projectile-intercepting barrier spores.",
        scatter: { count: 4, spreadAngle: 0.75, forwardDist: 0.15 },
        projectile: { speed: 11, gravity: -0.5, homing: 12, radius: 0.2 },
        trail: {
          concept: "barrier",
          measure: "wood",
          params: { strength: 16, upkeep: 16 },
          weight: 0.2,
        },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "imbue", measure: "poison", params: { duration: 4 }, weight: 0.45 },
        ],
      }),
  },
  {
    id: "noita:nuke",
    kind: "noita:projectile",
    title: "Nuke",
    domain: "spatial",
    group: "projectile",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Projectile",
    featured: true,
    noita: ["Nuke"],
    technique: "hold(0.02s) single pulse -> heavy warhead -> MATCH/REST area_polygon(5.5m) -> excavate + gunpowder + catalyze + wave(6.0m)",
    what: "Cataclysmic thermobaric warhead vaporizing terrain and unleashing a massive shockfront.",
    graph: () => {
      const [wExc, wGun, wCat, wHeat, wWave] = dyadicWeights([0.25, 0.2, 0.2, 0.2, 0.15], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("warhead", "projectile", { speed: 18, gravity: 12, radius: 0.35 }, "mana"),
        makeConceptNode("crater", "area_polygon", { sides: 0, radius: 5.5 }, "mana"),
        makeConceptNode("dig", "excavate", { hardness: 18 }, "mana"),
        makeConceptNode("charge", "manifest", { rate: 0 }, "gunpowder"),
        makeConceptNode("ignite", "catalyze", { boost: 8 }, "heat"),
        makeConceptNode("fireball", "manifest", { rate: 0 }, "heat"),
        makeConceptNode("shock", "wave", { expandSpeed: 22, maxRadius: 6.0 }, "kinetic"),
        makeConceptNode("blast_push", "launch", { impulseScale: 36 }, "kinetic"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "warhead", { exit: "rest", weight: 1 }),
        makeChannel("warhead", "crater", { exit: "match", weight: 1 }),
        makeChannel("warhead", "crater", { exit: "rest", weight: 1 }),
        makeChannel("crater", "dig", { exit: "flow", weight: wExc! }),
        makeChannel("crater", "charge", { exit: "flow", weight: wGun! }),
        makeChannel("crater", "ignite", { exit: "flow", weight: wCat! }),
        makeChannel("crater", "fireball", { exit: "flow", weight: wHeat! }),
        makeChannel("crater", "shock", { exit: "flow", weight: wWave! }),
        makeChannel("shock", "blast_push", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        "noita:nuke",
        "Single-shot thermobaric Nuke combining crater excavation, gunpowder catalysis, thermal surge, and expanding shockwave.",
      );
    },
  },

  /* ---- Static Projectile (7) ---- */
  {
    id: "noita:circle-of-shielding",
    kind: "noita:static",
    title: "Circle of Shielding",
    domain: "spatial",
    group: "static",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Circle of Shielding"],
    technique: "bind_caster -> area_polygon(disk, 3.4m) -> barrier(180) --REST--> shatter repel + radiance",
    what: "Summons a genuine protective ward dome intercepting incoming damage and projectiles, bursting on shatter.",
    graph: () =>
      makeShieldWithShatterGraph({
        id: "noita:circle-of-shielding",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Caster-bound circular barrier with honest REST shatter recoil.",
        bindCaster: true,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 3.4 },
        barrierMeasure: "mana",
        strength: 180,
        upkeep: 20,
        shatterEffects: [
          { concept: "repel", measure: "kinetic", params: { strength: 75, upkeep: 18 }, weight: 0.65 },
          { concept: "manifest", measure: "radiance", weight: 0.35 },
        ],
      }),
  },
  {
    id: "noita:circle-of-vigour",
    kind: "noita:static",
    title: "Circle of Vigour",
    domain: "spatial",
    group: "static",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Circle of Vigour"],
    technique: "bind_caster -> area_polygon(3.8m) -> pulse_repeat(6x0.35s) -> cohesion + dispel",
    what: "Radiant sanctuary aura pulsing steady organic cohesion and cleansing hostile afflictions.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("self", "bind_caster", undefined, "mana"),
        makeConceptNode("aura", "area_polygon", { sides: 0, radius: 3.8 }, "mana"),
        makeConceptNode("pulses", "pulse_repeat", { count: 6, interval: 0.35 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "self", { weight: 1 }),
        makeChannel("self", "aura", { exit: "flow", weight: 1 }),
        makeChannel("aura", "pulses", { exit: "flow", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "pulses",
        "match",
        [
          { concept: "manifest", measure: "cohesion", weight: 0.75 },
          { concept: "dispel", measure: "radiance", params: { strength: 22 }, weight: 0.25 },
        ],
        "mend",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:circle-of-vigour",
        "Sustained healing and cleansing sanctuary circle.",
      );
    },
  },
  {
    id: "noita:square-barrier",
    kind: "noita:static",
    title: "Square Barrier",
    domain: "spatial",
    group: "static",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Square Barrier"],
    technique: "area_polygon(sides=4, radius=3.6) -> barrier(stone, 160) --REST--> shatter burst",
    what: "Erects an exact 4-sided square fortified barrier perimeter that shatters outward if breached.",
    graph: () =>
      makeShieldWithShatterGraph({
        id: "noita:square-barrier",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Exact regular 4-gon fortified stone barrier with REST shatter discharge.",
        shaper: "area_polygon",
        shaperParams: { sides: 4, radius: 3.6 },
        barrierMeasure: "stone",
        strength: 160,
        upkeep: 16,
        shatterEffects: [
          { concept: "manifest", measure: "stone", weight: 0.55 },
          { concept: "manifest", measure: "cohesion", weight: 0.45 },
        ],
      }),
  },
  {
    id: "noita:giga-black-hole",
    kind: "noita:static",
    title: "Giga Black Hole",
    domain: "spatial",
    group: "static",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Giga Black Hole"],
    technique: "raycast(12m) -> area_polygon(5.0m) -> attract(120) + vortex(75) + excavate(20) + hold(0.85s) --REST--> wave(5.5m) -> damage",
    what: "Downrange gravitational singularity dragging terrain and bodies into a swirling excavation core.",
    graph: () => {
      const [wAttr, wVort, wExc, wHold] = dyadicWeights([0.3, 0.25, 0.2, 0.25], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 12 }, "mana"),
        makeConceptNode("horizon", "area_polygon", { sides: 0, radius: 5.0 }, "mana"),
        makeConceptNode("pull", "attract", { strength: 120, upkeep: 22 }, "mana"),
        makeConceptNode("swirl", "vortex", { strength: 75, upkeep: 18 }, "mana"),
        makeConceptNode("crush", "excavate", { hardness: 20 }, "mana"),
        makeConceptNode("collapse", "hold", { duration: 0.85 }, "mana"),
        makeConceptNode("implode", "wave", { expandSpeed: 16, maxRadius: 5.5 }, "kinetic"),
        makeConceptNode("implode_dmg", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "horizon", { exit: "match", weight: 1 }),
        makeChannel("aim", "horizon", { exit: "rest", weight: 1 }),
        makeChannel("horizon", "pull", { exit: "flow", weight: wAttr! }),
        makeChannel("horizon", "swirl", { exit: "flow", weight: wVort! }),
        makeChannel("horizon", "crush", { exit: "flow", weight: wExc! }),
        makeChannel("horizon", "collapse", { exit: "flow", weight: wHold! }),
        makeChannel("collapse", "implode", { exit: "rest", weight: 1 }),
        makeChannel("implode", "implode_dmg", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:giga-black-hole",
        "Downrange stationary singularity combining radial attraction, vortex swirl, excavation, and collapse wave.",
      );
    },
  },
  {
    id: "noita:thundercloud",
    kind: "noita:static",
    title: "Thundercloud",
    domain: "spatial",
    group: "static",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Thundercloud"],
    technique: "raycast(10m) -> area_polygon(4.4m) -> pulse_repeat(5) -> imbue(water) + chain(electric, 3 hops)",
    what: "Downrange storm cell drenching the target zone while firing periodic chaining lightning arcs.",
    graph: () => {
      const [wRain, wArc] = dyadicBudgetPair(0.35, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
        makeConceptNode("cloud", "area_polygon", { sides: 0, radius: 4.4 }, "mana"),
        makeConceptNode("storm", "pulse_repeat", { count: 5, interval: 0.45 }, "mana"),
        makeConceptNode("rain", "imbue", { duration: 7 }, "water"),
        makeConceptNode("bolt", "chain", { maxHops: 3, jumpRange: 4.8 }, "electric"),
        makeConceptNode("shock", "manifest", { rate: 0 }, "electric"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "cloud", { exit: "match", weight: 1 }),
        makeChannel("aim", "cloud", { exit: "rest", weight: 1 }),
        makeChannel("cloud", "storm", { exit: "flow", weight: 1 }),
        makeChannel("storm", "rain", { exit: "match", weight: wRain }),
        makeChannel("storm", "bolt", { exit: "match", weight: wArc }),
        makeChannel("bolt", "shock", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        "noita:thundercloud",
        "Periodic storm cloud soaking targets and striking with chaining lightning.",
      );
    },
  },
  {
    id: "noita:rain-cloud",
    kind: "noita:static",
    title: "Rain Cloud",
    domain: "spatial",
    group: "static",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Rain Cloud"],
    technique: "raycast(9m) -> area_polygon(5.2m) -> pulse_repeat(6) -> water + imbue(water) + dispel(water)",
    what: "Persistent raincloud flooding terrain downrange with water, staining entities wet, and dousing fire.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 9 }, "mana"),
        makeConceptNode("cloud", "area_polygon", { sides: 0, radius: 5.2 }, "mana"),
        makeConceptNode("showers", "pulse_repeat", { count: 6, interval: 0.4 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "cloud", { exit: "match", weight: 1 }),
        makeChannel("aim", "cloud", { exit: "rest", weight: 1 }),
        makeChannel("cloud", "showers", { exit: "flow", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "showers",
        "match",
        [
          { concept: "manifest", measure: "water", weight: 0.5 },
          { concept: "imbue", measure: "water", params: { duration: 8 }, weight: 0.3 },
          { concept: "dispel", measure: "water", params: { strength: 18 }, weight: 0.2 },
        ],
        "rain",
      );
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        "noita:rain-cloud",
        "Aqueous storm cloud pouring water, wetting entities, and dispelling thermal hazards.",
      );
    },
  },
  {
    id: "noita:giga-death-cross",
    kind: "noita:static",
    title: "Giga Death Cross",
    domain: "spatial",
    group: "static",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Giga Death Cross"],
    technique: "raycast(12m) -> hold(0.8s) --REST--> crossed area_wall + area_polygon -> damage + heat + excavate",
    what: "Downrange sealed glowing reticle that pauses 0.8s before detonating into twin orthogonal plasma arms.",
    graph: () => {
      const [wWarn, wHold] = dyadicBudgetPair(0.1, 1);
      const [wBar, wCore] = dyadicBudgetPair(0.55, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 12 }, "mana"),
        makeConceptNode("glow", "manifest", { rate: 0 }, "radiance"),
        makeConceptNode("seal", "hold", { duration: 0.8 }, "mana"),
        makeConceptNode("arm_wall", "area_wall", { width: 9.0, thickness: 0.9 }, "mana"),
        makeConceptNode("arm_cross", "area_polygon", { sides: 4, radius: 4.5 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "glow", { exit: "match", weight: wWarn }),
        makeChannel("aim", "seal", { exit: "match", weight: wHold }),
        makeChannel("aim", "glow", { exit: "rest", weight: wWarn }),
        makeChannel("aim", "seal", { exit: "rest", weight: wHold }),
        makeChannel("seal", "arm_wall", { exit: "rest", weight: wBar }),
        makeChannel("seal", "arm_cross", { exit: "rest", weight: wCore }),
      ];
      wireEffects(
        nodes,
        channels,
        "arm_wall",
        "flow",
        [
          { concept: "manifest", measure: "damage", weight: 0.5 },
          { concept: "manifest", measure: "heat", weight: 0.3 },
          { concept: "excavate", measure: "mana", params: { hardness: 11 }, weight: 0.2 },
        ],
        "wall_hit",
      );
      wireEffects(
        nodes,
        channels,
        "arm_cross",
        "flow",
        [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "manifest", measure: "radiance", weight: 0.45 },
        ],
        "core_hit",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:giga-death-cross",
        "Downrange delayed sealed cross detonation carving two perpendicular thermal blades.",
      );
    },
  },

  /* ---- Projectile Modifier (7) ---- */
  {
    id: "noita:accelerating-shot",
    kind: "noita:modifier",
    title: "Accelerating Shot",
    domain: "spatial",
    group: "modifier",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Accelerating Shot"],
    technique: "hold(0.02s) single pulse -> straight piercing railgun --FLOW(0.20)--> accelerate(3.0x) --MATCH--> launch + damage",
    what: "Straight-line railgun accelerator ramping velocity along a piercing bore into heavy kinetic knockback.",
    graph: () =>
      makeSingleShotBoltGraph({
        id: "noita:accelerating-shot",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Single-shot straight railgun Accelerating Shot with haste wake and heavy kinetic knockback.",
        projectile: { speed: 14, gravity: 0, pierce: 2, homing: 0, radius: 0.14 },
        trail: {
          concept: "accelerate",
          measure: "kinetic",
          params: { factor: 3.0, upkeep: 18 },
          weight: 0.2,
        },
        payloads: [
          { concept: "launch", measure: "kinetic", params: { impulseScale: 28 }, weight: 0.55 },
          { concept: "manifest", measure: "damage", weight: 0.45 },
        ],
      }),
  },
  {
    id: "noita:orbiting-arc",
    kind: "noita:modifier",
    title: "Orbiting Arc",
    domain: "spatial",
    group: "modifier",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Orbiting Arc"],
    technique: "raycast(9m) -> orbit(radius=2.8, w=6.5, 3.8s) -> FLOW(0.20) radiance + MATCH damage + heat",
    what: "Bends a projectile into a relentless swirling circular orbit sweeping targets around its downrange axis.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 9 }, "mana"),
        makeConceptNode(
          "orbiter",
          "orbit",
          { radius: 2.8, angularSpeed: 6.5, phaseOffset: 0, duration: 3.8 },
          "mana",
        ),
        makeConceptNode("halo", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "orbiter", { exit: "match", weight: 1 }),
        makeChannel("aim", "orbiter", { exit: "rest", weight: 1 }),
        makeChannel("orbiter", "halo", { exit: "flow", weight: 0.2 }),
      ];
      wireEffects(
        nodes,
        channels,
        "orbiter",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "heat", weight: 0.4 },
        ],
        "hit",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:orbiting-arc",
        "Genuine parametric orbital trajectory carrier.",
      );
    },
  },
  {
    id: "noita:boomerang",
    kind: "noita:modifier",
    title: "Boomerang",
    domain: "spatial",
    group: "modifier",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Boomerang"],
    technique: "hold(0.02s) single pulse -> boomerang(returnDist=10.5) -> MATCH damage + launch + REST cohesion return",
    what: "Curves an outbound shot smoothly back into the caster's hands along a closed loop.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("arc", "boomerang", { speed: 22, returnDist: 10.5, radius: 0.32 }, "mana"),
        makeConceptNode("catch", "manifest", { rate: 0 }, "cohesion"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "arc", { exit: "rest", weight: 1 }),
        makeChannel("arc", "catch", { exit: "rest", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "arc",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 14 }, weight: 0.4 },
        ],
        "strike",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:boomerang",
        "Single-shot returning boomerang trajectory with REST catch recovery.",
      );
    },
  },
  {
    id: "noita:ping-pong-path",
    kind: "noita:modifier",
    title: "Ping-Pong Path",
    domain: "spatial",
    group: "modifier",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Ping-Pong Path"],
    technique: "hold(0.02s) single pulse -> projectile(bounce=12, pierce=4) -> FLOW(0.15) radiance + MATCH damage",
    what: "Repeatedly rebounds and pierces back and forth down corridors, turning beams into persistent slicers.",
    graph: () =>
      makeSingleShotBoltGraph({
        id: "noita:ping-pong-path",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Single-shot high-bounce piercing corridor oscillation path.",
        projectile: { speed: 30, gravity: 0, bounce: 12, pierce: 4, radius: 0.16 },
        trail: { concept: "manifest", measure: "radiance", weight: 0.15 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.65 },
          { concept: "manifest", measure: "kinetic", weight: 0.35 },
        ],
      }),
  },
  {
    id: "noita:venomous-curse",
    kind: "noita:modifier",
    title: "Venomous Curse",
    domain: "spatial",
    group: "modifier",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Venomous Curse"],
    technique: "hold(0.02s) single pulse -> projectile --MATCH--> weaken(poison, 2.1x) + imbue(poison) + pulse_repeat ticks",
    what: "Applies a genuine vulnerability hex and persistent toxic coating that ticks poison damage over time.",
    graph: () => {
      const [wWeak, wImb, wTick] = dyadicWeights([0.3, 0.3, 0.4], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("dart", "projectile", { speed: 36, gravity: 0.5, radius: 0.15 }, "mana"),
        makeConceptNode("hex", "weaken", { factor: 2.1, upkeep: 16 }, "poison"),
        makeConceptNode("coat", "imbue", { duration: 8 }, "poison"),
        makeConceptNode("ticks", "pulse_repeat", { count: 4, interval: 0.4 }, "poison"),
        makeConceptNode("venom", "manifest", { rate: 0 }, "poison"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "dart", { exit: "rest", weight: 1 }),
        makeChannel("dart", "hex", { exit: "match", weight: wWeak! }),
        makeChannel("dart", "coat", { exit: "match", weight: wImb! }),
        makeChannel("dart", "ticks", { exit: "match", weight: wTick! }),
        makeChannel("ticks", "venom", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        "noita:venomous-curse",
        "Single-shot Venomous Curse combining weaken vulnerability, poison coating, and periodic toxic ticks.",
      );
    },
  },
  {
    id: "noita:acid-trail",
    kind: "noita:modifier",
    title: "Acid Trail",
    domain: "spatial",
    group: "modifier",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Acid Trail"],
    technique: "hold(0.02s) single pulse -> projectile --FLOW(0.25)--> acid + imbue(acid) --MATCH--> excavate + acid",
    what: "Leaves a streaming wake of corrosive acid melting terrain beneath the projectile's flight path.",
    graph: () => {
      const [wPour, wCoat] = dyadicWeights([0.6, 0.4], 0.25);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("carrier", "projectile", { speed: 24, gravity: 3.5, radius: 0.18 }, "mana"),
        makeConceptNode("drip", "manifest", { rate: 0 }, "acid"),
        makeConceptNode("stain", "imbue", { duration: 6 }, "acid"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "carrier", { exit: "rest", weight: 1 }),
        makeChannel("carrier", "drip", { exit: "flow", weight: wPour! }),
        makeChannel("carrier", "stain", { exit: "flow", weight: wCoat! }),
      ];
      wireEffects(
        nodes,
        channels,
        "carrier",
        "match",
        [
          { concept: "manifest", measure: "acid", weight: 0.55 },
          { concept: "excavate", measure: "acid", params: { hardness: 9 }, weight: 0.45 },
        ],
        "splash",
      );
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        "noita:acid-trail",
        "Single-shot corrosive Acid Trail streaming acid along FLOW and dissolving stone on MATCH.",
      );
    },
  },
  {
    id: "noita:spells-to-power",
    kind: "noita:modifier",
    title: "Spells to Power",
    domain: "spatial",
    group: "modifier",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Spells to Power"],
    technique: "raycast(10m) -> area_polygon(5.0m) -> sense_motion(3.8, 4.5s) -> MATCH catalyze+weaken+damage",
    what: "Siphons fast moving projectiles downrange and converts their kinetic commotion into amplified lethality.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
        makeConceptNode("gather", "area_polygon", { sides: 0, radius: 5.0 }, "mana"),
        makeConceptNode("scan", "sense_motion", { minSpeed: 3.8, timeout: 4.5 }, "mana"),
        makeConceptNode("fallback", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "gather", { exit: "match", weight: 1 }),
        makeChannel("aim", "gather", { exit: "rest", weight: 1 }),
        makeChannel("gather", "scan", { exit: "flow", weight: 1 }),
        makeChannel("scan", "fallback", { exit: "rest", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "scan",
        "match",
        [
          { concept: "catalyze", measure: "mana", params: { boost: 5 }, weight: 0.35 },
          { concept: "weaken", measure: "mana", params: { factor: 2.4, upkeep: 16 }, weight: 0.25 },
          { concept: "manifest", measure: "damage", weight: 0.4 },
        ],
        "surge",
      );
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        "noita:spells-to-power",
        "Downrange motion-sensing arcane amplifier converting fast active flight into catalyzed damage.",
      );
    },
  },

  /* ---- Material (5) ---- */
  {
    id: "noita:sea-of-lava",
    kind: "noita:material",
    title: "Sea of Lava",
    domain: "spatial",
    group: "material",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Material",
    featured: true,
    budget: 300,
    noita: ["Sea of Lava"],
    technique: "raycast(12m) -> bind_surface -> area_polygon(5.2m) -> lava + imbue(lava) + heat",
    what: "Floods the basin downrange with a searing molten sea of magma.",
    graph: () =>
      makeAimedAreaGraph({
        id: "noita:sea-of-lava",
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Downrange surface-projected Sea of Lava depositing molten silicate and radiant heat.",
        maxRange: 12,
        bindSurface: 14,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 5.2 },
        effects: [
          { concept: "manifest", measure: "lava", weight: 0.5 },
          { concept: "imbue", measure: "lava", params: { duration: 10 }, weight: 0.25 },
          { concept: "manifest", measure: "heat", weight: 0.25 },
        ],
      }),
  },
  {
    id: "noita:sea-of-acid",
    kind: "noita:material",
    title: "Sea of Acid",
    domain: "spatial",
    group: "material",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Material",
    featured: true,
    budget: 300,
    noita: ["Sea of Acid"],
    technique: "raycast(12m) -> bind_surface -> area_polygon(5.2m) -> acid + excavate(12) + imbue(acid)",
    what: "Deluges a huge downrange basin in fuming acid that rapidly dissolves stone and everything submerged.",
    graph: () =>
      makeAimedAreaGraph({
        id: "noita:sea-of-acid",
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Downrange surface-projected Sea of Acid carving floors and saturating targets.",
        maxRange: 12,
        bindSurface: 14,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 5.2 },
        effects: [
          { concept: "manifest", measure: "acid", weight: 0.45 },
          { concept: "excavate", measure: "acid", params: { hardness: 12 }, weight: 0.35 },
          { concept: "imbue", measure: "acid", params: { duration: 9 }, weight: 0.2 },
        ],
      }),
  },
  {
    id: "noita:touch-of-oil",
    kind: "noita:material",
    title: "Touch of Oil",
    domain: "spatial",
    group: "material",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Material",
    featured: true,
    noita: ["Touch of Oil"],
    technique: "raycast -> area_polygon -> transmute(oil) + imbue(oil) (Measure IS target substance)",
    what: "Instantly transmutes matter at the aimed point into slick flammable oil with zero enum switches.",
    graph: () =>
      makeTouchOfGraph(
        "noita:touch-of-oil",
        "oil",
        { concept: "imbue", measure: "oil", params: { duration: 10 } },
        "Genuine Touch of Oil using incoming oil Measure on transmute.",
      ),
  },
  {
    id: "noita:touch-of-gold",
    kind: "noita:material",
    title: "Touch of Gold",
    domain: "spatial",
    group: "material",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Material",
    featured: true,
    noita: ["Touch of Gold"],
    technique: "raycast -> area_polygon -> transmute(metal) + alloy(metal, temper=6)",
    what: "Alchemically converts everything inside the impact sphere into tempered precious metal.",
    graph: () =>
      makeTouchOfGraph(
        "noita:touch-of-gold",
        "metal",
        { concept: "alloy", measure: "metal", params: { temper: 6 } },
        "Genuine Touch of Gold transmuting matter into alloyed metal.",
      ),
  },
  {
    id: "noita:touch-of-acid",
    kind: "noita:material",
    title: "Touch of Acid",
    domain: "spatial",
    group: "material",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Material",
    featured: true,
    noita: ["Touch of Acid"],
    technique: "raycast -> area_polygon -> transmute(acid) + catalyze(acid, boost=3.5)",
    what: "Converts all solids and bodies inside the target sphere directly into catalyzed acid.",
    graph: () =>
      makeTouchOfGraph(
        "noita:touch-of-acid",
        "acid",
        { concept: "catalyze", measure: "acid", params: { boost: 3.5 } },
        "Genuine Touch of Acid transmuting target volume into catalyzed acid.",
      ),
  },

  /* ---- Multicast (3) ---- */
  {
    id: "noita:formation-pentagon",
    kind: "noita:multicast",
    title: "Formation - Pentagon",
    domain: "spatial",
    group: "multicast",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Multicast",
    featured: true,
    noita: ["Formation - Pentagon"],
    technique: "hold(0.02s) single pulse -> area_polygon(sides=5) -> scatter(5, 2*pi) -> 5-way projectile star burst",
    what: "Casts five simultaneous spells in an exact 72-degree pentagonal star pattern.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("pent", "area_polygon", { sides: 5, radius: 3.2 }, "mana"),
        makeConceptNode("fan", "scatter", { count: 5, spreadAngle: 6.2832, forwardDist: 0.4 }, "mana"),
        makeConceptNode("bolts", "projectile", { speed: 30, gravity: 0, radius: 0.14 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "pent", { exit: "rest", weight: 1 }),
        makeChannel("pent", "fan", { exit: "flow", weight: 1 }),
        makeChannel("fan", "bolts", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "bolts",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "radiance", weight: 0.4 },
        ],
        "hit",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:formation-pentagon",
        "Single-shot exact 5-vertex pentagonal multicast scatter formation.",
      );
    },
  },
  {
    id: "noita:formation-hexagon",
    kind: "noita:multicast",
    title: "Formation - Hexagon",
    domain: "spatial",
    group: "multicast",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Multicast",
    featured: true,
    noita: ["Formation - Hexagon"],
    technique: "hold(0.02s) single pulse -> area_polygon(sides=6) -> scatter(6, 2*pi) -> 6-way hexagonal volley",
    what: "Discharges six evenly spaced 60-degree projectiles around a regular hexagonal locus.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("hex", "area_polygon", { sides: 6, radius: 3.6 }, "mana"),
        makeConceptNode("fan", "scatter", { count: 6, spreadAngle: 6.2832, forwardDist: 0.45 }, "mana"),
        makeConceptNode("bolts", "projectile", { speed: 32, gravity: 0, bounce: 1, radius: 0.14 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "hex", { exit: "rest", weight: 1 }),
        makeChannel("hex", "fan", { exit: "flow", weight: 1 }),
        makeChannel("fan", "bolts", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "bolts",
        "match",
        [
          { concept: "manifest", measure: "electric", weight: 0.5 },
          { concept: "manifest", measure: "damage", weight: 0.5 },
        ],
        "hit",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:formation-hexagon",
        "Single-shot exact 6-vertex hexagonal multicast scatter formation.",
      );
    },
  },
  {
    id: "noita:formation-bifurcated",
    kind: "noita:multicast",
    title: "Formation - Bifurcated",
    domain: "spatial",
    group: "multicast",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Multicast",
    featured: true,
    noita: ["Formation - Bifurcated"],
    technique: "hold(0.02s) single pulse -> scatter(2, 0.85 rad) -> twin angled homing projectiles",
    what: "Splits a cast cleanly into two angled flanking bolts that curve back together onto targets.",
    graph: () =>
      makeSingleShotBoltGraph({
        id: "noita:formation-bifurcated",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Single-shot two-way bifurcated scatter formation with homing convergence.",
        scatter: { count: 2, spreadAngle: 0.85, forwardDist: 0.2 },
        projectile: { speed: 30, gravity: 0, homing: 8.5, radius: 0.14 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "kinetic", weight: 0.4 },
        ],
      }),
  },

  /* ---- Utility (3) ---- */
  {
    id: "noita:return",
    kind: "noita:utility",
    title: "Return",
    domain: "spatial",
    group: "utility",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Utility",
    featured: true,
    noita: ["Return"],
    technique: "hold(2.4s) anchor --REST--> teleport(maxRange=48) --MATCH/REST--> radiance flash",
    what: "Seals a glowing recall anchor at the cast location and snaps the caster back after 2.4 seconds (staying put if you never left).",
    graph: () => {
      const [wMark, wHold] = dyadicBudgetPair(0.12, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("beacon", "manifest", { rate: 0 }, "radiance"),
        makeConceptNode("timer", "hold", { duration: 2.4 }, "mana"),
        makeConceptNode("recall", "teleport", { maxRange: 48 }, "mana"),
        makeConceptNode("arrival_flash", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "beacon", { weight: wMark }),
        makeChannel("in", "timer", { weight: wHold }),
        makeChannel("timer", "recall", { exit: "rest", weight: 1 }),
        makeChannel("recall", "arrival_flash", { exit: "match", weight: 1 }),
        makeChannel("recall", "arrival_flash", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:return",
        "Genuine delayed Return recall anchor using hold + teleport back to the frozen cast origin.",
      );
    },
  },
  {
    id: "noita:long-distance-cast",
    kind: "noita:utility",
    title: "Long-Distance Cast",
    domain: "spatial",
    group: "utility",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Utility",
    featured: true,
    noita: ["Long-Distance Cast"],
    technique: "non-colliding scatter(1, 0, forwardDist=8m) --MATCH--> area_polygon(3.2m) -> damage + excavate + radiance",
    what: "Projects a spell's origin 8 meters forward straight through intervening walls before manifesting its payload.",
    graph: () => {
      const [wDmg, wDig, wRad] = dyadicWeights([0.45, 0.3, 0.25], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("reach", "scatter", { count: 1, spreadAngle: 0, forwardDist: 8.0 }, "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.2 }, "mana"),
        makeConceptNode("strike", "manifest", { rate: 0 }, "damage"),
        makeConceptNode("carve", "excavate", { hardness: 8 }, "mana"),
        makeConceptNode("flash", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "reach", { weight: 1 }),
        makeChannel("reach", "zone", { exit: "match", weight: 1 }),
        makeChannel("zone", "strike", { exit: "flow", weight: wDmg! }),
        makeChannel("zone", "carve", { exit: "flow", weight: wDig! }),
        makeChannel("zone", "flash", { exit: "flow", weight: wRad! }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:long-distance-cast",
        "Non-colliding wall-bypassing 8m offset casting effects directly past masonry barriers.",
      );
    },
  },
  {
    id: "noita:all-seeing-eye",
    kind: "noita:utility",
    title: "All-Seeing Eye",
    domain: "spatial",
    group: "utility",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Utility",
    featured: true,
    noita: ["All-Seeing Eye"],
    technique: "bind_caster -> area_polygon(14m) -> sense_entity + dispel(radiance) + radiance",
    what: "Sweeps a wide luminous divination sphere revealing hidden entities and stripping cloaks.",
    graph: () => {
      const [wScan, wStrip, wLight] = dyadicWeights([0.4, 0.3, 0.3], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("self", "bind_caster", undefined, "mana"),
        makeConceptNode("sight", "area_polygon", { sides: 0, radius: 14 }, "mana"),
        makeConceptNode("detect", "sense_entity", { minCount: 1, timeout: 0 }, "mana"),
        makeConceptNode("mark", "manifest", { rate: 0 }, "radiance"),
        makeConceptNode("uncloak", "dispel", { strength: 35 }, "radiance"),
        makeConceptNode("illuminate", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "self", { weight: 1 }),
        makeChannel("self", "sight", { exit: "flow", weight: 1 }),
        makeChannel("sight", "detect", { exit: "flow", weight: wScan! }),
        makeChannel("detect", "mark", { exit: "match", weight: 1 }),
        makeChannel("sight", "uncloak", { exit: "flow", weight: wStrip! }),
        makeChannel("sight", "illuminate", { exit: "flow", weight: wLight! }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:all-seeing-eye",
        "Wide-radius luminous sensor stripping concealment and illuminating all entities.",
      );
    },
  },

  /* ---- Passive (2) ---- */
  {
    id: "noita:energy-shield",
    kind: "noita:passive",
    title: "Energy Shield",
    domain: "spatial",
    group: "passive",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Passive",
    featured: true,
    noita: ["Energy Shield"],
    technique: "bind_caster -> area_ring(1.2..2.2m) -> barrier(140) --REST--> repel(electric)",
    what: "Passive circular forcefield ring orbiting the caster and discharging an electric push if broken.",
    graph: () =>
      makeShieldWithShatterGraph({
        id: "noita:energy-shield",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Genuine caster-bound annular Energy Shield with REST electric shatter push.",
        bindCaster: true,
        shaper: "area_ring",
        shaperParams: { innerRadius: 1.2, outerRadius: 2.2 },
        barrierMeasure: "mana",
        strength: 140,
        upkeep: 12,
        shatterEffects: [
          { concept: "repel", measure: "electric", params: { strength: 85, upkeep: 16 }, weight: 0.65 },
          { concept: "manifest", measure: "electric", weight: 0.35 },
        ],
      }),
  },
  {
    id: "noita:energy-shield-sector",
    kind: "noita:passive",
    title: "Energy Shield Sector",
    domain: "spatial",
    group: "passive",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Passive",
    featured: true,
    noita: ["Energy Shield Sector"],
    technique: "bind_caster -> area_cone(1.4 rad, 2.6m) -> barrier(170) --REST--> launch(kinetic)",
    what: "Directional forward Aegis sector blocking frontal fire at lower upkeep and blasting back on shatter.",
    graph: () =>
      makeShieldWithShatterGraph({
        id: "noita:energy-shield-sector",
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Directional cone-shaped forward energy shield with kinetic shatter push.",
        bindCaster: true,
        shaper: "area_cone",
        shaperParams: { angle: 1.4, range: 2.6 },
        barrierMeasure: "mana",
        strength: 170,
        upkeep: 12,
        shatterEffects: [
          { concept: "launch", measure: "kinetic", params: { impulseScale: 26 }, weight: 0.65 },
          { concept: "manifest", measure: "radiance", weight: 0.35 },
        ],
      }),
  },

  /* ---- Other (4) ---- */
  {
    id: "noita:omega",
    kind: "noita:other",
    title: "Omega",
    domain: "spatial",
    group: "other",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Other",
    featured: true,
    noita: ["Omega"],
    technique: "nested subgraphs + pulse_repeat(4) + split_echo(3) duplicating wand stages downrange",
    what: "Greek-letter grand duplicator repeating and echoing reusable child spell subgraphs in cascade.",
    graph: () => {
      const [wRad, wDmg] = dyadicBudgetPair(0.45, 1);
      const boltSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("proj", "projectile", { speed: 38, gravity: 0, bounce: 1, radius: 0.14 }, "mana"),
          makeConceptNode("hit_rad", "manifest", { rate: 0 }, "radiance"),
          makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
        ],
        [
          makeChannel("in", "proj", { weight: 1 }),
          makeChannel("proj", "hit_rad", { exit: "match", weight: wRad }),
          makeChannel("proj", "hit_dmg", { exit: "match", weight: wDmg }),
        ],
        { id: "omega_lance" },
      );
      const novaSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("aim", "raycast", { maxRange: 12 }, "mana"),
          makeConceptNode("ring", "area_ring", { innerRadius: 0.8, outerRadius: 3.4 }, "mana"),
          makeConceptNode("blast", "manifest", { rate: 0 }, "electric"),
        ],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", "ring", { exit: "match", weight: 1 }),
          makeChannel("aim", "ring", { exit: "rest", weight: 1 }),
          makeChannel("ring", "blast", { exit: "flow", weight: 1 }),
        ],
        { id: "omega_ring" },
      );
      const [wPulse, wEcho] = dyadicBudgetPair(0.55, 1);
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { omega_lance: boltSub, omega_ring: novaSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("rep", "pulse_repeat", { count: 4, interval: 0.14 }, "mana"),
          makeConceptNode("echo", "split_echo", { count: 3, decay: 0.72 }, "mana"),
        ],
        [
          { graph: "omega_lance", name: "lance" },
          { graph: "omega_ring", name: "ring" },
        ],
        [
          makeChannel("in", "rep", { weight: wPulse }),
          makeChannel("in", "echo", { weight: wEcho }),
          makeChannel("rep", instEnd("lance", "in"), { exit: "match", weight: 1 }),
          makeChannel("echo", instEnd("ring", "in"), { exit: "match", weight: 1 }),
        ],
        "noita:omega",
        "Greek-letter Omega duplicating child spell subgraphs through pulse_repeat and split_echo.",
      );
    },
  },
  {
    id: "noita:alpha",
    kind: "noita:other",
    title: "Alpha",
    domain: "spatial",
    group: "other",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Other",
    featured: true,
    noita: ["Alpha"],
    technique: "hold(0.02s) single pulse -> split_echo(2, decay=0.85) -> reusable nested first-slot bolt subgraph",
    what: "Greek-letter opener recasting the wand's leading spell subgraph via high-retention echoes.",
    graph: () => {
      const [wDmg, wKin] = dyadicBudgetPair(0.6, 1);
      const leadSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("proj", "projectile", { speed: 42, gravity: 0.6, radius: 0.14 }, "mana"),
          makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("hit_kin", "manifest", { rate: 0 }, "kinetic"),
        ],
        [
          makeChannel("in", "proj", { weight: 1 }),
          makeChannel("proj", "hit_dmg", { exit: "match", weight: wDmg }),
          makeChannel("proj", "hit_kin", { exit: "match", weight: wKin }),
        ],
        { id: "alpha_lead" },
      );
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { alpha_lead: leadSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("echo", "split_echo", { count: 2, decay: 0.85 }, "mana"),
        ],
        [{ graph: "alpha_lead", name: "first_spell" }],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "echo", { exit: "rest", weight: 1 }),
          makeChannel("echo", instEnd("first_spell", "in"), { exit: "match", weight: 1 }),
        ],
        "noita:alpha",
        "Greek-letter Alpha copying the opening bolt subgraph via single-shot split_echo.",
      );
    },
  },
  {
    id: "noita:divide-by-10",
    kind: "noita:other",
    title: "Divide By 10",
    domain: "spatial",
    group: "other",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "Other",
    featured: true,
    noita: ["Divide By 10"],
    technique: "hold(0.02s) single pulse -> scatter(count=10) -> split_echo(2, decay=0.75) -> 10-way attenuated volley",
    what: "Fractions incoming arcane flux across ten simultaneous fanned and echoed projectiles.",
    graph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("div10", "scatter", { count: 10, spreadAngle: 1.25, forwardDist: 0.25 }, "mana"),
        makeConceptNode("echo", "split_echo", { count: 2, decay: 0.75 }, "mana"),
        makeConceptNode("proj", "projectile", { speed: 34, gravity: 1.2, radius: 0.1 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "div10", { exit: "rest", weight: 1 }),
        makeChannel("div10", "echo", { exit: "match", weight: 1 }),
        makeChannel("echo", "proj", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "proj",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "radiance", weight: 0.4 },
        ],
        "hit",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        "noita:divide-by-10",
        "Single-shot ten-way scatter divider combined with attenuated split_echo replication.",
      );
    },
  },
  {
    id: "noita:tau",
    kind: "noita:other",
    title: "Tau",
    domain: "spatial",
    group: "other",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "Other",
    featured: true,
    noita: ["Tau"],
    technique: "pulse_repeat(2) -> twin nested subgraphs (cryo_lance + thermal_lance)",
    what: "Greek-letter twin copy firing two distinct elemental spell subgraphs in tight lockstep.",
    graph: () => {
      const [wFrost, wIce] = dyadicBudgetPair(0.6, 1);
      const cryoSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("proj", "projectile", { speed: 36, gravity: 0, radius: 0.15 }, "mana"),
          makeConceptNode("chill", "manifest", { rate: 0 }, "frost"),
          makeConceptNode("rime", "imbue", { duration: 6 }, "ice"),
        ],
        [
          makeChannel("in", "proj", { weight: 1 }),
          makeChannel("proj", "chill", { exit: "match", weight: wFrost }),
          makeChannel("proj", "rime", { exit: "match", weight: wIce }),
        ],
        { id: "tau_cryo" },
      );
      const [wHeat, wCat] = dyadicBudgetPair(0.6, 1);
      const pyroSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("proj", "projectile", { speed: 36, gravity: 0, radius: 0.15 }, "mana"),
          makeConceptNode("burn", "manifest", { rate: 0 }, "heat"),
          makeConceptNode("flare", "catalyze", { boost: 3 }, "heat"),
        ],
        [
          makeChannel("in", "proj", { weight: 1 }),
          makeChannel("proj", "burn", { exit: "match", weight: wHeat }),
          makeChannel("proj", "flare", { exit: "match", weight: wCat }),
        ],
        { id: "tau_pyro" },
      );
      const [wA, wB] = dyadicBudgetPair(0.5, 1);
      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { tau_cryo: cryoSub, tau_pyro: pyroSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("twin", "pulse_repeat", { count: 2, interval: 0.06 }, "mana"),
        ],
        [
          { graph: "tau_cryo", name: "cryo" },
          { graph: "tau_pyro", name: "pyro" },
        ],
        [
          makeChannel("in", "twin", { weight: 1 }),
          makeChannel("twin", instEnd("cryo", "in"), { exit: "match", weight: wA }),
          makeChannel("twin", instEnd("pyro", "in"), { exit: "match", weight: wB }),
        ],
        "noita:tau",
        "Greek-letter Tau cloning and firing two paired elemental subgraphs simultaneously.",
      );
    },
  },
];

/* ========================================================================= */
/* 2. 18 Multi-Subgraph Noita God-Wands (All Featured)                       */
/* ========================================================================= */

export const GOD_WAND_PRESETS: readonly PresetEntry[] = [
  /* 1. Sun Seed Reactor */
  {
    id: "noita:god-sun-seed-reactor",
    kind: "noita:god-wand",
    title: "Sun Seed Reactor",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Giga Black Hole", "Sea of Lava", "Meteor", "Omega"],
    technique: "raycast(12m) -> gravity_core (attract+vortex) -> LIF ignition gate -> corona_shell (lava+catalyze+wave)",
    what: "Three-stage miniature star downrange: gravitational core compresses flux past a LIF ignition threshold into a blazing lava corona.",
    graph: () => {
      const [wAttr, wVort, wFeed] = dyadicWeights([0.35, 0.25, 0.4], 1);
      const gravityCore = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("aim", "raycast", { maxRange: 12 }, "mana"),
          makeConceptNode("well", "area_polygon", { sides: 0, radius: 4.8 }, "mana"),
          makeConceptNode("pull", "attract", { strength: 110, upkeep: 18 }, "mana"),
          makeConceptNode("spin", "vortex", { strength: 70, upkeep: 16 }, "mana"),
          makeConceptNode("fuse", "hold", { duration: 0.7 }, "mana"),
        ],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", "well", { exit: "match", weight: 1 }),
          makeChannel("aim", "well", { exit: "rest", weight: 1 }),
          makeChannel("well", "pull", { exit: "flow", weight: wAttr! }),
          makeChannel("well", "spin", { exit: "flow", weight: wVort! }),
          makeChannel("well", "fuse", { exit: "flow", weight: wFeed! }),
        ],
        { id: "sun_gravity_core" },
      );

      const [wLava, wCat, wDig, wWave] = dyadicWeights([0.3, 0.25, 0.25, 0.2], 1);
      const coronaShell = makeSubgraph(
        [
          makeLifNode("ignite", "mana", 25, 6.0),
          makeConceptNode("corona", "area_ring", { innerRadius: 1.0, outerRadius: 5.2 }, "mana"),
          makeConceptNode("magma", "manifest", { rate: 0 }, "lava"),
          makeConceptNode("flare", "catalyze", { boost: 8 }, "heat"),
          makeConceptNode("vaporize", "excavate", { hardness: 20 }, "heat"),
          makeConceptNode("solar_wave", "wave", { expandSpeed: 18, maxRadius: 5.5 }, "radiance"),
          makeConceptNode("sunburn", "manifest", { rate: 0 }, "heat"),
        ],
        [
          makeChannel("ignite", "corona", { weight: 1 }),
          makeChannel("corona", "magma", { exit: "flow", weight: wLava! }),
          makeChannel("corona", "flare", { exit: "flow", weight: wCat! }),
          makeChannel("corona", "vaporize", { exit: "flow", weight: wDig! }),
          makeChannel("corona", "solar_wave", { exit: "flow", weight: wWave! }),
          makeChannel("solar_wave", "sunburn", { exit: "match", weight: 1 }),
        ],
        { id: "sun_corona_shell" },
      );

      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { sun_gravity_core: gravityCore, sun_corona_shell: coronaShell },
        [makeEntryNode("in", "mana")],
        [
          { graph: "sun_gravity_core", name: "core" },
          { graph: "sun_corona_shell", name: "corona" },
        ],
        [
          makeChannel("in", instEnd("core", "in"), { weight: 1 }),
          makeChannel(instEnd("core", "fuse"), instEnd("corona", "ignite"), {
            exit: "rest",
            weight: 1,
          }),
        ],
        "noita:god-sun-seed-reactor",
        "Downrange multi-stage Sun Seed Reactor collapsing gravity into an ignited lava-radiance corona.",
      );
    },
  },

  /* 2. Alchemical Oil-to-Nova */
  {
    id: "noita:god-alchemical-oil-to-nova",
    kind: "noita:god-wand",
    title: "Alchemical Oil-to-Nova",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Oil Trail", "Touch of Oil", "Critical On Oiled Enemies", "Fireball"],
    technique: "LIF pulse -> oil_sprayer -> sense_substance(oil) --MATCH--> oil->heat catalyze nova",
    what: "Saturates the arena with oil, then senses oiled targets to convert oil directly into a catalyzed thermal nova.",
    graph: () => {
      const [wPour, wImb, wNext] = dyadicWeights([0.35, 0.3, 0.35], 1);
      const oilSprayer = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("shell", "projectile", { speed: 28, gravity: 4, radius: 0.2 }, "mana"),
          makeConceptNode("splash", "area_polygon", { sides: 0, radius: 4.5 }, "mana"),
          makeConceptNode("pour", "manifest", { rate: 0 }, "oil"),
          makeConceptNode("coat", "imbue", { duration: 10 }, "oil"),
          makeConceptNode("pause", "hold", { duration: 0.2 }, "mana"),
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "shell", { exit: "rest", weight: 1 }),
          makeChannel("shell", "splash", { exit: "match", weight: 1 }),
          makeChannel("shell", "splash", { exit: "rest", weight: 1 }),
          makeChannel("splash", "pour", { exit: "flow", weight: wPour! }),
          makeChannel("splash", "coat", { exit: "flow", weight: wImb! }),
          makeChannel("splash", "pause", { exit: "flow", weight: wNext! }),
        ],
        { id: "oil_sprayer" },
      );

      const [wCat, wHeat, wWave] = dyadicWeights([0.35, 0.4, 0.25], 1);
      const oilIgnitor = makeSubgraph(
        [
          makeEntryNode("in", "oil"),
          makeConceptNode("probe", "sense_substance", { threshold: 0.5, timeout: 0 }, "oil"),
          makeConceptNode("cat", "catalyze", { boost: 7 }, "heat"),
          makeConceptNode("burn", "manifest", { rate: 0 }, "heat"),
          makeConceptNode("nova", "wave", { expandSpeed: 16, maxRadius: 5.5 }, "heat"),
          makeConceptNode("scorch", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("recoat", "imbue", { duration: 8 }, "oil"),
        ],
        [
          makeChannel("in", "probe", { weight: 1 }),
          makeChannel("probe", "cat", { exit: "match", weight: wCat! }),
          makeChannel("probe", "burn", { exit: "match", weight: wHeat! }),
          makeChannel("probe", "nova", { exit: "match", weight: wWave! }),
          makeChannel("nova", "scorch", { exit: "match", weight: 1 }),
          makeChannel("probe", "recoat", { exit: "rest", weight: 1 }),
        ],
        { id: "oil_ignitor" },
      );

      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { oil_sprayer: oilSprayer, oil_ignitor: oilIgnitor },
        [makeEntryNode("in", "mana")],
        [
          { graph: "oil_sprayer", name: "sprayer" },
          { graph: "oil_ignitor", name: "ignitor" },
        ],
        [
          makeChannel("in", instEnd("sprayer", "in"), { weight: 1 }),
          makeChannel(instEnd("sprayer", "pause"), instEnd("ignitor", "in"), {
            exit: "rest",
            weight: 1,
          }),
        ],
        "noita:god-alchemical-oil-to-nova",
        "Genuine oil-to-heat conversion wand sensing oil before catalyzing a thermal wave.",
      );
    },
  },

  /* 3. Wet-Lightning Storm Conduit */
  {
    id: "noita:god-wet-lightning-storm-conduit",
    kind: "noita:god-wand",
    title: "Wet-Lightning Storm Conduit",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Rain Cloud", "Thundercloud", "Chain Bolt", "Electric Charge"],
    technique: "downrange monsoon_cloud (water+imbue) + delayed chain(electric, 6 hops) + wet frost-snap sensor",
    what: "Drenches the battlefield downrange with monsoon rain before driving a catalyzed 6-hop lightning conduit and wet-triggered flash freeze.",
    graph: () => {
      const [wPour, wImb] = dyadicBudgetPair(0.55, 1);
      const monsoonSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
          makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.2 }, "mana"),
          makeConceptNode("rain", "manifest", { rate: 0 }, "water"),
          makeConceptNode("soak", "imbue", { duration: 9 }, "water"),
        ],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", "zone", { exit: "match", weight: 1 }),
          makeChannel("aim", "zone", { exit: "rest", weight: 1 }),
          makeChannel("zone", "rain", { exit: "flow", weight: wPour }),
          makeChannel("zone", "soak", { exit: "flow", weight: wImb }),
        ],
        { id: "monsoon_cloud" },
      );

      const [wVolt, wCat] = dyadicBudgetPair(0.65, 1);
      const conduitSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
          makeConceptNode("wait", "hold", { duration: 0.22 }, "mana"),
          makeConceptNode("conduit", "chain", { maxHops: 6, jumpRange: 4.8 }, "electric"),
          makeConceptNode("zap", "manifest", { rate: 0 }, "electric"),
          makeConceptNode("overcharge", "catalyze", { boost: 5 }, "electric"),
        ],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", "wait", { exit: "match", weight: 1 }),
          makeChannel("aim", "wait", { exit: "rest", weight: 1 }),
          makeChannel("wait", "conduit", { exit: "rest", weight: 1 }),
          makeChannel("conduit", "zap", { exit: "match", weight: wVolt }),
          makeChannel("conduit", "overcharge", { exit: "match", weight: wCat }),
        ],
        { id: "storm_conduit" },
      );

      const wetSnapSub = makeSubgraph(
        [
          makeEntryNode("in", "water"),
          makeConceptNode("aim", "raycast", { maxRange: 10 }, "water"),
          makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.5 }, "water"),
          makeConceptNode("wet_check", "sense_substance", { threshold: 0.4, timeout: 0 }, "water"),
          makeConceptNode("snap_frost", "manifest", { rate: 0 }, "frost"),
          makeConceptNode("wet_fallback", "manifest", { rate: 0 }, "water"),
        ],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", "zone", { exit: "match", weight: 1 }),
          makeChannel("aim", "zone", { exit: "rest", weight: 1 }),
          makeChannel("zone", "wet_check", { exit: "flow", weight: 1 }),
          makeChannel("wet_check", "snap_frost", { exit: "match", weight: 1 }),
          makeChannel("wet_check", "wet_fallback", { exit: "rest", weight: 1 }),
        ],
        { id: "wet_snap" },
      );

      const [wMon, wCond, wSnap] = dyadicWeights([0.3, 0.5, 0.2], 1);
      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { monsoon_cloud: monsoonSub, storm_conduit: conduitSub, wet_snap: wetSnapSub },
        [makeEntryNode("in", "mana")],
        [
          { graph: "monsoon_cloud", name: "monsoon" },
          { graph: "storm_conduit", name: "conduit" },
          { graph: "wet_snap", name: "snap" },
        ],
        [
          makeChannel("in", instEnd("monsoon", "in"), { weight: wMon! }),
          makeChannel("in", instEnd("conduit", "in"), { weight: wCond! }),
          makeChannel("in", instEnd("snap", "in"), { weight: wSnap! }),
        ],
        "noita:god-wet-lightning-storm-conduit",
        "Wet-Lightning Storm Conduit combining aqueous saturation, delayed 6-hop electric chain, and wet-triggered frost snap.",
      );
    },
  },

  /* 4. Black Hole Excavator */
  {
    id: "noita:god-black-hole-excavator",
    kind: "noita:god-wand",
    title: "Black Hole Excavator",
    domain: "spatial",
    group: "god-wand",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Accelerating Shot", "Black Hole", "Energy Shield", "Double Spell"],
    technique: "LIF pulse -> scatter(2) -> shared bh_drill instance + caster-bound protective ring barrier",
    what: "Parallel twin accelerated Black Hole bores carving highways through solid bedrock under a live caster shield.",
    graph: () => {
      const [wPull, wDig, wHaste] = dyadicWeights([0.35, 0.4, 0.25], 1);
      const drillSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode(
            "bore",
            "projectile",
            { speed: 9, gravity: 0, pierce: 16, radius: 0.9 },
            "mana",
          ),
          makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.4 }, "mana"),
          makeConceptNode("pull", "attract", { strength: 72, upkeep: 18 }, "mana"),
          makeConceptNode("carve", "excavate", { hardness: 20 }, "mana"),
          makeConceptNode("boost", "accelerate", { factor: 2.2, upkeep: 16 }, "mana"),
        ],
        [
          makeChannel("in", "bore", { weight: 1 }),
          makeChannel("bore", "zone", { exit: "flow", weight: 0.25 }),
          makeChannel("bore", "zone", { exit: "match", weight: 1 }),
          makeChannel("bore", "zone", { exit: "rest", weight: 1 }),
          makeChannel("zone", "pull", { exit: "flow", weight: wPull! }),
          makeChannel("zone", "carve", { exit: "flow", weight: wDig! }),
          makeChannel("zone", "boost", { exit: "flow", weight: wHaste! }),
        ],
        { id: "bh_drill" },
      );

      const wardSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("self", "bind_caster", undefined, "mana"),
          makeConceptNode("ring", "area_ring", { innerRadius: 1.1, outerRadius: 2.3 }, "mana"),
          makeConceptNode("aegis", "barrier", { strength: 130, upkeep: 14 }, "mana"),
        ],
        [
          makeChannel("in", "self", { weight: 1 }),
          makeChannel("self", "ring", { exit: "flow", weight: 1 }),
          makeChannel("ring", "aegis", { exit: "flow", weight: 1 }),
        ],
        { id: "miner_ward" },
      );

      const [wDrills, wWard] = dyadicBudgetPair(0.75, 1);
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { bh_drill: drillSub, miner_ward: wardSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate_drill", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("split", "scatter", { count: 2, spreadAngle: 0.24 }, "mana"),
        ],
        [
          { graph: "bh_drill", name: "drill" },
          { graph: "miner_ward", name: "ward" },
        ],
        [
          makeChannel("in", "gate_drill", { weight: wDrills }),
          makeChannel("gate_drill", "split", { exit: "rest", weight: 1 }),
          makeChannel("in", instEnd("ward", "in"), { weight: wWard }),
          makeChannel("split", instEnd("drill", "in"), { exit: "match", weight: 1 }),
        ],
        "noita:god-black-hole-excavator",
        "Twin accelerated Black Hole tunneling wand paired with a caster-bound barrier ring.",
      );
    },
  },

  /* 5. Teleport-Swap Assassin */
  {
    id: "noita:god-teleport-swap-assassin",
    kind: "noita:god-wand",
    title: "Teleport-Swap Assassin",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Swapper", "Venomous Curse", "Chainsaw", "Return"],
    technique: "LIF swap_dart --MATCH--> venom_cone (weaken+imbue+damage) + cloak_veil & delayed recall",
    what: "Swaps positions with a marked foe, slashes surrounding foes with a weakened venom cone, and snaps back under cloak.",
    graph: () => {
      const swapSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("dart", "projectile", { speed: 52, gravity: 0, radius: 0.16, lifetime: 0.7 }, "mana"),
          makeConceptNode("exchange", "swap", { maxRange: 34 }, "mana"),
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "dart", { exit: "rest", weight: 1 }),
          makeChannel("dart", "exchange", { exit: "match", weight: 1 }),
        ],
        { id: "swap_opener" },
      );

      const [wWeak, wVenom, wCut] = dyadicWeights([0.3, 0.3, 0.4], 1);
      const strikeSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("zone", "area_polygon", { sides: 0, radius: 1.6 }, "mana"),
          makeConceptNode("fragile", "weaken", { factor: 2.5, upkeep: 18 }, "poison"),
          makeConceptNode("toxin", "imbue", { duration: 1.1 }, "poison"),
          makeConceptNode("blade", "manifest", { rate: 0 }, "damage"),
        ],
        [
          makeChannel("in", "zone", { weight: 1 }),
          makeChannel("zone", "fragile", { exit: "flow", weight: wWeak! }),
          makeChannel("zone", "toxin", { exit: "flow", weight: wVenom! }),
          makeChannel("zone", "blade", { exit: "flow", weight: wCut! }),
        ],
        { id: "venom_strike" },
      );

      const [wVeil, wRecall] = dyadicBudgetPair(0.45, 1);
      const escapeSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("self", "bind_caster", undefined, "mana"),
          makeConceptNode("veil", "cloak", { opacity: 0.15, upkeep: 16 }, "mana"),
          makeConceptNode("safe_spot", "scatter", { count: 1, spreadAngle: 0, forwardDist: 2.6 }, "mana"),
          makeConceptNode("wait", "hold", { duration: 1.5 }, "mana"),
          makeConceptNode("snap", "teleport", { maxRange: 40 }, "mana"),
        ],
        [
          makeChannel("in", "self", { weight: 1 }),
          makeChannel("self", "veil", { exit: "flow", weight: wVeil }),
          makeChannel("self", "safe_spot", { exit: "flow", weight: wRecall }),
          makeChannel("safe_spot", "wait", { exit: "match", weight: 1 }),
          makeChannel("wait", "snap", { exit: "rest", weight: 1 }),
        ],
        { id: "shadow_escape" },
      );

      const [wSwap, wEsc] = dyadicBudgetPair(0.7, 1);
      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { swap_opener: swapSub, venom_strike: strikeSub, shadow_escape: escapeSub },
        [makeEntryNode("in", "mana")],
        [
          { graph: "swap_opener", name: "swap" },
          { graph: "venom_strike", name: "strike" },
          { graph: "shadow_escape", name: "escape" },
        ],
        [
          makeChannel("in", instEnd("swap", "in"), { weight: wSwap }),
          makeChannel("in", instEnd("escape", "in"), { weight: wEsc }),
          makeChannel(instEnd("swap", "exchange"), instEnd("strike", "in"), {
            exit: "match",
            weight: 1,
          }),
          makeChannel(instEnd("swap", "exchange"), instEnd("strike", "in"), {
            exit: "rest",
            weight: 1,
          }),
          makeChannel(instEnd("swap", "dart"), instEnd("strike", "in"), {
            exit: "rest",
            weight: 1,
          }),
        ],
        "noita:god-teleport-swap-assassin",
        "Genuine position-swapping assassin wand chaining venom weaken strikes at the swapped locus with delayed recall.",
      );
    },
  },

  /* 6. Hexagram Aegis Citadel */
  {
    id: "noita:god-hexagram-aegis-citadel",
    kind: "noita:god-wand",
    title: "Hexagram Aegis Citadel",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Formation - Hexagon", "Circle of Shielding", "Circle of Vigour", "Cement"],
    technique: "area_polygon(sides=6) -> stone barrier(260) --REST--> counter-wave(heat -> damage + launch) + alloy(stone) + cohesion pulses",
    what: "Raises a six-sided tempered stone fortress with a healing sanctuary core and violent shatter counter-nova.",
    graph: () => {
      const [wWall, wTemp] = dyadicBudgetPair(0.7, 1);
      const [wShatterDmg, wShatterPush] = dyadicBudgetPair(0.65, 1);
      const citadelSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("hex", "area_polygon", { sides: 6, radius: 4.8 }, "mana"),
          makeConceptNode("bastion", "barrier", { strength: 260, upkeep: 16 }, "stone"),
          makeConceptNode("temper", "alloy", { temper: 8 }, "stone"),
          makeConceptNode("shatter_wave", "wave", { expandSpeed: 15, maxRadius: 7.5 }, "heat"),
          makeConceptNode("shatter_dmg", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("shatter_push", "launch", { impulseScale: 22 }, "heat"),
        ],
        [
          makeChannel("in", "hex", { weight: 1 }),
          makeChannel("hex", "bastion", { exit: "flow", weight: wWall }),
          makeChannel("hex", "temper", { exit: "flow", weight: wTemp }),
          makeChannel("bastion", "shatter_wave", { exit: "rest", weight: 1 }),
          makeChannel("shatter_wave", "shatter_dmg", { exit: "match", weight: wShatterDmg }),
          makeChannel("shatter_wave", "shatter_push", { exit: "match", weight: wShatterPush }),
        ],
        { id: "hex_bastion" },
      );

      const sanctuarySub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("self", "bind_caster", undefined, "mana"),
          makeConceptNode("sanctum", "area_polygon", { sides: 6, radius: 3.4 }, "mana"),
          makeConceptNode("beats", "pulse_repeat", { count: 5, interval: 0.4 }, "mana"),
          makeConceptNode("heal", "manifest", { rate: 0 }, "cohesion"),
        ],
        [
          makeChannel("in", "self", { weight: 1 }),
          makeChannel("self", "sanctum", { exit: "flow", weight: 1 }),
          makeChannel("sanctum", "beats", { exit: "flow", weight: 1 }),
          makeChannel("beats", "heal", { exit: "match", weight: 1 }),
        ],
        { id: "sanctuary_core" },
      );

      const [wCit, wSanc] = dyadicBudgetPair(0.65, 1);
      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { hex_bastion: citadelSub, sanctuary_core: sanctuarySub },
        [makeEntryNode("in", "mana")],
        [
          { graph: "hex_bastion", name: "citadel" },
          { graph: "sanctuary_core", name: "sanctuary" },
        ],
        [
          makeChannel("in", instEnd("citadel", "in"), { weight: wCit }),
          makeChannel("in", instEnd("sanctuary", "in"), { weight: wSanc }),
        ],
        "noita:god-hexagram-aegis-citadel",
        "Hexagonal alloyed stone bastion coupled with a pulsing cohesion sanctuary.",
      );
    },
  },

  /* 7. Boomerang Sawblade Blender */
  {
    id: "noita:god-boomerang-sawblade-blender",
    kind: "noita:god-wand",
    title: "Boomerang Sawblade Blender",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Triple Spell", "Giga Disc Projectile", "Boomerang", "Energy Shield"],
    technique: "LIF pulse -> scatter(3) -> shared boomerang saw_blade instance + caster catch shield",
    what: "Launches three swirling boomerang sawblades that carve terrain and flesh while a caster barrier absorbs their return.",
    graph: () => {
      const [wDmg, wDig, wBlood] = dyadicWeights([0.5, 0.3, 0.2], 1);
      const sawSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("blade", "boomerang", { speed: 26, returnDist: 11, radius: 0.42 }, "mana"),
          makeConceptNode("swirl", "vortex", { strength: 45, upkeep: 18 }, "kinetic"),
          makeConceptNode("rip", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("shred", "excavate", { hardness: 8 }, "kinetic"),
          makeConceptNode("bleed", "imbue", { duration: 6 }, "blood"),
        ],
        [
          makeChannel("in", "blade", { weight: 1 }),
          makeChannel("blade", "swirl", { exit: "flow", weight: 0.25 }),
          makeChannel("blade", "rip", { exit: "match", weight: wDmg! }),
          makeChannel("blade", "shred", { exit: "match", weight: wDig! }),
          makeChannel("blade", "bleed", { exit: "match", weight: wBlood! }),
        ],
        { id: "saw_boomerang" },
      );

      const catchSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("self", "bind_caster", undefined, "mana"),
          makeConceptNode("guard", "area_ring", { innerRadius: 0.8, outerRadius: 2.0 }, "mana"),
          makeConceptNode("shield", "barrier", { strength: 150, upkeep: 14 }, "metal"),
        ],
        [
          makeChannel("in", "self", { weight: 1 }),
          makeChannel("self", "guard", { exit: "flow", weight: 1 }),
          makeChannel("guard", "shield", { exit: "flow", weight: 1 }),
        ],
        { id: "catch_guard" },
      );

      const [wSaws, wGuard] = dyadicBudgetPair(0.78, 1);
      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { saw_boomerang: sawSub, catch_guard: catchSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate_saws", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("fan", "scatter", { count: 3, spreadAngle: 0.7 }, "mana"),
        ],
        [
          { graph: "saw_boomerang", name: "saw" },
          { graph: "catch_guard", name: "guard" },
        ],
        [
          makeChannel("in", "gate_saws", { weight: wSaws }),
          makeChannel("gate_saws", "fan", { exit: "rest", weight: 1 }),
          makeChannel("in", instEnd("guard", "in"), { weight: wGuard }),
          makeChannel("fan", instEnd("saw", "in"), { exit: "match", weight: 1 }),
        ],
        "noita:god-boomerang-sawblade-blender",
        "Triple boomerang sawblade blender protected by a caster metal barrier ring.",
      );
    },
  },

  /* 8. Orbital Plasma Halo */
  {
    id: "noita:god-orbital-plasma-halo",
    kind: "noita:god-wand",
    title: "Orbital Plasma Halo",
    domain: "spatial",
    group: "god-wand",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["True Orbit", "Plasma Beam Orbit", "Plasma Cutter", "Quadruple Spell"],
    technique: "bind_caster -> 4 quadrature-phased orbit satellites firing FLOW(0.25) raycast plasma cutters",
    what: "Suspends four quadrature-phased plasma emitter satellites in continuous orbit around the caster.",
    graph: () => {
      const makeSatSub = (id: string, phaseOffset: number): V1SubgraphDoc => {
        const [wHeat, wDmg] = dyadicBudgetPair(0.5, 1);
        const [wSlice, wRayHeat, wRayDmg] = dyadicWeights([0.4, 0.35, 0.25], 1);
        return makeSubgraph(
          [
            makeEntryNode("in", "mana"),
            makeConceptNode(
              "sat",
              "orbit",
              { radius: 3.0, angularSpeed: 5.2, phaseOffset, duration: 4.0 },
              "mana",
            ),
            makeConceptNode("beam", "raycast", { maxRange: 8.5 }, "mana"),
            makeConceptNode("glow", "manifest", { rate: 0 }, "radiance"),
            makeConceptNode("slice", "excavate", { hardness: 14 }, "heat"),
            makeConceptNode("ray_burn", "manifest", { rate: 0 }, "heat"),
            makeConceptNode("ray_sear", "manifest", { rate: 0 }, "damage"),
            makeConceptNode("burn", "manifest", { rate: 0 }, "heat"),
            makeConceptNode("sear", "manifest", { rate: 0 }, "damage"),
          ],
          [
            makeChannel("in", "sat", { weight: 1 }),
            makeChannel("sat", "beam", { exit: "flow", weight: 0.25 }),
            makeChannel("beam", "glow", { exit: "flow", weight: 0.2 }),
            makeChannel("beam", "slice", { exit: "match", weight: wSlice! }),
            makeChannel("beam", "ray_burn", { exit: "match", weight: wRayHeat! }),
            makeChannel("beam", "ray_sear", { exit: "match", weight: wRayDmg! }),
            makeChannel("sat", "burn", { exit: "match", weight: wHeat }),
            makeChannel("sat", "sear", { exit: "match", weight: wDmg }),
            makeChannel("sat", "beam", { exit: "rest", weight: 1 }),
          ],
          { id },
        );
      };

      const phases = [0, 1.5708, 3.1416, -1.5708] as const;
      const quarter = dyadicShare(1, 4);
      const subgraphs: Record<string, V1SubgraphDoc> = {};
      const instances: V1InstanceDoc[] = [];
      const channels: V1ChannelDoc[] = [makeChannel("in", "self", { weight: 1 })];

      for (let i = 0; i < phases.length; i++) {
        const key = `plasma_sat_${i}`;
        subgraphs[key] = makeSatSub(key, phases[i]!);
        instances.push({ graph: key, name: key });
        channels.push(makeChannel("self", instEnd(key, "in"), { exit: "flow", weight: quarter }));
      }

      return composedGraph(
        PHYSICAL_LEXICON_ID,
        subgraphs,
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("self", "bind_caster", undefined, "mana"),
        ],
        instances,
        channels,
        "noita:god-orbital-plasma-halo",
        "Four phase-locked orbiting plasma satellites revolving around the caster.",
      );
    },
  },

  /* 9. Omega Echo Machinegun */
  {
    id: "noita:god-omega-echo-machinegun",
    kind: "noita:god-wand",
    title: "Omega Echo Machinegun",
    domain: "spatial",
    group: "god-wand",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Omega", "Chainsaw", "Accelerating Shot", "Spark Bolt"],
    technique: "2-level nested subgraphs + pulse_repeat(6) + split_echo(3) + high-flow finite bandwidth pipe + muzzle launch",
    what: "Two-level recursive rapid-fire machinegun regulated by a high-throughput finite-bandwidth chamber and muzzle knockback.",
    graph: () => {
      const [wDmg, wKin] = dyadicBudgetPair(0.65, 1);
      const microBolt = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("proj", "projectile", { speed: 56, gravity: 0.4, pierce: 1, radius: 0.1 }, "mana"),
          makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("hit_kin", "manifest", { rate: 0 }, "kinetic"),
        ],
        [
          makeChannel("in", "proj", { weight: 1 }),
          makeChannel("proj", "hit_dmg", { exit: "match", weight: wDmg }),
          makeChannel("proj", "hit_kin", { exit: "match", weight: wKin }),
        ],
        { id: "mg_micro_bolt" },
      );

      const chamber = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("cyclic", "pulse_repeat", { count: 6, interval: 0.06 }, "mana"),
          makeConceptNode("echo", "split_echo", { count: 3, decay: 0.78 }, "mana"),
        ],
        [
          makeChannel("in", "cyclic", { weight: 1, bandwidth: 150 }),
          makeChannel("cyclic", "echo", { exit: "match", weight: 1 }),
          makeChannel("echo", instEnd("round", "in"), { exit: "match", weight: 1 }),
        ],
        {
          id: "mg_chamber",
          subgraphs: { mg_micro_bolt: microBolt },
          instances: [{ graph: "mg_micro_bolt", name: "round" }],
        },
      );

      const [wFire, wMuzzle] = dyadicBudgetPair(0.85, 1);
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { mg_chamber: chamber },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("muzzle", "area_cone", { angle: 0.45, range: 6.5 }, "mana"),
          makeConceptNode("kick", "launch", { impulseScale: 18 }, "kinetic"),
        ],
        [{ graph: "mg_chamber", name: "chamber" }],
        [
          makeChannel("in", instEnd("chamber", "in"), { weight: wFire, bandwidth: 180 }),
          makeChannel("in", "muzzle", { weight: wMuzzle }),
          makeChannel("muzzle", "kick", { exit: "flow", weight: 1 }),
        ],
        "noita:god-omega-echo-machinegun",
        "2-level nested Omega rapid-fire repeater with high-bandwidth chamber and pneumatic muzzle blast.",
      );
    },
  },

  /* 10. Acid-Catalyst Meltdown */
  {
    id: "noita:god-acid-catalyst-meltdown",
    kind: "noita:god-wand",
    title: "Acid-Catalyst Meltdown",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Acid Ball", "Sea of Acid", "Touch of Acid", "Weakening Curse"],
    technique: "LIF pulse -> acid_mortar (manifest+imbue+excavate) -> sense_substance(acid) -> catalyze + weaken + damage",
    what: "Corrosive mortar saturating a crater with acid before triggering an acid-sensed catalytic meltdown.",
    graph: () => {
      const [wAcid, wImb, wDig, wRelay] = dyadicWeights([0.3, 0.25, 0.25, 0.2], 1);
      const mortarSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("lob", "projectile", { speed: 26, gravity: 2.5, radius: 0.3 }, "mana"),
          makeConceptNode("pool", "area_polygon", { sides: 0, radius: 4.2 }, "mana"),
          makeConceptNode("flood", "manifest", { rate: 0 }, "acid"),
          makeConceptNode("coat", "imbue", { duration: 10 }, "acid"),
          makeConceptNode("dissolve", "excavate", { hardness: 15 }, "acid"),
          makeConceptNode("wait", "hold", { duration: 0.25 }, "mana"),
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "lob", { exit: "rest", weight: 1 }),
          makeChannel("lob", "pool", { exit: "match", weight: 1 }),
          makeChannel("lob", "pool", { exit: "rest", weight: 1 }),
          makeChannel("pool", "flood", { exit: "flow", weight: wAcid! }),
          makeChannel("pool", "coat", { exit: "flow", weight: wImb! }),
          makeChannel("pool", "dissolve", { exit: "flow", weight: wDig! }),
          makeChannel("pool", "wait", { exit: "flow", weight: wRelay! }),
        ],
        { id: "acid_mortar" },
      );

      const [wCat, wWeak, wMelt] = dyadicWeights([0.35, 0.25, 0.4], 1);
      const meltdownSub = makeSubgraph(
        [
          makeEntryNode("in", "acid"),
          makeConceptNode("probe", "sense_substance", { threshold: 0.5, timeout: 0 }, "acid"),
          makeConceptNode("cat", "catalyze", { boost: 7.5 }, "acid"),
          makeConceptNode("erode", "weaken", { factor: 2.8, upkeep: 16 }, "acid"),
          makeConceptNode("melt", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("extra", "manifest", { rate: 0 }, "acid"),
        ],
        [
          makeChannel("in", "probe", { weight: 1 }),
          makeChannel("probe", "cat", { exit: "match", weight: wCat! }),
          makeChannel("probe", "erode", { exit: "match", weight: wWeak! }),
          makeChannel("probe", "melt", { exit: "match", weight: wMelt! }),
          makeChannel("probe", "extra", { exit: "rest", weight: 1 }),
        ],
        { id: "acid_meltdown" },
      );

      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { acid_mortar: mortarSub, acid_meltdown: meltdownSub },
        [makeEntryNode("in", "mana")],
        [
          { graph: "acid_mortar", name: "mortar" },
          { graph: "acid_meltdown", name: "meltdown" },
        ],
        [
          makeChannel("in", instEnd("mortar", "in"), { weight: 1 }),
          makeChannel(instEnd("mortar", "wait"), instEnd("meltdown", "in"), {
            exit: "rest",
            weight: 1,
          }),
        ],
        "noita:god-acid-catalyst-meltdown",
        "Two-stage corrosive Acid-Catalyst Meltdown sensing deposited acid before accelerating dissolution.",
      );
    },
  },

  /* 11. Vortex Implosion Singularity */
  {
    id: "noita:god-vortex-implosion-singularity",
    kind: "noita:god-wand",
    title: "Vortex Implosion Singularity",
    domain: "spatial",
    group: "god-wand",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Vacuum Field", "Personal Gravity Field", "Giga Black Hole", "Explosion"],
    technique: "LIF projectile -> parallel vortex + attract + anchor + hold(0.85s) -> LIF implosion wave",
    what: "Pins and swirls enemies into a tight center for 0.85s before snapping shut in a crushing kinetic implosion.",
    graph: () => {
      const [wVort, wAttr, wAnc, wHold] = dyadicWeights([0.25, 0.3, 0.2, 0.25], 1);
      const wellSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.8 }, "mana"),
          makeConceptNode("swirl", "vortex", { strength: 90, upkeep: 18 }, "mana"),
          makeConceptNode("pull", "attract", { strength: 105, upkeep: 20 }, "mana"),
          makeConceptNode("pin", "anchor", { strength: 85, upkeep: 16 }, "mana"),
          makeConceptNode("fuse", "hold", { duration: 0.85 }, "mana"),
        ],
        [
          makeChannel("in", "zone", { weight: 1 }),
          makeChannel("zone", "swirl", { exit: "flow", weight: wVort! }),
          makeChannel("zone", "pull", { exit: "flow", weight: wAttr! }),
          makeChannel("zone", "pin", { exit: "flow", weight: wAnc! }),
          makeChannel("zone", "fuse", { exit: "flow", weight: wHold! }),
        ],
        { id: "vortex_well" },
      );

      const [wDmg, wExc] = dyadicBudgetPair(0.65, 1);
      const implosionSub = makeSubgraph(
        [
          makeLifNode("gate", "mana", 12, 6.0),
          makeConceptNode("shock", "wave", { expandSpeed: 20, maxRadius: 5.5 }, "kinetic"),
          makeConceptNode("crush", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("carve", "excavate", { hardness: 14 }, "kinetic"),
        ],
        [
          makeChannel("gate", "shock", { weight: 1 }),
          makeChannel("shock", "crush", { exit: "match", weight: wDmg }),
          makeChannel("shock", "carve", { exit: "match", weight: wExc }),
        ],
        { id: "implosion_core" },
      );

      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { vortex_well: wellSub, implosion_core: implosionSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("carrier", "projectile", { speed: 28, gravity: 1.5, radius: 0.2 }, "mana"),
        ],
        [
          { graph: "vortex_well", name: "well" },
          { graph: "implosion_core", name: "implosion" },
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "carrier", { exit: "rest", weight: 1 }),
          makeChannel("carrier", instEnd("well", "in"), { exit: "match", weight: 1 }),
          makeChannel("carrier", instEnd("well", "in"), { exit: "rest", weight: 1 }),
          makeChannel(instEnd("well", "fuse"), instEnd("implosion", "gate"), {
            exit: "rest",
            weight: 1,
          }),
        ],
        "noita:god-vortex-implosion-singularity",
        "Vortex-attract-anchor containment trap collapsing into a LIF-gated kinetic shockwave.",
      );
    },
  },

  /* 12. Chain-Arc Railgun */
  {
    id: "noita:god-chain-arc-railgun",
    kind: "noita:god-wand",
    title: "Chain-Arc Railgun",
    domain: "spatial",
    group: "god-wand",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Pinpoint Of Light", "Lightning Bolt", "Chain Bolt", "Electric Charge"],
    technique: "hitscan raycast(36m) --FLOW(0.15)--> radiance beam --MATCH--> chain(electric, 7 hops) + launch",
    what: "Instantaneous 36m electromagnetic railgun slug that fractures on impact into a 7-hop chaining lightning storm.",
    graph: () => {
      const [wElec, wLaunch, wDmg] = dyadicWeights([0.4, 0.25, 0.35], 1);
      const chainSub = makeSubgraph(
        [
          makeEntryNode("in", "electric"),
          makeConceptNode("arcs", "chain", { maxHops: 7, jumpRange: 4.8 }, "electric"),
          makeConceptNode("shock", "manifest", { rate: 0 }, "electric"),
          makeConceptNode("kick", "launch", { impulseScale: 22 }, "electric"),
          makeConceptNode("burn", "manifest", { rate: 0 }, "damage"),
        ],
        [
          makeChannel("in", "arcs", { weight: 1 }),
          makeChannel("arcs", "shock", { exit: "match", weight: wElec! }),
          makeChannel("arcs", "kick", { exit: "match", weight: wLaunch! }),
          makeChannel("arcs", "burn", { exit: "match", weight: wDmg! }),
        ],
        { id: "rail_chain" },
      );

      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { rail_chain: chainSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("slug", "raycast", { maxRange: 36 }, "electric"),
          makeConceptNode("tracer", "manifest", { rate: 0 }, "radiance"),
        ],
        [{ graph: "rail_chain", name: "chain" }],
        [
          makeChannel("in", "slug", { weight: 1 }),
          makeChannel("slug", "tracer", { exit: "flow", weight: 0.15 }),
          makeChannel("slug", instEnd("chain", "in"), { exit: "match", weight: 1 }),
        ],
        "noita:god-chain-arc-railgun",
        "Hitscan electromagnetic railgun triggering a 7-hop chaining voltaic cascade.",
      );
    },
  },

  /* 13. Frost-Shatter Cryo Lance */
  {
    id: "noita:god-frost-shatter-cryo-lance",
    kind: "noita:god-wand",
    title: "Frost-Shatter Cryo Lance",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Freezing Gaze", "Freeze Charge", "Glowing Lance", "Iceball"],
    technique: "LIF cryo_primer (imbue ice + damp + weaken + frost) -> hold(0.18s) -> sense_substance(ice) shatter lance",
    what: "Flash-freezes and slows targets in brittle rime before driving a sensing lance that shatters iced targets.",
    graph: () => {
      const [wImb, wDamp, wBrittle, wFrost, wRelay] = dyadicWeights([0.14, 0.1, 0.14, 0.12, 0.5], 1);
      const primerSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("bolt", "projectile", { speed: 40, gravity: 0, radius: 0.18 }, "mana"),
          makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.4 }, "mana"),
          makeConceptNode("rime", "imbue", { duration: 8 }, "ice"),
          makeConceptNode("chill", "damp", { factor: 0.15, upkeep: 16 }, "frost"),
          makeConceptNode("brittle", "weaken", { factor: 2.8, upkeep: 12 }, "frost"),
          makeConceptNode("freeze", "manifest", { rate: 0 }, "frost"),
          makeConceptNode("pause", "hold", { duration: 0.18 }, "mana"),
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "bolt", { exit: "rest", weight: 1 }),
          makeChannel("bolt", "zone", { exit: "match", weight: 1 }),
          makeChannel("bolt", "zone", { exit: "rest", weight: 1 }),
          makeChannel("zone", "rime", { exit: "flow", weight: wImb! }),
          makeChannel("zone", "chill", { exit: "flow", weight: wDamp! }),
          makeChannel("zone", "brittle", { exit: "flow", weight: wBrittle! }),
          makeChannel("zone", "freeze", { exit: "flow", weight: wFrost! }),
          makeChannel("zone", "pause", { exit: "flow", weight: wRelay! }),
        ],
        { id: "cryo_primer" },
      );

      const [wProbe, wKick] = dyadicBudgetPair(0.65, 1);
      const [wLanceDmg, wLanceKnock] = dyadicBudgetPair(0.6, 1);
      const shatterSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("ice_probe", "sense_substance", { threshold: 0.4, timeout: 0 }, "ice"),
          makeConceptNode("shatter_dmg", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("re_ice", "manifest", { rate: 0 }, "ice"),
          makeConceptNode("lance", "raycast", { maxRange: 24 }, "kinetic"),
          makeConceptNode("lance_dmg", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("knock", "launch", { impulseScale: 24 }, "kinetic"),
        ],
        [
          makeChannel("in", "ice_probe", { weight: wProbe }),
          makeChannel("ice_probe", "shatter_dmg", { exit: "match", weight: 1 }),
          makeChannel("ice_probe", "re_ice", { exit: "rest", weight: 1 }),
          makeChannel("in", "lance", { weight: wKick }),
          makeChannel("lance", "lance_dmg", { exit: "match", weight: wLanceDmg }),
          makeChannel("lance", "knock", { exit: "match", weight: wLanceKnock }),
        ],
        { id: "shatter_lance" },
      );

      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { cryo_primer: primerSub, shatter_lance: shatterSub },
        [makeEntryNode("in", "mana")],
        [
          { graph: "cryo_primer", name: "primer" },
          { graph: "shatter_lance", name: "shatter" },
        ],
        [
          makeChannel("in", instEnd("primer", "in"), { weight: 1 }),
          makeChannel(instEnd("primer", "pause"), instEnd("shatter", "in"), {
            exit: "rest",
            weight: 1,
          }),
        ],
        "noita:god-frost-shatter-cryo-lance",
        "Cryo primer chilling and coating targets in ice followed by an ice-sensing shatter lance.",
      );
    },
  },

  /* 14. Gunpowder Cascade Mortar */
  {
    id: "noita:god-gunpowder-cascade-mortar",
    kind: "noita:god-wand",
    title: "Gunpowder Cascade Mortar",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Gunpowder Trail", "Glitter Bomb", "Explosive Detonator", "Clusterbolt"],
    technique: "LIF mortar shell (FLOW 0.25 gunpowder) -> scatter(5) submunitions -> hold(0.35s) -> catalyze cascade",
    what: "High-arc mortar dusting the sky with gunpowder before scattering five submunitions that catalyze in a rolling chain blast.",
    graph: () => {
      const [wPow, wCoat, wWait] = dyadicWeights([0.4, 0.3, 0.3], 1);
      const clusterSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("bomblet", "projectile", { speed: 14, gravity: 6, bounce: 1, radius: 0.2 }, "mana"),
          makeConceptNode("dust", "area_polygon", { sides: 0, radius: 3.0 }, "mana"),
          makeConceptNode("powder", "manifest", { rate: 0 }, "gunpowder"),
          makeConceptNode("coat", "imbue", { duration: 6 }, "gunpowder"),
          makeConceptNode("fuse", "hold", { duration: 0.35 }, "gunpowder"),
        ],
        [
          makeChannel("in", "bomblet", { weight: 1 }),
          makeChannel("bomblet", "dust", { exit: "match", weight: 1 }),
          makeChannel("bomblet", "dust", { exit: "rest", weight: 1 }),
          makeChannel("dust", "powder", { exit: "flow", weight: wPow! }),
          makeChannel("dust", "coat", { exit: "flow", weight: wCoat! }),
          makeChannel("dust", "fuse", { exit: "flow", weight: wWait! }),
        ],
        { id: "mortar_bomblet" },
      );

      const [wCat, wHeat, wKick] = dyadicWeights([0.4, 0.35, 0.25], 1);
      const detonateSub = makeSubgraph(
        [
          makeEntryNode("in", "gunpowder"),
          makeConceptNode("cat", "catalyze", { boost: 8 }, "gunpowder"),
          makeConceptNode("boom", "manifest", { rate: 0 }, "heat"),
          makeConceptNode("shove", "launch", { impulseScale: 24 }, "kinetic"),
        ],
        [
          makeChannel("in", "cat", { weight: wCat! }),
          makeChannel("in", "boom", { weight: wHeat! }),
          makeChannel("in", "shove", { weight: wKick! }),
        ],
        { id: "mortar_detonate" },
      );

      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { mortar_bomblet: clusterSub, mortar_detonate: detonateSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("shell", "projectile", { speed: 26, gravity: 3.0, radius: 0.28 }, "mana"),
          makeConceptNode("trail_gp", "manifest", { rate: 0 }, "gunpowder"),
          makeConceptNode("burst", "scatter", { count: 5, spreadAngle: 2.2 }, "mana"),
        ],
        [
          { graph: "mortar_bomblet", name: "cluster" },
          { graph: "mortar_detonate", name: "detonate" },
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "shell", { exit: "rest", weight: 1 }),
          makeChannel("shell", "trail_gp", { exit: "flow", weight: 0.25 }),
          makeChannel("shell", "burst", { exit: "match", weight: 1 }),
          makeChannel("shell", "burst", { exit: "rest", weight: 1 }),
          makeChannel("burst", instEnd("cluster", "in"), { exit: "match", weight: 1 }),
          makeChannel(instEnd("cluster", "fuse"), instEnd("detonate", "in"), {
            exit: "rest",
            weight: 1,
          }),
        ],
        "noita:god-gunpowder-cascade-mortar",
        "Cascading gunpowder mortar deploying 5 delayed catalyzed submunitions.",
      );
    },
  },

  /* 15. Tether-Launch Catapult */
  {
    id: "noita:god-tether-launch-catapult",
    kind: "noita:god-wand",
    title: "Tether-Launch Catapult",
    domain: "spatial",
    group: "god-wand",
    lexicon: PHYSICAL_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Hookbolt", "Circle of Buoyancy", "Burst Of Air", "Heavy Shot"],
    technique: "LIF grapple_hook -> tether + levitate -> hold(0.45s) --REST--> launch(36) + repel(95) + damage",
    what: "Hooks and levitates an enemy on an elastic tether for 0.45s before flinging them across the cavern at lethal velocity.",
    graph: () => {
      const [wTeth, wLift, wHold] = dyadicWeights([0.4, 0.3, 0.3], 1);
      const grappleSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("hook", "projectile", { speed: 44, gravity: 1.5, radius: 0.18 }, "mana"),
          makeConceptNode("rope", "tether", { stiffness: 95, maxLength: 12, upkeep: 18 }, "kinetic"),
          makeConceptNode("float", "levitate", { lift: 32, upkeep: 16 }, "kinetic"),
          makeConceptNode("windup", "hold", { duration: 0.45 }, "kinetic"),
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "hook", { exit: "rest", weight: 1 }),
          makeChannel("hook", "rope", { exit: "match", weight: wTeth! }),
          makeChannel("hook", "float", { exit: "match", weight: wLift! }),
          makeChannel("hook", "windup", { exit: "match", weight: wHold! }),
        ],
        { id: "grapple_lock" },
      );

      const [wKick, wPush, wDmg] = dyadicWeights([0.45, 0.3, 0.25], 1);
      const catapultSub = makeSubgraph(
        [
          makeEntryNode("in", "kinetic"),
          makeConceptNode("fling", "launch", { impulseScale: 36 }, "kinetic"),
          makeConceptNode("blast", "repel", { strength: 95, upkeep: 18 }, "kinetic"),
          makeConceptNode("impact", "manifest", { rate: 0 }, "damage"),
        ],
        [
          makeChannel("in", "fling", { weight: wKick! }),
          makeChannel("in", "blast", { weight: wPush! }),
          makeChannel("in", "impact", { weight: wDmg! }),
        ],
        { id: "catapult_release" },
      );

      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { grapple_lock: grappleSub, catapult_release: catapultSub },
        [makeEntryNode("in", "mana")],
        [
          { graph: "grapple_lock", name: "grapple" },
          { graph: "catapult_release", name: "catapult" },
        ],
        [
          makeChannel("in", instEnd("grapple", "in"), { weight: 1 }),
          makeChannel(instEnd("grapple", "windup"), instEnd("catapult", "in"), {
            exit: "rest",
            weight: 1,
          }),
        ],
        "noita:god-tether-launch-catapult",
        "Genuine tether + levitate grapple trap followed by high-impulse kinetic catapult launch.",
      );
    },
  },

  /* 16. Prismatic Scatter Barrage */
  {
    id: "noita:god-prismatic-scatter-barrage",
    kind: "noita:god-wand",
    title: "Prismatic Scatter Barrage",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Formation - Hexagon", "Firebolt", "Iceball", "Chain Bolt"],
    technique: "LIF pulse -> scatter(6) -> shared prismatic tri-element bolt instance converging onto a LIF prism nova",
    what: "Fans six prismatic bolts packing fire, frost, and chaining lightning whose impacts converge to detonate a LIF nova.",
    graph: () => {
      const [wBurn, wChill, wArc, wNova] = dyadicWeights([0.2, 0.2, 0.25, 0.35], 1);
      const prismBoltSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("bolt", "projectile", { speed: 36, gravity: 1, homing: 5, radius: 0.14 }, "mana"),
          makeConceptNode("burn", "manifest", { rate: 0 }, "heat"),
          makeConceptNode("chill", "manifest", { rate: 0 }, "frost"),
          makeConceptNode("arc", "chain", { maxHops: 2, jumpRange: 5 }, "electric"),
          makeConceptNode("zap", "manifest", { rate: 0 }, "electric"),
        ],
        [
          makeChannel("in", "bolt", { weight: 1 }),
          makeChannel("bolt", "burn", { exit: "match", weight: wBurn! }),
          makeChannel("bolt", "chill", { exit: "match", weight: wChill! }),
          makeChannel("bolt", "arc", { exit: "match", weight: wArc! }),
          makeChannel("arc", "zap", { exit: "match", weight: 1 }),
        ],
        { id: "prism_bolt" },
      );

      const novaSub = makeSubgraph(
        [
          makeLifNode("prism_lif", "mana", 10, 6.0),
          makeConceptNode("flare", "wave", { expandSpeed: 18, maxRadius: 9 }, "radiance"),
          makeConceptNode("pop", "manifest", { rate: 0 }, "damage"),
        ],
        [
          makeChannel("prism_lif", "flare", { weight: 1 }),
          makeChannel("flare", "pop", { exit: "match", weight: 1 }),
        ],
        { id: "prism_nova" },
      );

      return composedGraph(
        ALCHEMY_LEXICON_ID,
        {
          prism_bolt: prismBoltSub,
          prism_nova: novaSub,
        },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("fan", "scatter", { count: 6, spreadAngle: 1.15 }, "mana"),
        ],
        [
          { graph: "prism_bolt", name: "bolt" },
          { graph: "prism_nova", name: "nova" },
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "fan", { exit: "rest", weight: 1 }),
          makeChannel("fan", instEnd("bolt", "in"), { exit: "match", weight: 1 }),
          makeChannel(instEnd("bolt", "bolt"), instEnd("nova", "prism_lif"), {
            exit: "match",
            weight: wNova!,
          }),
        ],
        "noita:god-prismatic-scatter-barrage",
        "Six-bolt tri-element prismatic scatter volley converging onto a fast-draining LIF coincidence nova.",
      );
    },
  },

  /* 17. Dispel-Weaken Executioner */
  {
    id: "noita:god-dispel-weaken-executioner",
    kind: "noita:god-wand",
    title: "Dispel-Weaken Executioner",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["All-Seeing Eye", "Weakening Curse", "Pinpoint Of Light", "Acid Ball"],
    technique: "strip_wave (dispel + weaken) -> sense_vitality(0.45) --MATCH--> execution raycast / REST acid pulses",
    what: "Strips enemy shields with a radiant dispel wave, applies a weakening hex, and executes wounded foes on sight.",
    graph: () => {
      const [wDisp, wWeak, wPass] = dyadicWeights([0.35, 0.35, 0.3], 1);
      const stripSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
          makeConceptNode("sweep", "wave", { expandSpeed: 22, maxRadius: 5.5 }, "mana"),
          makeConceptNode("strip", "dispel", { strength: 70 }, "radiance"),
          makeConceptNode("hex", "weaken", { factor: 2.7, upkeep: 18 }, "mana"),
          makeConceptNode("pause", "hold", { duration: 0.12 }, "mana"),
        ],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", "sweep", { exit: "match", weight: 1 }),
          makeChannel("aim", "sweep", { exit: "rest", weight: 1 }),
          makeChannel("sweep", "strip", { exit: "match", weight: wDisp! }),
          makeChannel("sweep", "hex", { exit: "match", weight: wWeak! }),
          makeChannel("sweep", "pause", { exit: "match", weight: wPass! }),
        ],
        { id: "dispel_stripper" },
      );

      const [wExecDmg, wExecBlood] = dyadicBudgetPair(0.75, 1);
      const executeSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("vital", "sense_vitality", { hpRatio: 0.45, timeout: 0 }, "mana"),
          makeConceptNode("beam", "raycast", { maxRange: 28 }, "mana"),
          makeConceptNode("cull", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("splatter", "imbue", { duration: 6 }, "blood"),
          makeConceptNode("whittle", "pulse_repeat", { count: 3, interval: 0.2 }, "acid"),
          makeConceptNode("corrode", "manifest", { rate: 0 }, "acid"),
        ],
        [
          makeChannel("in", "vital", { weight: 1 }),
          makeChannel("vital", "beam", { exit: "match", weight: 1 }),
          makeChannel("beam", "cull", { exit: "match", weight: wExecDmg }),
          makeChannel("beam", "splatter", { exit: "match", weight: wExecBlood }),
          makeChannel("vital", "whittle", { exit: "rest", weight: 1 }),
          makeChannel("whittle", "corrode", { exit: "match", weight: 1 }),
        ],
        { id: "vital_executioner" },
      );

      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { dispel_stripper: stripSub, vital_executioner: executeSub },
        [makeEntryNode("in", "mana")],
        [
          { graph: "dispel_stripper", name: "stripper" },
          { graph: "vital_executioner", name: "exec" },
        ],
        [
          makeChannel("in", instEnd("stripper", "in"), { weight: 1 }),
          makeChannel(instEnd("stripper", "pause"), instEnd("exec", "in"), {
            exit: "rest",
            weight: 1,
          }),
        ],
        "noita:god-dispel-weaken-executioner",
        "Ward-stripping Dispel-Weaken Executioner branching on live target vitality.",
      );
    },
  },

  /* 18. Three-Layer Alchemy Grand Opus */
  {
    id: "noita:god-three-layer-alchemy-grand-opus",
    kind: "noita:god-wand",
    title: "Three-Layer Alchemy Grand Opus",
    domain: "spatial",
    group: "god-wand",
    lexicon: ALCHEMY_LEXICON_ID,
    noitaType: "God-Wand",
    featured: true,
    noita: ["Touch of Gold", "Touch of Oil", "Sea of Lava", "Omega"],
    technique: "raycast(12m) -> 3-level nested subgraphs: distill+transmute -> catalyze+alloy -> echoed wave + caster bastion",
    what: "A true three-level recursive alchemical opus distilling reagents and detonating waves downrange while raising a caster bastion.",
    graph: () => {
      // Level 3 (innermost): reagent distillation & gunpowder transmutation (runs first before ignition)
      const [wDist, wTrans] = dyadicBudgetPair(0.55, 1);
      const reagentCore = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("basin", "area_polygon", { sides: 6, radius: 3.8 }, "mana"),
          makeConceptNode("refine", "distill", { purity: 4.0 }, "oil"),
          makeConceptNode("seed", "transmute", { rate: 0 }, "gunpowder"),
        ],
        [
          makeChannel("in", "basin", { weight: 1 }),
          makeChannel("basin", "refine", { exit: "flow", weight: wDist }),
          makeChannel("basin", "seed", { exit: "flow", weight: wTrans }),
        ],
        { id: "opus_reagent_core" },
      );

      // Level 2: crucible sequencing reagentCore + wide-hex metal alloying before delayed catalysis
      const [wCore, wAlloy, wSteep, wDone] = dyadicWeights([0.28, 0.24, 0.26, 0.22], 1);
      const crucible = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("anvil", "area_polygon", { sides: 6, radius: 5.8 }, "mana"),
          makeConceptNode("forge", "alloy", { temper: 9 }, "metal"),
          makeConceptNode("steep", "hold", { duration: 0.12 }, "mana"),
          makeConceptNode("hearth", "area_polygon", { sides: 6, radius: 4.2 }, "mana"),
          makeConceptNode("furnace", "catalyze", { boost: 8 }, "heat"),
          makeConceptNode("cure", "hold", { duration: 0.3 }, "mana"),
        ],
        [
          makeChannel("in", instEnd("core", "in"), { weight: wCore! }),
          makeChannel("in", "anvil", { weight: wAlloy! }),
          makeChannel("anvil", "forge", { exit: "flow", weight: 1 }),
          makeChannel("in", "steep", { weight: wSteep! }),
          makeChannel("steep", "hearth", { exit: "rest", weight: 1 }),
          makeChannel("hearth", "furnace", { exit: "flow", weight: 1 }),
          makeChannel("in", "cure", { weight: wDone! }),
        ],
        {
          id: "opus_crucible",
          subgraphs: { opus_reagent_core: reagentCore },
          instances: [{ graph: "opus_reagent_core", name: "core" }],
        },
      );

      // Level 1 (root): downrange crucible -> split_echo -> thermal shockwave + caster metal fortress
      const [wWave, wFort] = dyadicBudgetPair(0.55, 1);
      return composedGraph(
        ALCHEMY_LEXICON_ID,
        { opus_crucible: crucible },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("aim", "raycast", { maxRange: 12 }, "mana"),
          makeConceptNode("echo", "split_echo", { count: 3, decay: 0.78 }, "mana"),
          makeConceptNode("nova", "wave", { expandSpeed: 18, maxRadius: 5.5 }, "heat"),
          makeConceptNode("sear", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("self", "bind_caster", undefined, "mana"),
          makeConceptNode("hex_fort", "area_polygon", { sides: 6, radius: 4.4 }, "mana"),
          makeConceptNode("bastion", "barrier", { strength: 220, upkeep: 16 }, "metal"),
        ],
        [{ graph: "opus_crucible", name: "crucible" }],
        [
          makeChannel("in", "aim", { weight: 1 }),
          makeChannel("aim", instEnd("crucible", "in"), { exit: "match", weight: 1 }),
          makeChannel("aim", instEnd("crucible", "in"), { exit: "rest", weight: 1 }),
          makeChannel(instEnd("crucible", "cure"), "echo", { exit: "rest", weight: 1 }),
          makeChannel("echo", "nova", { exit: "match", weight: wWave }),
          makeChannel("nova", "sear", { exit: "match", weight: 1 }),
          makeChannel("echo", "self", { exit: "match", weight: wFort }),
          makeChannel("self", "hex_fort", { exit: "flow", weight: 1 }),
          makeChannel("hex_fort", "bastion", { exit: "flow", weight: 1 }),
        ],
        "noita:god-three-layer-alchemy-grand-opus",
        "Three-level recursive nested alchemical Grand Opus chaining downrange distillation, transmutation, catalysis, alloying, echoed waves, and a caster bastion.",
      );
    },
  },
];

/* ========================================================================= */
/* 3. Unified Flagship + God-Wand Export                                     */
/* ========================================================================= */

export const NOITA_PRESETS: readonly PresetEntry[] = [
  ...FLAGSHIP_NOITA_PRESETS,
  ...GOD_WAND_PRESETS,
];
