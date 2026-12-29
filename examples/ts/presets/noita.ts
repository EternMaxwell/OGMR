/**
 * Complete OGMR v1.0.0 Noita Showcase & Full Arsenal (`examples/ts/presets/noita.ts`).
 *
 * Combines:
 * - 35 handcrafted flagship Noita spells (20 projectiles, 8 static/material/utility,
 *   7 modifiers/larpa);
 * - 16 iconic Multi-Spell Noita God-Wands showcasing modular subgraph sharing,
 *   mixed glue nodes + child instances, multi-instance `MATCH`/`REST`/`FLOW`
 *   relays, `compileWand`, and leaky LIF convergence;
 * - All 338 catalog spells from `examples/ts/presets/noita-catalog.ts`;
 * Total: 389 executable `ogmr-graph/1.0.0` Noita presets over `ogmr.sandbox.v1`.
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
  makeBoltGraph,
  makeBoltSubgraph,
  makeCircleGraph,
  makeCloudGraph,
  makeCoincidenceGraph,
  makeConceptNode,
  makeDelayGraph,
  makeEntryNode,
  makeExplosionGraph,
  makeModulateGraph,
  makeOrbitGraph,
  makeSeaGraph,
  makeSubgraph,
  makeTargetSenseGraph,
  makeThrowerGraph,
  multiInstanceGraph,
  singleSubgraphToGraph,
  type EmitEffect,
} from "./builders.ts";
import {
  CONTACT_MODE,
  DIR_MODE,
  MOD_KIND,
  PATH_MODE,
  SENSOR_KIND,
  SHAPE,
  contactParams,
  delayParams,
  emitParams,
  modulateParams,
  periodicParams,
  projectileParams,
  sensorParams,
  type EmitParamInput,
} from "./lexicon.ts";
import { EXTRA_NOITA_PRESETS } from "./noita-catalog.ts";
import type {
  NoitaGroup,
  NoitaType,
  PresetEntry,
  V1ChannelDoc,
  V1InstanceDoc,
  V1NodeDoc,
  V1SubgraphDoc,
} from "./types.ts";
import { compileWand } from "./wand/compiler.ts";

export type { NoitaGroup, NoitaType };

const kin = (w = 1, opts?: EmitParamInput): EmitEffect => eff("kinetic", w, opts);
const heat = (w = 1, opts?: EmitParamInput): EmitEffect => eff("heat", w, opts);
const harm = (w = 1, opts?: EmitParamInput): EmitEffect => harmEff(w, opts);
const rad = (w = 1, opts?: EmitParamInput): EmitEffect => eff("radiance", w, opts);
const elec = (w = 1, opts?: EmitParamInput): EmitEffect => eff("electricity", w, opts);
const freeze = (w = 1, opts?: EmitParamInput): EmitEffect => eff("frost", w, opts);

/* ========================================================================= */
/* Reusable Flagship & God-Wand Subgraphs                                    */
/* ========================================================================= */

function makePlasmaCrossSubgraph(id = "plasma_cross", threshold?: number, leak?: number): V1SubgraphDoc {
  const [wArm1, wArm2] = dyadicBudgetPair(0.5, 1);
  const [a1h, a1c, a1r] = dyadicWeights([0.45, 0.4, 0.15], wArm1);
  const [a2h, a2c, a2r] = dyadicWeights([0.45, 0.4, 0.15], wArm2);

  const nodes: V1NodeDoc[] = [
    makeEntryNode("mana", { name: "in", threshold, leak }),
    makeConceptNode(
      "sweep",
      "mana",
      "periodic",
      periodicParams({ rate: 32, cooldown: 0.12, radius: 1.0, sweepRate: 2.4 }),
    ),
    makeConceptNode("a1_h_m", "heat", "emit", emitParams({ radius: 0.24, shape: SHAPE.LINE, length: 7.5, falloff: 0.4 })),
    makeConceptNode("a1_c_m", "cohesion", "emit", emitParams({ radius: 0.24, shape: SHAPE.LINE, length: 7.5, falloff: 0.4, sign: -1 })),
    makeConceptNode("a1_r_m", "radiance", "emit", emitParams({ radius: 0.24, shape: SHAPE.LINE, length: 7.5, falloff: 0.4 })),
    makeConceptNode("a2_h_m", "heat", "emit", emitParams({ radius: 0.24, shape: SHAPE.WALL, length: 7.5, falloff: 0.4 })),
    makeConceptNode("a2_c_m", "cohesion", "emit", emitParams({ radius: 0.24, shape: SHAPE.WALL, length: 7.5, falloff: 0.4, sign: -1 })),
    makeConceptNode("a2_r_m", "radiance", "emit", emitParams({ radius: 0.24, shape: SHAPE.WALL, length: 7.5, falloff: 0.4 })),
    makeConceptNode("a1_h_r", "heat", "emit", emitParams({ radius: 0.24, shape: SHAPE.LINE, length: 7.5, falloff: 0.4 })),
    makeConceptNode("a1_c_r", "cohesion", "emit", emitParams({ radius: 0.24, shape: SHAPE.LINE, length: 7.5, falloff: 0.4, sign: -1 })),
    makeConceptNode("a1_r_r", "radiance", "emit", emitParams({ radius: 0.24, shape: SHAPE.LINE, length: 7.5, falloff: 0.4 })),
    makeConceptNode("a2_h_r", "heat", "emit", emitParams({ radius: 0.24, shape: SHAPE.WALL, length: 7.5, falloff: 0.4 })),
    makeConceptNode("a2_c_r", "cohesion", "emit", emitParams({ radius: 0.24, shape: SHAPE.WALL, length: 7.5, falloff: 0.4, sign: -1 })),
    makeConceptNode("a2_r_r", "radiance", "emit", emitParams({ radius: 0.24, shape: SHAPE.WALL, length: 7.5, falloff: 0.4 })),
  ];

  const channels: V1ChannelDoc[] = [
    { from: "in", to: "sweep", weight: 1 },
    { from: "sweep", to: "a1_h_m", exit: "match", weight: a1h! },
    { from: "sweep", to: "a1_c_m", exit: "match", weight: a1c! },
    { from: "sweep", to: "a1_r_m", exit: "match", weight: a1r! },
    { from: "sweep", to: "a2_h_m", exit: "match", weight: a2h! },
    { from: "sweep", to: "a2_c_m", exit: "match", weight: a2c! },
    { from: "sweep", to: "a2_r_m", exit: "match", weight: a2r! },
    { from: "sweep", to: "a1_h_r", exit: "rest", weight: a1h! },
    { from: "sweep", to: "a1_c_r", exit: "rest", weight: a1c! },
    { from: "sweep", to: "a1_r_r", exit: "rest", weight: a1r! },
    { from: "sweep", to: "a2_h_r", exit: "rest", weight: a2h! },
    { from: "sweep", to: "a2_c_r", exit: "rest", weight: a2c! },
    { from: "sweep", to: "a2_r_r", exit: "rest", weight: a2r! },
  ];

  return makeSubgraph(nodes, channels, { id });
}

function makeDeathCrossSubgraph(id = "giga_death_cross", threshold?: number, leak?: number): V1SubgraphDoc {
  const [wWarn, wDelay] = dyadicBudgetPair(0.08, 1);
  const [wLine, wWall, wCore] = dyadicWeights([0.37, 0.37, 0.26], 1);
  const [lh, lk, lq] = dyadicWeights([0.55, 0.3, 0.15], wLine!);
  const [wh, wk, wq] = dyadicWeights([0.55, 0.3, 0.15], wWall!);
  const [ch, ck] = dyadicWeights([0.5, 0.5], wCore!);

  const nodes: V1NodeDoc[] = [
    makeEntryNode("mana", { name: "in", threshold, leak }),
    makeConceptNode("warn", "radiance", "emit", emitParams({ radius: 1.0, upkeepRate: 14 })),
    makeConceptNode("delay", "mana", "delay", delayParams({ duration: 0.75, radius: 1.0 })),
    makeConceptNode("l_harm", "cohesion", "emit", emitParams({ radius: 0.45, shape: SHAPE.LINE, length: 7.5, falloff: 0.4, sign: -1 })),
    makeConceptNode("l_kin", "kinetic", "emit", emitParams({ radius: 0.45, shape: SHAPE.LINE, length: 7.5, falloff: 0.4 })),
    makeConceptNode("l_heat", "heat", "emit", emitParams({ radius: 0.45, shape: SHAPE.LINE, length: 7.5, falloff: 0.4 })),
    makeConceptNode("w_harm", "cohesion", "emit", emitParams({ radius: 0.5, shape: SHAPE.WALL, length: 7.5, falloff: 0.4, sign: -1 })),
    makeConceptNode("w_kin", "kinetic", "emit", emitParams({ radius: 0.5, shape: SHAPE.WALL, length: 7.5, falloff: 0.4 })),
    makeConceptNode("w_heat", "heat", "emit", emitParams({ radius: 0.5, shape: SHAPE.WALL, length: 7.5, falloff: 0.4 })),
    makeConceptNode("c_harm", "cohesion", "emit", emitParams({ radius: 3.2, falloff: 1.4, sign: -1 })),
    makeConceptNode("c_kin", "kinetic", "emit", emitParams({ radius: 3.2, falloff: 1.4 })),
  ];
  const channels: V1ChannelDoc[] = [
    { from: "in", to: "warn", weight: wWarn },
    { from: "in", to: "delay", weight: wDelay },
    { from: "delay", to: "l_harm", exit: "rest", weight: lh! },
    { from: "delay", to: "l_kin", exit: "rest", weight: lk! },
    { from: "delay", to: "l_heat", exit: "rest", weight: lq! },
    { from: "delay", to: "w_harm", exit: "rest", weight: wh! },
    { from: "delay", to: "w_kin", exit: "rest", weight: wk! },
    { from: "delay", to: "w_heat", exit: "rest", weight: wq! },
    { from: "delay", to: "c_harm", exit: "rest", weight: ch! },
    { from: "delay", to: "c_kin", exit: "rest", weight: ck! },
  ];
  return makeSubgraph(nodes, channels, { id });
}

function makeCrystalLobSubgraph(id: string, yaw = 0): V1SubgraphDoc {
  return makeBoltSubgraph({
    subgraphName: id,
    speed: 11,
    duration: 0.55,
    gravity: 0.7,
    radius: 0.15,
    yaw,
    suppressDefaultBurst: true,
  });
}

function makeCrystalMineSubgraph(id = "crystal_mine"): V1SubgraphDoc {
  const [wH, wK] = dyadicWeights([0.55, 0.45], 1);
  return makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "sensor",
        "kinetic",
        "sensor",
        sensorParams({ kind: SENSOR_KIND.PROXIMITY, radius: 3.4, threshold: 8, holdMode: 1, gain: 1 }),
      ),
      makeConceptNode("bm_h", "cohesion", "emit", emitParams({ radius: 3.8, falloff: 1.3, sign: -1 })),
      makeConceptNode("bm_k", "kinetic", "emit", emitParams({ radius: 3.8, falloff: 1.3 })),
      makeConceptNode("br_h", "cohesion", "emit", emitParams({ radius: 3.8, falloff: 1.3, sign: -1 })),
      makeConceptNode("br_k", "kinetic", "emit", emitParams({ radius: 3.8, falloff: 1.3 })),
    ],
    [
      { from: "in", to: "sensor", weight: 1 },
      { from: "sensor", to: "bm_h", exit: "match", weight: wH! },
      { from: "sensor", to: "bm_k", exit: "match", weight: wK! },
      { from: "sensor", to: "br_h", exit: "rest", weight: wH! },
      { from: "sensor", to: "br_k", exit: "rest", weight: wK! },
    ],
    { id },
  );
}

function makeThundercloudSubgraph(id = "thundercloud"): V1SubgraphDoc {
  const [wRain, wBolt] = dyadicBudgetPair(0.35, 1);
  const [wElec, wKin] = dyadicWeights([0.75, 0.25], wBolt);
  return makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode("cloud", "mana", "periodic", periodicParams({ rate: 28, cooldown: 0.7, radius: 3.8 })),
      makeConceptNode("rain_m", "liquid", "emit", emitParams({ radius: 3.8, falloff: 0.5 })),
      makeConceptNode("bolt_e_m", "electricity", "emit", emitParams({ radius: 0.35, shape: SHAPE.LINE, length: 6.5, falloff: 0.4 })),
      makeConceptNode("bolt_k_m", "kinetic", "emit", emitParams({ radius: 0.35, shape: SHAPE.LINE, length: 6.5, falloff: 0.4 })),
      makeConceptNode("rain_r", "liquid", "emit", emitParams({ radius: 3.8, falloff: 0.5 })),
      makeConceptNode("bolt_e_r", "electricity", "emit", emitParams({ radius: 0.35, shape: SHAPE.LINE, length: 6.5, falloff: 0.4 })),
      makeConceptNode("bolt_k_r", "kinetic", "emit", emitParams({ radius: 0.35, shape: SHAPE.LINE, length: 6.5, falloff: 0.4 })),
    ],
    [
      { from: "in", to: "cloud", weight: 1 },
      { from: "cloud", to: "rain_m", exit: "match", weight: wRain },
      { from: "cloud", to: "bolt_e_m", exit: "match", weight: wElec! },
      { from: "cloud", to: "bolt_k_m", exit: "match", weight: wKin! },
      { from: "cloud", to: "rain_r", exit: "rest", weight: wRain },
      { from: "cloud", to: "bolt_e_r", exit: "rest", weight: wElec! },
      { from: "cloud", to: "bolt_k_r", exit: "rest", weight: wKin! },
    ],
    { id },
  );
}

/* ========================================================================= */
/* A, B, C. 35 Handcrafted Flagship Noita Presets                            */
/* ========================================================================= */

export const FLAGSHIP_NOITA_PRESETS: readonly PresetEntry[] = [
  // ---- A. 20 Flagship Projectiles ----
  {
    id: "noita:spark-bolt",
    kind: "noita:projectile",
    title: "Spark Bolt",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Spark Bolt"],
    technique: "ballistic + instant REST emit",
    what: "Noita's signature starter bolt: fast, crisp kinetic/cohesion impact with subtle drop.",
    graph: () =>
      makeBoltGraph({
        id: "noita:spark-bolt",
        speed: 40,
        duration: 1.2,
        gravity: 0.05,
        radius: 0.05,
        effects: [kin(0.7), harm(0.3)],
        burstRadius: 0.65,
      }),
  },
  {
    id: "noita:triplicate-bolt",
    kind: "noita:projectile",
    title: "Triplicate Bolt",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Triplicate Bolt"],
    technique: "projectile count=3 tight fan",
    what: "Three tight-spread high-velocity pellets firing together in a crisp fan.",
    graph: () =>
      makeBoltGraph({
        id: "noita:triplicate-bolt",
        speed: 36,
        duration: 1.1,
        count: 3,
        spread: 0.15,
        gravity: 0.1,
        radius: 0.06,
        effects: [kin(0.6), harm(0.4)],
        burstRadius: 0.55,
      }),
  },
  {
    id: "noita:spitter-bolt",
    kind: "noita:projectile",
    title: "Spitter Bolt",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Spitter Bolt"],
    technique: "short-lifetime burst carrier",
    what: "Short-lived punchy bolt that pops quickly into a tight kinetic/cohesion burst.",
    graph: () =>
      makeBoltGraph({
        id: "noita:spitter-bolt",
        speed: 34,
        duration: 0.38,
        gravity: 0.15,
        radius: 0.06,
        effects: [kin(0.55), harm(0.45)],
        burstRadius: 0.9,
      }),
  },
  {
    id: "noita:bouncing-burst",
    kind: "noita:projectile",
    title: "Bouncing Burst",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    preset: "floor",
    featured: true,
    noita: ["Bouncing Burst"],
    technique: "bounce(8) + MATCH contact hits + REST finisher",
    what: "Ricochets rapidly across floors and walls, striking on every bounce.",
    graph: () =>
      makeBoltGraph({
        id: "noita:bouncing-burst",
        speed: 24,
        duration: 3.2,
        gravity: 0.2,
        radius: 0.08,
        bounce: 8,
        contactHit: { effects: [kin(0.65), harm(0.35)], radius: 0.7 },
        endBurst: { effects: [kin(0.65), harm(0.35)], radius: 0.7 },
      }),
  },
  {
    id: "noita:luminous-drill",
    kind: "noita:projectile",
    title: "Luminous Drill",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Luminous Drill"],
    technique: "SHAPE.LINE (3.8m x 0.22m)",
    what: "Pinpoint concentrated laser beam that carves straight through rock and enemies.",
    graph: () =>
      makeCircleGraph({
        id: "noita:luminous-drill",
        effects: [harm(0.65), rad(0.2), kin(0.15)],
        radius: 0.22,
        length: 3.8,
        shape: SHAPE.LINE,
        upkeepRate: 0,
        falloff: 0.3,
        dirMode: DIR_MODE.FORWARD,
      }),
  },
  {
    id: "noita:plasma-beam",
    kind: "noita:projectile",
    title: "Plasma Beam",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Plasma Beam"],
    technique: "telegraph + delay(0.25) -> sustained 11m LINE emitter",
    what: "Brief telegraph glow followed by a searing 11m sustained plasma beam.",
    graph: () =>
      makeDelayGraph({
        id: "noita:plasma-beam",
        duration: 0.25,
        warningEffects: [rad(1, { shape: SHAPE.LINE, length: 11 })],
        warningWeight: 0.06,
        warningRadius: 0.14,
        effects: [heat(0.5, { length: 11 }), harm(0.35, { length: 11 }), rad(0.15, { length: 11 })],
        burstRadius: 0.3,
        burstShape: SHAPE.LINE,
        burstDirMode: DIR_MODE.FORWARD,
        burstUpkeepRate: 42,
      }),
  },
  {
    id: "noita:plasma-beam-cross",
    kind: "noita:projectile",
    title: "Plasma Beam Cross",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Plasma Beam Cross"],
    technique: "periodic sweepRate=2.4 + orthogonal LINE/WALL beams",
    what: "Rotating cross of searing plasma beams sweeping continuously around the cast point.",
    graph: () => singleSubgraphToGraph(makePlasmaCrossSubgraph("plasma_cross"), { id: "noita:plasma-beam-cross" }),
  },
  {
    id: "noita:giga-death-cross",
    kind: "noita:projectile",
    title: "Giga Death Cross",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Giga Death Cross"],
    technique: "delay(0.75) telegraph + orthogonal LINE/WALL/SPHERE cross blast",
    what: "Hovers with a quiet warning pulse, then detonates in a huge cross-shaped laser explosion.",
    graph: () => singleSubgraphToGraph(makeDeathCrossSubgraph("giga_death_cross"), { id: "noita:giga-death-cross" }),
  },
  {
    id: "noita:chainsaw",
    kind: "noita:projectile",
    title: "Chainsaw",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Chainsaw"],
    technique: "fast short-range forward cutting slash (projectile speed=24, dur=0.35)",
    what: "Brutal close-quarters forward cutting slash -- iconic Noita rapid-fire finisher.",
    graph: () =>
      makeBoltGraph({
        id: "noita:chainsaw",
        speed: 24,
        duration: 0.35,
        gravity: 0,
        radius: 0.22,
        upkeepRate: 6,
        effects: [harm(0.72), kin(0.28)],
        burstRadius: 2.2,
        burstFalloff: 0.4,
        burstDirMode: DIR_MODE.FORWARD,
      }),
  },
  {
    id: "noita:lightning-bolt",
    kind: "noita:projectile",
    title: "Lightning Bolt",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Lightning Bolt"],
    technique: "high-speed piercing carrier + FLOW arc + electricity shockwave",
    what: "Blinding high-speed electrical arc that explodes on impact with thunderous force.",
    graph: () =>
      makeBoltGraph({
        id: "noita:lightning-bolt",
        carrierMeasure: "electricity",
        speed: 55,
        duration: 0.45,
        gravity: 0,
        radius: 0.12,
        pierce: 2,
        upkeepRate: 14,
        trail: { effects: [elec(0.8, { shape: SHAPE.LINE, length: 4.5 }), rad(0.2, { shape: SHAPE.LINE, length: 4.5 })], weight: 0.25, radius: 0.25 },
        contactHit: { effects: [elec(0.65), kin(0.35)], radius: 2.8, falloff: 1.2 },
        pierceSelfLoop: { weight: 0.6 },
        endBurst: { effects: [elec(0.65), kin(0.35)], radius: 2.8, falloff: 1.2 },
      }),
  },
  {
    id: "noita:glowing-lance",
    kind: "noita:projectile",
    title: "Glowing Lance",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Glowing Lance"],
    technique: "pierce(5) REST self-loop + zero-gravity lance",
    what: "High-velocity piercing energy spear punching cleanly through a whole row of enemies.",
    graph: () =>
      makeBoltGraph({
        id: "noita:glowing-lance",
        carrierMeasure: "radiance",
        speed: 58,
        duration: 1.0,
        gravity: 0,
        radius: 0.06,
        pierce: 5,
        contactHit: { effects: [harm(0.65), kin(0.25), rad(0.1)], radius: 0.65 },
        pierceSelfLoop: { weight: 0.85 },
        endBurst: { effects: [harm(0.65), kin(0.25), rad(0.1)], radius: 0.65 },
      }),
  },
  {
    id: "noita:giga-disc",
    kind: "noita:projectile",
    title: "Giga Disc Projectile",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Giga Disc Projectile"],
    technique: "PATH_MODE.BOOMERANG + bounce(4) + pierce(2)",
    what: "Notoriously lethal sawblade that slices forward, bounces, then boomerangs back toward its caster.",
    graph: () =>
      makeBoltGraph({
        id: "noita:giga-disc",
        speed: 22,
        duration: 3.2,
        gravity: 0,
        radius: 0.24,
        bounce: 4,
        pierce: 2,
        pathMode: PATH_MODE.BOOMERANG,
        contactHit: { effects: [harm(0.82), kin(0.18)], radius: 0.95 },
        pierceSelfLoop: { weight: 0.8 },
        endBurst: { effects: [harm(0.82), kin(0.18)], radius: 0.95 },
      }),
  },
  {
    id: "noita:unstable-crystal",
    kind: "noita:projectile",
    title: "Unstable Crystal",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Unstable Crystal"],
    technique: "2-stage Graph: lobbed crystal -> sealed proximity sensor mine",
    what: "Lobbed crystal that rests silently and detonates when any moving creature passes nearby.",
    graph: () =>
      chainSubgraphs(
        [
          { subgraphName: "lob", subgraph: makeCrystalLobSubgraph("lob", 0), instanceName: "lob", exit: "rest", weight: 1 },
          { subgraphName: "mine", subgraph: makeCrystalMineSubgraph("mine"), instanceName: "mine" },
        ],
        { id: "noita:unstable-crystal" },
      ),
  },
  {
    id: "noita:freezing-gaze",
    kind: "noita:projectile",
    title: "Freezing Gaze",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Freezing Gaze"],
    technique: "12-pellet cryogenic fan volley",
    what: "Shattering 12-shard fan of cryogenic projectiles that flash-freeze targets in place.",
    graph: () =>
      makeBoltGraph({
        id: "noita:freezing-gaze",
        carrierMeasure: "frost",
        speed: 28,
        duration: 0.9,
        count: 12,
        spread: 0.45,
        gravity: 0.05,
        radius: 0.06,
        effects: [freeze(0.75), kin(0.25)],
        burstRadius: 0.65,
      }),
  },
  {
    id: "noita:propane-tank",
    kind: "noita:projectile",
    title: "Propane Tank",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Propane Tank"],
    technique: "PATH_MODE.CHAOTIC + FLOW frost leak + violent 4.6m freezing blast",
    what: "Wildly fishtailing pressurized canister that careens erratically and erupts in freezing shrapnel.",
    graph: () =>
      makeBoltGraph({
        id: "noita:propane-tank",
        carrierMeasure: "frost",
        speed: 14,
        duration: 2.2,
        gravity: 0.5,
        radius: 0.25,
        pathMode: PATH_MODE.CHAOTIC,
        upkeepRate: 12,
        trail: { effects: [freeze(1)], weight: 0.2, radius: 0.8 },
        endBurst: { effects: [freeze(0.45), harm(0.35), kin(0.2)], radius: 4.6, falloff: 1.4 },
      }),
  },
  {
    id: "noita:black-hole",
    kind: "noita:projectile",
    title: "Black Hole",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Black Hole"],
    technique: "slow piercing singularity + FLOW terrain eater + anti-gravity field",
    what: "Slow, unstoppable void orb that pulls debris inward and carves a clean tunnel through rock.",
    graph: () => {
      const [wEat, wGrav] = dyadicBudgetPair(0.75, 0.9);
      const [wH, wK] = dyadicWeights([0.65, 0.35], wEat);
      return directGraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode(
            "proj",
            "mana",
            "projectile",
            projectileParams({ speed: 3.4, duration: 4.5, gravity: 0, radius: 0.48, pierce: 12, upkeepRate: 24 }),
          ),
          makeConceptNode("eat_h", "cohesion", "emit", emitParams({ radius: 2.4, falloff: 0.4, sign: -1 })),
          makeConceptNode("eat_k", "kinetic", "emit", emitParams({ radius: 2.4, falloff: 0.4, sign: -1 })),
          makeConceptNode(
            "grav",
            "mana",
            "modulate",
            modulateParams({ kind: MOD_KIND.GRAVITY, radius: 3.5, strength: -0.7, upkeepRate: 18 }),
          ),
        ],
        [
          { from: "in", to: "proj", weight: 1 },
          { from: "proj", to: "eat_h", exit: "flow", weight: wH! },
          { from: "proj", to: "eat_k", exit: "flow", weight: wK! },
          { from: "proj", to: "grav", exit: "flow", weight: wGrav },
        ],
        { id: "noita:black-hole" },
      );
    },
  },
  {
    id: "noita:pollen",
    kind: "noita:projectile",
    title: "Pollen",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    preset: "off-target",
    featured: true,
    noita: ["Pollen"],
    technique: "count=4 homing toxin spores",
    what: "Four drifting homing spores that seek nearby enemies and burst with poison.",
    graph: () =>
      makeBoltGraph({
        id: "noita:pollen",
        carrierMeasure: "poison",
        speed: 6,
        duration: 5.0,
        count: 4,
        spread: 0.4,
        gravity: 0,
        homing: 3.2,
        radius: 0.06,
        effects: [eff("poison", 0.75), kin(0.25)],
        burstRadius: 0.8,
      }),
  },
  {
    id: "noita:meteor",
    kind: "noita:projectile",
    title: "Meteor",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Meteor"],
    technique: "2-stage Graph: flaming meteor + blast -> 8 molten shrapnel",
    what: "Blazing celestial rock that leaves a scorching trail and shatters into 8 molten fragments.",
    graph: () => {
      const [wBlast, wShrap] = dyadicBudgetPair(0.65, 1);
      const meteorSub = makeBoltSubgraph({
        subgraphName: "meteor_main",
        carrierMeasure: "heat",
        speed: 20,
        duration: 2.2,
        gravity: 0.8,
        radius: 0.3,
        upkeepRate: 14,
        trail: { effects: [heat(0.7), eff("lava", 0.3)], weight: 0.25, radius: 1.0 },
        endBurst: { effects: [heat(0.45), harm(0.35), kin(0.2)], weight: wBlast, radius: 5.2, falloff: 1.4 },
      });
      const shrapSub = makeBoltSubgraph({
        subgraphName: "meteor_shrapnel",
        carrierMeasure: "lava",
        speed: 12,
        duration: 0.65,
        count: 8,
        spread: Math.PI,
        gravity: 0.7,
        radius: 0.1,
        endBurst: { effects: [heat(0.6), eff("lava", 0.4)], radius: 1.4 },
      });
      return chainSubgraphs(
        [
          { subgraphName: "meteor_main", subgraph: meteorSub, instanceName: "meteor", exit: "rest", weight: wShrap },
          { subgraphName: "meteor_shrapnel", subgraph: shrapSub, instanceName: "shrapnel" },
        ],
        { id: "noita:meteor" },
      );
    },
  },
  {
    id: "noita:nuke",
    kind: "noita:projectile",
    title: "Nuke",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Nuke"],
    technique: "lob -> growing fireball + 9.5m shockwave + delayed rubble fallout",
    what: "Cataclysmic warhead: expanding plasma sphere, 9.5m blast wave, and delayed falling rubble.",
    graph: () =>
      makeExplosionGraph({
        id: "noita:nuke",
        carrier: { carrierMeasure: "heat", speed: 12, duration: 2.2, gravity: 0.9, radius: 0.28 },
        effects: [harm(0.45), kin(0.3), heat(0.17), rad(0.08)],
        radius: 9.5,
        growth: 3.4,
        falloff: 1.6,
        aftershock: { delay: 0.85, effects: [eff("granular", 0.55), heat(0.45)], weight: 0.2, radius: 7.5, upkeepRate: 26 },
      }),
  },
  {
    id: "noita:holy-bomb",
    kind: "noita:projectile",
    title: "Holy Bomb",
    domain: "spatial",
    group: "projectile",
    noitaType: "Projectile",
    featured: true,
    noita: ["Holy Bomb"],
    technique: "bouncing timed warhead -> radiant FLOW halo + 6.8m REST mega-blast",
    what: "Heavy bouncing sacred bomb that waits its full fuse before unleashing a golden shockwave.",
    graph: () =>
      makeBoltGraph({
        id: "noita:holy-bomb",
        carrierMeasure: "radiance",
        speed: 9,
        duration: 2.2,
        gravity: 0.85,
        radius: 0.28,
        bounce: 4,
        upkeepRate: 10,
        trail: { effects: [rad(1)], weight: 0.15, radius: 1.2 },
        endBurst: { effects: [harm(0.45), kin(0.35), rad(0.2)], radius: 6.8, falloff: 1.4 },
      }),
  },

  // ---- B. 8 Flagship Static Projectiles, Materials & Utilities ----
  {
    id: "noita:rain-cloud",
    kind: "noita:static",
    title: "Rain Cloud",
    domain: "spatial",
    group: "static",
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Rain Cloud"],
    technique: "periodic cloud pouring liquid rain",
    what: "Conjures a sustained raincloud that drenches enemies (priming Crit-on-Wet) and fills basins.",
    graph: () =>
      makeCloudGraph({
        id: "noita:rain-cloud",
        effects: [eff("liquid", 1)],
        radius: 3.2,
        cooldown: 0.35,
      }),
  },
  {
    id: "noita:thundercloud",
    kind: "noita:static",
    title: "Thundercloud",
    domain: "spatial",
    group: "static",
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Thundercloud"],
    technique: "periodic cloud combining rain + periodic LINE lightning strikes",
    what: "Storm cloud that soaks the battlefield and periodically smites beneath it with lightning bolts.",
    graph: () => singleSubgraphToGraph(makeThundercloudSubgraph("thundercloud"), { id: "noita:thundercloud" }),
  },
  {
    id: "noita:circle-of-vigour",
    kind: "noita:static",
    title: "Circle of Vigour",
    domain: "spatial",
    group: "static",
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Circle of Vigour"],
    technique: "sustained healing/repair sanctuary",
    what: "Warm restorative aura that continuously heals wounded allies and mends cracked structures.",
    graph: () =>
      makeCircleGraph({
        id: "noita:circle-of-vigour",
        entryMeasure: "healing",
        effects: [eff("healing", 1)],
        radius: 3.5,
        upkeepRate: 22,
        falloff: 0,
      }),
  },
  {
    id: "noita:circle-of-stillness",
    kind: "noita:static",
    title: "Circle of Stillness",
    domain: "spatial",
    group: "static",
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Circle of Stillness"],
    technique: "simultaneous freeze field + friction slow modulator",
    what: "Wide cryogenic ring that flash-freezes everything inside and slows motion.",
    graph: () =>
      makeModulateGraph({
        id: "noita:circle-of-stillness",
        measure: "frost",
        kind: MOD_KIND.FRICTION,
        radius: 4.5,
        strength: 0.8,
        upkeepRate: 22,
        companionEffects: [freeze(1)],
        companionWeight: 0.75,
        companionRadius: 4.5,
        companionUpkeepRate: 22,
      }),
  },
  {
    id: "noita:circle-of-buoyancy",
    kind: "noita:static",
    title: "Circle of Buoyancy",
    domain: "spatial",
    group: "static",
    noitaType: "Static Projectile",
    featured: true,
    noita: ["Circle of Buoyancy"],
    technique: "reversible anti-gravity modulation zone",
    what: "Reversible zero/negative-gravity zone that lifts crates, debris, and projectiles skyward.",
    graph: () =>
      makeModulateGraph({
        id: "noita:circle-of-buoyancy",
        kind: MOD_KIND.GRAVITY,
        radius: 4.5,
        strength: -0.85,
        upkeepRate: 18,
      }),
  },
  {
    id: "noita:circle-of-acid",
    kind: "noita:material",
    title: "Circle of Acid",
    domain: "spatial",
    group: "material",
    noitaType: "Material",
    featured: true,
    noita: ["Circle of Acid"],
    technique: "expanding growth(3.0) corrosive acid pool",
    what: "Growing pool of sizzling acid that eats through terrain and enemies alike.",
    graph: () =>
      makeCircleGraph({
        id: "noita:circle-of-acid",
        entryMeasure: "acid",
        effects: [eff("acid", 1)],
        radius: 1.4,
        growth: 3.0,
        upkeepRate: 28,
        falloff: 0.4,
      }),
  },
  {
    id: "noita:sea-of-lava",
    kind: "noita:material",
    title: "Sea Of Lava",
    domain: "spatial",
    group: "material",
    noitaType: "Material",
    featured: true,
    noita: ["Sea Of Lava"],
    technique: "SHELL ring + SPHERE core molten lava deluge",
    what: "Floods a wide ring and basin with blistering molten lava.",
    graph: () =>
      makeSeaGraph({
        id: "noita:sea-of-lava",
        effects: [eff("lava", 0.78), heat(0.22)],
        outerRadius: 4.8,
        innerRadius: 3.0,
      }),
  },
  {
    id: "noita:summon-wall",
    kind: "noita:utility",
    title: "Summon Wall",
    domain: "spatial",
    group: "utility",
    noitaType: "Utility",
    featured: true,
    noita: ["Summon Wall"],
    technique: "SHAPE.WALL solid material creation",
    what: "Raises an instant slab of solid rock directly across the line of fire.",
    graph: () =>
      makeCircleGraph({
        id: "noita:summon-wall",
        entryMeasure: "solid",
        effects: [eff("solid", 1)],
        radius: 0.6,
        length: 5.5,
        shape: SHAPE.WALL,
        upkeepRate: 0,
        falloff: 0,
      }),
  },

  // ---- C. 7 Flagship Modifiers & Larpa ----
  {
    id: "noita:fireball-thrower",
    kind: "noita:modifier",
    title: "Fireball Thrower",
    domain: "spatial",
    group: "modifier",
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Fireball Thrower"],
    technique: "3-instance Graph: carrier --FLOW--> periodic -> radial fireballs",
    what: "A slow carrier that sprays explosive fireballs outward every 0.28s throughout its flight.",
    graph: () =>
      makeThrowerGraph({
        id: "noita:fireball-thrower",
        carrier: {
          speed: 9,
          duration: 3.2,
          gravity: 0.05,
          radius: 0.16,
          endBurst: { effects: [heat(0.6), kin(0.25), harm(0.15)], radius: 1.8 },
        },
        cooldown: 0.28,
        subBolt: {
          carrierMeasure: "heat",
          speed: 12,
          duration: 0.75,
          count: 4,
          spread: Math.PI,
          gravity: 0.2,
          radius: 0.1,
          endBurst: { effects: [heat(0.6), kin(0.25), harm(0.15)], radius: 1.8 },
        },
      }),
  },
  {
    id: "noita:orbit-larpa",
    kind: "noita:modifier",
    title: "Orbit Larpa",
    domain: "spatial",
    group: "modifier",
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Orbit Larpa"],
    technique: "carrier --FLOW--> periodic(orbitMode=1) orbiting electric spark-copies",
    what: "Launches an electric orb surrounded by periodic orbiting spark-copies.",
    graph: () =>
      makeOrbitGraph({
        id: "noita:orbit-larpa",
        carrierMeasure: "electricity",
        orbitMeasure: "electricity",
        carrier: { speed: 8, duration: 3.2, gravity: 0, radius: 0.2 },
        orbitRadius: 2.0,
        orbitCooldown: 0.35,
        satelliteEffects: [elec(0.6), kin(0.4)],
        satelliteRadius: 1.2,
        endEffects: [elec(0.6), kin(0.4)],
        endRadius: 1.4,
      }),
  },
  {
    id: "noita:chaos-larpa",
    kind: "noita:modifier",
    title: "Chaos Larpa",
    domain: "spatial",
    group: "modifier",
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Chaos Larpa"],
    technique: "3-instance Graph: carrier --FLOW--> periodic -> chaotic clones",
    what: "Sprays erratic high-jitter clones in random directions all along the primary bolt's flight.",
    graph: () =>
      makeThrowerGraph({
        id: "noita:chaos-larpa",
        carrier: {
          speed: 12,
          duration: 2.8,
          gravity: 0.1,
          radius: 0.14,
          endBurst: { effects: [kin(0.5), harm(0.5)], radius: 1.1 },
        },
        cooldown: 0.25,
        subBolt: {
          speed: 14,
          duration: 0.8,
          count: 3,
          spread: Math.PI,
          gravity: 0.1,
          radius: 0.07,
          pathMode: PATH_MODE.CHAOTIC,
          endBurst: { effects: [kin(0.5), harm(0.5)], radius: 1.1 },
        },
      }),
  },
  {
    id: "noita:downwards-bolt-bundle",
    kind: "noita:modifier",
    title: "Downwards Bolt Bundle",
    domain: "spatial",
    group: "modifier",
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Downwards Bolt Bundle"],
    technique: "2-stage Graph: high arc --REST--> 6 downward-diving bolts",
    what: "Arcs up over obstacles, then splits into 6 steep downward-diving bolts.",
    graph: () =>
      chainSubgraphs(
        [
          {
            subgraphName: "arc_carrier",
            subgraph: makeBoltSubgraph({
              subgraphName: "arc_carrier",
              speed: 16,
              pitch: 0.35,
              duration: 0.65,
              gravity: 0.3,
              radius: 0.12,
              suppressDefaultBurst: true,
            }),
            instanceName: "carrier",
            exit: "rest",
            weight: 1,
          },
          {
            subgraphName: "dive_bundle",
            subgraph: makeBoltSubgraph({
              subgraphName: "dive_bundle",
              speed: 24,
              pitch: -0.95,
              duration: 1.4,
              count: 6,
              spread: 0.5,
              gravity: 0.6,
              radius: 0.07,
              endBurst: { effects: [harm(0.5), kin(0.5)], radius: 1.3 },
            }),
            instanceName: "bundle",
          },
        ],
        { id: "noita:downwards-bolt-bundle" },
      ),
  },
  {
    id: "noita:quantum-split",
    kind: "noita:modifier",
    title: "Quantum Split",
    domain: "spatial",
    group: "modifier",
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Quantum Split"],
    technique: "count=3 tight spiral-weaving parallel copies",
    what: "Splits one shot into three tightly interwoven wave-oscillating quantum bolts.",
    graph: () =>
      makeBoltGraph({
        id: "noita:quantum-split",
        carrierMeasure: "electricity",
        speed: 22,
        duration: 2.2,
        count: 3,
        spread: 0.18,
        gravity: 0,
        radius: 0.08,
        pathMode: PATH_MODE.SPIRAL,
        effects: [elec(0.55), kin(0.45)],
        burstRadius: 1.2,
      }),
  },
  {
    id: "noita:matter-eater-bolt",
    kind: "noita:modifier",
    title: "Matter Eater",
    domain: "spatial",
    group: "modifier",
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Matter Eater"],
    technique: "pierce(8) + continuous FLOW cohesion-dissolving aura",
    what: "Fast drilling projectile that continuously erases rock walls right ahead of its nose.",
    graph: () =>
      makeBoltGraph({
        id: "noita:matter-eater-bolt",
        speed: 16,
        duration: 2.4,
        gravity: 0,
        radius: 0.16,
        pierce: 8,
        upkeepRate: 20,
        trail: { effects: [harm(1)], weight: 0.7, radius: 1.3, falloff: 0 },
        endBurst: { effects: [kin(0.6), harm(0.4)], radius: 1.2 },
      }),
  },
  {
    id: "noita:crit-on-burning",
    kind: "noita:modifier",
    title: "Critical On Burning",
    domain: "spatial",
    group: "modifier",
    noitaType: "Projectile Modifier",
    featured: true,
    noita: ["Critical On Burning"],
    technique: "2-stage Graph: fire-trail bolt -> MATCH sensor(BURNING) crit",
    what: "Ignites targets along its flight path and triggers a heavy critical strike on burning foes.",
    graph: () =>
      makeTargetSenseGraph({
        id: "noita:crit-on-burning",
        sensorKind: SENSOR_KIND.BURNING,
        carrier: {
          carrierMeasure: "heat",
          speed: 26,
          duration: 1.8,
          gravity: 0.1,
          radius: 0.1,
          trail: { effects: [heat(1)], weight: 0.25, radius: 0.8 },
          effects: [heat(0.5), kin(0.5)],
        },
        critEffects: [harm(0.75), heat(0.25)],
        critRadius: 1.8,
      }),
  },
];

/* ========================================================================= */
/* D. 16 Legendary Multi-Spell Noita God-Wands                               */
/* ========================================================================= */

export const GOD_WAND_PRESETS: readonly PresetEntry[] = [
  {
    id: "noita-wand:trigger-plasma-cross",
    kind: "noita:god-wand",
    title: "Trigger -> Plasma Cross",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Spark Bolt With Trigger", "Plasma Beam Cross"],
    technique: "compileWand: MATCH contact relay -> rotating beam cross",
    what: "Delivers a deadly spinning Plasma Beam Cross safely at long range on contact.",
    cards: ["spark-trigger", "plasma-beam-cross"],
    graph: () => compileWand(["spark-trigger", "plasma-beam-cross"]).graph,
  },
  {
    id: "noita-wand:trigger-giga-death-cross",
    kind: "noita:god-wand",
    title: "Trigger -> Giga Death Cross",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Spark Bolt With Trigger", "Giga Death Cross"],
    technique: "compileWand: trigger bolt -> delayed cross explosion",
    what: "Plants a delayed Giga Death Cross directly on the struck enemy via Spark Trigger.",
    cards: ["spark-trigger", "death-cross"],
    graph: () => compileWand(["spark-trigger", "death-cross"]).graph,
  },
  {
    id: "noita:homing-damage-mist",
    kind: "noita:god-wand",
    title: "Homing Damage Mist",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    preset: "off-target",
    featured: true,
    noita: ["Toxic Mist", "Homing", "Damage Field"],
    technique: "slow homing piercing mist + continuous FLOW damage field",
    what: "Classic Noita god-combo: slow homing toxic cloud carrying a lethal continuous damage field.",
    graph: () =>
      makeBoltGraph({
        id: "noita:homing-damage-mist",
        carrierMeasure: "poison",
        speed: 4.5,
        duration: 5.5,
        gravity: 0,
        homing: 3.8,
        pierce: 10,
        radius: 0.25,
        upkeepRate: 22,
        trail: { effects: [harm(0.65), eff("poison", 0.35)], weight: 0.85, radius: 2.3, falloff: 0.4 },
        endBurst: { effects: [harm(0.65), eff("poison", 0.35)], radius: 2.3, falloff: 0.4 },
      }),
  },
  {
    id: "noita-wand:homing-mist-fireball-thrower",
    kind: "noita:god-wand",
    title: "Homing Mist + Fireball Thrower",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    preset: "off-target",
    featured: true,
    noita: ["Toxic Mist", "Homing", "Damage Field", "Fireball Thrower"],
    technique: "3-stage Graph: homing mist (FLOW damage field + periodic thrower) -> radial fireballs",
    what: "Legendary boss-melter: slow homing mist with damage field AND periodic radial fireballs.",
    graph: () =>
      makeThrowerGraph({
        id: "noita-wand:homing-mist-fireball-thrower",
        carrier: {
          carrierMeasure: "poison",
          speed: 4.5,
          duration: 5.0,
          gravity: 0,
          homing: 3.6,
          pierce: 8,
          radius: 0.25,
          upkeepRate: 26,
          trail: { effects: [harm(0.6), eff("poison", 0.4)], weight: 0.4, radius: 2.2, falloff: 0.4 },
        },
        emitterWeight: 0.55,
        cooldown: 0.45,
        subBolt: {
          carrierMeasure: "heat",
          speed: 12,
          duration: 0.7,
          count: 4,
          spread: Math.PI,
          gravity: 0.15,
          radius: 0.1,
          endBurst: { effects: [heat(0.55), harm(0.25), kin(0.2)], radius: 1.8 },
        },
      }),
  },
  {
    id: "noita-wand:double-trigger-freeze-chainsaw",
    kind: "noita:god-wand",
    title: "Double Trigger -> Freeze + Chainsaw",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Spark Bolt With Double Trigger", "Freezing Gaze", "Chainsaw"],
    technique: "compileWand: MATCH fan-out -> freeze volley + instant chainsaw",
    what: "Classic freeze-melee one-shot: spark hits, flash-freezes, and instantly chainsaws the target.",
    cards: ["spark-double-trigger", "freezing-gaze", "chainsaw"],
    graph: () => compileWand(["spark-double-trigger", "freezing-gaze", "chainsaw"]).graph,
  },
  {
    id: "noita-wand:divide4-explosive-bounce",
    kind: "noita:god-wand",
    title: "Divide x4 Explosive Bounce Fireball",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    preset: "floor",
    featured: true,
    noita: ["Divide By 4", "Bounce", "Explosive Bounce", "Fireball"],
    technique: "compileWand: 4 shared Fireball subgraph instances + MATCH bounce explosions",
    what: "Four bouncing fireballs carpeting the room in rapid explosions on every surface hit.",
    cards: ["divide-4", "bounce", "explosive-bounce", "fireball"],
    graph: () => compileWand(["divide-4", "bounce", "explosive-bounce", "fireball"]).graph,
  },
  {
    id: "noita-wand:long-distance-luminous-drill",
    kind: "noita:god-wand",
    title: "Long-Distance Luminous Drill",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Long-Distance Cast", "Luminous Drill"],
    technique: "compileWand: piercing ghost relay -> LINE beam through walls",
    what: "Punches an invisible relay through solid walls and fires a Luminous Drill on the other side.",
    cards: ["long-distance", "luminous-drill"],
    graph: () => compileWand(["long-distance", "luminous-drill"]).graph,
  },
  {
    id: "noita-wand:timer-fireworks-cascade",
    kind: "noita:god-wand",
    title: "3-Stage Timer Fireworks Cascade",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Spark Bolt With Timer", "Triple Spell", "Fireworks!"],
    technique: "subgraph reuse: 3-deep timer tree sharing 1 starBurst subgraph x3 (exact 1/3 shares)",
    what: "Timer bolt splits in midair into 3 timed rockets, each bursting into fiery stars.",
    graph: () => {
      const [wSpark, wRelay] = dyadicBudgetPair(0.2, 1);
      const thirdRelay = dyadicShare(wRelay, 3);
      const makeStage = (id: string, yaw: number, speed: number): V1SubgraphDoc =>
        makeBoltSubgraph({
          subgraphName: id,
          carrierMeasure: "heat",
          speed,
          yaw,
          duration: 0.45,
          gravity: 0.15,
          radius: 0.1,
          endBurst: { effects: [heat(0.5), rad(0.5)], weight: wSpark, radius: 1.2 },
        });
      const starBurst = makeBoltSubgraph({
        subgraphName: "star_burst",
        carrierMeasure: "heat",
        speed: 11,
        duration: 0.45,
        count: 6,
        spread: Math.PI,
        gravity: 0.3,
        radius: 0.08,
        endBurst: { effects: [heat(0.45), elec(0.35), kin(0.2)], radius: 1.5 },
      });
      return multiInstanceGraph({
        subgraphs: {
          stage_root: makeStage("stage_root", 0, 18),
          stage_l: makeStage("stage_l", -0.55, 14),
          stage_c: makeStage("stage_c", 0, 14),
          stage_r: makeStage("stage_r", 0.55, 14),
          star_burst: starBurst,
        },
        instances: [
          { graph: "stage_root", name: "root" },
          { graph: "stage_l", name: "mid_0" },
          { graph: "stage_c", name: "mid_1" },
          { graph: "stage_r", name: "mid_2" },
          { graph: "star_burst", name: "burst_0" },
          { graph: "star_burst", name: "burst_1" },
          { graph: "star_burst", name: "burst_2" },
        ],
        channels: [
          { from: instEnd("root", "proj"), to: instEnd("mid_0", "in"), exit: "rest", weight: thirdRelay },
          { from: instEnd("root", "proj"), to: instEnd("mid_1", "in"), exit: "rest", weight: thirdRelay },
          { from: instEnd("root", "proj"), to: instEnd("mid_2", "in"), exit: "rest", weight: thirdRelay },
          { from: instEnd("mid_0", "proj"), to: instEnd("burst_0", "in"), exit: "rest", weight: wRelay },
          { from: instEnd("mid_1", "proj"), to: instEnd("burst_1", "in"), exit: "rest", weight: wRelay },
          { from: instEnd("mid_2", "proj"), to: instEnd("burst_2", "in"), exit: "rest", weight: wRelay },
        ],
        id: "noita-wand:timer-fireworks-cascade",
      });
    },
  },
  {
    id: "noita-wand:unstable-crystal-pentagon",
    kind: "noita:god-wand",
    title: "Pentagon Unstable Crystal Field",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Formation - Pentagon", "Unstable Crystal"],
    technique: "5 lobbed arms -> 5 sealed mines sharing 1 Proximity Mine subgraph (1/5 dyadic shares)",
    what: "Deploys a 5-point minefield of proximity-sensing Unstable Crystals around the caster.",
    graph: () => {
      const subgraphs: Record<string, V1SubgraphDoc> = {
        mine: makeCrystalMineSubgraph("mine"),
      };
      const instances: V1InstanceDoc[] = [];
      const channels: V1ChannelDoc[] = [];
      const fifth = dyadicShare(1, 5);

      for (let k = 0; k < 5; k++) {
        const yaw = Math.max(-3.14, Math.min(3.14, (2 * Math.PI * k) / 5 - Math.PI));
        const armKey = `arm_${k}`;
        subgraphs[armKey] = makeCrystalLobSubgraph(armKey, yaw);
        instances.push({ graph: armKey, name: armKey });
        instances.push({ graph: "mine", name: `mine_${k}` });
        channels.push({ from: "in", to: instEnd(armKey, "in"), weight: fifth });
        channels.push({ from: instEnd(armKey, "proj"), to: instEnd(`mine_${k}`, "in"), exit: "rest", weight: 1 });
      }
      return multiInstanceGraph({
        subgraphs,
        nodes: [makeEntryNode("mana", { name: "in" })],
        instances,
        channels,
        id: "noita-wand:unstable-crystal-pentagon",
      });
    },
  },
  {
    id: "noita-wand:trigger-nuke-escape",
    kind: "noita:god-wand",
    title: "Trigger -> Nuke",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Spark Bolt With Trigger", "Nuke"],
    technique: "compileWand: long-range MATCH delivery of 3-phase Nuke",
    what: "Safely delivers a full Nuke (expanding fireball + shockwave + rubble) at the impact point.",
    cards: ["spark-trigger", "nuke"],
    graph: () => compileWand(["spark-trigger", "nuke"]).graph,
  },
  {
    id: "noita-wand:pincer-lightning-arc",
    kind: "noita:god-wand",
    title: "Twin Pincer Thunder Convergence",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Formation - Bifurcated", "Homing", "Lightning Bolt", "Thunder Charge"],
    technique: "2 bifurcated homing lightning wings -> leaky LIF convergence -> Thunder Charge",
    what: "Two bifurcated homing lightning arcs converge on the target and fuse into a Thunder Charge.",
    graph: () =>
      makeCoincidenceGraph({
        id: "noita-wand:pincer-lightning-arc",
        sources: [
          {
            name: "wing_l",
            measure: "electricity",
            carrier: { kind: "projectile", speed: 14, duration: 1.0, gravity: 0, homing: 3.5, yaw: 0.65, radius: 0.1 },
          },
          {
            name: "wing_r",
            measure: "electricity",
            carrier: { kind: "projectile", speed: 14, duration: 1.0, gravity: 0, homing: 3.5, yaw: -0.65, radius: 0.1 },
          },
        ],
        gateMeasure: "electricity",
        threshold: 40,
        leak: 0.45,
        effects: [elec(0.55), kin(0.3), harm(0.15)],
        burstRadius: 4.2,
      }),
  },
  {
    id: "noita-wand:teleport-luminous-dig",
    kind: "noita:god-wand",
    title: "Teleport + Luminous Drill Travel Wand",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Small Teleport Bolt", "Luminous Drill", "Double Spell"],
    technique: "parallel cast: instant wall drill + blink warp",
    what: "End-game Noita parallel-world travel wand: carves stone ahead while blinking straight through.",
    graph: () => {
      const [wDrill, wBlink] = dyadicBudgetPair(0.55, 1);
      const [wH, wR] = dyadicWeights([0.75, 0.25], 1);
      const drillSub = makeSubgraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode("d_h", "cohesion", "emit", emitParams({ radius: 0.35, shape: SHAPE.LINE, length: 5.2, falloff: 0.25, sign: -1 })),
          makeConceptNode("d_r", "radiance", "emit", emitParams({ radius: 0.35, shape: SHAPE.LINE, length: 5.2, falloff: 0.25 })),
        ],
        [
          { from: "in", to: "d_h", weight: wH! },
          { from: "in", to: "d_r", weight: wR! },
        ],
        { id: "travel_drill" },
      );
      const blinkSub = makeBoltSubgraph({
        subgraphName: "travel_blink",
        carrierMeasure: "teleport",
        speed: 52,
        duration: 0.22,
        gravity: 0,
        radius: 0.05,
        pierce: 4,
        endBurst: { effects: [eff("teleport", 0.85), rad(0.15)], radius: 0.9, falloff: 0.8 },
      });
      return multiInstanceGraph({
        subgraphs: {
          travel_drill: drillSub,
          travel_blink: blinkSub,
        },
        nodes: [makeEntryNode("mana", { name: "in" })],
        instances: [
          { graph: "travel_drill", name: "drill" },
          { graph: "travel_blink", name: "blink" },
        ],
        channels: [
          { from: "in", to: instEnd("drill", "in"), weight: wDrill },
          { from: "in", to: instEnd("blink", "in"), weight: wBlink },
        ],
        id: "noita-wand:teleport-luminous-dig",
      });
    },
  },
  {
    id: "noita-wand:boomerang-vigour-sanctuary",
    kind: "noita:god-wand",
    title: "Boomerang Circle of Vigour",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Boomerang", "Healing Bolt", "Circle of Vigour"],
    technique: "2-stage Graph: PATH_MODE.BOOMERANG carrier --REST--> healing sanctuary",
    what: "Classic god-run healing wand: curves straight back to the caster and blooms a Circle of Vigour.",
    graph: () => {
      const [wSelf, wRelay] = dyadicBudgetPair(0.2, 1);
      const boomSub = makeBoltSubgraph({
        subgraphName: "boom_heal",
        carrierMeasure: "healing",
        speed: 16,
        duration: 0.9,
        gravity: 0,
        radius: 0.08,
        pathMode: PATH_MODE.BOOMERANG,
        endBurst: { effects: [eff("healing", 1)], weight: wSelf, radius: 1.0 },
      });
      const [wHeal, wShield] = dyadicWeights([0.8, 0.2], 1);
      const circleSub = makeSubgraph(
        [
          makeEntryNode("healing", { name: "in" }),
          makeConceptNode("c_heal", "healing", "emit", emitParams({ radius: 3.6, upkeepRate: 20, falloff: 0.2 })),
          makeConceptNode("c_shield", "shield", "emit", emitParams({ radius: 3.6, upkeepRate: 20, falloff: 0.2 })),
        ],
        [
          { from: "in", to: "c_heal", weight: wHeal! },
          { from: "in", to: "c_shield", weight: wShield! },
        ],
        { id: "vigour_circle" },
      );
      return chainSubgraphs(
        [
          { subgraphName: "boom_heal", subgraph: boomSub, instanceName: "boomerang", exit: "rest", weight: wRelay },
          { subgraphName: "vigour_circle", subgraph: circleSub, instanceName: "sanctuary" },
        ],
        { id: "noita-wand:boomerang-vigour-sanctuary" },
      );
    },
  },
  {
    id: "noita-wand:chain-bolt-thundercloud",
    kind: "noita:god-wand",
    title: "Chain Bolt -> Thundercloud Storm",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    preset: "off-target",
    featured: true,
    noita: ["Chain Bolt", "Add Trigger", "Thundercloud"],
    technique: "2-stage Graph: homing piercing chain --FLOW--> contact(PIERCE) --MATCH--> storm cloud",
    what: "Arcing Chain Bolt leaps across enemies and seeds a lightning-smiting Thundercloud on contact.",
    graph: () => {
      const [wHit, wStorm] = dyadicBudgetPair(0.3, 1);
      const [wHitE, wHitK] = dyadicWeights([0.75, 0.25], wHit);
      const [wLoop, wEnd] = dyadicBudgetPair(0.8, 1);
      const [wEndE, wEndK] = dyadicWeights([0.75, 0.25], wEnd);
      const chainSub = makeSubgraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode(
            "proj",
            "electricity",
            "projectile",
            projectileParams({
              speed: 30,
              duration: 1.8,
              gravity: 0,
              homing: 5.0,
              pierce: 4,
              radius: 0.09,
              upkeepRate: 12,
            }),
          ),
          makeConceptNode(
            "contact",
            "electricity",
            "contact",
            contactParams({ mode: CONTACT_MODE.PIERCE, gain: 1 }),
          ),
          makeConceptNode("hit_e", "electricity", "emit", emitParams({ radius: 1.2 })),
          makeConceptNode("hit_k", "kinetic", "emit", emitParams({ radius: 1.2 })),
          makeConceptNode("end_e", "electricity", "emit", emitParams({ radius: 1.2 })),
          makeConceptNode("end_k", "kinetic", "emit", emitParams({ radius: 1.2 })),
        ],
        [
          { from: "in", to: "proj", weight: 1 },
          { from: "proj", to: "contact", exit: "flow", weight: 0.75 },
          { from: "contact", to: "hit_e", exit: "match", weight: wHitE! },
          { from: "contact", to: "hit_k", exit: "match", weight: wHitK! },
          { from: "proj", to: "proj", exit: "rest", weight: wLoop },
          { from: "proj", to: "end_e", exit: "rest", weight: wEndE! },
          { from: "proj", to: "end_k", exit: "rest", weight: wEndK! },
        ],
        { id: "chain_bolt" },
      );
      const stormSub = makeThundercloudSubgraph("storm_cloud");
      return multiInstanceGraph({
        subgraphs: { chain_bolt: chainSub, storm_cloud: stormSub },
        instances: [
          { graph: "chain_bolt", name: "chain" },
          { graph: "storm_cloud", name: "storm" },
        ],
        channels: [
          { from: instEnd("chain", "contact"), to: instEnd("storm", "in"), exit: "match", weight: wStorm },
        ],
        id: "noita-wand:chain-bolt-thundercloud",
      });
    },
  },
  {
    id: "noita-wand:shielded-trigger-acid-sea",
    kind: "noita:god-wand",
    title: "Shielded Trigger -> Sea of Acid",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Energy Shield", "Spark Bolt With Trigger", "Sea Of Acid"],
    technique: "parallel shield + MATCH trigger relay -> remote Sea of Acid",
    what: "Raises an Energy Shield around the caster while a Trigger Bolt unleashes Sea of Acid far downrange.",
    graph: () => {
      const [wWard, wTrig] = dyadicBudgetPair(0.25, 1);
      const [wSh, wK] = dyadicWeights([0.75, 0.25], 1);
      const wardSub = makeSubgraph(
        [
          makeEntryNode("shield", { name: "in" }),
          makeConceptNode("w_sh", "shield", "emit", emitParams({ radius: 2.0, shape: SHAPE.SHELL, upkeepRate: 16, falloff: 0.2 })),
          makeConceptNode("w_k", "kinetic", "emit", emitParams({ radius: 2.0, shape: SHAPE.SHELL, upkeepRate: 16, falloff: 0.2 })),
        ],
        [
          { from: "in", to: "w_sh", weight: wSh! },
          { from: "in", to: "w_k", weight: wK! },
        ],
        { id: "caster_ward" },
      );
      const [wHit, wAcid] = dyadicBudgetPair(0.15, 1);
      const trigSub = makeBoltSubgraph({
        subgraphName: "acid_trigger",
        speed: 42,
        duration: 1.2,
        gravity: 0.05,
        radius: 0.06,
        contactHit: { effects: [kin(0.7), harm(0.3)], weight: wHit, radius: 0.7 },
        endBurst: { effects: [kin(0.7), harm(0.3)], radius: 0.7 },
      });
      const [wRing, wCore] = dyadicBudgetPair(0.62, 1);
      const [ra, rh] = dyadicWeights([0.85, 0.15], wRing);
      const [ca, ch] = dyadicWeights([0.85, 0.15], wCore);
      const acidSeaSub = makeSubgraph(
        [
          makeEntryNode("acid", { name: "in" }),
          makeConceptNode("ring_a", "acid", "emit", emitParams({ radius: 4.2, shape: SHAPE.SHELL, upkeepRate: 40, falloff: 0.4 })),
          makeConceptNode("ring_h", "cohesion", "emit", emitParams({ radius: 4.2, shape: SHAPE.SHELL, upkeepRate: 40, falloff: 0.4, sign: -1 })),
          makeConceptNode("core_a", "acid", "emit", emitParams({ radius: 2.8, upkeepRate: 40, falloff: 0.5 })),
          makeConceptNode("core_h", "cohesion", "emit", emitParams({ radius: 2.8, upkeepRate: 40, falloff: 0.5, sign: -1 })),
        ],
        [
          { from: "in", to: "ring_a", weight: ra! },
          { from: "in", to: "ring_h", weight: rh! },
          { from: "in", to: "core_a", weight: ca! },
          { from: "in", to: "core_h", weight: ch! },
        ],
        { id: "acid_sea" },
      );
      return multiInstanceGraph({
        subgraphs: {
          caster_ward: wardSub,
          acid_trigger: trigSub,
          acid_sea: acidSeaSub,
        },
        nodes: [makeEntryNode("mana", { name: "in" })],
        instances: [
          { graph: "caster_ward", name: "ward" },
          { graph: "acid_trigger", name: "trigger" },
          { graph: "acid_sea", name: "sea" },
        ],
        channels: [
          { from: "in", to: instEnd("ward", "in"), weight: wWard },
          { from: "in", to: instEnd("trigger", "in"), weight: wTrig },
          { from: instEnd("trigger", "contact"), to: instEnd("sea", "in"), exit: "match", weight: wAcid },
        ],
        id: "noita-wand:shielded-trigger-acid-sea",
      });
    },
  },
  {
    id: "noita-wand:omega-divide-supernova",
    kind: "noita:god-wand",
    title: "Omega Divide x4 Cross Supernova",
    domain: "spatial",
    group: "god-wand",
    noitaType: "God-Wand",
    featured: true,
    noita: ["Omega", "Divide By 4", "Plasma Beam Cross", "Giga Death Cross"],
    technique: "4-way homing relay -> leaky LIF convergence -> Plasma Cross + Giga Death Cross",
    what: "Four orbiting omega relays converge to detonate a simultaneous Plasma + Giga Death Cross.",
    graph: () => {
      const yaws = [-0.6, -0.2, 0.2, 0.6] as const;
      const [wSelf, wRelay] = dyadicBudgetPair(0.2, 1);
      const halfRelay = dyadicShare(wRelay, 2);
      const quarter = dyadicShare(1, 4);

      const subgraphs: Record<string, V1SubgraphDoc> = {
        plasma_cross: makePlasmaCrossSubgraph("plasma_cross", 25, 0.4),
        death_cross: makeDeathCrossSubgraph("death_cross", 25, 0.4),
      };
      const instances: V1InstanceDoc[] = [];
      const channels: V1ChannelDoc[] = [];

      for (let i = 0; i < yaws.length; i++) {
        const key = `omega_arm_${i}`;
        subgraphs[key] = makeBoltSubgraph({
          subgraphName: key,
          carrierMeasure: "radiance",
          speed: 15,
          duration: 0.75,
          gravity: 0,
          homing: 3.2,
          yaw: yaws[i]!,
          radius: 0.1,
          endBurst: { effects: [rad(0.6), heat(0.4)], weight: wSelf, radius: 0.9 },
        });
        instances.push({ graph: key, name: key });
        channels.push({ from: "in", to: instEnd(key, "in"), weight: quarter });
        channels.push({ from: instEnd(key, "proj"), to: instEnd("plasma", "in"), exit: "rest", weight: halfRelay });
        channels.push({ from: instEnd(key, "proj"), to: instEnd("death", "in"), exit: "rest", weight: halfRelay });
      }
      instances.push({ graph: "plasma_cross", name: "plasma" });
      instances.push({ graph: "death_cross", name: "death" });

      return multiInstanceGraph({
        subgraphs,
        nodes: [makeEntryNode("mana", { name: "in" })],
        instances,
        channels,
        id: "noita-wand:omega-divide-supernova",
      });
    },
  },
];

/* ========================================================================= */
/* Unified Sorted 389-Preset Noita Arsenal                                   */
/* ========================================================================= */

const GROUP_ORDER: readonly NoitaGroup[] = [
  "god-wand",
  "projectile",
  "static",
  "modifier",
  "material",
  "multicast",
  "utility",
  "passive",
  "other",
];

export const NOITA_PRESETS: readonly PresetEntry[] = [
  ...GOD_WAND_PRESETS,
  ...FLAGSHIP_NOITA_PRESETS,
  ...EXTRA_NOITA_PRESETS,
].sort((a, b) => {
  const ga = GROUP_ORDER.indexOf(a.group as NoitaGroup);
  const gb = GROUP_ORDER.indexOf(b.group as NoitaGroup);
  if (ga !== gb) return ga - gb;
  const fa = a.featured ? 0 : 1;
  const fb = b.featured ? 0 : 1;
  if (fa !== fb) return fa - fb;
  return a.title.localeCompare(b.title);
});
