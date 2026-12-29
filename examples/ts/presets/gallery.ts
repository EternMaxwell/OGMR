/**
 * Complete OGMR v1.0.0 Spell Gallery (`examples/ts/presets/gallery.ts`):
 * - All 16 classic spatial / RPG / wand use cases;
 * - All 5 shaped-scope / multi-hop spatial showcases;
 * - All 6 pure 0D Social Network spells (`rumor`, `attention`, `trust`, `reputation`, `influence`, `fear`);
 * - All 5 pure 0D Occult Sympathetic-Causality spells (`spirit`, `corruption`, `resonance`, `omen`, `vitality`);
 * - 6 signature OGMR v1.0.0 showcases exercising `FlowKind.PULSE` vs `FlowKind.CONTINUOUS`
 *   duality, orbiting `FLOW` satellites, reversible `modulate(shield)` shatter recoil,
 *   continuous healing aura bolts, and multi-measure `sensor(WET)` conversion diamonds.
 *
 * Total: 38 canonical `ogmr-graph/1.0.0` presets over `ogmr.sandbox.v1`.
 */
import {
  directGraph,
  dyadicBudgetPair,
  dyadicWeights,
  eff,
  harmEff,
  instEnd,
  makeBeamOrFlamethrowerGraph,
  makeBoltGraph,
  makeBoltSubgraph,
  makeCircleGraph,
  makeCoincidenceGraph,
  makeConceptNode,
  makeDelayGraph,
  makeEntryNode,
  makeModulateGraph,
  makeOccultGraph,
  makeOrbitGraph,
  makeSocialGraph,
  makeSubgraph,
  multiInstanceGraph,
} from "./builders.ts";
import {
  DIR_MODE,
  MOD_KIND,
  SENSOR_KIND,
  SHAPE,
  THREAD_SCOPE,
  emitParams,
  periodicParams,
  projectileParams,
  sensorParams,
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
/* Helper Constructors for Multi-Stage Gallery Showcases                     */
/* ========================================================================= */

function buildMeteorStormGraph(): V1GraphDoc {
  const stormSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "storm",
        "mana",
        "periodic",
        periodicParams({ rate: 30, cooldown: 0.5, radius: 4.5, sweepRate: 0.4, orbitMode: 0 }),
      ),
    ],
    [{ from: "in", to: "storm", weight: 1 }],
    { id: "meteor_storm_driver" },
  );

  const meteorSub = makeBoltSubgraph({
    subgraphName: "meteor_rock",
    carrierMeasure: "heat",
    speed: 14,
    pitch: 0.4,
    yaw: -0.6,
    duration: 3.0,
    gravity: 0.45,
    radius: 0.3,
    upkeepRate: 6,
    endBurst: {
      effects: [eff("kinetic", 0.5), harmEff(0.3), eff("heat", 0.2)],
      radius: 2.5,
      falloff: 1.5,
      dirMode: DIR_MODE.RADIAL,
    },
  });

  return multiInstanceGraph({
    subgraphs: { meteor_storm_driver: stormSub, meteor_rock: meteorSub },
    instances: [
      { graph: "meteor_storm_driver", name: "storm" },
      { graph: "meteor_rock", name: "meteor" },
    ],
    channels: [
      {
        from: instEnd("storm", "storm"),
        to: instEnd("meteor", "in"),
        exit: "match",
        weight: 1,
      },
      {
        from: instEnd("storm", "storm"),
        to: instEnd("meteor", "in"),
        exit: "rest",
        weight: 1,
      },
    ],
    id: "gallery:meteor-storm",
    doc: "2-stage periodic meteor storm",
  });
}

function buildProximityMineGraph(): V1GraphDoc {
  const lobSub = makeBoltSubgraph({
    subgraphName: "mine_lob",
    carrierMeasure: "kinetic",
    speed: 5,
    duration: 0.6,
    gravity: 0.3,
    radius: 0.2,
    upkeepRate: 4,
    suppressDefaultBurst: true,
  });

  const [wKin, wHarm] = dyadicWeights([0.6, 0.4], 1);
  const mineSub = makeSubgraph(
    [
      makeEntryNode("kinetic", { name: "in" }),
      makeConceptNode(
        "sensor",
        "kinetic",
        "sensor",
        sensorParams({
          kind: SENSOR_KIND.PROXIMITY,
          radius: 2.5,
          threshold: 30,
          holdMode: 1,
          gain: 1,
        }),
      ),
      makeConceptNode(
        "blast_kin_m",
        "kinetic",
        "emit",
        emitParams({ radius: 3.0, falloff: 1.5, dirMode: DIR_MODE.RADIAL }),
      ),
      makeConceptNode(
        "blast_harm_m",
        "cohesion",
        "emit",
        emitParams({ radius: 3.0, falloff: 1.5, sign: -1, dirMode: DIR_MODE.RADIAL }),
      ),
      makeConceptNode(
        "blast_kin_r",
        "kinetic",
        "emit",
        emitParams({ radius: 3.0, falloff: 1.5, dirMode: DIR_MODE.RADIAL }),
      ),
      makeConceptNode(
        "blast_harm_r",
        "cohesion",
        "emit",
        emitParams({ radius: 3.0, falloff: 1.5, sign: -1, dirMode: DIR_MODE.RADIAL }),
      ),
    ],
    [
      { from: "in", to: "sensor", weight: 1 },
      { from: "sensor", to: "blast_kin_m", exit: "match", weight: wKin! },
      { from: "sensor", to: "blast_harm_m", exit: "match", weight: wHarm! },
      { from: "sensor", to: "blast_kin_r", exit: "rest", weight: wKin! },
      { from: "sensor", to: "blast_harm_r", exit: "rest", weight: wHarm! },
    ],
    { id: "proximity_mine_stage" },
  );

  return multiInstanceGraph({
    subgraphs: { mine_lob: lobSub, proximity_mine_stage: mineSub },
    instances: [
      { graph: "mine_lob", name: "lob" },
      { graph: "proximity_mine_stage", name: "mine" },
    ],
    channels: [
      {
        from: instEnd("lob", "proj"),
        to: instEnd("mine", "in"),
        exit: "rest",
        weight: 1,
      },
    ],
    id: "gallery:proximity-mine",
    doc: "Lobbed carrier arming a sealed B_eff=0 proximity mine",
  });
}

function buildSingleSpellChainGraph(): V1GraphDoc {
  const yaws = [0.25, -0.5, 0.5, -0.25] as const;
  const [wSpark, wRelay] = dyadicBudgetPair(0.25, 1);
  const subgraphs: Record<string, V1SubgraphDoc> = {};
  const instances: V1InstanceDoc[] = [];
  const channels: V1ChannelDoc[] = [];

  for (let i = 0; i < yaws.length; i++) {
    const isLast = i === yaws.length - 1;
    const subKey = `hop_${i}`;
    subgraphs[subKey] = makeBoltSubgraph({
      subgraphName: subKey,
      carrierMeasure: "heat",
      speed: 12,
      duration: 0.4,
      gravity: 0,
      radius: 0.1,
      upkeepRate: 6,
      yaw: yaws[i]!,
      endBurst: {
        effects: isLast
          ? [eff("heat", 0.5), eff("kinetic", 0.5)]
          : [eff("heat", 0.6), eff("kinetic", 0.4)],
        weight: isLast ? 1 : wSpark,
        radius: isLast ? 3.0 : 1.2,
        falloff: isLast ? 1.5 : 1.0,
      },
    });
    instances.push({ graph: subKey, name: `hop_${i}` });
    if (i > 0) {
      channels.push({
        from: instEnd(`hop_${i - 1}`, "proj"),
        to: instEnd(`hop_${i}`, "in"),
        exit: "rest",
        weight: wRelay,
      });
    }
  }

  return multiInstanceGraph({
    subgraphs,
    instances,
    channels,
    id: "gallery:single-spell-chain",
    doc: "4-hop zig-zag ricochet and burst chain",
  });
}

function buildV1FireballPulseGraph(): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("heat", { name: "in" }),
    makeEntryNode("heat", { name: "lif", threshold: 80 }),
    makeConceptNode(
      "proj",
      "heat",
      "projectile",
      projectileParams({
        speed: 18,
        upkeepRate: 10,
        duration: 2.0,
        gravity: 0.08,
        radius: 0.18,
      }),
    ),
    makeConceptNode(
      "blast",
      "heat",
      "emit",
      emitParams({
        radius: 3.5,
        shape: SHAPE.SPHERE,
        upkeepRate: 0,
        falloff: 1.1,
        dirMode: DIR_MODE.RADIAL,
      }),
    ),
  ];
  const channels: V1ChannelDoc[] = [
    { from: "in", to: "lif", weight: 1 },
    { from: "lif", to: "proj", weight: 1 },
    { from: "proj", to: "blast", exit: "rest", weight: 1 },
  ];
  return directGraph(nodes, channels, {
    id: "gallery:v1-fireball-pulse",
    doc: "IN(heat) -> LIF(threshold=80) -> projectile(speed=18, upkeepRate=10) -> REST emit(radius=3.5) [FlowKind.PULSE]",
  });
}

function buildV1FrostfireWetSensorGraph(): V1GraphDoc {
  const [wDouse, wSense] = dyadicBudgetPair(0.25, 1);
  const [wCritFrost, wCritElec] = dyadicWeights([0.5, 0.5], 1);
  const [wFallHeat, wFallFrost] = dyadicWeights([0.6, 0.4], 1);

  const nodes: V1NodeDoc[] = [
    makeEntryNode("mana", { name: "in" }),
    makeConceptNode(
      "douse",
      "liquid",
      "emit",
      emitParams({ radius: 3.5, shape: SHAPE.SPHERE, upkeepRate: 0, falloff: 0.4 }),
    ),
    makeConceptNode(
      "wet_sensor",
      "mana",
      "sensor",
      sensorParams({
        kind: SENSOR_KIND.WET,
        radius: 3.5,
        threshold: 1,
        holdMode: 0,
        gain: 0.75,
      }),
    ),
    makeConceptNode(
      "crit_frost",
      "frost",
      "emit",
      emitParams({ radius: 2.8, falloff: 1.0, dirMode: DIR_MODE.RADIAL }),
    ),
    makeConceptNode(
      "crit_elec",
      "electricity",
      "emit",
      emitParams({ radius: 2.8, falloff: 1.0, dirMode: DIR_MODE.RADIAL }),
    ),
    makeConceptNode(
      "fallback_heat",
      "heat",
      "emit",
      emitParams({ radius: 2.2, falloff: 1.1, dirMode: DIR_MODE.RADIAL }),
    ),
    makeConceptNode(
      "fallback_frost",
      "frost",
      "emit",
      emitParams({ radius: 2.2, falloff: 1.1, dirMode: DIR_MODE.RADIAL }),
    ),
  ];

  const channels: V1ChannelDoc[] = [
    { from: "in", to: "douse", weight: wDouse },
    { from: "in", to: "wet_sensor", weight: wSense },
    { from: "wet_sensor", to: "crit_frost", exit: "match", weight: wCritFrost! },
    { from: "wet_sensor", to: "crit_elec", exit: "match", weight: wCritElec! },
    { from: "wet_sensor", to: "fallback_heat", exit: "rest", weight: wFallHeat! },
    { from: "wet_sensor", to: "fallback_frost", exit: "rest", weight: wFallFrost! },
  ];

  return directGraph(nodes, channels, {
    id: "gallery:v1-frostfire-wet-sensor",
    doc: "Water douse + sensor(WET) -> MATCH frost/electricity crit + REST heat/frost fallback",
  });
}

/* ========================================================================= */
/* Complete 38-Preset Gallery                                                */
/* ========================================================================= */

export const GALLERY_PRESETS: readonly PresetEntry[] = [
  // ---- 6 Signature OGMR v1.0.0 Showcases ----
  {
    id: "v1-fireball-pulse",
    kind: "use case",
    title: "v1 Fireball (PULSE)",
    what: "IN(heat) -> LIF(threshold=80) -> projectile(speed=18, upkeepRate=10) -> REST emit(radius=3.5) demonstrating FlowKind.PULSE",
    domain: "spatial",
    group: "spatial-v1",
    technique: "IN(heat) -> LIF(80) -> projectile(PULSE) --REST--> emit(3.5m)",
    featured: true,
    graph: buildV1FireballPulseGraph,
  },
  {
    id: "v1-flamethrower-continuous",
    kind: "use case",
    title: "v1 Flamethrower (CONTINUOUS)",
    what: "IN(heat) -> projectile(speed=14, upkeepRate=0) streaming FlowKind.CONTINUOUS on the exact same projectile concept",
    domain: "spatial",
    group: "spatial-v1",
    technique: "IN(heat) -> projectile(upkeepRate=0, FlowKind.CONTINUOUS)",
    featured: true,
    graph: () =>
      makeBeamOrFlamethrowerGraph({
        id: "gallery:v1-flamethrower-continuous",
        mode: "projectile",
        entryMeasure: "heat",
        measure: "heat",
        projectile: {
          speed: 14,
          upkeepRate: 0,
          duration: 1.8,
          gravity: 0,
          radius: 0.3,
        },
      }),
  },
  {
    id: "v1-orbiting-ice-fireball",
    kind: "use case",
    title: "v1 Orbiting Ice Fireball",
    what: "Fireball carrier driving a FLOW orbiting frost satellite (periodic orbitMode=1 -> emit frost) plus REST fire detonation",
    domain: "spatial",
    group: "spatial-v1",
    technique: "heat projectile --FLOW--> APSP(heat->mana->frost) periodic(orbitMode=1) + REST blast",
    featured: true,
    graph: () =>
      makeOrbitGraph({
        id: "gallery:v1-orbiting-ice-fireball",
        entryMeasure: "heat",
        carrierMeasure: "heat",
        orbitMeasure: "frost",
        pulseThreshold: 80,
        carrier: { speed: 12, upkeepRate: 16, duration: 2.6, gravity: 0.05, radius: 0.16 },
        orbitWeight: 0.5,
        orbitRadius: 2.0,
        angularSpeed: 4.0,
        orbitRate: 28,
        orbitCooldown: 0.25,
        satelliteEffects: [eff("frost", 1)],
        satelliteRadius: 1.3,
        endEffects: [eff("heat", 0.75), eff("kinetic", 0.25)],
        endRadius: 3.5,
      }),
  },
  {
    id: "v1-reversible-arcane-shield",
    kind: "use case",
    title: "v1 Reversible Arcane Shield",
    what: "modulate(shield, upkeepRate=12, shatterRatio=0.6) unsealing remaining energy into a REST kinetic shatter counter-nova",
    domain: "spatial",
    group: "spatial-v1",
    technique: "modulate(SHIELD, upkeepRate=12, shatterRatio=0.6) --REST--> kinetic counter-nova",
    featured: true,
    graph: () =>
      makeModulateGraph({
        id: "gallery:v1-reversible-arcane-shield",
        entryMeasure: "mana",
        measure: "shield",
        kind: MOD_KIND.SHIELD,
        radius: 3.2,
        strength: 1.0,
        upkeepRate: 12,
        shatterRatio: 0.6,
        recoil: [eff("kinetic", 0.75), harmEff(0.25)],
        recoilRadius: 3.8,
      }),
  },
  {
    id: "v1-healing-aura-bolt",
    kind: "use case",
    title: "v1 Healing Aura Bolt",
    what: "Slow healing projectile emitting a continuous FLOW healing aura in flight plus a REST healing burst on closure",
    domain: "spatial",
    group: "spatial-v1",
    technique: "healing projectile --FLOW--> continuous emit(healing) + REST healing burst",
    featured: true,
    graph: () =>
      makeBoltGraph({
        id: "gallery:v1-healing-aura-bolt",
        entryMeasure: "healing",
        carrierMeasure: "healing",
        pulseThreshold: 60,
        speed: 10,
        upkeepRate: 16,
        duration: 2.6,
        gravity: 0,
        radius: 0.14,
        trail: {
          effects: [eff("healing", 1)],
          weight: 0.5,
          radius: 3.5,
          falloff: 0.4,
        },
        endBurst: {
          effects: [eff("healing", 1)],
          radius: 4.0,
          falloff: 0.4,
        },
      }),
  },
  {
    id: "v1-frostfire-wet-sensor",
    kind: "use case",
    title: "v1 Frostfire Wet Sensor",
    what: "Water douse paired with sensor(WET) routing MATCH into a frost/electricity crit and REST into a heat/frost fallback",
    domain: "spatial",
    group: "spatial-v1",
    technique: "liquid douse + sensor(WET) -> MATCH frost+electricity crit / REST fallback diamond",
    featured: true,
    graph: buildV1FrostfireWetSensorGraph,
  },

  // ---- Classic 16 Spatial / RPG / Wand Use Cases ----
  {
    id: "heal-over-time",
    kind: "use case",
    title: "heal-over-time",
    what: "healing around the caster for 5 s",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeCircleGraph({
        id: "gallery:heal-over-time",
        entryMeasure: "healing",
        effects: [eff("healing", 1)],
        radius: 3,
        upkeepRate: 20,
        falloff: 0,
      }),
  },
  {
    id: "haste-aura",
    kind: "use case",
    title: "haste-aura",
    what: "allies nearby act faster for 6 s",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeModulateGraph({
        id: "gallery:haste-aura",
        kind: MOD_KIND.HASTE,
        measure: "mana",
        radius: 4,
        strength: 0.6,
        upkeepRate: 18,
      }),
  },
  {
    id: "slow-field",
    kind: "use case",
    title: "slow-field",
    what: "a field ahead that slows whatever is in it",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeModulateGraph({
        id: "gallery:slow-field",
        kind: MOD_KIND.HASTE,
        measure: "frost",
        radius: 3,
        strength: -0.6,
        upkeepRate: 18,
        carrier: { speed: 8, duration: 0.6, gravity: 0.3, radius: 0.2 },
      }),
  },
  {
    id: "stone-wall",
    kind: "use case",
    title: "stone-wall",
    what: "an arc of rock raised ahead",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeBoltGraph({
        id: "gallery:stone-wall",
        carrierMeasure: "solid",
        speed: 6,
        duration: 0.5,
        count: 5,
        spread: 0.5,
        gravity: 0,
        radius: 0.12,
        effects: [eff("solid", 1)],
        burstRadius: 0.6,
      }),
  },
  {
    id: "flood",
    kind: "use case",
    title: "flood",
    what: "water poured out ahead for 3 s",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeCircleGraph({
        id: "gallery:flood",
        entryMeasure: "liquid",
        effects: [eff("liquid", 1)],
        radius: 2.5,
        upkeepRate: 30,
        falloff: 1,
        lob: { speed: 8, duration: 0.6, gravity: 0.3, radius: 0.2, carrierMeasure: "liquid" },
      }),
  },
  {
    id: "freeze",
    kind: "use case",
    title: "freeze",
    what: "everything ahead is chilled hard",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeCircleGraph({
        id: "gallery:freeze",
        entryMeasure: "frost",
        effects: [eff("frost", 1)],
        radius: 4,
        upkeepRate: 45,
        falloff: 0.5,
        lob: { speed: 8, duration: 0.6, gravity: 0.3, radius: 0.2, carrierMeasure: "frost" },
      }),
  },
  {
    id: "chain-lightning",
    kind: "use case",
    title: "chain-lightning",
    what: "a bolt that seeks creatures and passes through three of them",
    domain: "spatial",
    group: "spatial",
    preset: "off-target",
    graph: () =>
      makeBoltGraph({
        id: "gallery:chain-lightning",
        entryMeasure: "electricity",
        carrierMeasure: "electricity",
        speed: 30,
        duration: 1.5,
        gravity: 0,
        pierce: 3,
        homing: 4,
        upkeepRate: 6,
        contactHit: { effects: [eff("electricity", 1)], radius: 1.1 },
        pierceSelfLoop: { weight: 0.85 },
        endBurst: { effects: [eff("electricity", 1)], radius: 1.0 },
      }),
  },
  {
    id: "meteor-storm",
    kind: "use case",
    title: "meteor-storm",
    what: "heavy rocks rain down across the field ahead, every half second for 3 s (2-stage Graph)",
    domain: "spatial",
    group: "spatial",
    graph: buildMeteorStormGraph,
  },
  {
    id: "proximity-mine",
    kind: "use case",
    title: "proximity-mine",
    what: "a mine thrown ahead that explodes when something moves near it (2-stage Graph)",
    domain: "spatial",
    group: "spatial",
    graph: buildProximityMineGraph,
  },
  {
    id: "summon-ally",
    kind: "use case",
    title: "summon-ally",
    what: "a creature appears beside the caster",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeCircleGraph({
        id: "gallery:summon-ally",
        entryMeasure: "creature",
        effects: [eff("creature", 1)],
        radius: 1.0,
        upkeepRate: 0,
        falloff: 1,
      }),
  },
  {
    id: "earthquake",
    kind: "use case",
    title: "earthquake",
    what: "the ground ahead shakes and cracks for 3 s",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeCircleGraph({
        id: "gallery:earthquake",
        effects: [harmEff(0.6), eff("kinetic", 0.4)],
        radius: 6.0,
        upkeepRate: 30,
        falloff: 0.5,
        dirMode: DIR_MODE.UPWARD,
        lob: { speed: 12, duration: 0.6, gravity: 0.3, radius: 0.2 },
      }),
  },
  {
    id: "delayed-blast",
    kind: "use case",
    title: "delayed-blast",
    what: "a charge placed ahead explodes after 2 s (2-stage Graph)",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeDelayGraph({
        id: "gallery:delayed-blast",
        duration: 2.0,
        radius: 1.0,
        carrier: { speed: 8, duration: 0.6, gravity: 0.3, radius: 0.2 },
        effects: [harmEff(0.5), eff("kinetic", 0.3), eff("heat", 0.2)],
        burstRadius: 3.5,
      }),
  },
  {
    id: "missile-swarm",
    kind: "use case",
    title: "missile-swarm",
    what: "six homing missiles that seek the nearest creatures",
    domain: "spatial",
    group: "spatial",
    preset: "off-target",
    graph: () =>
      makeBoltGraph({
        id: "gallery:missile-swarm",
        speed: 15,
        duration: 3.0,
        count: 6,
        spread: 0.6,
        gravity: 0,
        homing: 3,
        contactHit: {
          effects: [eff("kinetic", 0.6), harmEff(0.4)],
          radius: 1.5,
          dirMode: DIR_MODE.RADIAL,
        },
        endBurst: {
          effects: [eff("kinetic", 0.6), harmEff(0.4)],
          radius: 1.5,
          dirMode: DIR_MODE.RADIAL,
        },
      }),
  },
  {
    id: "gravity-well",
    kind: "use case",
    title: "gravity-well",
    what: "heavy gravity ahead that pulls things in",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeModulateGraph({
        id: "gallery:gravity-well",
        kind: MOD_KIND.GRAVITY,
        radius: 4.0,
        strength: 0.5,
        upkeepRate: 22,
        carrier: { speed: 10, duration: 0.6, gravity: 0.3, radius: 0.2 },
        companionEffects: [eff("kinetic", 1, { sign: -1, dirMode: DIR_MODE.RADIAL })],
        companionWeight: 0.5,
        companionRadius: 4.0,
        companionUpkeepRate: 22,
      }),
  },
  {
    id: "fear-shout",
    kind: "use case",
    title: "fear-shout",
    what: "a frightening shout in a cone ahead",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeCircleGraph({
        id: "gallery:fear-shout",
        entryMeasure: "fear",
        effects: [eff("fear", 1)],
        radius: 13.5,
        length: 13.5,
        shape: SHAPE.CONE,
        upkeepRate: 0,
        falloff: 1,
        dirMode: DIR_MODE.FORWARD,
      }),
  },
  {
    id: "poison-cloud",
    kind: "use case",
    title: "poison-cloud",
    what: "a lingering toxic cloud thrown ahead",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeCircleGraph({
        id: "gallery:poison-cloud",
        entryMeasure: "poison",
        effects: [eff("poison", 1)],
        radius: 3.0,
        upkeepRate: 22,
        falloff: 0,
        lob: { speed: 8, duration: 0.6, gravity: 0.3, radius: 0.2, carrierMeasure: "poison" },
      }),
  },

  // ---- 5 Shaped-Scope & Multi-Hop Spatial Showcases (Legacy 0013) ----
  {
    id: "laser-beam",
    kind: "use case",
    title: "laser-beam",
    what: "a scorching line-scoped beam cutting straight ahead",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeBeamOrFlamethrowerGraph({
        id: "gallery:laser-beam",
        mode: "emit",
        entryMeasure: "heat",
        effects: [eff("heat", 0.6), eff("radiance", 0.25), eff("kinetic", 0.15)],
        emit: {
          shape: SHAPE.LINE,
          length: 14,
          radius: 1.1,
          falloff: 0.5,
          upkeepRate: 55,
          dirMode: DIR_MODE.FORWARD,
        },
      }),
  },
  {
    id: "flame-wall",
    kind: "use case",
    title: "flame-wall",
    what: "a blazing slab barrier raised across the caster's forward line",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeCircleGraph({
        id: "gallery:flame-wall",
        effects: [eff("heat", 0.7), eff("solid", 0.3)],
        radius: 4.0,
        length: 4.0,
        shape: SHAPE.WALL,
        upkeepRate: 25,
        falloff: 0.5,
        lob: { speed: 9, duration: 0.6, gravity: 0.3, radius: 0.2 },
      }),
  },
  {
    id: "shock-ring",
    kind: "use case",
    title: "shock-ring",
    what: "an expanding hollow shockwave ring (shell shape + growth)",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeCircleGraph({
        id: "gallery:shock-ring",
        effects: [eff("kinetic", 0.65), harmEff(0.35)],
        radius: 1.2,
        shape: SHAPE.SHELL,
        growth: 5.0,
        upkeepRate: 40,
        falloff: 0.5,
        dirMode: DIR_MODE.RADIAL,
        lob: { speed: 10, duration: 0.6, gravity: 0.3, radius: 0.2 },
      }),
  },
  {
    id: "cyclone-vortex",
    kind: "use case",
    title: "cyclone-vortex",
    what: "a spinning low-gravity cyclone (vortex emission + light gravity)",
    domain: "spatial",
    group: "spatial",
    graph: () =>
      makeModulateGraph({
        id: "gallery:cyclone-vortex",
        kind: MOD_KIND.GRAVITY,
        radius: 4.5,
        strength: -0.45,
        upkeepRate: 24,
        carrier: { speed: 10, duration: 0.6, gravity: 0.3, radius: 0.2 },
        companionEffects: [eff("kinetic", 0.8), eff("heat", 0.2)],
        companionWeight: 0.55,
        companionRadius: 4.5,
        companionUpkeepRate: 24,
      }),
  },
  {
    id: "single-spell-chain",
    kind: "use case",
    title: "single-spell-chain",
    what: "a 4-hop zig-zag ricochet and burst chain orchestrated in one modular Graph",
    domain: "spatial",
    group: "spatial",
    graph: buildSingleSpellChainGraph,
  },

  // ---- 6 Native 0D Social Network Spells ----
  {
    id: "social-rumor-wave",
    kind: "social & occult (0D)",
    title: "social-rumor-wave",
    what: "two viral rumor threads fan out from the Tavern across high-trust ties, spiking fear at the end",
    domain: "social",
    group: "social",
    preset: "tavern",
    graph: () =>
      makeSocialGraph({
        id: "gallery:social-rumor-wave",
        entryMeasure: "attention",
        carrierMeasure: "rumor",
        hops: 4,
        hopDelay: 0.45,
        minWeight: 0.25,
        echo: 0.35,
        scopeMode: THREAD_SCOPE.HOPS,
        contactEffects: [eff("rumor", 0.6), eff("attention", 0.4)],
        endEffects: [eff("fear", 0.55), eff("trust", 0.45, { sign: -1 })],
      }),
  },
  {
    id: "social-stealth-leak",
    kind: "social & occult (0D)",
    title: "social-stealth-leak",
    what: "a covert underground whisper that skirts Watchmen and censors to erode Court reputation",
    domain: "social",
    group: "social",
    preset: "whisper",
    graph: () =>
      makeSocialGraph({
        id: "gallery:social-stealth-leak",
        entryMeasure: "attention",
        carrierMeasure: "rumor",
        hops: 5,
        hopDelay: 0.4,
        minWeight: 0.2,
        stealth: 0.9,
        bias: -0.7,
        scopeMode: THREAD_SCOPE.FACTION,
        contactEffects: [eff("rumor", 0.5), eff("reputation", 0.5, { sign: -1 })],
        endEffects: [eff("trust", 0.6, { sign: -1 }), eff("attention", 0.4)],
      }),
  },
  {
    id: "social-faction-rally",
    kind: "social & occult (0D)",
    title: "social-faction-rally",
    what: "an amplified Court proclamation boosting trust, reputation and influence inside the faction",
    domain: "social",
    group: "social",
    preset: "herald",
    graph: () =>
      makeSocialGraph({
        id: "gallery:social-faction-rally",
        mode: "modulate",
        entryMeasure: "attention",
        carrierMeasure: "influence",
        modKind: MOD_KIND.AMPLIFY,
        modStrength: 0.7,
        modWeight: 0.35,
        endEffects: [
          eff("trust", 0.45),
          eff("reputation", 0.35),
          eff("fear", 0.2, { sign: -1 }),
        ],
      }),
  },
  {
    id: "social-city-blackout",
    kind: "social & occult (0D)",
    title: "social-city-blackout",
    what: "broadcast censorship silencing the entire social network",
    domain: "social",
    group: "social",
    preset: "captain",
    graph: () =>
      makeSocialGraph({
        id: "gallery:social-city-blackout",
        mode: "modulate",
        entryMeasure: "influence",
        carrierMeasure: "influence",
        modKind: MOD_KIND.SILENCE,
        modStrength: 0.9,
        modUpkeepRate: 14,
        sensorRadius: 8.0,
      }),
  },
  {
    id: "social-panic-crackdown",
    kind: "social & occult (0D)",
    title: "social-panic-crackdown",
    what: "reactive Watch sensor: detects rising rumor within 2 hops and enforces silence + influence surge",
    domain: "social",
    group: "social",
    preset: "captain",
    graph: () =>
      makeSocialGraph({
        id: "gallery:social-panic-crackdown",
        mode: "sensor",
        entryMeasure: "influence",
        sensorThreshold: 12,
        sensorRadius: 2.0,
        modKind: MOD_KIND.SILENCE,
        modStrength: 0.85,
        modWeight: 0.55,
        endEffects: [eff("influence", 0.55), eff("fear", 0.45, { sign: -1 })],
      }),
  },
  {
    id: "social-dual-scandal",
    kind: "social & occult (0D)",
    title: "social-dual-scandal",
    what: "two rumor threads diverge and converge on a leaky LIF coincidence gate, triggering reputation collapse",
    domain: "social",
    group: "social",
    preset: "tavern",
    graph: () =>
      makeCoincidenceGraph({
        id: "gallery:social-dual-scandal",
        sources: [
          {
            name: "faction_pos",
            measure: "rumor",
            carrier: {
              kind: "thread",
              hops: 2,
              hopDelay: 0.4,
              minWeight: 0.3,
              bias: 0.6,
              scopeMode: THREAD_SCOPE.HOPS,
            },
          },
          {
            name: "faction_neg",
            measure: "rumor",
            carrier: {
              kind: "thread",
              hops: 2,
              hopDelay: 0.4,
              minWeight: 0.3,
              bias: -0.6,
              scopeMode: THREAD_SCOPE.HOPS,
            },
          },
        ],
        gateMeasure: "rumor",
        threshold: 40,
        leak: 0.4,
        effects: [
          eff("reputation", 0.5, { sign: -1 }),
          eff("rumor", 0.3),
          eff("fear", 0.2),
        ],
        burstRadius: 2.0,
      }),
  },

  // ---- 5 Native 0D Occult Sympathetic-Causality Spells ----
  {
    id: "occult-bloodline-hex",
    kind: "social & occult (0D)",
    title: "occult-bloodline-hex",
    what: "a concealed ritual thread travels House Ashford's bloodline ties, spreading omens and draining vitality",
    domain: "occult",
    group: "occult",
    preset: "chalice",
    graph: () =>
      makeOccultGraph({
        id: "gallery:occult-bloodline-hex",
        entryMeasure: "spirit",
        carrierMeasure: "omen",
        hops: 4,
        hopDelay: 0.4,
        minWeight: 0.2,
        stealth: 0.55,
        echo: 0.5,
        scopeMode: THREAD_SCOPE.BLOODLINE,
        contactEffects: [eff("omen", 0.5), eff("corruption", 0.5)],
        endEffects: [eff("corruption", 0.55), eff("vitality", 0.45, { sign: -1 })],
      }),
  },
  {
    id: "occult-covenant-ward",
    kind: "social & occult (0D)",
    title: "occult-covenant-ward",
    what: "raises protective ward-seals across Circle 2 and purifies lingering corruption",
    domain: "occult",
    group: "occult",
    preset: "altar",
    graph: () =>
      makeOccultGraph({
        id: "gallery:occult-covenant-ward",
        mode: "modulate",
        entryMeasure: "spirit",
        carrierMeasure: "spirit",
        modKind: MOD_KIND.WARD_SEAL,
        modStrength: 0.85,
        modWeight: 0.5,
        endEffects: [eff("corruption", 0.6, { sign: -1 }), eff("vitality", 0.4)],
      }),
  },
  {
    id: "occult-omen-divination",
    kind: "social & occult (0D)",
    title: "occult-omen-divination",
    what: "divination sensor watching the Mirror of Ash: whenever omens cross threshold, resonates spirit across the covenant",
    domain: "occult",
    group: "occult",
    preset: "mirror",
    graph: () =>
      makeOccultGraph({
        id: "gallery:occult-omen-divination",
        mode: "sensor",
        entryMeasure: "spirit",
        sensorThreshold: 6,
        sensorRadius: 2.0,
        endEffects: [eff("spirit", 0.55), eff("resonance", 0.45)],
      }),
  },
  {
    id: "occult-chaotic-relic-drift",
    kind: "social & occult (0D)",
    title: "occult-chaotic-relic-drift",
    what: "hex-drift threads leap unpredictably between resonant relics while concealing the terminal locus",
    domain: "occult",
    group: "occult",
    preset: "altar",
    graph: () =>
      makeOccultGraph({
        id: "gallery:occult-chaotic-relic-drift",
        entryMeasure: "spirit",
        carrierMeasure: "resonance",
        hops: 4,
        hopDelay: 0.35,
        minWeight: 0.15,
        bias: 0.9,
        echo: 0.6,
        scopeMode: THREAD_SCOPE.DIRECT,
        contactEffects: [eff("resonance", 0.55), eff("omen", 0.45)],
        modKind: MOD_KIND.CONCEAL,
        modStrength: 0.6,
      }),
  },
  {
    id: "occult-fate-convergence",
    kind: "social & occult (0D)",
    title: "occult-fate-convergence",
    what: "two ritual threads traverse the sanctum and converge on a leaky LIF gate for a spirit surge",
    domain: "occult",
    group: "occult",
    preset: "chalice",
    graph: () =>
      makeCoincidenceGraph({
        id: "gallery:occult-fate-convergence",
        sources: [
          {
            name: "rite_a",
            measure: "spirit",
            carrier: {
              kind: "thread",
              hops: 2,
              hopDelay: 0.35,
              minWeight: 0.2,
              echo: 0.6,
              scopeMode: THREAD_SCOPE.BLOODLINE,
            },
          },
          {
            name: "rite_b",
            measure: "omen",
            carrier: {
              kind: "thread",
              hops: 2,
              hopDelay: 0.35,
              minWeight: 0.2,
              echo: 0.6,
              scopeMode: THREAD_SCOPE.BLOODLINE,
            },
          },
        ],
        gateMeasure: "spirit",
        threshold: 35,
        leak: 0.35,
        effects: [
          eff("spirit", 0.5),
          eff("resonance", 0.3),
          eff("vitality", 0.2),
        ],
        burstRadius: 2.5,
      }),
  },
];
