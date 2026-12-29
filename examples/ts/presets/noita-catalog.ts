/**
 * Complete OGMR v1.0.0 Noita Spell Catalogue (`examples/ts/presets/noita-catalog.ts`).
 *
 * Implements all 338 catalog Noita spells across all 8 Noita wiki spell types
 * (complementing the 35 handcrafted flagships and 16 multi-spell God-Wands in
 * `examples/ts/presets/noita.ts` for 389 total Noita presets) directly as canonical
 * `ogmr-graph/1.0.0` documents over `ogmr.sandbox.v1` using the 17 declarative
 * builders in `examples/ts/presets/builders.ts`.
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
  isSubgraphDoc,
  makeBoltGraph,
  makeBoltSubgraph,
  makeBounceGraph,
  makeCircleGraph,
  makeCloudGraph,
  makeConceptNode,
  makeCurseGraph,
  makeDelayGraph,
  makeEntryNode,
  makeExplosionGraph,
  makeFormationGraph,
  makeMaterialSplashGraph,
  makeModulateGraph,
  makeOrbitGraph,
  makeRelayGraph,
  makeSeaGraph,
  makeSpellsToGraph,
  makeSubgraph,
  makeTargetSenseGraph,
  makeThrowerGraph,
  makeTouchOfGraph,
  makeTransmuteGraph,
  multiInstanceGraph,
  type BoltOptions,
  type EmitEffect,
} from "./builders.ts";
import {
  DIR_MODE,
  MOD_KIND,
  PATH_MODE,
  SENSOR_KIND,
  SHAPE,
  delayParams,
  emitParams,
  modulateParams,
  periodicParams,
  projectileParams,
  sensorParams,
  type EmitParamInput,
  type SandboxMeasureName,
} from "./lexicon.ts";
import type {
  NoitaGroup,
  NoitaType,
  PresetEntry,
  V1ChannelDoc,
  V1GraphDoc,
  V1NodeDoc,
  V1SubgraphDoc,
} from "./types.ts";

/* ========================================================================= */
/* Measure & Effect Shortcuts (Mapped 1:1 onto `ogmr.sandbox.v1`)            */
/* ========================================================================= */

const kin = (w = 1, opts?: EmitParamInput): EmitEffect => eff("kinetic", w, opts);
const heat = (w = 1, opts?: EmitParamInput): EmitEffect => eff("heat", w, opts);
const harm = (w = 1, opts?: EmitParamInput): EmitEffect => harmEff(w, opts);
const rad = (w = 1, opts?: EmitParamInput): EmitEffect => eff("radiance", w, opts);
const solid = (w = 1, opts?: EmitParamInput): EmitEffect => eff("solid", w, opts);
const liquid = (w = 1, opts?: EmitParamInput): EmitEffect => eff("liquid", w, opts);
const granular = (w = 1, opts?: EmitParamInput): EmitEffect => eff("granular", w, opts);
const creature = (w = 1, opts?: EmitParamInput): EmitEffect => eff("creature", w, opts);
const elec = (w = 1, opts?: EmitParamInput): EmitEffect => eff("electricity", w, opts);
const freeze = (w = 1, opts?: EmitParamInput): EmitEffect => eff("frost", w, opts);
const poison = (w = 1, opts?: EmitParamInput): EmitEffect => eff("poison", w, opts);
const toxic = (w = 1, opts?: EmitParamInput): EmitEffect => eff("poison", w, opts);
const healing = (w = 1, opts?: EmitParamInput): EmitEffect => eff("healing", w, opts);
const curse = (w = 1, opts?: EmitParamInput): EmitEffect => eff("curse", w, opts);
const charm = (w = 1, opts?: EmitParamInput): EmitEffect => eff("influence", w, opts);
const poly = (w = 1, opts?: EmitParamInput): EmitEffect => eff("transmute", w, opts);
const tele = (w = 1, opts?: EmitParamInput): EmitEffect => eff("teleport", w, opts);
const shield = (w = 1, opts?: EmitParamInput): EmitEffect => eff("shield", w, opts);
const vision = (w = 1, opts?: EmitParamInput): EmitEffect => eff("radiance", w, opts);
const transmute = (w = 1, opts?: EmitParamInput): EmitEffect => eff("transmute", w, opts);
const convSpell = (w = 1, opts?: EmitParamInput): EmitEffect => eff("transmute", w, opts);
const oil = (w = 1, opts?: EmitParamInput): EmitEffect => eff("oil", w, opts);
const blood = (w = 1, opts?: EmitParamInput): EmitEffect => eff("blood", w, opts);
const alcohol = (w = 1, opts?: EmitParamInput): EmitEffect => eff("alcohol", w, opts);
const acid = (w = 1, opts?: EmitParamInput): EmitEffect => eff("acid", w, opts);
const slime = (w = 1, opts?: EmitParamInput): EmitEffect => eff("slime", w, opts);
const glue = (w = 1, opts?: EmitParamInput): EmitEffect => eff("slime", w, opts);
const lava = (w = 1, opts?: EmitParamInput): EmitEffect => eff("lava", w, opts);
const gunpowder = (w = 1, opts?: EmitParamInput): EmitEffect => eff("granular", w, opts);
const smoke = (w = 1, opts?: EmitParamInput): EmitEffect => eff("heat", w, opts);
const swamp = (w = 1, opts?: EmitParamInput): EmitEffect => eff("liquid", w, opts);

const slug = (name: string): string =>
  name
    .toLowerCase()
    .replace(/\?/g, "-q")
    .replace(/[^a-z0-9]+/g, "-")
    .replace(/^-+|-+$/g, "");

/* ========================================================================= */
/* Compact Declarative v1.0 Graph Helpers                                    */
/* ========================================================================= */

interface BoltSpec {
  speed?: number;
  dur?: number;
  count?: number;
  spread?: number;
  yaw?: number;
  pitch?: number;
  body?: number;
  gravity?: number;
  bounce?: number;
  pierce?: number;
  homing?: number;
  pathMode?: number;
  upkeepRate?: number;
  carrierMeasure?: SandboxMeasureName;
  radius?: number;
  falloff?: number;
  effects?: readonly EmitEffect[];
  dirMode?: number;
  trail?: { effects: readonly EmitEffect[]; radius?: number; weight?: number };
  contactHit?: boolean;
  pierceLoop?: boolean;
}

function boltOptsFromSpec(s: BoltSpec): BoltOptions {
  const effects = s.effects ?? [kin(0.6), harm(0.4)];
  const r = s.radius ?? 0.8;
  const f = s.falloff ?? 1;
  return {
    carrierMeasure: s.carrierMeasure ?? "mana",
    speed: s.speed ?? 32,
    duration: s.dur ?? 1.2,
    count: s.count ?? 1,
    spread: s.spread ?? 0,
    yaw: s.yaw ?? 0,
    pitch: s.pitch ?? 0,
    radius: s.body ?? 0.08,
    gravity: s.gravity ?? 0.1,
    bounce: s.bounce ?? 0,
    pierce: s.pierce ?? 0,
    homing: s.homing ?? 0,
    pathMode: s.pathMode ?? PATH_MODE.BALLISTIC,
    upkeepRate: s.upkeepRate ?? (s.trail ? 14 : 6),
    ...(s.trail
      ? {
          trail: {
            effects: s.trail.effects,
            weight: s.trail.weight ?? 0.25,
            radius: s.trail.radius ?? 0.8,
            falloff: 1,
          },
        }
      : {}),
    ...(s.contactHit
      ? {
          contactHit: {
            effects,
            radius: r,
            falloff: f,
            dirMode: s.dirMode ?? DIR_MODE.RADIAL,
          },
        }
      : {}),
    ...(s.pierceLoop ? { pierceSelfLoop: { weight: 0.78 } } : {}),
    endBurst: {
      effects,
      radius: r,
      falloff: f,
      dirMode: s.dirMode ?? DIR_MODE.RADIAL,
    },
  };
}

const bolt = (s: BoltSpec): V1GraphDoc => makeBoltGraph(boltOptsFromSpec(s));

const relay = (
  carrier: BoltSpec,
  triggerOn: "contact" | "expire" | "rest",
  payload?: BoltSpec | readonly EmitEffect[] | V1SubgraphDoc,
): V1GraphDoc => {
  const cOpts = boltOptsFromSpec(carrier);
  if (!payload) {
    return makeRelayGraph({ carrier: cOpts, triggerOn });
  }
  if (Array.isArray(payload)) {
    return makeRelayGraph({ carrier: cOpts, triggerOn, payload });
  }
  if (isSubgraphDoc(payload)) {
    return makeRelayGraph({ carrier: cOpts, triggerOn, payload });
  }
  return makeRelayGraph({
    carrier: cOpts,
    triggerOn,
    payload: boltOptsFromSpec(payload as BoltSpec),
  });
};

const beam = (
  effects: readonly EmitEffect[],
  length: number,
  radius: number,
  upkeepRate = 0,
  shape: number = SHAPE.LINE,
  falloff = 0.3,
  dirMode: number = DIR_MODE.FORWARD,
): V1GraphDoc =>
  makeCircleGraph({
    effects,
    radius,
    length,
    shape,
    upkeepRate,
    falloff,
    dirMode,
  });

function makePeriodicEmitterSubgraph(
  id: string,
  cooldown: number,
  radius: number,
  sweepRate: number,
  effects: readonly EmitEffect[],
  emitOpts: { radius: number; shape?: number; length?: number; falloff?: number },
): V1SubgraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("mana", { name: "in" }),
    makeConceptNode(
      "periodic",
      "mana",
      "periodic",
      periodicParams({ rate: 30, cooldown, radius, sweepRate, orbitMode: 0 }),
    ),
  ];
  const channels: V1ChannelDoc[] = [{ from: "in", to: "periodic", weight: 1 }];
  const ws = dyadicWeights(
    effects.map((e) => e.weight ?? 1),
    1,
  );
  for (let i = 0; i < effects.length; i++) {
    const e = effects[i]!;
    const w = ws[i]!;
    if (w <= 0) continue;
    const params = emitParams({
      radius: emitOpts.radius,
      shape: emitOpts.shape ?? SHAPE.SPHERE,
      length: emitOpts.length ?? 0,
      falloff: emitOpts.falloff ?? 0.4,
      sign: e.sign ?? 1,
    });
    nodes.push(makeConceptNode(`em_${i}`, e.measure, "emit", params));
    nodes.push(makeConceptNode(`er_${i}`, e.measure, "emit", params));
    channels.push({ from: "periodic", to: `em_${i}`, exit: "match", weight: w });
    channels.push({ from: "periodic", to: `er_${i}`, exit: "rest", weight: w });
  }
  return makeSubgraph(nodes, channels, { id });
}

function carrierToPeriodicGraph(
  carrier: BoltSpec,
  exit: "flow" | "rest",
  cooldown: number,
  sweepRate: number,
  effects: readonly EmitEffect[],
  emitOpts: { radius: number; shape?: number; length?: number; falloff?: number },
): V1GraphDoc {
  const baseOpts = boltOptsFromSpec(carrier);
  const carrierSub = makeBoltSubgraph({
    ...baseOpts,
    subgraphName: "carrier",
    ...(exit === "rest" ? { endBurst: undefined, suppressDefaultBurst: true } : {}),
  });
  const perSub = makePeriodicEmitterSubgraph(
    "periodic_stage",
    cooldown,
    1.5,
    sweepRate,
    effects,
    emitOpts,
  );
  return chainSubgraphs([
    {
      subgraphName: "carrier",
      subgraph: carrierSub,
      instanceName: "carrier",
      exit,
      weight: exit === "flow" ? 0.75 : 1,
    },
    { subgraphName: "periodic_stage", subgraph: perSub, instanceName: "periodic" },
  ]);
}

function makeCrateMineGraph(
  speed: number,
  body: number,
  senseRadius: number,
  blastRadius: number,
): V1GraphDoc {
  const [wBox, wRelay] = dyadicBudgetPair(0.15, 1);
  const lobSub = makeBoltSubgraph({
    subgraphName: "crate_lob",
    speed,
    duration: 0.45,
    gravity: 0.9,
    radius: body,
    endBurst: {
      effects: [solid(0.5), gunpowder(0.5)],
      weight: wBox,
      radius: 1.0,
      falloff: 0.5,
    },
  });
  const [wHeat, wHarm, wKin] = dyadicWeights([0.45, 0.35, 0.2], 1);
  const mineSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "sensor",
        "kinetic",
        "sensor",
        sensorParams({
          kind: SENSOR_KIND.PROXIMITY,
          radius: senseRadius,
          threshold: 6,
          holdMode: 1,
          gain: 1,
        }),
      ),
      makeConceptNode("bm_h", "heat", "emit", emitParams({ radius: blastRadius, falloff: 1.3 })),
      makeConceptNode("bm_c", "cohesion", "emit", emitParams({ radius: blastRadius, falloff: 1.3, sign: -1 })),
      makeConceptNode("bm_k", "kinetic", "emit", emitParams({ radius: blastRadius, falloff: 1.3 })),
      makeConceptNode("br_h", "heat", "emit", emitParams({ radius: blastRadius, falloff: 1.3 })),
      makeConceptNode("br_c", "cohesion", "emit", emitParams({ radius: blastRadius, falloff: 1.3, sign: -1 })),
      makeConceptNode("br_k", "kinetic", "emit", emitParams({ radius: blastRadius, falloff: 1.3 })),
    ],
    [
      { from: "in", to: "sensor", weight: 1 },
      { from: "sensor", to: "bm_h", exit: "match", weight: wHeat! },
      { from: "sensor", to: "bm_c", exit: "match", weight: wHarm! },
      { from: "sensor", to: "bm_k", exit: "match", weight: wKin! },
      { from: "sensor", to: "br_h", exit: "rest", weight: wHeat! },
      { from: "sensor", to: "br_c", exit: "rest", weight: wHarm! },
      { from: "sensor", to: "br_k", exit: "rest", weight: wKin! },
    ],
    { id: "crate_mine" },
  );
  return chainSubgraphs([
    { subgraphName: "crate_lob", subgraph: lobSub, instanceName: "lob", exit: "rest", weight: wRelay },
    { subgraphName: "crate_mine", subgraph: mineSub, instanceName: "mine" },
  ]);
}

function makeSubClusterGraph(
  carrier: BoltSpec,
  sub: BoltSpec,
  carrierBurstWeight = 0,
): V1GraphDoc {
  const [wBurst, wRelay] =
    carrierBurstWeight > 0 ? dyadicBudgetPair(carrierBurstWeight, 1) : [0, 1];
  const carrierSub = makeBoltSubgraph({
    ...boltOptsFromSpec(carrier),
    subgraphName: "cluster_carrier",
    suppressDefaultBurst: wBurst <= 0,
    ...(wBurst > 0
      ? {
          endBurst: {
            effects: carrier.effects ?? [harm(0.5), kin(0.5)],
            weight: wBurst,
            radius: carrier.radius ?? 2.0,
            falloff: 1.2,
          },
        }
      : { endBurst: undefined }),
  });
  const subSub = makeBoltSubgraph({ ...boltOptsFromSpec(sub), subgraphName: "cluster_sub" });
  return chainSubgraphs([
    { subgraphName: "cluster_carrier", subgraph: carrierSub, instanceName: "carrier", exit: "rest", weight: wRelay },
    { subgraphName: "cluster_sub", subgraph: subSub, instanceName: "sub" },
  ]);
}

const entry = (
  noitaName: string,
  noitaType: NoitaType,
  group: NoitaGroup,
  technique: string,
  what: string,
  graph: () => V1GraphDoc,
  opts: { id?: string; aim?: string; featured?: boolean } = {},
): PresetEntry => ({
  id: opts.id ?? `noita:${slug(noitaName)}`,
  kind: `noita:${group}`,
  title: noitaName,
  what,
  domain: "spatial",
  group,
  noitaType,
  noita: [noitaName],
  technique,
  ...(opts.aim ? { preset: opts.aim } : {}),
  ...(opts.featured ? { featured: true } : {}),
  graph,
});

/* ========================================================================= */
/* Complete 338-Entry Noita Catalogue                                        */
/* ========================================================================= */

export const EXTRA_NOITA_PRESETS: readonly PresetEntry[] = [
  // =========================================================================
  // 1. PROJECTILES (100 entries)
  // =========================================================================
  entry(
    "Spark Bolt With Trigger",
    "Projectile",
    "projectile",
    "2-instance MATCH contact relay -> blast payload",
    "Fast Spark Bolt that casts its linked payload spell at the exact point of impact.",
    () => relay({ speed: 40, dur: 1.2, gravity: 0.05, effects: [kin(0.7), harm(0.3)] }, "contact"),
    { featured: true },
  ),
  entry(
    "Spark Bolt With Double Trigger",
    "Projectile",
    "projectile",
    "2-way MATCH fan-out -> 2 simultaneous payloads",
    "Spark Bolt delivering two simultaneous payload spells on contact.",
    () =>
      makeRelayGraph({
        carrier: boltOptsFromSpec({ speed: 40, dur: 1.2, gravity: 0.05, body: 0.06, effects: [kin(0.7), harm(0.3)] }),
        triggerOn: "contact",
        carrierHitWeight: 0.2,
        payloads: [
          [heat(0.6), kin(0.4)],
          [elec(0.6), harm(0.4)],
        ],
      }),
  ),
  entry(
    "Spark Bolt With Timer",
    "Projectile",
    "projectile",
    "REST timer relay (0.45s) -> payload",
    "Spark Bolt that casts a linked payload after a short flight timer expires.",
    () => relay({ speed: 38, dur: 0.45, gravity: 0.05 }, "rest"),
  ),
  entry(
    "Spitter Bolt With Timer",
    "Projectile",
    "projectile",
    "short-fuse Spitter -> REST timer -> burst",
    "Rapid short-lived Spitter Bolt that releases a follow-up spell on expiry.",
    () => relay({ speed: 34, dur: 0.32, gravity: 0.15 }, "rest"),
  ),
  entry(
    "Large Spitter Bolt",
    "Projectile",
    "projectile",
    "medium-fuse punchy spitter bolt",
    "Heavier, wider Spitter Bolt with stronger kinetic punch and radius.",
    () => bolt({ speed: 30, dur: 0.48, body: 0.1, radius: 1.25, gravity: 0.18, effects: [kin(0.55), harm(0.45)] }),
  ),
  entry(
    "Large Spitter Bolt With Timer",
    "Projectile",
    "projectile",
    "Large Spitter -> REST timer -> radial burst",
    "Heavy Spitter Bolt triggering a secondary burst when its short fuse expires.",
    () => relay({ speed: 30, dur: 0.42, body: 0.1, radius: 1.1 }, "rest"),
  ),
  entry(
    "Giant Spitter Bolt",
    "Projectile",
    "projectile",
    "heavy high-impulse giant spitter",
    "Massive, slow-burning spitter bolt bursting with wide concussive shock.",
    () => bolt({ speed: 24, dur: 0.58, body: 0.16, radius: 2.0, gravity: 0.22, effects: [kin(0.5), harm(0.5)] }),
  ),
  entry(
    "Giant Spitter Bolt With Timer",
    "Projectile",
    "projectile",
    "Giant Spitter -> REST timer -> shockwave",
    "Giant Spitter Bolt releasing an explosive payload on timer expiry.",
    () => relay({ speed: 24, dur: 0.5, body: 0.16, radius: 1.6 }, "rest"),
  ),
  entry(
    "Bubble Spark",
    "Projectile",
    "projectile",
    "count=3 buoyant bouncy chaotic bubbles",
    "Cluster of buoyant, unpredictable bouncing sparks that pop on touch.",
    () =>
      bolt({
        speed: 20,
        dur: 2.2,
        count: 3,
        spread: 0.35,
        body: 0.08,
        radius: 0.75,
        contactHit: true,
        gravity: -0.12,
        bounce: 5,
        pathMode: PATH_MODE.CHAOTIC,
        effects: [kin(0.5), harm(0.35), rad(0.15)],
      }),
    { aim: "floor" },
  ),
  entry(
    "Bubble Spark With Trigger",
    "Projectile",
    "projectile",
    "bouncy Bubble Spark -> MATCH contact payload",
    "Bouncy Bubble Spark carrying a trigger payload into tight corners.",
    () =>
      relay(
        { speed: 22, dur: 2.0, gravity: -0.1, bounce: 3, pathMode: PATH_MODE.CHAOTIC },
        "contact",
      ),
    { aim: "floor" },
  ),
  entry(
    "Energy Sphere",
    "Projectile",
    "projectile",
    "bouncy radiant orb (bounce=3)",
    "Luminous bouncing energy sphere dealing clean kinetic and radiant damage.",
    () =>
      bolt({
        speed: 26,
        dur: 2.4,
        body: 0.12,
        radius: 1.1,
        contactHit: true,
        gravity: 0.15,
        bounce: 3,
        effects: [harm(0.45), kin(0.35), rad(0.2)],
      }),
  ),
  entry(
    "Energy Sphere With Timer",
    "Projectile",
    "projectile",
    "bouncy Energy Sphere -> REST timer nova",
    "Bouncing Energy Sphere that releases a linked payload on timer expiry.",
    () => relay({ speed: 26, dur: 0.85, body: 0.12, gravity: 0.15, bounce: 3 }, "rest"),
  ),
  entry(
    "Energy Orb",
    "Projectile",
    "projectile",
    "slow heavy terrain-digging orb",
    "Slow, dense arcane orb that chips through stone and knocks foes back.",
    () => bolt({ speed: 15, dur: 2.0, body: 0.16, radius: 1.6, gravity: 0.05, effects: [harm(0.6), kin(0.25), rad(0.15)] }),
  ),
  entry(
    "Energy Orb With A Trigger",
    "Projectile",
    "projectile",
    "Energy Orb -> MATCH contact payload",
    "Slow digging Energy Orb casting a payload at the struck rock or enemy.",
    () => relay({ speed: 15, dur: 2.0, body: 0.16, radius: 1.4, gravity: 0.05 }, "contact"),
  ),
  entry(
    "Energy Orb With A Timer",
    "Projectile",
    "projectile",
    "Energy Orb -> REST timer payload",
    "Slow Energy Orb discharging a linked spell once its timer runs down.",
    () => relay({ speed: 15, dur: 0.85, body: 0.16, radius: 1.4, gravity: 0.05 }, "rest"),
  ),
  entry(
    "Magic Arrow",
    "Projectile",
    "projectile",
    "fast accurate precision arrow",
    "Crisp high-velocity enchanted arrow with minimal drop and strong pierce-feel.",
    () => bolt({ speed: 46, dur: 1.4, body: 0.06, radius: 0.75, gravity: 0.08, effects: [harm(0.55), kin(0.35), rad(0.1)] }),
  ),
  entry(
    "Magic Arrow With Trigger",
    "Projectile",
    "projectile",
    "Magic Arrow -> MATCH contact payload",
    "Fast accurate Magic Arrow delivering a payload on direct hit.",
    () => relay({ speed: 46, dur: 1.4, body: 0.06, gravity: 0.08 }, "contact"),
  ),
  entry(
    "Magic Arrow With Timer",
    "Projectile",
    "projectile",
    "Magic Arrow -> REST timer payload",
    "Fast Magic Arrow firing a linked payload after mid-air timer expiry.",
    () => relay({ speed: 46, dur: 0.55, body: 0.06, gravity: 0.08 }, "rest"),
  ),
  entry(
    "Magic Bolt",
    "Projectile",
    "projectile",
    "sturdy arcane bolt with knockback",
    "Reliable glowing arcane bolt with moderate speed and solid knockback.",
    () =>
      bolt({
        speed: 32,
        dur: 1.5,
        body: 0.09,
        radius: 1.0,
        gravity: 0.12,
        dirMode: DIR_MODE.FORWARD,
        effects: [harm(0.45), kin(0.4), rad(0.15)],
      }),
  ),
  entry(
    "Magic Bolt With Trigger",
    "Projectile",
    "projectile",
    "Magic Bolt -> MATCH contact payload",
    "Magic Bolt delivering a linked spell upon impact.",
    () => relay({ speed: 32, dur: 1.5, body: 0.09, gravity: 0.12 }, "contact"),
  ),
  entry(
    "Magic Bolt With Timer",
    "Projectile",
    "projectile",
    "Magic Bolt -> REST timer payload",
    "Magic Bolt triggering its payload when the flight fuse runs out.",
    () => relay({ speed: 32, dur: 0.6, body: 0.09, gravity: 0.12 }, "rest"),
  ),
  entry(
    "Arrow",
    "Projectile",
    "projectile",
    "parabolic gravity physical arrow",
    "Sharp wooden-and-steel physical arrow following a classic gravity arc.",
    () => bolt({ speed: 34, dur: 2.0, body: 0.06, radius: 0.65, gravity: 0.85, effects: [harm(0.7), kin(0.3)] }),
  ),
  entry(
    "Firebolt",
    "Projectile",
    "projectile",
    "arcing bouncy firebolt + FLOW heat trail",
    "Classic explosive Firebolt arching through the air with a fiery tail.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 22,
        dur: 2.0,
        body: 0.12,
        radius: 2.2,
        gravity: 0.55,
        bounce: 1,
        effects: [heat(0.55), harm(0.25), kin(0.2)],
        trail: { effects: [heat(1)], radius: 0.7 },
      }),
    { featured: true },
  ),
  entry(
    "Firebolt With Trigger",
    "Projectile",
    "projectile",
    "Firebolt -> MATCH secondary fireburst",
    "Arcing Firebolt delivering a linked spell right inside its explosion.",
    () => relay({ carrierMeasure: "heat", speed: 22, dur: 2.0, body: 0.12, gravity: 0.55, effects: [heat(0.6), kin(0.4)] }, "contact"),
  ),
  entry(
    "Large Firebolt",
    "Projectile",
    "projectile",
    "heavy firebolt -> 3.2m fiery shockwave",
    "Bigger, heavier Firebolt exploding into a scorching 3.2m blast.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 19,
        dur: 2.2,
        body: 0.16,
        radius: 3.2,
        gravity: 0.65,
        bounce: 1,
        effects: [heat(0.55), harm(0.25), kin(0.2)],
        trail: { effects: [heat(1)], radius: 0.9 },
      }),
  ),
  entry(
    "Giant Firebolt",
    "Projectile",
    "projectile",
    "massive arcing firebolt -> 4.4m blast",
    "Colossal Firebolt that leaves a blazing trail and erupts in a 4.4m shockwave.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 16,
        dur: 2.4,
        body: 0.22,
        radius: 4.4,
        gravity: 0.75,
        effects: [heat(0.5), harm(0.3), kin(0.2)],
        trail: { effects: [heat(0.7), lava(0.3)], radius: 1.1 },
      }),
  ),
  entry(
    "Odd Firebolt",
    "Projectile",
    "projectile",
    "erratic chaotic bouncy firebolt",
    "Unpredictably wobbling, triple-bouncing firebolt with wild flight.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 24,
        dur: 2.6,
        body: 0.12,
        radius: 2.4,
        gravity: 0.35,
        bounce: 3,
        pathMode: PATH_MODE.CHAOTIC,
        effects: [heat(0.55), harm(0.25), kin(0.2)],
        trail: { effects: [heat(1)], radius: 0.7 },
      }),
  ),
  entry(
    "Fireball",
    "Projectile",
    "projectile",
    "straight blazing orb + FLOW trail + 2.8m burst",
    "Straight-flying fiery sphere leaving flames and detonating cleanly.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 20,
        dur: 1.8,
        body: 0.14,
        radius: 2.8,
        gravity: 0.15,
        effects: [heat(0.6), harm(0.2), kin(0.2)],
        trail: { effects: [heat(1)], radius: 0.85 },
      }),
  ),
  entry(
    "Firebomb",
    "Projectile",
    "projectile",
    "lobbed incendiary bomb -> heat + oil splash",
    "Lobbed incendiary flask that splashes flammable oil and ignites it.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 13,
        dur: 2.0,
        body: 0.14,
        radius: 2.6,
        gravity: 0.85,
        bounce: 2,
        effects: [heat(0.5), oil(0.3), kin(0.2)],
      }),
  ),
  entry(
    "Flamethrower",
    "Projectile",
    "projectile",
    "count=5 buoyant flame gout",
    "Short-range gout of five billowing, rising fire wisps.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 18,
        dur: 0.65,
        count: 5,
        spread: 0.32,
        body: 0.1,
        radius: 1.1,
        gravity: -0.25,
        upkeepRate: 0,
        effects: [heat(0.85), rad(0.15)],
      }),
  ),
  entry(
    "Magic Missile",
    "Projectile",
    "projectile",
    "high-speed rocket + 3.0m shockwave",
    "Self-propelled arcane rocket that accelerates in flight and explodes violently.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 20,
        dur: 2.2,
        body: 0.14,
        radius: 3.0,
        gravity: 0.05,
        effects: [heat(0.45), harm(0.35), kin(0.2)],
        trail: { effects: [heat(0.6), smoke(0.4)], radius: 0.65 },
      }),
    { featured: true },
  ),
  entry(
    "Large Magic Missile",
    "Projectile",
    "projectile",
    "heavy accelerating rocket -> 4.4m shockwave",
    "Heavy magic rocket punching craters with a wide 4.4m blast.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 18,
        dur: 2.4,
        body: 0.18,
        radius: 4.4,
        gravity: 0.08,
        effects: [heat(0.45), harm(0.35), kin(0.2)],
        trail: { effects: [heat(0.6), smoke(0.4)], radius: 0.85 },
      }),
  ),
  entry(
    "Giant Magic Missile",
    "Projectile",
    "projectile",
    "colossal rocket -> 6.2m shockwave + rubble",
    "Massive demolition rocket showering debris across 6.2m.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 15,
        dur: 2.6,
        body: 0.24,
        radius: 6.2,
        gravity: 0.1,
        effects: [heat(0.45), harm(0.35), kin(0.2)],
        trail: { effects: [heat(0.6), smoke(0.4)], radius: 1.0 },
      }),
  ),
  entry(
    "Bomb",
    "Projectile",
    "projectile",
    "heavy rolling timed bomb -> 4.0m blast",
    "Classic iron Noita bomb: lobbed, bounces to rest, then blasts a huge crater.",
    () =>
      bolt({
        speed: 8,
        dur: 2.4,
        body: 0.22,
        radius: 4.0,
        gravity: 0.95,
        bounce: 3,
        effects: [harm(0.5), kin(0.3), heat(0.2)],
      }),
    { aim: "floor" },
  ),
  entry(
    "Dynamite",
    "Projectile",
    "projectile",
    "quick-fuse thrown explosive stick",
    "Fast-thrown mining stick with crisp 1.4s fuse and clean rock-blasting punch.",
    () =>
      bolt({
        speed: 15,
        dur: 1.4,
        body: 0.14,
        radius: 3.2,
        gravity: 0.85,
        bounce: 2,
        effects: [harm(0.5), kin(0.3), heat(0.2)],
      }),
  ),
  entry(
    "Glitter Bomb",
    "Projectile",
    "projectile",
    "2-stage REST cluster: lobbed bomb -> 8 bouncing explosive sparks",
    "Explosive canister that erupts into 8 bouncing mini-bomblets scattering across the floor.",
    () =>
      makeSubClusterGraph(
        { speed: 12, dur: 1.4, body: 0.18, gravity: 0.85, bounce: 2, radius: 2.4, effects: [harm(0.4), rad(0.3), kin(0.3)] },
        { speed: 11, dur: 1.1, count: 8, spread: Math.PI, body: 0.06, gravity: 0.6, bounce: 3, radius: 1.2, effects: [heat(0.45), rad(0.35), kin(0.2)] },
        0.35,
      ),
  ),
  entry(
    "Bomb Cart",
    "Projectile",
    "projectile",
    "self-propelled rolling explosive minecart",
    "Motorized rolling bomb cart that hugs floors before exploding violently.",
    () =>
      bolt({
        speed: 12,
        dur: 2.6,
        body: 0.24,
        radius: 4.2,
        gravity: 1.1,
        bounce: 6,
        effects: [harm(0.45), heat(0.35), kin(0.2)],
      }),
    { aim: "floor" },
  ),
  entry(
    "Fireworks!",
    "Projectile",
    "projectile",
    "2-stage REST: rising rocket -> 10-way starry radial burst",
    "Skyward thrust rocket that blooms into 10 dazzling incandescent firework stars.",
    () =>
      makeSubClusterGraph(
        { speed: 16, pitch: 0.35, dur: 0.9, body: 0.1, gravity: 0.15 },
        { speed: 12, dur: 0.55, count: 10, spread: Math.PI, body: 0.06, gravity: 0.25, radius: 1.5, effects: [heat(0.45), rad(0.4), kin(0.15)] },
      ),
  ),
  entry(
    "Giga Holy Bomb",
    "Projectile",
    "projectile",
    "colossal bouncing sacred bomb -> 9.2m golden blast",
    "Enormous bouncing holy warhead obliterating everything in a 9.2m radiant wave.",
    () =>
      bolt({
        carrierMeasure: "radiance",
        speed: 8,
        dur: 2.6,
        body: 0.34,
        radius: 9.2,
        falloff: 1.3,
        gravity: 0.9,
        bounce: 4,
        trail: { effects: [rad(1)], radius: 1.8, weight: 0.12 },
        effects: [harm(0.45), kin(0.35), rad(0.2)],
      }),
  ),
  entry(
    "Giga Nuke",
    "Projectile",
    "projectile",
    "apocalyptic warhead: growing fireball + 14m wave + delayed rubble",
    "Maximum-yield thermonuclear warhead flattening terrain and burying the arena in rubble.",
    () =>
      makeExplosionGraph({
        carrier: { speed: 10, duration: 2.4, gravity: 0.95, radius: 0.36, carrierMeasure: "heat" },
        effects: [harm(0.45), kin(0.35), heat(0.12), rad(0.08)],
        radius: 14.0,
        growth: 4.5,
        falloff: 1.3,
        aftershock: {
          delay: 1.0,
          effects: [granular(0.65), heat(0.35)],
          weight: 0.22,
          radius: 12.0,
          upkeepRate: 25,
        },
      }),
  ),
  entry(
    "Earthquake",
    "Projectile",
    "projectile",
    "seismic shock + delayed crumbling ceiling rubble",
    "Triggers a violent tectonic tremor followed by crushing falling stone debris.",
    () =>
      makeExplosionGraph({
        effects: [kin(0.6), harm(0.4)],
        radius: 7.5,
        falloff: 0.8,
        aftershock: {
          delay: 0.65,
          effects: [granular(0.55), harm(0.3), kin(0.15)],
          weight: 0.6,
          radius: 7.5,
          upkeepRate: 28,
        },
      }),
  ),
  entry(
    "Dormant Crystal",
    "Projectile",
    "projectile",
    "stationary glowing crystal awaiting remote detonation",
    "Lobbed crystal that embeds quietly on terrain until detonated by an explosion.",
    () =>
      makeCircleGraph({
        lob: { speed: 11, duration: 0.55, gravity: 0.75, radius: 0.14 },
        effects: [rad(0.6), solid(0.4)],
        radius: 1.2,
        upkeepRate: 15,
        falloff: 0.8,
      }),
  ),
  entry(
    "Dormant Crystal With Trigger",
    "Projectile",
    "projectile",
    "Dormant Crystal -> REST relay -> payload",
    "Lobbed crystal that releases its linked spell when shattered or triggered.",
    () => relay({ speed: 11, dur: 0.6, body: 0.14, gravity: 0.75, effects: [rad(0.7), harm(0.3)] }, "rest"),
  ),
  entry(
    "Unstable Crystal With Trigger",
    "Projectile",
    "projectile",
    "3-stage Graph: lobbed crystal -> proximity sensor -> blast + payload",
    "Proximity-sensing crystal mine that fires a linked spell when an enemy approaches.",
    () => {
      const lobSub = makeBoltSubgraph({
        subgraphName: "cryst_lob",
        speed: 11,
        duration: 0.55,
        gravity: 0.7,
        radius: 0.15,
        suppressDefaultBurst: true,
      });
      const [wBoom, wPay] = dyadicBudgetPair(0.4, 1);
      const [wH, wK] = dyadicWeights([0.55, 0.45], wBoom);
      const mineSub = makeSubgraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode(
            "sensor",
            "kinetic",
            "sensor",
            sensorParams({ kind: SENSOR_KIND.PROXIMITY, radius: 3.4, threshold: 8, holdMode: 1, gain: 1 }),
          ),
          makeConceptNode("boom_h", "cohesion", "emit", emitParams({ radius: 3.2, falloff: 1.2, sign: -1 })),
          makeConceptNode("boom_k", "kinetic", "emit", emitParams({ radius: 3.2, falloff: 1.2 })),
        ],
        [
          { from: "in", to: "sensor", weight: 1 },
          { from: "sensor", to: "boom_h", exit: "match", weight: wH! },
          { from: "sensor", to: "boom_k", exit: "match", weight: wK! },
        ],
        { id: "cryst_sensor" },
      );
      const [wHeat, wElec] = dyadicWeights([0.6, 0.4], 1);
      const paySub = makeSubgraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode("p_heat", "heat", "emit", emitParams({ radius: 2.8, falloff: 1.1 })),
          makeConceptNode("p_elec", "electricity", "emit", emitParams({ radius: 2.8, falloff: 1.1 })),
        ],
        [
          { from: "in", to: "p_heat", weight: wHeat! },
          { from: "in", to: "p_elec", weight: wElec! },
        ],
        { id: "cryst_pay" },
      );
      return multiInstanceGraph({
        subgraphs: { cryst_lob: lobSub, cryst_sensor: mineSub, cryst_pay: paySub },
        instances: [
          { graph: "cryst_lob", name: "lob" },
          { graph: "cryst_sensor", name: "mine" },
          { graph: "cryst_pay", name: "pay" },
        ],
        channels: [
          { from: instEnd("lob", "proj"), to: instEnd("mine", "in"), exit: "rest", weight: 1 },
          { from: instEnd("mine", "sensor"), to: instEnd("pay", "in"), exit: "match", weight: wPay },
          { from: instEnd("mine", "sensor"), to: instEnd("pay", "in"), exit: "rest", weight: 1 },
        ],
      });
    },
  ),
  entry(
    "Dropper Bolt",
    "Projectile",
    "projectile",
    "heavy plummeting gravity(1.8) crater bolt",
    "Dense bolt that plummets sharply downward and explodes on impact.",
    () => bolt({ speed: 14, dur: 1.8, body: 0.12, radius: 2.2, gravity: 1.8, effects: [harm(0.55), kin(0.45)] }),
  ),
  entry(
    "Burst Of Air",
    "Projectile",
    "projectile",
    "pure forward kinetic gust cone",
    "Harmless high-impulse blast of compressed air pushing creatures and debris away.",
    () => beam([kin(1)], 4.8, 4.8, 0, SHAPE.CONE, 0.4, DIR_MODE.FORWARD),
  ),
  entry(
    "Digging Bolt",
    "Projectile",
    "projectile",
    "short-range stone-chipping mining bolt",
    "Very short-range excavation spark tailored for carving soft soil and rock.",
    () => bolt({ speed: 18, dur: 0.16, body: 0.1, radius: 0.9, gravity: 0, effects: [harm(0.85), kin(0.15)] }),
  ),
  entry(
    "Digging Blast",
    "Projectile",
    "projectile",
    "wider short-range excavation cone",
    "Wider, stronger mining pulse that clears soft terrain swiftly.",
    () => beam([harm(0.8), kin(0.2)], 2.6, 2.6, 0, SHAPE.CONE, 0.4, DIR_MODE.FORWARD),
  ),
  entry(
    "Luminous Drill With Timer",
    "Projectile",
    "projectile",
    "line drill beam + REST timer continuation",
    "Luminous Drill that casts a linked spell at the tip of its beam.",
    () =>
      relay(
        {
          speed: 30,
          dur: 0.12,
          body: 0.08,
          gravity: 0,
          pierce: 8,
          trail: { effects: [harm(0.65), rad(0.2), kin(0.15)], radius: 0.4, weight: 0.4 },
          effects: [harm(0.65), rad(0.2), kin(0.15)],
        },
        "rest",
        [harm(0.6), elec(0.4)],
      ),
  ),
  entry(
    "Concentrated Light",
    "Projectile",
    "projectile",
    "pinpoint 9.5m emerald laser beam",
    "Tight, instant beam of concentrated light slicing straight along the aim line.",
    () => beam([harm(0.5), rad(0.35), heat(0.15)], 9.5, 0.18, 0, SHAPE.LINE, 0.25),
  ),
  entry(
    "Intense Concentrated Light",
    "Projectile",
    "projectile",
    "telegraph + heavy sustained 12m beam",
    "High-powered sustained emerald laser searing enemies and stone alike.",
    () =>
      makeDelayGraph({
        duration: 0.2,
        warningEffects: [rad(1)],
        warningWeight: 0.1,
        warningRadius: 0.4,
        effects: [harm(0.5), heat(0.3), rad(0.2)],
        burstRadius: 0.3,
        burstShape: SHAPE.LINE,
        burstDirMode: DIR_MODE.FORWARD,
        burstUpkeepRate: 45,
      }),
  ),
  entry(
    "Pinpoint Of Light",
    "Projectile",
    "projectile",
    "delayed focus telegraph -> razor 14m flash-beam",
    "Charges briefly as a pinpoint spark, then discharges a razor-thin long-range beam.",
    () =>
      makeDelayGraph({
        duration: 0.38,
        warningEffects: [rad(1)],
        warningWeight: 0.1,
        warningRadius: 0.6,
        effects: [harm(0.65), rad(0.25), kin(0.1)],
        burstRadius: 0.18,
        burstShape: SHAPE.LINE,
        burstDirMode: DIR_MODE.FORWARD,
      }),
  ),
  entry(
    "Plasma Cutter",
    "Projectile",
    "projectile",
    "short high-intensity rock-cutting plasma torch",
    "Focused 5.5m plasma torch engineered to slice through dense brickwork and steel.",
    () => beam([harm(0.65), heat(0.35)], 5.5, 0.32, 42, SHAPE.LINE, 0.2),
  ),
  entry(
    "Death Cross",
    "Projectile",
    "projectile",
    "delayed telegraph -> 4.5m orthogonal cross blast",
    "Glowing stationary cross telegraph that erupts into orthogonal cutting beams.",
    () => {
      const [wWarn, wDelay] = dyadicBudgetPair(0.1, 1);
      const [wL, wW] = dyadicBudgetPair(0.5, 1);
      const [lh, lk, lq] = dyadicWeights([0.55, 0.3, 0.15], wL);
      const [wh, wk, wq] = dyadicWeights([0.55, 0.3, 0.15], wW);
      return directGraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode("warn", "radiance", "emit", emitParams({ radius: 0.8, upkeepRate: 14 })),
          makeConceptNode("delay", "mana", "delay", delayParams({ duration: 0.6, radius: 1.0 })),
          makeConceptNode("l_harm", "cohesion", "emit", emitParams({ radius: 0.35, shape: SHAPE.LINE, length: 4.5, sign: -1 })),
          makeConceptNode("l_kin", "kinetic", "emit", emitParams({ radius: 0.35, shape: SHAPE.LINE, length: 4.5 })),
          makeConceptNode("l_heat", "heat", "emit", emitParams({ radius: 0.35, shape: SHAPE.LINE, length: 4.5 })),
          makeConceptNode("w_harm", "cohesion", "emit", emitParams({ radius: 0.38, shape: SHAPE.WALL, length: 4.5, sign: -1 })),
          makeConceptNode("w_kin", "kinetic", "emit", emitParams({ radius: 0.38, shape: SHAPE.WALL, length: 4.5 })),
          makeConceptNode("w_heat", "heat", "emit", emitParams({ radius: 0.38, shape: SHAPE.WALL, length: 4.5 })),
        ],
        [
          { from: "in", to: "warn", weight: wWarn },
          { from: "in", to: "delay", weight: wDelay },
          { from: "delay", to: "l_harm", exit: "rest", weight: lh! },
          { from: "delay", to: "l_kin", exit: "rest", weight: lk! },
          { from: "delay", to: "l_heat", exit: "rest", weight: lq! },
          { from: "delay", to: "w_harm", exit: "rest", weight: wh! },
          { from: "delay", to: "w_kin", exit: "rest", weight: wk! },
          { from: "delay", to: "w_heat", exit: "rest", weight: wq! },
        ],
      );
    },
  ),
  entry(
    "Holy Lance",
    "Projectile",
    "projectile",
    "ultra-fast pierce(8) radiant lance",
    "Blazing white lance moving at 68 m/s and skewering up to eight targets.",
    () =>
      bolt({
        carrierMeasure: "radiance",
        speed: 68,
        dur: 1.1,
        body: 0.07,
        radius: 0.85,
        contactHit: true,
        pierceLoop: true,
        gravity: 0,
        pierce: 8,
        effects: [harm(0.55), rad(0.35), kin(0.1)],
      }),
  ),
  entry(
    "Thunder Charge",
    "Projectile",
    "projectile",
    "crackling bouncy orb -> 4.6m electric blast",
    "Heavy glowing thunder orb leaving sparks before erupting in a massive shockwave.",
    () =>
      bolt({
        carrierMeasure: "electricity",
        speed: 12,
        dur: 2.0,
        body: 0.18,
        radius: 4.6,
        gravity: 0.45,
        bounce: 2,
        effects: [elec(0.65), kin(0.25), rad(0.1)],
        trail: { effects: [elec(1)], radius: 1.1 },
      }),
  ),
  entry(
    "Ball Lightning",
    "Projectile",
    "projectile",
    "count=3 drifting crackling electric spheres",
    "Three slow, hovering balls of lightning zapping anything that wanders close.",
    () =>
      bolt({
        carrierMeasure: "electricity",
        speed: 8,
        dur: 2.6,
        count: 3,
        spread: 0.45,
        body: 0.14,
        radius: 1.8,
        gravity: 0,
        pathMode: PATH_MODE.FLOATING,
        effects: [elec(0.8), rad(0.2)],
        trail: { effects: [elec(0.8), rad(0.2)], radius: 1.4, weight: 0.6 },
      }),
  ),
  entry(
    "Chain Bolt",
    "Projectile",
    "projectile",
    "strong homing(5.2) + pierce(4) arcing shock",
    "Arcing bolt of electricity that leaps automatically from enemy to enemy.",
    () =>
      bolt({
        carrierMeasure: "electricity",
        speed: 34,
        dur: 2.0,
        body: 0.09,
        radius: 1.3,
        contactHit: true,
        pierceLoop: true,
        gravity: 0,
        homing: 5.2,
        pierce: 4,
        effects: [elec(0.7), kin(0.3)],
      }),
    { aim: "off-target", featured: true },
  ),
  entry(
    "Iceball",
    "Projectile",
    "projectile",
    "chilling icy orb + FLOW freeze trail -> 3.0m burst",
    "Frosty globe trailing rime that bursts into a flash-freezing cold blast.",
    () =>
      bolt({
        carrierMeasure: "frost",
        speed: 18,
        dur: 1.9,
        body: 0.14,
        radius: 3.0,
        gravity: 0.35,
        effects: [freeze(0.65), harm(0.2), kin(0.15)],
        trail: { effects: [freeze(1)], radius: 0.9 },
      }),
  ),
  entry(
    "Acid Ball",
    "Projectile",
    "projectile",
    "lobbed corrosive orb + FLOW acid trail -> 2.4m pool",
    "Volatile sphere of green acid dripping puddles and splashing violently on hit.",
    () =>
      bolt({
        carrierMeasure: "acid",
        speed: 17,
        dur: 1.9,
        body: 0.14,
        radius: 2.4,
        gravity: 0.55,
        effects: [acid(0.85), harm(0.15)],
        trail: { effects: [acid(1)], radius: 0.85 },
      }),
  ),
  entry(
    "Slimeball",
    "Projectile",
    "projectile",
    "bouncy viscous glob + sticky friction field",
    "Bouncing blob of slime that bursts and slows targets in sticky goo.",
    () =>
      makeModulateGraph({
        carrier: { carrierMeasure: "slime", speed: 15, duration: 2.0, gravity: 0.65, bounce: 2, radius: 0.14 },
        kind: MOD_KIND.FRICTION,
        measure: "slime",
        radius: 2.2,
        strength: 0.7,
        upkeepRate: 22,
        companionEffects: [slime(0.8), kin(0.2)],
        companionWeight: 0.7,
      }),
  ),
  entry(
    "Glue Ball",
    "Projectile",
    "projectile",
    "sticky binding glob -> heavy friction immobilizer",
    "Fires a wad of super-glue that binds creatures and objects nearly motionless.",
    () =>
      makeModulateGraph({
        carrier: { carrierMeasure: "slime", speed: 17, duration: 1.8, gravity: 0.6, radius: 0.14 },
        kind: MOD_KIND.FRICTION,
        measure: "slime",
        radius: 2.0,
        strength: 0.95,
        upkeepRate: 18,
        companionEffects: [glue(1)],
        companionWeight: 0.55,
      }),
  ),
  entry(
    "Cursed Sphere",
    "Projectile",
    "projectile",
    "slow homing orb + FLOW curse drain aura",
    "Ominous purple sphere that tracks foes and drains them with a venomous hex.",
    () =>
      bolt({
        carrierMeasure: "curse",
        speed: 14,
        dur: 2.8,
        body: 0.14,
        radius: 2.0,
        gravity: 0,
        homing: 2.2,
        effects: [curse(0.65), harm(0.35)],
        trail: { effects: [curse(1)], radius: 1.1, weight: 0.35 },
      }),
  ),
  entry(
    "Deadly Heal",
    "Projectile",
    "projectile",
    "brief harm sting -> delayed sustained heal on target",
    "Perilous healing shot that stings sharply on contact before restoring heavy vitality.",
    () =>
      makeDelayGraph({
        carrier: { carrierMeasure: "healing", speed: 28, duration: 1.5, gravity: 0.05, radius: 0.08 },
        warningEffects: [harm(1)],
        warningWeight: 0.1,
        warningRadius: 1.0,
        duration: 0.15,
        effects: [healing(1)],
        burstRadius: 2.2,
        burstUpkeepRate: 25,
      }),
  ),
  entry(
    "Healing Bolt",
    "Projectile",
    "projectile",
    "fast gentle healing bolt",
    "Beneficial bolt restoring health (or repairing structure) on whatever it strikes.",
    () => bolt({ carrierMeasure: "healing", speed: 32, dur: 1.4, body: 0.08, radius: 1.0, gravity: 0.05, effects: [healing(1)] }),
  ),
  entry(
    "Disc Projectile",
    "Projectile",
    "projectile",
    "ricocheting razor disc (bounce=4)",
    "Spinning serrated steel disc bouncing fiercely off cave walls.",
    () =>
      bolt({
        speed: 26,
        dur: 2.6,
        body: 0.14,
        radius: 0.85,
        contactHit: true,
        gravity: 0.15,
        bounce: 4,
        effects: [harm(0.75), kin(0.25)],
      }),
    { aim: "floor" },
  ),
  entry(
    "Summon Omega Sawblade",
    "Projectile",
    "projectile",
    "gigantic boomerang terrain-carving sawblade",
    "Terrifying giant sawblade carving straight through rock and racing back to its caster.",
    () =>
      bolt({
        speed: 18,
        dur: 4.0,
        body: 0.36,
        radius: 1.5,
        contactHit: true,
        pierceLoop: true,
        gravity: 0,
        pierce: 8,
        bounce: 4,
        pathMode: PATH_MODE.BOOMERANG,
        effects: [harm(0.85), kin(0.15)],
        trail: { effects: [harm(1)], radius: 1.2, weight: 0.45 },
      }),
    { featured: true },
  ),
  entry(
    "Black Hole with Death Trigger",
    "Projectile",
    "projectile",
    "2-stage Graph: terrain-carving Black Hole -> REST implosion blast",
    "Tunnel-carving Black Hole that fires a linked spell when the singularity collapses.",
    () =>
      relay(
        {
          speed: 3.6,
          dur: 3.5,
          body: 0.45,
          gravity: 0,
          pierce: 12,
          trail: { effects: [harm(0.65), kin(0.35)], radius: 2.2, weight: 0.6 },
        },
        "rest",
        [harm(0.5), heat(0.3), kin(0.2)],
      ),
  ),
  entry(
    "White Hole",
    "Projectile",
    "projectile",
    "slow piercing repulsive singularity + anti-gravity aura",
    "Luminous inverse singularity pushing creatures and projectiles violently outward.",
    () => {
      const [wEmit, wMod] = dyadicBudgetPair(0.8, 1);
      const [wR, wK] = dyadicWeights([0.55, 0.45], wEmit);
      return directGraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode(
            "proj",
            "radiance",
            "projectile",
            projectileParams({ speed: 3.6, duration: 4.0, gravity: 0, radius: 0.45, pierce: 12, upkeepRate: 24 }),
          ),
          makeConceptNode("rep_r", "radiance", "emit", emitParams({ radius: 2.8, falloff: 0.4 })),
          makeConceptNode("rep_k", "kinetic", "emit", emitParams({ radius: 2.8, falloff: 0.4 })),
          makeConceptNode(
            "rep_mod",
            "mana",
            "modulate",
            modulateParams({ kind: MOD_KIND.GRAVITY, radius: 3.5, strength: -0.5, upkeepRate: 18 }),
          ),
        ],
        [
          { from: "in", to: "proj", weight: 1 },
          { from: "proj", to: "rep_r", exit: "flow", weight: wR! },
          { from: "proj", to: "rep_k", exit: "flow", weight: wK! },
          { from: "proj", to: "rep_mod", exit: "flow", weight: wMod },
        ],
      );
    },
  ),
  entry(
    "Expanding Sphere",
    "Projectile",
    "projectile",
    "slow carrier + growth(4.5) continuous FLOW aura",
    "Hovering orb whose damaging energy radius swells steadily over its lifetime.",
    () =>
      bolt({
        speed: 4.0,
        dur: 3.0,
        body: 0.16,
        gravity: 0,
        pathMode: PATH_MODE.FLOATING,
        trail: { effects: [harm(0.5), kin(0.3), rad(0.2)], radius: 2.2, weight: 0.7 },
        effects: [harm(0.5), kin(0.3), rad(0.2)],
        radius: 3.8,
      }),
  ),
  entry(
    "Path Of Dark Flame",
    "Projectile",
    "projectile",
    "slow carrier leaving persistent cursed dark flames",
    "Slow orb laying down a lingering trail of scorching, cursed violet fire.",
    () =>
      bolt({
        carrierMeasure: "curse",
        speed: 6.5,
        dur: 3.6,
        body: 0.16,
        radius: 1.6,
        gravity: 0,
        pierce: 6,
        effects: [heat(0.5), curse(0.3), harm(0.2)],
        trail: { effects: [heat(0.5), curse(0.3), harm(0.2)], radius: 1.3, weight: 0.75 },
      }),
  ),
  entry(
    "Spiral Shot",
    "Projectile",
    "projectile",
    "count=4 spiral-path arcane bolts",
    "Four magical bolts spiraling rapidly outward around the aim axis.",
    () =>
      bolt({
        speed: 20,
        dur: 2.2,
        count: 4,
        spread: 0.75,
        body: 0.08,
        radius: 1.0,
        gravity: 0,
        pathMode: PATH_MODE.SPIRAL,
        effects: [harm(0.5), rad(0.3), kin(0.2)],
      }),
  ),
  entry(
    "Magic Guard",
    "Projectile",
    "projectile",
    "count=3 orbiting protective caster orbs",
    "Three glowing orbs orbiting the caster to deflect and bruise nearby foes.",
    () =>
      bolt({
        carrierMeasure: "shield",
        speed: 10,
        dur: 5.5,
        count: 3,
        spread: Math.PI,
        body: 0.1,
        radius: 1.1,
        contactHit: true,
        gravity: 0,
        pierce: 4,
        pathMode: PATH_MODE.ORBIT,
        effects: [shield(0.55), harm(0.25), rad(0.2)],
      }),
  ),
  entry(
    "Big Magic Guard",
    "Projectile",
    "projectile",
    "count=6 wider orbiting protective ring",
    "Six luminous defensive orbs spinning in a wider protective orbit around the caster.",
    () =>
      bolt({
        carrierMeasure: "shield",
        speed: 12,
        dur: 6.5,
        count: 6,
        spread: Math.PI,
        body: 0.12,
        radius: 1.3,
        contactHit: true,
        gravity: 0,
        pierce: 6,
        pathMode: PATH_MODE.ORBIT,
        effects: [shield(0.5), harm(0.3), rad(0.2)],
      }),
  ),
  entry(
    "Prickly Spore Pod",
    "Projectile",
    "projectile",
    "2-stage REST: bouncy pod -> 10-way piercing thorn burst",
    "Lobbed botanical pod that settles and explodes into 10 sharp piercing spikes.",
    () =>
      makeSubClusterGraph(
        { speed: 12, dur: 1.3, body: 0.16, gravity: 0.8, bounce: 2 },
        { speed: 18, dur: 0.7, count: 10, spread: Math.PI, body: 0.05, gravity: 0.2, pierce: 2, radius: 0.75, effects: [harm(0.7), poison(0.3)] },
      ),
  ),
  entry(
    "Infestation",
    "Projectile",
    "projectile",
    "count=12 bouncing chaotic scatter swarm",
    "Sprays 12 fast, erratic bouncing bolts flooding tight rooms with ricochets.",
    () =>
      bolt({
        speed: 24,
        dur: 1.8,
        count: 12,
        spread: 1.4,
        body: 0.06,
        radius: 0.65,
        contactHit: true,
        gravity: 0.25,
        bounce: 3,
        pathMode: PATH_MODE.CHAOTIC,
        effects: [harm(0.6), kin(0.4)],
      }),
  ),
  entry(
    "Rock",
    "Projectile",
    "projectile",
    "heavy rolling solid boulder",
    "Conjures and hurls a heavy physical boulder that crushes enemies on momentum.",
    () =>
      bolt({
        carrierMeasure: "solid",
        speed: 12,
        dur: 2.8,
        body: 0.34,
        radius: 1.2,
        contactHit: true,
        gravity: 1.0,
        bounce: 4,
        effects: [solid(0.55), kin(0.45)],
      }),
  ),
  entry(
    "Blood Mist",
    "Projectile",
    "projectile",
    "slow floating crimson blood mist",
    "Slow drifting cloud of blood that coats creatures and pools on floors.",
    () =>
      bolt({
        carrierMeasure: "blood",
        speed: 4.0,
        dur: 4.5,
        body: 0.24,
        radius: 2.2,
        gravity: 0,
        pierce: 8,
        pathMode: PATH_MODE.FLOATING,
        effects: [blood(1)],
        trail: { effects: [blood(1)], radius: 2.0, weight: 0.8 },
      }),
  ),
  entry(
    "Mist Of Spirits",
    "Projectile",
    "projectile",
    "slow floating intoxicating whiskey mist",
    "Drifting vapor of volatile spirits that drenches enemies (priming Drunk explosions).",
    () =>
      bolt({
        carrierMeasure: "alcohol",
        speed: 4.0,
        dur: 4.5,
        body: 0.24,
        radius: 2.2,
        gravity: 0,
        pierce: 8,
        pathMode: PATH_MODE.FLOATING,
        effects: [alcohol(1)],
        trail: { effects: [alcohol(1)], radius: 2.0, weight: 0.8 },
      }),
  ),
  entry(
    "Slime Mist",
    "Projectile",
    "projectile",
    "slow viscous mist + friction slow field",
    "Thick cloud of sticky slime slowing everything caught inside it.",
    () =>
      makeModulateGraph({
        carrier: { carrierMeasure: "slime", speed: 3.6, duration: 4.5, gravity: 0, pierce: 8, radius: 0.24, pathMode: PATH_MODE.FLOATING },
        kind: MOD_KIND.FRICTION,
        measure: "slime",
        radius: 2.2,
        strength: 0.65,
        upkeepRate: 20,
        companionEffects: [slime(1)],
        companionWeight: 0.7,
      }),
  ),
  entry(
    "Toxic Mist",
    "Projectile",
    "projectile",
    "slow lingering toxic sludge vapor",
    "Lingering green cloud of corrosive toxic mist.",
    () =>
      bolt({
        carrierMeasure: "poison",
        speed: 3.8,
        dur: 4.5,
        body: 0.24,
        radius: 2.2,
        gravity: 0,
        pierce: 8,
        pathMode: PATH_MODE.FLOATING,
        effects: [toxic(1)],
        trail: { effects: [toxic(1)], radius: 2.0, weight: 0.8 },
      }),
  ),
  entry(
    "Flock Of Ducks",
    "Projectile",
    "projectile",
    "count=7 homing chaotic summoned ducks",
    "Unleashes a chaotic quacking flock of seven homing summoned ducks.",
    () =>
      bolt({
        carrierMeasure: "creature",
        speed: 14,
        dur: 3.0,
        count: 7,
        spread: 0.8,
        body: 0.14,
        radius: 1.0,
        gravity: 0.1,
        homing: 2.4,
        pathMode: PATH_MODE.CHAOTIC,
        effects: [creature(0.55), kin(0.45)],
      }),
  ),
  entry(
    "Hookbolt",
    "Projectile",
    "projectile",
    "fast bolt -> inward radial yank",
    "Launches a grappling bolt that yanks struck targets sharply inward.",
    () =>
      bolt({
        speed: 46,
        dur: 1.0,
        body: 0.08,
        radius: 1.6,
        gravity: 0.05,
        effects: [eff("kinetic", 0.75, { sign: -1 }), harm(0.25)],
      }),
  ),
  entry(
    "Eldritch Portal",
    "Projectile",
    "projectile",
    "2-stage Graph: lobbed rift -> periodic sweeping tentacle portal",
    "Opens an otherworldly void rift that periodically lashes nearby enemies.",
    () =>
      carrierToPeriodicGraph(
        { speed: 12, dur: 0.65, body: 0.18, gravity: 0.35 },
        "rest",
        0.55,
        2.1,
        [harm(0.6), curse(0.4)],
        { radius: 0.4, shape: SHAPE.LINE, length: 4.5, falloff: 0.35 },
      ),
  ),
  entry(
    "Summon Deercoy",
    "Projectile",
    "projectile",
    "summons an alluring decoy creature",
    "Conjures an alluring decoy creature that draws enemies toward it.",
    () =>
      makeCircleGraph({
        lob: { speed: 9, duration: 0.5, gravity: 0.8, radius: 0.2 },
        effects: [creature(0.5), charm(0.5)],
        radius: 3.0,
        upkeepRate: 20,
        falloff: 0.5,
      }),
  ),
  entry(
    "Summon Egg",
    "Projectile",
    "projectile",
    "lobbed egg hatching a friendly creature",
    "Throws a fragile egg that hatches an allied creature where it breaks.",
    () => bolt({ carrierMeasure: "creature", speed: 13, dur: 1.6, body: 0.14, radius: 1.2, gravity: 0.85, effects: [creature(1)] }),
  ),
  entry(
    "Summon Hollow Egg",
    "Projectile",
    "projectile",
    "REST relay: lobbed egg -> stored spell",
    "Lobbed hollow egg shell that releases a stored payload spell when cracked open.",
    () => relay({ speed: 13, dur: 1.5, body: 0.14, gravity: 0.85, effects: [solid(0.5), kin(0.5)] }, "rest"),
  ),
  entry(
    "Summon Explosive Box",
    "Projectile",
    "projectile",
    "2-stage Graph: gunpowder crate -> proximity sensor blast",
    "Drops a volatile explosive crate that detonates violently when struck.",
    () => makeCrateMineGraph(8, 0.22, 2.2, 3.6),
  ),
  entry(
    "Summon Large Explosive Box",
    "Projectile",
    "projectile",
    "2-stage Graph: large gunpowder crate -> 5.4m shockwave",
    "Drops a massive unstable munitions crate primed for a 5.4m blast.",
    () => makeCrateMineGraph(7, 0.3, 2.6, 5.4),
  ),
  entry(
    "Summon Fish",
    "Projectile",
    "projectile",
    "flopping bouncy summoned fish",
    "Conjures a slippery, flopping fish that bounces cheerfully across the floor.",
    () =>
      bolt({
        carrierMeasure: "creature",
        speed: 11,
        dur: 2.2,
        body: 0.14,
        radius: 1.0,
        gravity: 0.85,
        bounce: 4,
        effects: [creature(0.6), liquid(0.4)],
      }),
  ),
  entry(
    "Summon Missile",
    "Projectile",
    "projectile",
    "homing guided summoned rocket",
    "Deploys a seeking guided missile that locks onto foes and detonates.",
    () =>
      bolt({
        carrierMeasure: "heat",
        speed: 16,
        dur: 2.8,
        body: 0.16,
        radius: 3.2,
        gravity: 0.05,
        homing: 3.2,
        effects: [heat(0.45), harm(0.35), kin(0.2)],
      }),
    { aim: "off-target" },
  ),
  entry(
    "Summon Rock Spirit",
    "Projectile",
    "projectile",
    "summons a sturdy earth spirit ally",
    "Summons a rocky elemental spirit that tumbles forward and batters enemies.",
    () =>
      bolt({
        carrierMeasure: "creature",
        speed: 10,
        dur: 2.6,
        body: 0.24,
        radius: 1.6,
        gravity: 0.8,
        homing: 1.5,
        effects: [creature(0.55), solid(0.25), kin(0.2)],
      }),
  ),
  entry(
    "Summon Tentacle",
    "Projectile",
    "projectile",
    "whipping 6.2m line lash",
    "Lashes out instantly with a shadowy eldritch tentacle that slashes and pulls.",
    () => beam([harm(0.65), kin(0.35)], 6.2, 0.45, 0, SHAPE.LINE, 0.35),
  ),
  entry(
    "Summon Tentacle With Timer",
    "Projectile",
    "projectile",
    "Tentacle lash + REST timer follow-up spell",
    "Eldritch tentacle that discharges a linked spell at the end of its lash.",
    () =>
      relay(
        {
          speed: 26,
          dur: 0.22,
          body: 0.14,
          gravity: 0,
          pierce: 4,
          trail: { effects: [harm(0.65), kin(0.35)], radius: 0.5, weight: 0.4 },
          effects: [harm(0.65), kin(0.35)],
        },
        "rest",
        [freeze(0.6), harm(0.4)],
      ),
  ),
  entry(
    "Worm Launcher",
    "Projectile",
    "projectile",
    "giant burrowing pierce(14) terrain-eating worm",
    "Unleashes a massive tunnelling worm that chews clean through solid rock.",
    () =>
      bolt({
        carrierMeasure: "creature",
        speed: 13,
        dur: 3.4,
        body: 0.32,
        radius: 1.8,
        gravity: 0.15,
        pierce: 14,
        homing: 1.6,
        effects: [creature(0.4), harm(0.6)],
        trail: { effects: [harm(1)], radius: 1.5, weight: 0.65 },
      }),
  ),
  entry(
    "Teleport Bolt",
    "Projectile",
    "projectile",
    "fast displacement bolt (teleport)",
    "Warps the caster directly to wherever the bolt strikes or expires.",
    () => bolt({ carrierMeasure: "teleport", speed: 46, dur: 0.9, body: 0.06, radius: 1.0, gravity: 0.05, effects: [tele(0.8), rad(0.2)] }),
    { featured: true },
  ),
  entry(
    "Small Teleport Bolt",
    "Projectile",
    "projectile",
    "snappy short-fuse rapid teleport bolt",
    "Noita's beloved high-speed movement bolt: brief fuse, instant crisp blinks.",
    () => bolt({ carrierMeasure: "teleport", speed: 52, dur: 0.24, body: 0.05, radius: 0.85, gravity: 0, effects: [tele(0.85), rad(0.15)] }),
    { featured: true },
  ),
  entry(
    "Homebringer Teleport Bolt",
    "Projectile",
    "projectile",
    "inward teleport pull",
    "Warps any struck creature right back toward the caster.",
    () =>
      bolt({
        carrierMeasure: "teleport",
        speed: 42,
        dur: 1.0,
        body: 0.07,
        radius: 1.2,
        gravity: 0.05,
        effects: [tele(0.7), eff("kinetic", 0.3, { sign: -1 })],
      }),
  ),
  entry(
    "Return",
    "Projectile",
    "projectile",
    "delayed spatial recall anchor (2.2s)",
    "Marks a glowing temporal beacon and teleports the caster back to it when the fuse finishes.",
    () =>
      makeDelayGraph({
        duration: 2.2,
        warningEffects: [rad(1)],
        warningWeight: 0.15,
        warningRadius: 1.2,
        effects: [tele(0.8), rad(0.2)],
        burstRadius: 2.2,
      }),
  ),
  entry(
    "Swapper",
    "Projectile",
    "projectile",
    "high-speed position-swapping bolt",
    "Exchanges the positions of the caster and whatever creature it hits.",
    () => bolt({ carrierMeasure: "teleport", speed: 48, dur: 1.1, body: 0.07, radius: 1.0, gravity: 0.02, effects: [tele(0.75), kin(0.25)] }),
  ),

  // =========================================================================
  // 2. STATIC PROJECTILES (38 entries)
  // =========================================================================
  entry(
    "Horizontal Barrier",
    "Static Projectile",
    "static",
    "wall(6.5 x 0.35) sustained energy barrier",
    "Suspends a lethal horizontal beam wall of crackling energy across the battlefield.",
    () => beam([harm(0.55), elec(0.25), rad(0.2)], 6.5, 0.35, 25, SHAPE.WALL, 0.2),
  ),
  entry(
    "Vertical Barrier",
    "Static Projectile",
    "static",
    "line(6.5 x 0.35) sustained energy beam",
    "Projects a tall cutting vertical energy barrier.",
    () => beam([harm(0.55), elec(0.25), rad(0.2)], 6.5, 0.35, 25, SHAPE.LINE, 0.2),
  ),
  entry(
    "Square Barrier",
    "Static Projectile",
    "static",
    "shell(3.6) perimeter energy cage",
    "Surrounds the cast point with a closed cutting perimeter barrier.",
    () => makeCircleGraph({ effects: [harm(0.55), elec(0.25), rad(0.2)], radius: 3.6, shape: SHAPE.SHELL, upkeepRate: 25, falloff: 0.2 }),
  ),
  entry(
    "Circle of Displacement",
    "Static Projectile",
    "static",
    "sustained teleportation scatter ring",
    "Mystic circle that randomly teleports creatures caught inside it.",
    () => makeCircleGraph({ effects: [tele(0.75), rad(0.25)], radius: 4.2, upkeepRate: 28 }),
  ),
  entry(
    "Circle of Fervour",
    "Static Projectile",
    "static",
    "sustained berserk frenzy circle",
    "Infuses creatures inside the circle with berserk ferocity.",
    () => makeCircleGraph({ effects: [charm(0.7), heat(0.3)], radius: 4.4, upkeepRate: 24 }),
  ),
  entry(
    "Circle of Shielding",
    "Static Projectile",
    "static",
    "shell(3.2) protective deflection dome",
    "Raises a shimmering protective dome that shields against incoming projectiles.",
    () => makeCircleGraph({ effects: [shield(0.75), kin(0.25)], radius: 3.2, shape: SHAPE.SHELL, upkeepRate: 20, falloff: 0.2 }),
    { featured: true },
  ),
  entry(
    "Circle of Thunder",
    "Static Projectile",
    "static",
    "crackling storm ring (electricity + kinetic)",
    "Electrifies a wide ring with continuous lightning arcs.",
    () => makeCircleGraph({ effects: [elec(0.7), kin(0.2), rad(0.1)], radius: 4.4, upkeepRate: 26 }),
  ),
  entry(
    "Circle of Transmogrification",
    "Static Projectile",
    "static",
    "sheep polymorph transformation ring",
    "Transforms creatures entering the circle into harmless sheep.",
    () => makeCircleGraph({ effects: [poly(0.8), rad(0.2)], radius: 4.0, upkeepRate: 24 }),
  ),
  entry(
    "Circle of Unstable Metamorphosis",
    "Static Projectile",
    "static",
    "chaotic unstable polymorph ring",
    "Chaotically polymorphs creatures inside into random monsters.",
    () => makeCircleGraph({ effects: [poly(0.6), charm(0.25), rad(0.15)], radius: 4.2, upkeepRate: 24 }),
  ),
  entry(
    "Oil Cloud",
    "Static Projectile",
    "static",
    "periodic cloud pouring flammable oil",
    "Conjures a dark cloud that rains slippery flammable oil.",
    () => makeCloudGraph({ effects: [oil(1)] }),
  ),
  entry(
    "Blood Cloud",
    "Static Projectile",
    "static",
    "periodic cloud pouring crimson blood",
    "Conjures an eerie cloud raining thick blood (priming Crit-on-Bloody).",
    () => makeCloudGraph({ effects: [blood(1)] }),
  ),
  entry(
    "Acid Cloud",
    "Static Projectile",
    "static",
    "periodic cloud pouring corrosive acid",
    "Conjures a sizzling cloud raining rock-melting acid.",
    () => makeCloudGraph({ effects: [acid(1)] }),
  ),
  entry(
    "Destruction",
    "Static Projectile",
    "static",
    "wide 14m entity-annihilating radiant wave",
    "Unleashes an immense screen-clearing purge wave obliterating nearby enemies.",
    () => makeExplosionGraph({ effects: [harm(0.6), curse(0.25), rad(0.15)], radius: 14.0, falloff: 0.3 }),
  ),
  entry(
    "Explosive Detonator",
    "Static Projectile",
    "static",
    "9m projectile/explosive detonation pulse",
    "Emits a shockwave that detonates all nearby explosives and volatile projectiles.",
    () => makeExplosionGraph({ effects: [convSpell(0.5), heat(0.25), kin(0.25)], radius: 9.0, falloff: 0.4 }),
  ),
  entry(
    "Glittering Field",
    "Static Projectile",
    "static",
    "periodic sparkling explosive field",
    "Creates a glittering zone that pops with rapid mini-explosions over time.",
    () => makeCloudGraph({ effects: [heat(0.45), rad(0.35), kin(0.2)], radius: 3.8, cooldown: 0.25, falloff: 1.0 }),
  ),
  entry(
    "Meteorisade",
    "Static Projectile",
    "static",
    "2-stage Graph: periodic sky driver -> falling blazing meteors",
    "Calls down a cataclysmic storm of flaming meteors raining across the arena.",
    () => {
      const skySub = makeSubgraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode(
            "sky",
            "mana",
            "periodic",
            periodicParams({ rate: 28, cooldown: 0.65, radius: 6.0 }),
          ),
        ],
        [{ from: "in", to: "sky", weight: 1 }],
        { id: "meteorisade_sky" },
      );
      const meteorSub = makeBoltSubgraph({
        subgraphName: "meteorisade_rock",
        carrierMeasure: "heat",
        speed: 18,
        pitch: -1.1,
        count: 2,
        spread: 0.4,
        duration: 1.0,
        gravity: 0.8,
        radius: 0.24,
        endBurst: { effects: [heat(0.45), harm(0.35), lava(0.2)], radius: 3.6, falloff: 1.3 },
      });
      return multiInstanceGraph({
        subgraphs: { meteorisade_sky: skySub, meteorisade_rock: meteorSub },
        instances: [
          { graph: "meteorisade_sky", name: "sky" },
          { graph: "meteorisade_rock", name: "meteors" },
        ],
        channels: [
          { from: instEnd("sky", "sky"), to: instEnd("meteors", "in"), exit: "match", weight: 1 },
          { from: instEnd("sky", "sky"), to: instEnd("meteors", "in"), exit: "rest", weight: 1 },
        ],
      });
    },
    { featured: true },
  ),
  entry(
    "Summon Fly Swarm",
    "Static Projectile",
    "static",
    "count=6 homing buzzing fly swarm",
    "Summons a swarm of six angry flies that pursue nearby enemies.",
    () =>
      bolt({
        carrierMeasure: "creature",
        speed: 8,
        dur: 4.5,
        count: 6,
        spread: 1.2,
        body: 0.08,
        radius: 0.9,
        gravity: 0,
        homing: 2.8,
        pathMode: PATH_MODE.CHAOTIC,
        effects: [creature(0.5), harm(0.5)],
      }),
    { aim: "off-target" },
  ),
  entry(
    "Summon Firebug Swarm",
    "Static Projectile",
    "static",
    "count=5 homing fiery firebug swarm",
    "Summons five blazing firebugs that dive-bomb and ignite foes.",
    () =>
      bolt({
        carrierMeasure: "creature",
        speed: 8,
        dur: 4.5,
        count: 5,
        spread: 1.1,
        body: 0.09,
        radius: 1.1,
        gravity: 0,
        homing: 2.6,
        pathMode: PATH_MODE.CHAOTIC,
        effects: [creature(0.4), heat(0.6)],
      }),
    { aim: "off-target" },
  ),
  entry(
    "Summon Wasp Swarm",
    "Static Projectile",
    "static",
    "count=6 venomous homing wasp swarm",
    "Summons six fast venomous wasps that sting and poison targets.",
    () =>
      bolt({
        carrierMeasure: "creature",
        speed: 11,
        dur: 4.5,
        count: 6,
        spread: 1.0,
        body: 0.07,
        radius: 0.9,
        gravity: 0,
        homing: 3.4,
        pathMode: PATH_MODE.CHAOTIC,
        effects: [creature(0.4), poison(0.6)],
      }),
    { aim: "off-target" },
  ),
  entry(
    "Summon Friendly Fly",
    "Static Projectile",
    "static",
    "persistent loyal homing fly ally",
    "Conjures a hardy friendly fly companion that patrols and wards off threats.",
    () => bolt({ carrierMeasure: "creature", speed: 9, dur: 6.0, body: 0.1, radius: 1.1, gravity: 0, homing: 3.0, effects: [creature(0.6), shield(0.4)] }),
  ),
  entry(
    "Delayed Spellcast",
    "Static Projectile",
    "static",
    "2-stage Graph: stationary 1.2s delay -> triple burst",
    "Suspends a glowing node in mid-air that casts a triple volley after 1.2 seconds.",
    () =>
      makeDelayGraph({
        duration: 1.2,
        warningEffects: [rad(1)],
        warningWeight: 0.12,
        warningRadius: 0.9,
        payloadSubgraph: makeBoltSubgraph({
          subgraphName: "delayed_triple",
          speed: 28,
          duration: 1.0,
          count: 3,
          spread: 0.55,
          endBurst: { effects: [harm(0.55), kin(0.45)], radius: 0.9 },
        }),
      }),
  ),
  entry(
    "Muodonmuutos",
    "Static Projectile",
    "static",
    "wide polymorph + transmutation field",
    "Ancient Finnish metamorphosis field warping both creatures and matter.",
    () => makeCircleGraph({ effects: [poly(0.6), transmute(0.4)], radius: 4.6, upkeepRate: 26 }),
  ),
  entry(
    "Projectile Gravity Field",
    "Static Projectile",
    "static",
    "inward vortex pulling & slowing projectiles",
    "Creates a dense gravity well that captures passing projectiles and drags them inward.",
    () =>
      makeModulateGraph({
        kind: MOD_KIND.FRICTION,
        radius: 4.8,
        strength: 0.75,
        upkeepRate: 20,
        companionEffects: [eff("kinetic", 0.6, { sign: -1 }), convSpell(0.4)],
        companionWeight: 0.7,
      }),
  ),
  entry(
    "Projectile Thunder Field",
    "Static Projectile",
    "static",
    "electrifying projectile-conversion aura",
    "Electrifies projectiles crossing the field, turning them into arcing thunderbolts.",
    () => makeCircleGraph({ effects: [elec(0.65), convSpell(0.35)], radius: 4.6, upkeepRate: 24 }),
  ),
  entry(
    "Projectile Transmutation Field",
    "Static Projectile",
    "static",
    "turns incoming projectiles into harmless critters",
    "Protective mystic zone transmuting hostile projectiles into harmless creatures.",
    () => makeCircleGraph({ effects: [poly(0.5), convSpell(0.5)], radius: 4.6, upkeepRate: 24 }),
  ),
  entry(
    "Giga Black Hole",
    "Static Projectile",
    "static",
    "expanding growth(3.8) stationary singularity",
    "Stationary super-massive black hole expanding outward while devouring rock and bodies.",
    () =>
      makeModulateGraph({
        kind: MOD_KIND.GRAVITY,
        radius: 6.5,
        strength: -0.8,
        upkeepRate: 20,
        companionEffects: [harm(0.65, { growth: 3.8 }), eff("kinetic", 0.35, { sign: -1, growth: 3.8 })],
        companionWeight: 0.8,
        companionRadius: 2.2,
      }),
  ),
  entry(
    "Omega Black Hole",
    "Static Projectile",
    "static",
    "moving growth(4.5) super-singularity",
    "Slowly drifting apocalyptic void consuming everything across an expanding 9m swath.",
    () =>
      bolt({
        speed: 2.2,
        dur: 6.0,
        body: 0.55,
        gravity: 0,
        pierce: 16,
        upkeepRate: 24,
        trail: { effects: [harm(0.65, { growth: 4.5 }), eff("kinetic", 0.25, { sign: -1, growth: 4.5 }), rad(0.1)], radius: 2.4, weight: 0.8 },
        effects: [harm(0.65), kin(0.25), rad(0.1)],
        radius: 5.5,
      }),
  ),
  entry(
    "Giga White Hole",
    "Static Projectile",
    "static",
    "expanding growth(3.8) repulsive radiant star",
    "Stationary expanding white singularity blasting debris and foes forcefully outward.",
    () =>
      makeModulateGraph({
        kind: MOD_KIND.GRAVITY,
        radius: 6.5,
        strength: -0.6,
        upkeepRate: 20,
        companionEffects: [rad(0.5, { growth: 3.8 }), kin(0.35, { growth: 3.8 }), harm(0.15, { growth: 3.8 })],
        companionWeight: 0.8,
        companionRadius: 2.2,
      }),
    { featured: true },
  ),
  entry(
    "Omega White Hole",
    "Static Projectile",
    "static",
    "moving growth(4.5) repulsive super-star",
    "Drifting incandescent white hole hurling everything outward in a radiant tempest.",
    () =>
      bolt({
        carrierMeasure: "radiance",
        speed: 2.2,
        dur: 6.0,
        body: 0.55,
        gravity: 0,
        pierce: 16,
        upkeepRate: 24,
        trail: { effects: [rad(0.45, { growth: 4.5 }), kin(0.35, { growth: 4.5 }), heat(0.2, { growth: 4.5 })], radius: 2.4, weight: 0.8 },
        effects: [rad(0.45), kin(0.35), heat(0.2)],
        radius: 5.5,
      }),
  ),
  entry(
    "Explosion",
    "Static Projectile",
    "static",
    "instant 3.4m concussive shockwave",
    "Clean, instant omnidirectional concussive detonation.",
    () => makeExplosionGraph({ effects: [harm(0.5), kin(0.35), heat(0.15)], radius: 3.4 }),
  ),
  entry(
    "Explosion of Brimstone",
    "Static Projectile",
    "static",
    "fiery sulfur detonation (3.8m)",
    "Scorching sulfurous explosion bathing the area in intense flames.",
    () => makeExplosionGraph({ effects: [heat(0.6), harm(0.25), kin(0.15)], radius: 3.8 }),
  ),
  entry(
    "Explosion of Poison",
    "Static Projectile",
    "static",
    "venomous toxin blast (3.8m)",
    "Erupts into a choking green cloud of lethal poison.",
    () => makeExplosionGraph({ effects: [poison(0.65), harm(0.2), kin(0.15)], radius: 3.8 }),
  ),
  entry(
    "Explosion of Spirits",
    "Static Projectile",
    "static",
    "drenching whiskey shockwave (4.0m)",
    "Shatters a spectral cask of spirits, soaking everything nearby in alcohol.",
    () => makeExplosionGraph({ effects: [alcohol(0.65), kin(0.2), heat(0.15)], radius: 4.0 }),
  ),
  entry(
    "Explosion of Thunder",
    "Static Projectile",
    "static",
    "blinding electric shockwave (4.2m)",
    "Violent thunderclap discharging intense electrical shock across 4.2m.",
    () => makeExplosionGraph({ effects: [elec(0.65), kin(0.25), rad(0.1)], radius: 4.2 }),
  ),
  entry(
    "Magical Explosion",
    "Static Projectile",
    "static",
    "arcane radiant blast (3.6m)",
    "Pure magical shockwave bursting with radiance and force.",
    () => makeExplosionGraph({ effects: [harm(0.45), rad(0.3), kin(0.25)], radius: 3.6 }),
  ),
  entry(
    "Liquid Vacuum Field",
    "Static Projectile",
    "static",
    "inward vortex drawing nearby liquids",
    "Swirling suction field pulling all nearby liquids toward the center.",
    () => makeCircleGraph({ effects: [liquid(0.5), eff("kinetic", 0.5, { sign: -1 })], radius: 5.0, upkeepRate: 24, falloff: 0.4 }),
  ),
  entry(
    "Powder Vacuum Field",
    "Static Projectile",
    "static",
    "inward vortex gathering powders & rubble",
    "Swirling suction field drawing loose powders and granular debris inward.",
    () => makeCircleGraph({ effects: [granular(0.5), eff("kinetic", 0.5, { sign: -1 })], radius: 5.0, upkeepRate: 24, falloff: 0.4 }),
  ),
  entry(
    "Vacuum Field",
    "Static Projectile",
    "static",
    "total suction vortex for bodies & projectiles",
    "Powerful vacuum vortex dragging creatures, items, and projectiles into its core.",
    () => makeCircleGraph({ effects: [eff("kinetic", 0.7, { sign: -1 }), convSpell(0.3)], radius: 5.6, upkeepRate: 24, falloff: 0.35 }),
  ),

  // =========================================================================
  // 3. PASSIVE (4 entries)
  // =========================================================================
  entry(
    "Energy Shield",
    "Passive",
    "passive",
    "sustained 360 deg deflection shell around caster",
    "Continuous energy dome around the caster deflecting incoming shots.",
    () => makeCircleGraph({ effects: [shield(0.7), kin(0.3)], radius: 1.9, shape: SHAPE.SHELL, upkeepRate: 14, falloff: 0.2 }),
    { featured: true },
  ),
  entry(
    "Energy Shield Sector",
    "Passive",
    "passive",
    "directional forward shield cone",
    "Focused forward shield arc blocking projectiles in the aim direction.",
    () => beam([shield(0.75), kin(0.25)], 2.4, 2.4, 14, SHAPE.CONE, 0.2, DIR_MODE.FORWARD),
  ),
  entry(
    "Summon Tiny Ghost",
    "Passive",
    "passive",
    "orbiting hovering spirit companion",
    "Conjures a tiny friendly ghost orbiting the caster and firing spectral sparks.",
    () =>
      bolt({
        carrierMeasure: "creature",
        speed: 8,
        dur: 7.0,
        body: 0.1,
        radius: 1.0,
        contactHit: true,
        gravity: 0,
        pierce: 4,
        pathMode: PATH_MODE.ORBIT,
        effects: [creature(0.5), rad(0.3), harm(0.2)],
      }),
  ),
  entry(
    "Electric Torch",
    "Passive",
    "passive",
    "sustained short-range electrical wand aura",
    "Charges the wand tip with crackling electricity that zaps nearby water and foes.",
    () => makeCircleGraph({ effects: [elec(0.7), rad(0.3)], radius: 1.8, upkeepRate: 16, falloff: 0.5 }),
  ),

  // =========================================================================
  // 4. UTILITY (20 entries)
  // =========================================================================
  entry(
    "All-Seeing Eye",
    "Utility",
    "utility",
    "wide 14m revelation vision pulse",
    "Illuminates dark caverns and reveals hidden creatures across a 14m radius.",
    () => makeCircleGraph({ effects: [vision(0.8), rad(0.2)], radius: 14.0, upkeepRate: 28, falloff: 0.2 }),
    { featured: true },
  ),
  entry(
    "Inner Spell",
    "Utility",
    "utility",
    "zero-offset self-centered cast",
    "Casts a concentrated pulse directly centered on the caster's own locus.",
    () => makeCircleGraph({ effects: [rad(0.5), kin(0.5)], radius: 1.3, upkeepRate: 0, falloff: 0.4 }),
  ),
  entry(
    "Iplicate Spell",
    "Utility",
    "utility",
    "tight 2-shot precision volley",
    "Tight dual-projectile precision spread.",
    () => bolt({ speed: 34, dur: 1.1, count: 2, spread: 0.08, effects: [kin(0.6), harm(0.4)] }),
  ),
  entry(
    "Yplicate Spell",
    "Utility",
    "utility",
    "3-shot Y-formation spread",
    "Three projectiles launched in a crisp Y-shaped spread.",
    () => bolt({ speed: 34, dur: 1.1, count: 3, spread: 0.28, effects: [kin(0.6), harm(0.4)] }),
  ),
  entry(
    "Tiplicate Spell",
    "Utility",
    "utility",
    "4-shot T-formation spread",
    "Four projectiles launched in a crisp T-shaped fan.",
    () => bolt({ speed: 34, dur: 1.1, count: 4, spread: 0.42, effects: [kin(0.6), harm(0.4)] }),
  ),
  entry(
    "Wuplicate Spell",
    "Utility",
    "utility",
    "5-shot W-formation spread",
    "Five projectiles launched across a symmetric W-fan.",
    () => bolt({ speed: 34, dur: 1.1, count: 5, spread: 0.55, effects: [kin(0.6), harm(0.4)] }),
  ),
  entry(
    "Quplicate Spell",
    "Utility",
    "utility",
    "6-shot concentrated fan",
    "Six-projectile fan volley.",
    () => bolt({ speed: 34, dur: 1.1, count: 6, spread: 0.68, effects: [kin(0.6), harm(0.4)] }),
  ),
  entry(
    "Peplicate Spell",
    "Utility",
    "utility",
    "7-shot sweeping fan",
    "Seven-projectile sweeping volley.",
    () => bolt({ speed: 34, dur: 1.1, count: 7, spread: 0.8, effects: [kin(0.6), harm(0.4)] }),
  ),
  entry(
    "Heplicate Spell",
    "Utility",
    "utility",
    "8-shot wide arc volley",
    "Eight-projectile wide arc barrage.",
    () => bolt({ speed: 34, dur: 1.1, count: 8, spread: 0.92, effects: [kin(0.6), harm(0.4)] }),
  ),
  entry(
    "Long-Distance Cast",
    "Utility",
    "utility",
    "piercing ghost relay -> casts payload through walls",
    "Projects an invisible wall-piercing relay and casts a payload on the far side.",
    () => relay({ speed: 32, dur: 0.28, body: 0.05, gravity: 0, pierce: 10, effects: [rad(1)] }, "rest"),
    { featured: true },
  ),
  entry(
    "Teleporting Cast",
    "Utility",
    "utility",
    "homing phantom relay -> casts on nearest foe",
    "Warps the cast origin directly onto the nearest enemy before firing the payload.",
    () => relay({ carrierMeasure: "teleport", speed: 55, dur: 0.32, body: 0.05, gravity: 0, homing: 6, pierce: 8, effects: [tele(1)] }, "rest"),
    { aim: "off-target" },
  ),
  entry(
    "Warp Cast",
    "Utility",
    "utility",
    "instant 95 m/s long-range warp relay",
    "Instantaneously leaps forward along the aim line to cast from far ahead.",
    () => relay({ carrierMeasure: "teleport", speed: 95, dur: 0.14, body: 0.05, gravity: 0, pierce: 12, effects: [tele(0.7), rad(0.3)] }, "rest"),
  ),
  entry(
    "Spells To Acid",
    "Utility",
    "utility",
    "6.5m field converting projectiles into acid",
    "Transmutes all nearby in-flight projectiles into corrosive splashes of acid.",
    () => makeSpellsToGraph({ effects: [acid(1)] }),
  ),
  entry(
    "Spells To Black Holes",
    "Utility",
    "utility",
    "6.5m field converting projectiles into black holes",
    "Turns every nearby projectile into a rock-eating mini black hole.",
    () => makeSpellsToGraph({ effects: [harm(0.7), eff("kinetic", 0.3, { sign: -1 })] }),
  ),
  entry(
    "Spells To Death Crosses",
    "Utility",
    "utility",
    "6.5m field converting projectiles into death crosses",
    "Turns nearby projectiles into delayed explosive Death Crosses.",
    () => makeSpellsToGraph({ effects: [harm(0.7), rad(0.3)] }),
  ),
  entry(
    "Spells To Magic Missiles",
    "Utility",
    "utility",
    "6.5m field converting projectiles into missiles",
    "Transforms nearby projectiles into explosive Magic Missiles.",
    () => makeSpellsToGraph({ effects: [heat(0.62), kin(0.38)] }),
  ),
  entry(
    "Spells To Nukes",
    "Utility",
    "utility",
    "7.5m apocalyptic field converting projectiles to nukes",
    "Catastrophically transforms every projectile in flight into a full Nuke.",
    () => makeSpellsToGraph({ effects: [heat(0.5), harm(0.5)], radius: 7.5, transmuteWeight: 0.3 }),
  ),
  entry(
    "Spells To Giga Sawblades",
    "Utility",
    "utility",
    "6.5m field turning projectiles into giga sawblades",
    "Converts all nearby projectiles into lethal returning Giga Sawblades.",
    () => makeSpellsToGraph({ effects: [harm(0.77), kin(0.23)] }),
  ),
  entry(
    "Summon Taikasauva",
    "Utility",
    "utility",
    "conjures an autonomous animated wand spirit",
    "Summons a floating animated magic wand spirit that attacks nearby foes.",
    () => bolt({ carrierMeasure: "creature", speed: 8, dur: 5.0, body: 0.14, radius: 1.4, gravity: 0, homing: 2.5, effects: [creature(0.55), rad(0.25), elec(0.2)] }),
  ),
  entry(
    "Summon Platform",
    "Utility",
    "utility",
    "wall(4.2 x 0.45) flat solid stone platform",
    "Conjures a sturdy temporary stone ledge in mid-air.",
    () => beam([solid(1)], 4.2, 0.45, 0, SHAPE.WALL, 0),
  ),

  // =========================================================================
  // 5. MATERIAL (24 entries)
  // =========================================================================
  entry(
    "Water",
    "Material",
    "material",
    "lobbed liquid splash",
    "Conjures a cooling splash of clean water.",
    () => makeMaterialSplashGraph({ material: "liquid" }),
  ),
  entry(
    "Oil",
    "Material",
    "material",
    "lobbed flammable oil splash",
    "Conjures a slick splash of flammable oil.",
    () => makeMaterialSplashGraph({ material: "oil" }),
  ),
  entry(
    "Acid",
    "Material",
    "material",
    "lobbed corrosive acid dollop",
    "Conjures a sizzling dollop of rock-dissolving acid.",
    () => makeMaterialSplashGraph({ material: "acid" }),
  ),
  entry(
    "Blood",
    "Material",
    "material",
    "lobbed blood splash",
    "Conjures a splash of fresh blood.",
    () => makeMaterialSplashGraph({ material: "blood" }),
  ),
  entry(
    "Cement",
    "Material",
    "material",
    "lobbed hardening cement glob",
    "Conjures wet cement that solidifies into durable stone.",
    () => makeMaterialSplashGraph({ material: "solid" }),
  ),
  entry(
    "Chunk of Soil",
    "Material",
    "material",
    "lobbed granular soil mound",
    "Conjures a heavy clod of earth and gravel.",
    () => makeMaterialSplashGraph({ material: "granular", splashRadius: 2.1 }),
  ),
  entry(
    "Circle of water",
    "Material",
    "material",
    "expanding water pool (growth=2.6)",
    "Generates a rapidly expanding sphere of clean water.",
    () => makeCircleGraph({ effects: [liquid(1)], radius: 1.6, growth: 2.6, upkeepRate: 30 }),
  ),
  entry(
    "Circle of Fire",
    "Material",
    "material",
    "expanding fiery shell ring (growth=2.2)",
    "Ignites an expanding ring of roaring fire.",
    () => makeCircleGraph({ effects: [heat(0.8), rad(0.2)], radius: 2.2, shape: SHAPE.SHELL, growth: 2.2, upkeepRate: 30 }),
  ),
  entry(
    "Circle of Oil",
    "Material",
    "material",
    "expanding flammable oil pool (growth=2.6)",
    "Floods an expanding circle with flammable oil.",
    () => makeCircleGraph({ effects: [oil(1)], radius: 1.6, growth: 2.6, upkeepRate: 30 }),
  ),
  entry(
    "Sea Of Water",
    "Material",
    "material",
    "ring + sphere flooding water deluge",
    "Drowns a wide basin in a torrential sea of water.",
    () => makeSeaGraph({ effects: [liquid(1)] }),
  ),
  entry(
    "Sea Of Oil",
    "Material",
    "material",
    "ring + sphere flammable oil deluge",
    "Floods the room with a vast slick of flammable oil.",
    () => makeSeaGraph({ effects: [oil(1)] }),
  ),
  entry(
    "Sea Of Acid",
    "Material",
    "material",
    "ring + sphere corrosive acid deluge",
    "Unleashes an arena-melting sea of acid.",
    () => makeSeaGraph({ effects: [acid(0.85), harm(0.15)] }),
    { featured: true },
  ),
  entry(
    "Sea Of Alcohol",
    "Material",
    "material",
    "ring + sphere volatile whiskey deluge",
    "Floods the arena with intoxicating flammable alcohol.",
    () => makeSeaGraph({ effects: [alcohol(1)] }),
  ),
  entry(
    "Sea Of Flammable Gas",
    "Material",
    "material",
    "ring + sphere explosive gas cloud",
    "Fills the air with a vast, volatile cloud of flammable gas.",
    () => makeSeaGraph({ effects: [smoke(0.75), heat(0.25)] }),
  ),
  entry(
    "Sea of Mimicium",
    "Material",
    "material",
    "alchemical mimic liquid deluge",
    "Pours reactive mimicium that copies whatever liquid it touches.",
    () => makeSeaGraph({ effects: [liquid(0.5), transmute(0.5)] }),
  ),
  entry(
    "Summon Swamp",
    "Material",
    "material",
    "wide basin of peat & swamp slurry",
    "Conjures a murky bog of peat and swamp water.",
    () => makeSeaGraph({ effects: [swamp(0.7), slime(0.3)] }),
  ),
  entry(
    "Touch Of Water",
    "Material",
    "material",
    "alchemical transmute -> water",
    "Instantly transmutes rock, foes, and everything in reach into pure water.",
    () => makeTouchOfGraph({ material: "liquid" }),
  ),
  entry(
    "Touch Of Oil",
    "Material",
    "material",
    "alchemical transmute -> oil",
    "Instantly transmutes everything in a 2.8m sphere into flammable oil.",
    () => makeTouchOfGraph({ material: "oil" }),
  ),
  entry(
    "Touch Of Blood",
    "Material",
    "material",
    "alchemical transmute -> blood",
    "Instantly transmutes matter and creatures in reach into blood.",
    () => makeTouchOfGraph({ material: "blood" }),
  ),
  entry(
    "Touch Of Smoke",
    "Material",
    "material",
    "alchemical transmute -> smoke",
    "Vaporizes solid matter and targets into harmless billowing smoke.",
    () => makeTouchOfGraph({ material: "heat" }),
  ),
  entry(
    "Touch Of Spirits",
    "Material",
    "material",
    "alchemical transmute -> alcohol",
    "Transmutes everything in reach into pure whiskey.",
    () => makeTouchOfGraph({ material: "alcohol" }),
  ),
  entry(
    "Touch Of Gold",
    "Material",
    "material",
    "Midas transmute -> gold dust",
    "Legendary Midas spell: turns stone and enemies alike into glittering gold.",
    () => makeTouchOfGraph({ material: "granular", extraEffects: [rad(0.2)] }),
    { featured: true },
  ),
  entry(
    "Touch of Gold?",
    "Material",
    "material",
    "suspicious Midas transmute -> gold + unstable twist",
    "Suspicious alchemy: mostly gold, with a dubious unstable twist.",
    () => makeTouchOfGraph({ material: "granular", extraEffects: [poly(0.2)] }),
  ),
  entry(
    "Touch of Grass",
    "Material",
    "material",
    "verdant transmute -> fertile soil + healing",
    "Turns everything in reach into peaceful fertile soil and grass.",
    () => makeTouchOfGraph({ material: "granular", extraEffects: [healing(0.2)] }),
  ),

  // =========================================================================
  // 6. MULTICAST (14 entries)
  // =========================================================================
  entry(
    "Double Spell",
    "Multicast",
    "multicast",
    "2 parallel instances sharing root dyadic fan-out",
    "Casts two spells simultaneously side-by-side.",
    () => makeFormationGraph({ angles: [{ yaw: -0.04 }, { yaw: 0.04 }] }),
  ),
  entry(
    "Triple Spell",
    "Multicast",
    "multicast",
    "3 parallel instances with exact 1/3 dyadic weights",
    "Casts three spells simultaneously in a crisp cluster.",
    () => makeFormationGraph({ angles: [{ yaw: -0.08 }, { yaw: 0 }, { yaw: 0.08 }] }),
  ),
  entry(
    "Quadruple Spell",
    "Multicast",
    "multicast",
    "4 parallel instances with exact 1/4 dyadic weights",
    "Casts four spells simultaneously in one cast.",
    () => makeFormationGraph({ angles: [{ yaw: -0.12 }, { yaw: -0.04 }, { yaw: 0.04 }, { yaw: 0.12 }] }),
  ),
  entry(
    "Octuple Spell",
    "Multicast",
    "multicast",
    "8 parallel instances in a sweeping fan",
    "Unleashes eight spells simultaneously in a sweeping fan.",
    () => makeFormationGraph({ angles: [-0.28, -0.2, -0.12, -0.04, 0.04, 0.12, 0.2, 0.28].map((yaw) => ({ yaw })) }),
    { featured: true },
  ),
  entry(
    "Myriad Spell",
    "Multicast",
    "multicast",
    "12 radial instances with exact 1/12 dyadic fan-out",
    "Casts 12 simultaneous spells in a full radiant ring.",
    () =>
      makeFormationGraph({
        angles: Array.from({ length: 12 }, (_, k) => ({
          yaw: Math.max(-3.14, Math.min(3.14, (2 * Math.PI * k) / 12 - Math.PI)),
        })),
      }),
    { featured: true },
  ),
  entry(
    "Double Scatter Spell",
    "Multicast",
    "multicast",
    "2-bolt wide deterministic scatter (spread=0.45)",
    "Fires two spells together with wide scatter spread.",
    () => bolt({ speed: 34, dur: 1.1, count: 2, spread: 0.45 }),
  ),
  entry(
    "Triple Scatter Spell",
    "Multicast",
    "multicast",
    "3-bolt wide deterministic scatter (spread=0.65)",
    "Fires three spells together across a wide scatter cone.",
    () => bolt({ speed: 34, dur: 1.1, count: 3, spread: 0.65 }),
  ),
  entry(
    "Quadruple Scatter Spell",
    "Multicast",
    "multicast",
    "4-bolt wide deterministic scatter (spread=0.85)",
    "Fires four spells together across a broad scatter arc.",
    () => bolt({ speed: 34, dur: 1.1, count: 4, spread: 0.85 }),
  ),
  entry(
    "Formation - Behind Your Back",
    "Multicast",
    "multicast",
    "2 instances at yaw 0 and pi",
    "Casts simultaneously straight ahead and directly behind your back.",
    () => makeFormationGraph({ angles: [{ yaw: 0 }, { yaw: 3.1415 }] }),
  ),
  entry(
    "Formation - Above And Below",
    "Multicast",
    "multicast",
    "2 instances at pitch +0.9 and -0.9",
    "Casts simultaneously straight upward and straight downward.",
    () => makeFormationGraph({ angles: [{ pitch: 0.9 }, { pitch: -0.9 }] }),
  ),
  entry(
    "Formation - Pentagon",
    "Multicast",
    "multicast",
    "5-way symmetric radial formation (1/5 dyadic shares)",
    "Fires five projectiles symmetrically in a 72 deg pentagon.",
    () =>
      makeFormationGraph({
        angles: Array.from({ length: 5 }, (_, k) => ({
          yaw: Math.max(-3.14, Math.min(3.14, (2 * Math.PI * k) / 5 - Math.PI)),
        })),
      }),
  ),
  entry(
    "Formation - Hexagon",
    "Multicast",
    "multicast",
    "6-way symmetric radial formation (1/6 dyadic shares)",
    "Fires six projectiles symmetrically in a 60 deg hexagon.",
    () =>
      makeFormationGraph({
        angles: Array.from({ length: 6 }, (_, k) => ({
          yaw: Math.max(-3.14, Math.min(3.14, (2 * Math.PI * k) / 6 - Math.PI)),
        })),
      }),
  ),
  entry(
    "Formation - Bifurcated",
    "Multicast",
    "multicast",
    "2-way V-split (yaw +/- 0.35)",
    "Splits cast into a twin V-formation at +/- 20 deg.",
    () => makeFormationGraph({ angles: [{ yaw: -0.35 }, { yaw: 0.35 }] }),
  ),
  entry(
    "Formation - Trifurcated",
    "Multicast",
    "multicast",
    "3-way trident (yaw -0.42, 0, +0.42)",
    "Splits cast into a classic 3-prong trident formation.",
    () => makeFormationGraph({ angles: [{ yaw: -0.42 }, { yaw: 0 }, { yaw: 0.42 }] }),
  ),

  // =========================================================================
  // 7. PROJECTILE MODIFIERS (119 entries)
  // =========================================================================
  // -- Projectile Arcs (4)
  entry(
    "Fire Arc",
    "Projectile Modifier",
    "modifier",
    "count=2 twin projectiles + blazing FLOW heat tether",
    "Links twin projectiles with a scorching bridge of fire.",
    () => bolt({ carrierMeasure: "heat", speed: 24, dur: 2.0, count: 2, spread: 0.35, gravity: 0.05, effects: [heat(0.7), kin(0.3)], trail: { effects: [heat(1)], radius: 1.2, weight: 0.4 } }),
  ),
  entry(
    "Gunpowder Arc",
    "Projectile Modifier",
    "modifier",
    "count=2 twin projectiles + volatile gunpowder FLOW curtain",
    "Stretches a curtain of explosive gunpowder between sibling projectiles.",
    () => bolt({ speed: 22, dur: 2.0, count: 2, spread: 0.35, gravity: 0.1, effects: [gunpowder(0.65), heat(0.35)], trail: { effects: [gunpowder(1)], radius: 1.2, weight: 0.4 } }),
  ),
  entry(
    "Poison Arc",
    "Projectile Modifier",
    "modifier",
    "count=2 twin projectiles + venomous FLOW poison beam",
    "Connects sibling projectiles with a lethal strand of poison.",
    () => bolt({ carrierMeasure: "poison", speed: 24, dur: 2.0, count: 2, spread: 0.35, gravity: 0.05, effects: [poison(0.75), kin(0.25)], trail: { effects: [poison(1)], radius: 1.2, weight: 0.4 } }),
  ),
  entry(
    "Electric Arc",
    "Projectile Modifier",
    "modifier",
    "count=2 twin projectiles + high-voltage FLOW lightning tether",
    "Crackles with lethal high-voltage lightning between paired projectiles.",
    () => bolt({ carrierMeasure: "electricity", speed: 26, dur: 2.0, count: 2, spread: 0.38, gravity: 0, effects: [elec(0.75), kin(0.25)], trail: { effects: [elec(1)], radius: 1.3, weight: 0.45 } }),
    { featured: true },
  ),

  // -- Bounce Variants (10)
  entry(
    "Bounce",
    "Projectile Modifier",
    "modifier",
    "bounce(6) + MATCH contact impacts",
    "Makes projectiles ricochet crisply off walls and floors.",
    () => makeBounceGraph({ bounces: 6, contactEffects: [kin(0.65), harm(0.35)], contactRadius: 0.8 }),
    { aim: "floor" },
  ),
  entry(
    "Remove Bounce",
    "Projectile Modifier",
    "modifier",
    "bounce(0) dead-stop on first impact",
    "Strips bounce so even elastic shots stop dead and explode on first touch.",
    () => bolt({ speed: 28, dur: 1.5, radius: 1.1, gravity: 0.15, bounce: 0, effects: [harm(0.6), kin(0.4)] }),
  ),
  entry(
    "Bubbly Bounce",
    "Projectile Modifier",
    "modifier",
    "2-instance bounce MATCH -> spawns 3 bubbly sparks",
    "Each bounce releases a cluster of popping bubble sparks.",
    () =>
      makeBounceGraph({
        bounces: 6,
        subBolt: { speed: 12, duration: 0.7, count: 3, spread: 1.2, gravity: -0.1, bounce: 2, radius: 0.06, effects: [kin(0.55), rad(0.45)], burstRadius: 0.8 },
      }),
    { aim: "floor" },
  ),
  entry(
    "Concentrated Light Bounce",
    "Projectile Modifier",
    "modifier",
    "bounce MATCH -> pinpoint laser line",
    "Each wall ricochet fires a slicing beam of concentrated light.",
    () =>
      makeBounceGraph({
        bounces: 6,
        contactEffects: [harm(0.55, { shape: SHAPE.LINE, length: 6.5 }), rad(0.45, { shape: SHAPE.LINE, length: 6.5 })],
        contactRadius: 0.2,
      }),
    { aim: "floor" },
  ),
  entry(
    "Sparkly Bounce",
    "Projectile Modifier",
    "modifier",
    "bounce MATCH -> radiant spark volley",
    "Scatters bright kinetic sparks every time the projectile bounces.",
    () => makeBounceGraph({ bounces: 6, contactEffects: [rad(0.5), kin(0.3), harm(0.2)], contactRadius: 1.4 }),
    { aim: "floor" },
  ),
  entry(
    "Vacuum Bounce",
    "Projectile Modifier",
    "modifier",
    "bounce MATCH -> inward suction pull",
    "Every bounce triggers a sudden vacuum implosion yanking objects inward.",
    () => makeBounceGraph({ bounces: 6, contactEffects: [eff("kinetic", 0.8, { sign: -1 }), harm(0.2)], contactRadius: 2.8 }),
    { aim: "floor" },
  ),
  entry(
    "Explosive Bounce",
    "Projectile Modifier",
    "modifier",
    "bounce MATCH -> 2.4m fiery blast",
    "Triggers a fiery concussive explosion on every single wall bounce.",
    () => makeBounceGraph({ bounces: 6, contactEffects: [heat(0.45), harm(0.35), kin(0.2)], contactRadius: 2.4 }),
    { aim: "floor" },
  ),
  entry(
    "Larpa Bounce",
    "Projectile Modifier",
    "modifier",
    "2-instance bounce MATCH -> spawns twin carrier clones",
    "Clones the projectile outward each time it bounces off terrain.",
    () =>
      makeBounceGraph({
        bounces: 6,
        subBolt: { speed: 18, duration: 0.9, count: 2, spread: 0.8, gravity: 0.2, radius: 0.07, effects: [harm(0.55), kin(0.45)], burstRadius: 1.0 },
      }),
    { aim: "floor" },
  ),
  entry(
    "Lightning Bounce",
    "Projectile Modifier",
    "modifier",
    "bounce MATCH -> crackling electric blast",
    "Unleashes an arcing lightning blast on every bounce.",
    () => makeBounceGraph({ bounces: 6, carrierMeasure: "electricity", contactEffects: [elec(0.7), kin(0.3)], contactRadius: 2.6 }),
    { aim: "floor" },
  ),
  entry(
    "Plasma Beam Bounce",
    "Projectile Modifier",
    "modifier",
    "bounce MATCH -> searing plasma line",
    "Erupts a searing plasma beam outward from every ricochet point.",
    () =>
      makeBounceGraph({
        bounces: 6,
        contactEffects: [
          heat(0.5, { shape: SHAPE.LINE, length: 7.0 }),
          harm(0.35, { shape: SHAPE.LINE, length: 7.0 }),
          rad(0.15, { shape: SHAPE.LINE, length: 7.0 }),
        ],
        contactRadius: 0.26,
      }),
    { aim: "floor" },
  ),

  // -- Damage, Speed, Lifetime & Ballistics (21)
  entry(
    "Damage Plus",
    "Projectile Modifier",
    "modifier",
    "boosted cohesion-damage channel mix",
    "Adds heavy flat structural/health damage to the carried projectile.",
    () => bolt({ speed: 34, dur: 1.2, radius: 1.1, effects: [harm(0.85), kin(0.15)] }),
  ),
  entry(
    "Heavy Shot",
    "Projectile Modifier",
    "modifier",
    "slow massive high-damage knockback shot",
    "Dramatically slows the projectile while amplifying impact damage and force.",
    () => bolt({ speed: 12, dur: 2.0, body: 0.16, radius: 1.6, gravity: 0.35, dirMode: DIR_MODE.FORWARD, effects: [harm(0.75), kin(0.25)] }),
  ),
  entry(
    "Light Shot",
    "Projectile Modifier",
    "modifier",
    "ultra-fast 78 m/s zero-gravity bolt",
    "Accelerates a projectile to blisteringly fast sniping speed with lighter punch.",
    () => bolt({ speed: 78, dur: 0.9, body: 0.05, radius: 0.55, gravity: 0, effects: [kin(0.7), rad(0.3)] }),
  ),
  entry(
    "Null Shot",
    "Projectile Modifier",
    "modifier",
    "zero-harm pure utility/radiance carrier",
    "Strips lethal damage so a carrier delivers triggers or fields safely.",
    () => bolt({ carrierMeasure: "radiance", speed: 28, dur: 1.6, body: 0.08, radius: 0.8, gravity: 0.05, effects: [rad(1)] }),
  ),
  entry(
    "Bloodlust",
    "Projectile Modifier",
    "modifier",
    "high-lethality wide-radius damage boost",
    "Supercharges projectile damage with perilous indiscriminate impact.",
    () => bolt({ speed: 32, dur: 1.4, body: 0.12, radius: 1.5, effects: [harm(0.85), blood(0.15)] }),
  ),
  entry(
    "Critical Plus",
    "Projectile Modifier",
    "modifier",
    "sharp precision critical damage focus",
    "Sharpens projectile lethality with heightened critical impact.",
    () => bolt({ speed: 38, dur: 1.2, body: 0.07, radius: 1.0, effects: [harm(0.75), kin(0.15), rad(0.1)] }),
  ),
  entry(
    "Random Damage",
    "Projectile Modifier",
    "modifier",
    "chaotic erratic high-variance impact bolt",
    "Unpredictable surging arcane bolt swinging between gentle and devastating hits.",
    () => bolt({ speed: 30, dur: 1.3, radius: 1.3, gravity: 0.1, pathMode: PATH_MODE.CHAOTIC, effects: [harm(0.65), elec(0.2), kin(0.15)] }),
  ),
  entry(
    "Fizzle",
    "Projectile Modifier",
    "modifier",
    "short-fuse sputtering premature pop",
    "Causes shots to sputter quickly into brief harmless sparks.",
    () => bolt({ speed: 16, dur: 0.3, radius: 0.7, gravity: 0.2, pathMode: PATH_MODE.FLOATING, effects: [rad(0.7), smoke(0.3)] }),
  ),
  entry(
    "Speed Up",
    "Projectile Modifier",
    "modifier",
    "high-velocity 66 m/s speed multiplier",
    "Doubles projectile flight velocity for flat, snappy long-range arcs.",
    () => bolt({ speed: 66, dur: 1.0, body: 0.06, radius: 0.8, gravity: 0.04, effects: [kin(0.65), harm(0.35)] }),
  ),
  entry(
    "Accelerating Shot",
    "Projectile Modifier",
    "modifier",
    "high-momentum accelerating hunter shot",
    "Starts slow, then rockets forward rapidly -- classic Noita speed-damage combo.",
    () => bolt({ speed: 46, dur: 2.2, body: 0.09, radius: 1.2, gravity: 0.02, effects: [kin(0.55), harm(0.45)] }),
    { featured: true },
  ),
  entry(
    "Decelerating Shot",
    "Projectile Modifier",
    "modifier",
    "floating airbrake shot slowing to a crawl",
    "Blasts out fast and brakes rapidly to a hovering crawl.",
    () => bolt({ speed: 16, dur: 2.4, body: 0.1, radius: 1.1, gravity: 0.02, pathMode: PATH_MODE.FLOATING, effects: [harm(0.55), kin(0.45)] }),
  ),
  entry(
    "Increase Lifetime",
    "Projectile Modifier",
    "modifier",
    "extended 5.0s flight duration + bounce(4)",
    "Dramatically prolongs projectile lifespan for long-range or bouncing builds.",
    () => bolt({ speed: 20, dur: 5.0, body: 0.09, radius: 0.9, gravity: 0.04, bounce: 4, effects: [harm(0.5), kin(0.5)] }),
  ),
  entry(
    "Reduce Lifetime",
    "Projectile Modifier",
    "modifier",
    "tight 0.25s short-fuse detonation",
    "Shortens projectile flight to a crisp close-range pop.",
    () => bolt({ speed: 32, dur: 0.25, body: 0.08, radius: 1.2, gravity: 0.05, effects: [harm(0.55), kin(0.45)] }),
  ),
  entry(
    "Nolla",
    "Projectile Modifier",
    "modifier",
    "instant zero-lifetime trigger pop",
    "Reduces projectile lifetime to near-zero so explosions and teleports fire instantaneously.",
    () => makeExplosionGraph({ effects: [harm(0.5), kin(0.3), rad(0.2)], radius: 2.2, falloff: 1.1 }),
  ),
  entry(
    "Gravity",
    "Projectile Modifier",
    "modifier",
    "heavy downward gravity(2.2) arc",
    "Pulls projectiles sharply downward to lob over cover.",
    () => bolt({ speed: 24, dur: 1.8, body: 0.09, radius: 1.0, gravity: 2.2, effects: [kin(0.6), harm(0.4)] }),
  ),
  entry(
    "Anti-Gravity",
    "Projectile Modifier",
    "modifier",
    "inverted negative gravity(-0.9) climb",
    "Makes projectiles curve gracefully upward toward ceilings.",
    () => bolt({ speed: 24, dur: 2.0, body: 0.09, radius: 1.0, gravity: -0.9, effects: [kin(0.5), rad(0.3), harm(0.2)] }),
  ),
  entry(
    "Knockback",
    "Projectile Modifier",
    "modifier",
    "forward-directed high-impulse kinetic shove",
    "Imparts massive forward knockback force sending enemies flying.",
    () => bolt({ speed: 34, dur: 1.2, body: 0.1, radius: 1.8, gravity: 0.05, dirMode: DIR_MODE.FORWARD, effects: [kin(0.9), harm(0.1)] }),
  ),
  entry(
    "Recoil",
    "Projectile Modifier",
    "modifier",
    "high-kick propulsion impulse bolt",
    "Adds heavy kickback impulse to the cast for flight-wand propulsion.",
    () => bolt({ speed: 42, dur: 1.1, body: 0.1, radius: 1.2, gravity: 0.05, dirMode: DIR_MODE.FORWARD, effects: [kin(0.7), harm(0.3)] }),
  ),
  entry(
    "Recoil Damper",
    "Projectile Modifier",
    "modifier",
    "stabilized zero-kick precision shot",
    "Neutralizes wand kickback for laser-steady rapid firing.",
    () => bolt({ speed: 40, dur: 1.2, body: 0.07, radius: 0.8, gravity: 0.03, effects: [kin(0.6), harm(0.4)] }),
  ),
  entry(
    "Reduce Spread",
    "Projectile Modifier",
    "modifier",
    "pinpoint zero-spread concentrated volley",
    "Tightens multi-pellet dispersion into a surgical pinpoint line.",
    () => bolt({ speed: 42, dur: 1.2, count: 3, spread: 0.02, body: 0.06, radius: 0.7, gravity: 0.04, effects: [harm(0.55), kin(0.45)] }),
  ),
  entry(
    "Remove Explosion",
    "Projectile Modifier",
    "modifier",
    "strips blast wave -> tight kinetic impact",
    "Neutralizes blast radius so explosive projectiles strike as safe pinpoint hits.",
    () => bolt({ speed: 26, dur: 1.5, body: 0.1, radius: 0.45, gravity: 0.15, effects: [kin(0.65), harm(0.35)] }),
  ),

  // -- Explosives, Piercing & Terrain (5)
  entry(
    "Explosive Projectile",
    "Projectile Modifier",
    "modifier",
    "converts standard bolt into 3.2m blast",
    "Turns any ordinary projectile into an explosive shell.",
    () => bolt({ speed: 28, dur: 1.4, body: 0.1, radius: 3.2, gravity: 0.15, effects: [heat(0.45), harm(0.35), kin(0.2)] }),
  ),
  entry(
    "Concentrated Explosion",
    "Projectile Modifier",
    "modifier",
    "tight high-density 2.0m shock blast",
    "Compresses explosive energy into a denser, more lethal core.",
    () => bolt({ speed: 28, dur: 1.4, body: 0.1, radius: 2.0, falloff: 0.5, gravity: 0.1, effects: [harm(0.6), heat(0.25), kin(0.15)] }),
  ),
  entry(
    "Earthquake Shot",
    "Projectile Modifier",
    "modifier",
    "impact -> seismic tremor + delayed falling rubble",
    "Triggers a miniature cave-in wherever the projectile strikes.",
    () =>
      makeExplosionGraph({
        carrier: { speed: 24, duration: 1.6, gravity: 0.25, radius: 0.12 },
        effects: [kin(0.5), harm(0.5)],
        radius: 4.5,
        falloff: 0.9,
        aftershock: { delay: 0.4, effects: [granular(0.6), harm(0.4)], weight: 0.55, radius: 4.5, upkeepRate: 25 },
      }),
  ),
  entry(
    "Drilling Shot",
    "Projectile Modifier",
    "modifier",
    "pierce(12) wall-phasing ghost shot",
    "Allows projectiles to bore smoothly through rock walls without stopping.",
    () => bolt({ speed: 26, dur: 2.2, body: 0.09, radius: 0.9, contactHit: true, pierceLoop: true, gravity: 0, pierce: 12, effects: [harm(0.65), kin(0.35)] }),
  ),
  entry(
    "Piercing Shot",
    "Projectile Modifier",
    "modifier",
    "pierce(14) continuous multi-hit through bodies",
    "Causes a projectile to slice right through enemies, hitting every contact.",
    () => bolt({ speed: 20, dur: 2.4, body: 0.1, radius: 0.9, contactHit: true, pierceLoop: true, gravity: 0.05, pierce: 14, effects: [harm(0.75), kin(0.25)] }),
    { featured: true },
  ),

  // -- Elemental Charges & Auras (6)
  entry(
    "Freeze Charge",
    "Projectile Modifier",
    "modifier",
    "adds cryogenic freeze payload + FLOW trail",
    "Imbues a projectile with freezing energy that turns targets brittle.",
    () => bolt({ carrierMeasure: "frost", speed: 30, dur: 1.4, body: 0.09, radius: 1.6, gravity: 0.08, effects: [freeze(0.75), kin(0.25)], trail: { effects: [freeze(1)], radius: 0.7 } }),
  ),
  entry(
    "Electric Charge",
    "Projectile Modifier",
    "modifier",
    "adds crackling electricity shock payload + FLOW trail",
    "Electrifies a projectile to stun foes and energize liquids on hit.",
    () => bolt({ carrierMeasure: "electricity", speed: 32, dur: 1.4, body: 0.09, radius: 1.8, gravity: 0.08, effects: [elec(0.75), kin(0.25)], trail: { effects: [elec(1)], radius: 0.7 } }),
  ),
  entry(
    "Damage Field",
    "Projectile Modifier",
    "modifier",
    "continuous 2.2m FLOW damaging aura on carrier",
    "Surrounds the flying projectile with a lethal continuous damage field.",
    () => bolt({ speed: 8, dur: 3.4, body: 0.14, gravity: 0, pierce: 8, upkeepRate: 20, trail: { effects: [harm(0.85), rad(0.15)], radius: 2.2, weight: 0.75 }, effects: [harm(0.85), rad(0.15)], radius: 2.2 }),
  ),
  entry(
    "Plasma Beam Enhancer",
    "Projectile Modifier",
    "modifier",
    "widened 13.5m amplified plasma beam",
    "Boosts plasma beam length, width, and searing intensity.",
    () => beam([heat(0.5), harm(0.4), rad(0.1)], 13.5, 0.55, 40, SHAPE.LINE, 0.2),
  ),
  entry(
    "Projectile Energy Shield",
    "Projectile Modifier",
    "modifier",
    "carrier wrapped in moving FLOW deflection shell",
    "Wraps a slow projectile in a mobile energy shield that deflects enemy shots.",
    () =>
      bolt({
        carrierMeasure: "shield",
        speed: 9,
        dur: 3.6,
        body: 0.16,
        gravity: 0,
        upkeepRate: 18,
        trail: { effects: [shield(0.75, { shape: SHAPE.SHELL }), kin(0.25, { shape: SHAPE.SHELL })], radius: 1.7, weight: 0.75 },
        effects: [shield(0.75), kin(0.25)],
        radius: 1.7,
      }),
  ),
  entry(
    "Petrify",
    "Projectile Modifier",
    "modifier",
    "turns struck foes into brittle solid stone",
    "Imbues a bolt with petrifying magic that turns targets to solid rock.",
    () => bolt({ speed: 30, dur: 1.5, body: 0.09, radius: 1.5, gravity: 0.08, effects: [solid(0.5), transmute(0.3), harm(0.2)] }),
  ),

  // -- Target-State Crits & Detonations (8)
  entry(
    "Critical On Bloody Enemies",
    "Projectile Modifier",
    "modifier",
    "MATCH sensor(BLOODY) -> critical strike",
    "Deals a devastating critical strike against blood-stained enemies.",
    () => makeTargetSenseGraph({ sensorKind: SENSOR_KIND.BLOODY, carrier: { speed: 28, duration: 1.8 }, critEffects: [harm(0.85), kin(0.15)], critRadius: 1.8 }),
  ),
  entry(
    "Critical On Oiled Enemies",
    "Projectile Modifier",
    "modifier",
    "MATCH sensor(OILED) -> critical strike",
    "Deals a massive critical strike against oil-coated enemies.",
    () => makeTargetSenseGraph({ sensorKind: SENSOR_KIND.OILED, carrier: { speed: 28, duration: 1.8 }, critEffects: [harm(0.75), heat(0.25)], critRadius: 1.8 }),
  ),
  entry(
    "Critical On Wet (Water) Enemies",
    "Projectile Modifier",
    "modifier",
    "MATCH sensor(WET) -> guaranteed critical strike",
    "Famous Noita crit-stacker: guaranteed critical strike on drenched enemies.",
    () => makeTargetSenseGraph({ sensorKind: SENSOR_KIND.WET, carrier: { speed: 28, duration: 1.8 }, critEffects: [harm(0.8), elec(0.2)], critRadius: 1.8 }),
    { featured: true },
  ),
  entry(
    "Explosion On Drunk Enemies",
    "Projectile Modifier",
    "modifier",
    "MATCH sensor(OILED/DRUNK) -> 3.0m fiery blast",
    "Detonates alcohol-soaked foes in a fiery explosion.",
    () => makeTargetSenseGraph({ sensorKind: SENSOR_KIND.OILED, carrier: { speed: 28, duration: 1.8 }, critEffects: [heat(0.55), harm(0.3), kin(0.15)], critRadius: 3.0 }),
  ),
  entry(
    "Giant Explosion On Drunk Enemies",
    "Projectile Modifier",
    "modifier",
    "MATCH sensor(OILED/DRUNK) -> 5.2m mega-blast",
    "Triggers a gigantic fiery detonation on intoxicated targets.",
    () => makeTargetSenseGraph({ sensorKind: SENSOR_KIND.OILED, carrier: { speed: 28, duration: 1.8 }, critEffects: [heat(0.5), harm(0.35), kin(0.15)], critRadius: 5.2 }),
  ),
  entry(
    "Explosion On Slimy Enemies",
    "Projectile Modifier",
    "modifier",
    "MATCH sensor(SLIMED) -> 3.0m blast",
    "Violently explodes enemies coated in slime.",
    () => makeTargetSenseGraph({ sensorKind: SENSOR_KIND.SLIMED, carrier: { speed: 28, duration: 1.8 }, critEffects: [harm(0.5), kin(0.3), slime(0.2)], critRadius: 3.0 }),
  ),
  entry(
    "Giant Explosion On Slimy Enemies",
    "Projectile Modifier",
    "modifier",
    "MATCH sensor(SLIMED) -> 5.2m mega-blast",
    "Unleashes a massive concussive blast on slimy foes.",
    () => makeTargetSenseGraph({ sensorKind: SENSOR_KIND.SLIMED, carrier: { speed: 28, duration: 1.8 }, critEffects: [harm(0.5), kin(0.35), slime(0.15)], critRadius: 5.2 }),
  ),
  entry(
    "Charm On Toxic Sludge",
    "Projectile Modifier",
    "modifier",
    "MATCH sensor(POISONED) -> charm aura",
    "Charms enemies stained with toxic sludge into temporary allies.",
    () => makeTargetSenseGraph({ sensorKind: SENSOR_KIND.POISONED, carrier: { speed: 28, duration: 1.8 }, critEffects: [charm(0.85), rad(0.15)], critRadius: 2.2 }),
  ),

  // -- Trails (7)
  entry(
    "Acid Trail",
    "Projectile Modifier",
    "modifier",
    "FLOW continuous corrosive acid trail",
    "Leaves a dripping trail of rock-dissolving acid along the flight path.",
    () => bolt({ carrierMeasure: "acid", speed: 24, dur: 2.0, gravity: 0.1, effects: [acid(0.6), kin(0.4)], trail: { effects: [acid(1)], radius: 0.9, weight: 0.55 } }),
  ),
  entry(
    "Burning Trail",
    "Projectile Modifier",
    "modifier",
    "FLOW continuous ember & heat trail",
    "Sheds glowing burning embers along the projectile's path.",
    () => bolt({ carrierMeasure: "heat", speed: 26, dur: 2.0, gravity: 0.1, effects: [heat(0.6), kin(0.4)], trail: { effects: [heat(0.8), smoke(0.2)], radius: 0.85, weight: 0.5 } }),
  ),
  entry(
    "Fire Trail",
    "Projectile Modifier",
    "modifier",
    "FLOW continuous roaring flame trail",
    "Streams roaring fire across everything the projectile flies over.",
    () => bolt({ carrierMeasure: "heat", speed: 24, dur: 2.0, gravity: 0.1, effects: [heat(0.7), kin(0.3)], trail: { effects: [heat(1)], radius: 1.0, weight: 0.55 } }),
  ),
  entry(
    "Gunpowder Trail",
    "Projectile Modifier",
    "modifier",
    "FLOW continuous explosive powder fuse",
    "Lays down a volatile powder trail ready to chain-ignite.",
    () => bolt({ speed: 22, dur: 2.0, gravity: 0.15, effects: [gunpowder(0.6), heat(0.4)], trail: { effects: [gunpowder(1)], radius: 0.9, weight: 0.55 } }),
  ),
  entry(
    "Oil Trail",
    "Projectile Modifier",
    "modifier",
    "FLOW continuous flammable oil trail",
    "Coats the path behind the bolt in slippery flammable oil.",
    () => bolt({ carrierMeasure: "oil", speed: 24, dur: 2.0, gravity: 0.15, effects: [oil(0.6), kin(0.4)], trail: { effects: [oil(1)], radius: 0.9, weight: 0.55 } }),
  ),
  entry(
    "Poison Trail",
    "Projectile Modifier",
    "modifier",
    "FLOW continuous venom trail",
    "Rains venomous poison droplets along the trajectory.",
    () => bolt({ carrierMeasure: "poison", speed: 24, dur: 2.0, gravity: 0.1, effects: [poison(0.65), kin(0.35)], trail: { effects: [poison(1)], radius: 0.9, weight: 0.55 } }),
  ),
  entry(
    "Water Trail",
    "Projectile Modifier",
    "modifier",
    "FLOW continuous drenching liquid trail",
    "Streams cooling water behind the projectile (extinguishing fire & priming Crit-on-Wet).",
    () => bolt({ carrierMeasure: "liquid", speed: 24, dur: 2.0, gravity: 0.1, effects: [liquid(0.6), kin(0.4)], trail: { effects: [liquid(1)], radius: 0.95, weight: 0.55 } }),
  ),

  // -- Flight Paths (12)
  entry(
    "Horizontal Path",
    "Projectile Modifier",
    "modifier",
    "zero-gravity flat horizontal trajectory",
    "Forces a projectile to fly perfectly level with zero gravity drop.",
    () => bolt({ speed: 34, dur: 1.8, gravity: 0, effects: [harm(0.55), kin(0.45)] }),
  ),
  entry(
    "Linear Arc",
    "Projectile Modifier",
    "modifier",
    "rigid locked-axis zero-gravity line",
    "Locks trajectory strictly to cardinal/linear flight with enhanced punch.",
    () => bolt({ speed: 38, dur: 1.6, gravity: 0, effects: [harm(0.6), kin(0.4)] }),
  ),
  entry(
    "Fly Downwards",
    "Projectile Modifier",
    "modifier",
    "pitched steep downward dive (pitch=-0.85)",
    "Steers the projectile sharply downward toward floors and pits.",
    () => bolt({ speed: 26, dur: 1.5, pitch: -0.85, gravity: 0.5, effects: [harm(0.55), kin(0.45)] }),
  ),
  entry(
    "Fly Upwards",
    "Projectile Modifier",
    "modifier",
    "pitched steep upward climb (pitch=+0.85)",
    "Sends the projectile soaring sharply upward.",
    () => bolt({ speed: 26, dur: 1.5, pitch: 0.85, gravity: -0.4, effects: [harm(0.55), kin(0.45)] }),
  ),
  entry(
    "Chaotic Path",
    "Projectile Modifier",
    "modifier",
    "PATH_MODE.CHAOTIC unpredictable zig-zag",
    "Sends the projectile careening wildly across erratic angles.",
    () => bolt({ speed: 24, dur: 2.2, gravity: 0, pathMode: PATH_MODE.CHAOTIC, effects: [harm(0.55), kin(0.45)] }),
  ),
  entry(
    "Slithering Path",
    "Projectile Modifier",
    "modifier",
    "PATH_MODE.SPIRAL sine-wave undulation",
    "Makes the projectile weave smoothly side-to-side like a serpent.",
    () => bolt({ speed: 24, dur: 2.4, gravity: 0, pathMode: PATH_MODE.SPIRAL, effects: [harm(0.55), kin(0.45)] }),
  ),
  entry(
    "Orbiting Arc",
    "Projectile Modifier",
    "modifier",
    "PATH_MODE.ORBIT circular launch-point orbit",
    "Causes the projectile to sweep in wide looping orbits around its trajectory.",
    () => bolt({ speed: 18, dur: 3.2, gravity: 0, pathMode: PATH_MODE.ORBIT, effects: [harm(0.5), rad(0.3), kin(0.2)] }),
  ),
  entry(
    "Phasing Arc",
    "Projectile Modifier",
    "modifier",
    "pierce(6) teleporting phase leaps",
    "Projectile blinks forward in discrete wall-skipping phase leaps.",
    () => bolt({ carrierMeasure: "teleport", speed: 28, dur: 2.0, contactHit: true, pierceLoop: true, gravity: 0, pierce: 6, effects: [tele(0.45), harm(0.35), rad(0.2)] }),
  ),
  entry(
    "Ping-Pong Path",
    "Projectile Modifier",
    "modifier",
    "PATH_MODE.PING_PONG forward-back oscillation",
    "Beloved Luminous-Drill combo: oscillates back and forth along the aim line.",
    () => bolt({ speed: 22, dur: 2.8, contactHit: true, pierceLoop: true, gravity: 0, pierce: 4, pathMode: PATH_MODE.PING_PONG, effects: [harm(0.6), rad(0.25), kin(0.15)] }),
    { featured: true },
  ),
  entry(
    "Spiral Arc",
    "Projectile Modifier",
    "modifier",
    "PATH_MODE.SPIRAL expanding helical flight",
    "Twists the projectile into a sweeping outward spiral.",
    () => bolt({ speed: 20, dur: 2.6, gravity: 0, pathMode: PATH_MODE.SPIRAL, effects: [harm(0.55), rad(0.25), kin(0.2)] }),
  ),
  entry(
    "True Orbit",
    "Projectile Modifier",
    "modifier",
    "PATH_MODE.ORBIT caster-locked protective spin",
    "Binds the projectile to orbit directly around the moving caster.",
    () => bolt({ carrierMeasure: "shield", speed: 12, dur: 5.0, count: 3, spread: Math.PI, gravity: 0, pierce: 4, pathMode: PATH_MODE.ORBIT, effects: [shield(0.45), harm(0.35), rad(0.2)] }),
  ),
  entry(
    "Floating Arc",
    "Projectile Modifier",
    "modifier",
    "PATH_MODE.FLOATING terrain-skimming hover",
    "Keeps the projectile hovering gently at steady elevation above floors.",
    () => bolt({ speed: 18, dur: 3.2, gravity: 0, pathMode: PATH_MODE.FLOATING, effects: [harm(0.5), kin(0.5)] }),
  ),

  // -- Steering & Homing (11)
  entry(
    "Homing",
    "Projectile Modifier",
    "modifier",
    "homing(3.8) creature-seeking steering",
    "Steers the projectile smoothly toward the nearest enemy.",
    () => bolt({ speed: 22, dur: 2.8, gravity: 0, homing: 3.8, effects: [harm(0.6), kin(0.4)] }),
    { aim: "off-target", featured: true },
  ),
  entry(
    "Short-range Homing",
    "Projectile Modifier",
    "modifier",
    "snappy close-quarters homing(5.5)",
    "Snaps sharply onto targets once the bolt closes in.",
    () => bolt({ speed: 28, dur: 1.8, gravity: 0, homing: 5.5, effects: [harm(0.6), kin(0.4)] }),
    { aim: "off-target" },
  ),
  entry(
    "Accelerative Homing",
    "Projectile Modifier",
    "modifier",
    "homing(4.4) escalating hunter",
    "Relentlessly locks on and accelerates toward its prey.",
    () => bolt({ speed: 26, dur: 2.8, gravity: 0, homing: 4.4, effects: [harm(0.6), kin(0.4)] }),
    { aim: "off-target" },
  ),
  entry(
    "Anti Homing",
    "Projectile Modifier",
    "modifier",
    "evasive chaotic trajectory curving away",
    "Actively curves away from nearby creatures.",
    () => bolt({ speed: 22, dur: 2.5, gravity: 0, pathMode: PATH_MODE.CHAOTIC, effects: [kin(0.6), rad(0.4)] }),
  ),
  entry(
    "Auto-Aim",
    "Projectile Modifier",
    "modifier",
    "instant initial target-lock steering",
    "Corrects initial launch aim smoothly toward the nearest enemy.",
    () => bolt({ speed: 34, dur: 1.4, gravity: 0.05, homing: 4.8, effects: [harm(0.55), kin(0.45)] }),
    { aim: "off-target" },
  ),
  entry(
    "Aiming Arc",
    "Projectile Modifier",
    "modifier",
    "responsive mid-flight aim tracking",
    "Guides the projectile smoothly along changing aim direction.",
    () => bolt({ speed: 24, dur: 2.4, gravity: 0, homing: 2.8, effects: [harm(0.55), rad(0.25), kin(0.2)] }),
    { aim: "off-target" },
  ),
  entry(
    "Avoiding Arc",
    "Projectile Modifier",
    "modifier",
    "floating obstacle/foe avoidance arc",
    "Curves around nearby bodies instead of colliding head-on.",
    () => bolt({ speed: 20, dur: 2.8, gravity: 0, pathMode: PATH_MODE.FLOATING, effects: [rad(0.6), kin(0.4)] }),
  ),
  entry(
    "Boomerang",
    "Projectile Modifier",
    "modifier",
    "PATH_MODE.BOOMERANG curving return to caster",
    "Curves gracefully back toward the caster -- iconic healing-bolt combo.",
    () => bolt({ speed: 22, dur: 2.8, gravity: 0, pathMode: PATH_MODE.BOOMERANG, effects: [harm(0.6), kin(0.4)] }),
  ),
  entry(
    "Rotate Towards Foes",
    "Projectile Modifier",
    "modifier",
    "gentle homing(3.2) continuous nose-turn",
    "Continuously rotates the projectile's velocity vector to face enemies.",
    () => bolt({ speed: 20, dur: 2.8, gravity: 0, homing: 3.2, effects: [harm(0.6), kin(0.4)] }),
    { aim: "off-target" },
  ),
  entry(
    "Wand Homing",
    "Projectile Modifier",
    "modifier",
    "homing(2.5) wand-guided tracking",
    "Steers projectile toward foes near the wand's line of sight.",
    () => bolt({ speed: 24, dur: 2.6, gravity: 0, homing: 2.5, effects: [harm(0.55), kin(0.45)] }),
    { aim: "off-target" },
  ),
  entry(
    "Projectile Area Teleport",
    "Projectile Modifier",
    "modifier",
    "fast homing(6) + pierce(6) blinking hunter",
    "Blinks projectiles straight onto nearby enemies.",
    () => bolt({ carrierMeasure: "teleport", speed: 44, dur: 1.6, gravity: 0, homing: 6, pierce: 6, effects: [tele(0.45), harm(0.55)] }),
    { aim: "off-target" },
  ),

  // -- Larpa, Bundles & Chains (8)
  entry(
    "Copy Trail",
    "Projectile Modifier",
    "modifier",
    "3-instance FLOW periodic thrower dropping clones behind",
    "Leaves a trail of cloned projectiles in the wake of the primary shot.",
    () =>
      makeThrowerGraph({
        carrier: { speed: 16, duration: 3.0 },
        cooldown: 0.25,
        subBolt: { speed: 2, duration: 0.7, gravity: 0.1, effects: [harm(0.55), kin(0.45)], burstRadius: 1.2 },
      }),
  ),
  entry(
    "Downwards Larpa",
    "Projectile Modifier",
    "modifier",
    "3-instance FLOW periodic thrower raining clones straight down",
    "Continuously drops downward-firing clones beneath the flying projectile.",
    () =>
      makeThrowerGraph({
        carrier: { speed: 14, duration: 3.0 },
        cooldown: 0.24,
        subBolt: { speed: 18, pitch: -1.35, duration: 0.8, gravity: 0.4, effects: [harm(0.55), kin(0.45)], burstRadius: 1.3 },
      }),
  ),
  entry(
    "Upwards Larpa",
    "Projectile Modifier",
    "modifier",
    "3-instance FLOW periodic thrower firing clones straight upward",
    "Continuously fires upward-soaring clones above the flying projectile.",
    () =>
      makeThrowerGraph({
        carrier: { speed: 14, duration: 3.0 },
        cooldown: 0.24,
        subBolt: { speed: 18, pitch: 1.35, duration: 0.8, gravity: -0.3, effects: [harm(0.55), kin(0.45)], burstRadius: 1.3 },
      }),
  ),
  entry(
    "Larpa Explosion",
    "Projectile Modifier",
    "modifier",
    "2-stage REST: carrier end -> 8-way radial clone ring",
    "Burst-clones the projectile in an 8-way radial ring upon impact or expiry.",
    () =>
      makeSubClusterGraph(
        { speed: 20, dur: 1.2, body: 0.12, gravity: 0.1 },
        { speed: 16, dur: 0.8, count: 8, spread: Math.PI, body: 0.07, gravity: 0.1, radius: 1.4, effects: [heat(0.45), harm(0.35), kin(0.2)] },
      ),
  ),
  entry(
    "Clusterbolt",
    "Projectile Modifier",
    "modifier",
    "2-stage REST: impact -> 6 bouncing cluster bomblets",
    "Splits on impact into six bouncing secondary cluster bomblets.",
    () =>
      makeSubClusterGraph(
        { speed: 22, dur: 1.1, body: 0.12, gravity: 0.25 },
        { speed: 13, dur: 0.9, count: 6, spread: Math.PI, body: 0.07, gravity: 0.55, bounce: 2, radius: 1.5, effects: [heat(0.5), harm(0.3), kin(0.2)] },
      ),
  ),
  entry(
    "Firecrackers",
    "Projectile Modifier",
    "modifier",
    "3-instance FLOW periodic thrower -> mini-crackers",
    "Sputters rapid crackling miniature blasts along its flight and on impact.",
    () =>
      makeThrowerGraph({
        carrier: { speed: 16, duration: 3.0 },
        cooldown: 0.2,
        subBolt: { speed: 10, duration: 0.35, count: 2, spread: Math.PI, gravity: 0.3, radius: 0.05, effects: [heat(0.55), rad(0.3), kin(0.15)], burstRadius: 1.2 },
      }),
  ),
  entry(
    "Octagonal Bolt Bundle",
    "Projectile Modifier",
    "modifier",
    "2-stage REST: carrier -> 8-way octagonal split",
    "Splits in mid-flight into an exact 8-point octagonal ring of bolts.",
    () =>
      makeSubClusterGraph(
        { speed: 18, dur: 0.65, body: 0.12, gravity: 0.25 },
        { speed: 22, dur: 1.1, count: 8, spread: Math.PI, body: 0.07, gravity: 0.1, radius: 1.1, effects: [harm(0.55), kin(0.45)] },
      ),
  ),
  entry(
    "Chain Spell",
    "Projectile Modifier",
    "modifier",
    "3-stage Graph chain sharing 1 hop subgraph: REST -> re-cast ahead",
    "Re-casts the projectile automatically 3 consecutive times along its trajectory.",
    () => {
      const [wBurst, wRelay] = dyadicBudgetPair(0.3, 1);
      const hopSub = makeBoltSubgraph({
        subgraphName: "chain_hop",
        carrierMeasure: "electricity",
        speed: 24,
        duration: 0.35,
        gravity: 0,
        radius: 0.08,
        endBurst: { effects: [elec(0.5), harm(0.5)], weight: wBurst, radius: 1.2 },
      });
      const finSub = makeBoltSubgraph({
        subgraphName: "chain_fin",
        carrierMeasure: "electricity",
        speed: 24,
        duration: 0.4,
        gravity: 0,
        radius: 0.08,
        endBurst: { effects: [elec(0.5), harm(0.5)], radius: 1.4 },
      });
      return chainSubgraphs([
        { subgraphName: "chain_hop", subgraph: hopSub, instanceName: "hop_0", exit: "rest", weight: wRelay },
        { subgraphName: "chain_hop", subgraph: hopSub, instanceName: "hop_1", exit: "rest", weight: wRelay },
        { subgraphName: "chain_fin", subgraph: finSub, instanceName: "hop_2" },
      ]);
    },
  ),

  // -- Orbits (4)
  entry(
    "Fireball Orbit",
    "Projectile Modifier",
    "modifier",
    "FLOW orbiting fireballs (periodic orbitMode=1)",
    "Surrounds the flying projectile with four whirling explosive fireballs.",
    () =>
      makeOrbitGraph({
        carrierMeasure: "heat",
        orbitMeasure: "heat",
        carrier: { speed: 11, duration: 3.0 },
        orbitRadius: 2.0,
        satelliteEffects: [heat(0.55), harm(0.25), kin(0.2)],
        satelliteRadius: 1.8,
        endEffects: [heat(0.55), harm(0.25), kin(0.2)],
        endRadius: 2.0,
      }),
  ),
  entry(
    "Nuke Orbit",
    "Projectile Modifier",
    "modifier",
    "FLOW orbiting mini-nukes (periodic orbitMode=1)",
    "Notoriously absurd Noita modifier: four thermonuclear warheads orbiting every shot.",
    () =>
      makeOrbitGraph({
        carrierMeasure: "heat",
        orbitMeasure: "heat",
        carrier: { speed: 9, duration: 3.0 },
        orbitRadius: 2.6,
        satelliteEffects: [heat(0.45), harm(0.4), kin(0.15)],
        satelliteRadius: 4.2,
        endEffects: [heat(0.45), harm(0.4), kin(0.15)],
        endRadius: 4.5,
      }),
    { featured: true },
  ),
  entry(
    "Sawblade Orbit",
    "Projectile Modifier",
    "modifier",
    "FLOW orbiting razor sawblades (periodic orbitMode=1)",
    "Encircles the projectile with four lethal slicing sawblades.",
    () =>
      makeOrbitGraph({
        carrierMeasure: "kinetic",
        orbitMeasure: "cohesion",
        carrier: { speed: 12, duration: 3.0 },
        orbitRadius: 1.8,
        satelliteEffects: [harm(0.8), kin(0.2)],
        satelliteRadius: 1.2,
        endEffects: [harm(0.8), kin(0.2)],
        endRadius: 1.4,
      }),
  ),
  entry(
    "Plasma Beam Orbit",
    "Projectile Modifier",
    "modifier",
    "2-stage Graph: carrier --FLOW--> rotating cutting plasma beams",
    "Attaches four searing plasma beams spinning around the flying bolt.",
    () =>
      carrierToPeriodicGraph(
        { speed: 10, dur: 3.0, body: 0.14, gravity: 0, upkeepRate: 22 },
        "flow",
        0.18,
        3.2,
        [heat(0.5), harm(0.35), rad(0.15)],
        { radius: 0.24, shape: SHAPE.LINE, length: 4.5, falloff: 0.3 },
      ),
  ),

  // -- Throwers & Personal Casters (8)
  entry(
    "Two-Way Fireball Thrower",
    "Projectile Modifier",
    "modifier",
    "3-instance FLOW periodic thrower -> paired fireballs",
    "Shoots twin opposed fireballs outward throughout the carrier's flight.",
    () =>
      makeThrowerGraph({
        carrier: { speed: 10, duration: 3.2 },
        cooldown: 0.28,
        subBolt: { carrierMeasure: "heat", speed: 14, duration: 0.8, count: 2, spread: Math.PI, gravity: 0.15, effects: [heat(0.55), harm(0.25), kin(0.2)], burstRadius: 2.0 },
      }),
  ),
  entry(
    "Lightning Thrower",
    "Projectile Modifier",
    "modifier",
    "3-instance FLOW periodic thrower -> lightning bolts",
    "Periodically fires crackling lightning bolts outward as it flies.",
    () =>
      makeThrowerGraph({
        carrier: { carrierMeasure: "electricity", speed: 10, duration: 3.2 },
        cooldown: 0.32,
        subBolt: { carrierMeasure: "electricity", speed: 42, duration: 0.45, count: 2, spread: Math.PI, gravity: 0, pierce: 2, effects: [elec(0.7), kin(0.3)], burstRadius: 2.0 },
      }),
  ),
  entry(
    "Tentacler",
    "Projectile Modifier",
    "modifier",
    "2-stage Graph: carrier --FLOW--> periodic lashing tentacles",
    "Lashes whipping eldritch tentacles outward along its flight.",
    () =>
      carrierToPeriodicGraph(
        { speed: 9, dur: 3.2, body: 0.14, gravity: 0.05, upkeepRate: 22 },
        "flow",
        0.35,
        2.4,
        [harm(0.7), kin(0.3)],
        { radius: 0.36, shape: SHAPE.LINE, length: 4.8, falloff: 0.35 },
      ),
  ),
  entry(
    "Plasma Beam Thrower",
    "Projectile Modifier",
    "modifier",
    "2-stage Graph: carrier --FLOW--> periodic sweeping plasma beams",
    "Emits blazing plasma beams in rotating directions all along its flight.",
    () =>
      carrierToPeriodicGraph(
        { speed: 8, dur: 3.2, body: 0.14, gravity: 0, upkeepRate: 22 },
        "flow",
        0.28,
        2.6,
        [heat(0.5), harm(0.35), rad(0.15)],
        { radius: 0.26, shape: SHAPE.LINE, length: 6.5, falloff: 0.3 },
      ),
  ),
  entry(
    "Personal Fireball Thrower",
    "Projectile Modifier",
    "modifier",
    "3-stage Graph: curse bolt --REST--> periodic emitter -> radial fireballs",
    "Attaches a lingering fireball-spewing hex directly onto the struck enemy.",
    () => {
      const curseSub = makeBoltSubgraph({
        subgraphName: "pft_carrier",
        carrierMeasure: "curse",
        speed: 28,
        duration: 1.5,
        gravity: 0.08,
        radius: 0.09,
        suppressDefaultBurst: true,
      });
      const perSub = makeSubgraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode("periodic", "mana", "periodic", periodicParams({ rate: 28, cooldown: 0.45, radius: 1.5 })),
        ],
        [{ from: "in", to: "periodic", weight: 1 }],
        { id: "pft_periodic" },
      );
      const subSub = makeBoltSubgraph({
        subgraphName: "pft_sub",
        carrierMeasure: "heat",
        speed: 12,
        duration: 0.65,
        count: 4,
        spread: Math.PI,
        gravity: 0.2,
        radius: 0.09,
        endBurst: { effects: [heat(0.55), harm(0.25), kin(0.2)], radius: 2.0 },
      });
      return multiInstanceGraph({
        subgraphs: { pft_carrier: curseSub, pft_periodic: perSub, pft_sub: subSub },
        instances: [
          { graph: "pft_carrier", name: "carrier" },
          { graph: "pft_periodic", name: "emitter" },
          { graph: "pft_sub", name: "sub" },
        ],
        channels: [
          { from: instEnd("carrier", "proj"), to: instEnd("emitter", "in"), exit: "rest", weight: 1 },
          { from: instEnd("emitter", "periodic"), to: instEnd("sub", "in"), exit: "match", weight: 1 },
          { from: instEnd("emitter", "periodic"), to: instEnd("sub", "in"), exit: "rest", weight: 1 },
        ],
      });
    },
  ),
  entry(
    "Personal Gravity Field",
    "Projectile Modifier",
    "modifier",
    "curses target with an inward projectile magnet",
    "Turns the struck enemy into a walking gravity well pulling shots straight into them.",
    () =>
      makeCircleGraph({
        lob: { carrierMeasure: "curse", speed: 28, duration: 1.5, gravity: 0.08, radius: 0.09 },
        effects: [eff("kinetic", 0.65, { sign: -1 }), convSpell(0.35)],
        radius: 4.2,
        upkeepRate: 20,
        falloff: 0.4,
      }),
  ),
  entry(
    "Personal Tentacler",
    "Projectile Modifier",
    "modifier",
    "2-stage Graph: curse bolt --REST--> periodic tentacle lashes",
    "Afflicts the struck foe with wild radial tentacle lashes.",
    () =>
      carrierToPeriodicGraph(
        { carrierMeasure: "curse", speed: 28, dur: 1.5, body: 0.09, gravity: 0.08 },
        "rest",
        0.4,
        2.8,
        [harm(0.65), curse(0.35)],
        { radius: 0.35, shape: SHAPE.LINE, length: 4.5, falloff: 0.35 },
      ),
  ),
  entry(
    "Personal Lightning Caster",
    "Projectile Modifier",
    "modifier",
    "2-stage Graph: curse bolt --REST--> periodic lightning discharges",
    "Turns the struck creature into a walking lightning rod discharging bolts.",
    () =>
      carrierToPeriodicGraph(
        { carrierMeasure: "curse", speed: 28, dur: 1.5, body: 0.09, gravity: 0.08 },
        "rest",
        0.55,
        0,
        [elec(0.75), kin(0.25)],
        { radius: 3.0, falloff: 1.1 },
      ),
  ),

  // -- Material Transmutations (7)
  entry(
    "Blood To Acid",
    "Projectile Modifier",
    "modifier",
    "transmutes nearby blood into corrosive acid",
    "Converts nearby pools of blood into deadly sizzling acid.",
    () => makeTransmuteGraph({ resultMeasure: "acid" }),
  ),
  entry(
    "Chaotic Transmutation",
    "Projectile Modifier",
    "modifier",
    "chaotic alchemical matter conversion",
    "Unpredictably transmutes nearby liquids and powders into exotic substances.",
    () => makeTransmuteGraph({ resultMeasure: "transmute", extraEffects: [rad(0.2)] }),
  ),
  entry(
    "Ground To Sand",
    "Projectile Modifier",
    "modifier",
    "crumbles solid stone into loose granular sand",
    "Disintegrates solid rock around the projectile into pouring sand.",
    () => makeTransmuteGraph({ resultMeasure: "granular", radius: 3.0 }),
  ),
  entry(
    "Lava To Blood",
    "Projectile Modifier",
    "modifier",
    "quenches molten lava into cool blood",
    "Safely converts deadly molten lava along the flight path into blood.",
    () => makeTransmuteGraph({ resultMeasure: "blood", radius: 3.0 }),
  ),
  entry(
    "Liquid Detonation",
    "Projectile Modifier",
    "modifier",
    "2-stage Graph: carrier --FLOW--> sensor(WET) explosive detonator",
    "Causes liquids near the projectile to detonate explosively.",
    () => {
      const carrierSub = makeBoltSubgraph({
        subgraphName: "ld_carrier",
        speed: 22,
        duration: 1.8,
        gravity: 0.1,
        radius: 0.1,
        upkeepRate: 20,
      });
      const [wh, wc, wk] = dyadicWeights([0.5, 0.3, 0.2], 1);
      const detSub = makeSubgraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode(
            "wet",
            "mana",
            "sensor",
            sensorParams({ kind: SENSOR_KIND.WET, radius: 2.6, threshold: 1, holdMode: 0, gain: 0.85 }),
          ),
          makeConceptNode("b_h", "heat", "emit", emitParams({ radius: 3.0, falloff: 1.2 })),
          makeConceptNode("b_c", "cohesion", "emit", emitParams({ radius: 3.0, falloff: 1.2, sign: -1 })),
          makeConceptNode("b_k", "kinetic", "emit", emitParams({ radius: 3.0, falloff: 1.2 })),
        ],
        [
          { from: "in", to: "wet", weight: 1 },
          { from: "wet", to: "b_h", exit: "match", weight: wh! },
          { from: "wet", to: "b_c", exit: "match", weight: wc! },
          { from: "wet", to: "b_k", exit: "match", weight: wk! },
        ],
        { id: "ld_sensor" },
      );
      return chainSubgraphs([
        { subgraphName: "ld_carrier", subgraph: carrierSub, instanceName: "carrier", exit: "flow", weight: 0.75 },
        { subgraphName: "ld_sensor", subgraph: detSub, instanceName: "detonator" },
      ]);
    },
  ),
  entry(
    "Toxic Sludge To Acid",
    "Projectile Modifier",
    "modifier",
    "upgrades toxic sludge into pure acid",
    "Transmutes nearby toxic sludge into far more corrosive acid.",
    () => makeTransmuteGraph({ resultMeasure: "acid" }),
  ),
  entry(
    "Water To Poison",
    "Projectile Modifier",
    "modifier",
    "corrupts nearby water into lethal poison",
    "Turns nearby water pools into deadly poison along the bolt's path.",
    () => makeTransmuteGraph({ resultMeasure: "poison" }),
  ),

  // -- Weakening Curses, Necromancy & Power Scaling (8)
  entry(
    "Weakening Curse - Electricity",
    "Projectile Modifier",
    "modifier",
    "applies electrical vulnerability curse",
    "Hexes struck enemies so electrical attacks deal amplified shock.",
    () => makeCurseGraph({ extraEffects: [elec(0.35)] }),
  ),
  entry(
    "Weakening Curse - Explosives",
    "Projectile Modifier",
    "modifier",
    "applies explosive vulnerability curse",
    "Hexes struck enemies to shatter under explosions.",
    () => makeCurseGraph({ extraEffects: [heat(0.35)] }),
  ),
  entry(
    "Weakening Curse - Melee",
    "Projectile Modifier",
    "modifier",
    "applies close-quarters melee vulnerability curse",
    "Weakens the target's physical guard against slicing/melee strikes.",
    () => makeCurseGraph({ extraEffects: [harm(0.35)] }),
  ),
  entry(
    "Weakening Curse - Projectiles",
    "Projectile Modifier",
    "modifier",
    "applies projectile vulnerability curse",
    "Renders struck enemies vulnerable to all projectile fire.",
    () => makeCurseGraph({ extraEffects: [kin(0.35)] }),
  ),
  entry(
    "Venomous Curse",
    "Projectile Modifier",
    "modifier",
    "sustained venomous poison + curse damage-over-time",
    "Inflicts a lingering venomous hex that eats away vitality over 3.5s.",
    () => makeCurseGraph({ extraEffects: [poison(0.35)] }),
  ),
  entry(
    "Necromancy",
    "Projectile Modifier",
    "modifier",
    "slays target -> delayed raise of undead minion",
    "Reanimates slain foes into fighting spectral allies.",
    () =>
      makeExplosionGraph({
        carrier: { carrierMeasure: "curse", speed: 30, duration: 1.5, gravity: 0.08, radius: 0.08 },
        effects: [harm(0.6), curse(0.4)],
        radius: 1.2,
        aftershock: { delay: 0.35, effects: [creature(0.75), curse(0.25)], weight: 0.45, radius: 1.8, upkeepRate: 0 },
      }),
  ),
  entry(
    "Essence to Power",
    "Projectile Modifier",
    "modifier",
    "drains nearby foe essence -> supercharged mega-bolt",
    "Draws power from nearby creatures to supercharge a devastating bolt.",
    () => {
      const [wDrain, wBolt] = dyadicBudgetPair(0.2, 1);
      const [wC, wR] = dyadicWeights([0.5, 0.5], wDrain);
      const [wH, wK, wRad] = dyadicWeights([0.6, 0.25, 0.15], 1);
      return directGraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode("drain_c", "curse", "emit", emitParams({ radius: 5.5, falloff: 0.5, sign: -1 })),
          makeConceptNode("drain_r", "radiance", "emit", emitParams({ radius: 5.5, falloff: 0.5, sign: -1 })),
          makeConceptNode("delay", "mana", "delay", delayParams({ duration: 0.15, radius: 1.0 })),
          makeConceptNode("proj", "mana", "projectile", projectileParams({ speed: 36, duration: 1.4, gravity: 0.05, radius: 0.14 })),
          makeConceptNode("b_h", "cohesion", "emit", emitParams({ radius: 3.0, falloff: 1.1, sign: -1 })),
          makeConceptNode("b_k", "kinetic", "emit", emitParams({ radius: 3.0, falloff: 1.1 })),
          makeConceptNode("b_r", "radiance", "emit", emitParams({ radius: 3.0, falloff: 1.1 })),
        ],
        [
          { from: "in", to: "drain_c", weight: wC! },
          { from: "in", to: "drain_r", weight: wR! },
          { from: "in", to: "delay", weight: wBolt },
          { from: "delay", to: "proj", exit: "rest", weight: 1 },
          { from: "proj", to: "b_h", exit: "rest", weight: wH! },
          { from: "proj", to: "b_k", exit: "rest", weight: wK! },
          { from: "proj", to: "b_r", exit: "rest", weight: wRad! },
        ],
      );
    },
  ),
  entry(
    "Spells To Power",
    "Projectile Modifier",
    "modifier",
    "consumes nearby projectiles -> supercharged bolt",
    "Absorbs every other friendly projectile in flight to unleash an apocalyptic beam-bolt.",
    () => {
      const [wAbsorb, wBolt] = dyadicBudgetPair(0.2, 1);
      const [wT, wR] = dyadicWeights([0.65, 0.35], wAbsorb);
      const [wH, wHeat, wK] = dyadicWeights([0.55, 0.25, 0.2], 1);
      return directGraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode("abs_t", "transmute", "emit", emitParams({ radius: 6.5, falloff: 0.4, sign: -1 })),
          makeConceptNode("abs_r", "radiance", "emit", emitParams({ radius: 6.5, falloff: 0.4, sign: -1 })),
          makeConceptNode("delay", "mana", "delay", delayParams({ duration: 0.12, radius: 1.0 })),
          makeConceptNode("proj", "heat", "projectile", projectileParams({ speed: 42, duration: 1.5, gravity: 0, radius: 0.18 })),
          makeConceptNode("b_h", "cohesion", "emit", emitParams({ radius: 4.4, falloff: 1.2, sign: -1 })),
          makeConceptNode("b_heat", "heat", "emit", emitParams({ radius: 4.4, falloff: 1.2 })),
          makeConceptNode("b_k", "kinetic", "emit", emitParams({ radius: 4.4, falloff: 1.2 })),
        ],
        [
          { from: "in", to: "abs_t", weight: wT! },
          { from: "in", to: "abs_r", weight: wR! },
          { from: "in", to: "delay", weight: wBolt },
          { from: "delay", to: "proj", exit: "rest", weight: 1 },
          { from: "proj", to: "b_h", exit: "rest", weight: wH! },
          { from: "proj", to: "b_heat", exit: "rest", weight: wHeat! },
          { from: "proj", to: "b_k", exit: "rest", weight: wK! },
        ],
      );
    },
    { featured: true },
  ),

  // =========================================================================
  // 8. OTHER + HOST-COMPILED GREEK LETTERS & SPELL DUPLICATION (19 entries)
  // =========================================================================
  entry(
    "Add Trigger",
    "Other",
    "other",
    "2-instance MATCH link: adds contact trigger to any spell",
    "Attaches a contact trigger relay to the next projectile spell.",
    () => relay({ speed: 32, dur: 1.3, body: 0.09, effects: [heat(0.5), harm(0.5)] }, "contact"),
  ),
  entry(
    "Add Timer",
    "Other",
    "other",
    "2-instance REST link: adds timer relay to any spell",
    "Attaches a flight-timer trigger relay to the next projectile spell.",
    () => relay({ speed: 32, dur: 0.55, body: 0.09, effects: [elec(0.5), harm(0.5)] }, "rest"),
  ),
  entry(
    "Add Expiration Trigger",
    "Other",
    "other",
    "2-instance contact(EXPIRE) link: expire-only trigger",
    "Fires the linked payload only when the carrier expires.",
    () => relay({ speed: 24, dur: 0.8, body: 0.09, effects: [rad(0.5), harm(0.5)] }, "expire"),
    { aim: "open" },
  ),
  entry(
    "Divide By 2",
    "Other",
    "other",
    "2 instances sharing 1 subgraph (exact 1/2 dyadic split)",
    "Splits the next spell into 2 simultaneous copies.",
    () => makeFormationGraph({ copies: 2, bolt: { speed: 30, duration: 1.3, spread: 0.14, effects: [harm(0.55), kin(0.45)] } }),
  ),
  entry(
    "Divide By 3",
    "Other",
    "other",
    "3 instances sharing 1 subgraph (exact 1/3 dyadic split)",
    "Splits the next spell into 3 simultaneous copies.",
    () => makeFormationGraph({ copies: 3, bolt: { speed: 30, duration: 1.3, spread: 0.22, effects: [harm(0.55), kin(0.45)] } }),
  ),
  entry(
    "Divide By 4",
    "Other",
    "other",
    "4 instances sharing 1 subgraph (exact 1/4 dyadic split)",
    "Splits the next spell into 4 simultaneous copies.",
    () => makeFormationGraph({ copies: 4, bolt: { speed: 30, duration: 1.3, spread: 0.3, effects: [harm(0.55), kin(0.45)] } }),
  ),
  entry(
    "Divide By 10",
    "Other",
    "other",
    "10 instances sharing 1 subgraph (exact 1/10 dyadic split)",
    "Iconic late-game Noita multiplier: fires 10 simultaneous copies in one burst.",
    () => makeFormationGraph({ copies: 10, bolt: { speed: 28, duration: 1.4, spread: 0.55, effects: [harm(0.55), kin(0.3), rad(0.15)] } }),
    { featured: true },
  ),
  entry(
    "Requirement - Projectile Spells",
    "Other",
    "other",
    "sensor(PROXIMITY) conditional kinetic burst",
    "Conditional sensor that fires only when projectile/motion energy crosses threshold.",
    () => makeTargetSenseGraph({ sensorKind: SENSOR_KIND.PROXIMITY, radius: 6.5, threshold: 2, holdMode: 1, critEffects: [harm(0.6), rad(0.4)], critRadius: 3.2 }),
  ),
  entry(
    "Requirement - Enemies",
    "Other",
    "other",
    "2-stage Graph: creature proximity sensor -> triple volley",
    "Conditional sensor that fires only when an enemy creature is detected nearby.",
    () => {
      const senseSub = makeSubgraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode(
            "sensor",
            "creature",
            "sensor",
            sensorParams({ kind: SENSOR_KIND.PROXIMITY, radius: 5.5, threshold: 1, holdMode: 1, gain: 1 }),
          ),
        ],
        [{ from: "in", to: "sensor", weight: 1 }],
        { id: "req_enemy_sense" },
      );
      const volleySub = makeBoltSubgraph({
        subgraphName: "req_enemy_volley",
        speed: 36,
        duration: 1.0,
        count: 3,
        spread: 0.35,
        gravity: 0.1,
        endBurst: { effects: [harm(0.65), kin(0.35)], radius: 1.4 },
      });
      return multiInstanceGraph({
        subgraphs: { req_enemy_sense: senseSub, req_enemy_volley: volleySub },
        instances: [
          { graph: "req_enemy_sense", name: "sensor" },
          { graph: "req_enemy_volley", name: "volley" },
        ],
        channels: [
          { from: instEnd("sensor", "sensor"), to: instEnd("volley", "in"), exit: "match", weight: 1 },
          { from: instEnd("sensor", "sensor"), to: instEnd("volley", "in"), exit: "rest", weight: 1 },
        ],
      });
    },
  ),
  entry(
    "Summon Portal",
    "Other",
    "other",
    "stationary sustained dimensional warp portal",
    "Opens a shimmering stationary dimensional portal at the cast point.",
    () => makeCircleGraph({ effects: [tele(0.6), rad(0.4)], radius: 2.4, upkeepRate: 16 }),
  ),

  // -- Host-Compiled Greek Letters & Spell Duplication (9)
  entry(
    "Alpha",
    "Other",
    "other",
    "Host->Graph: copies 1st deck spell (shared subgraph)",
    "Greek letter Alpha: duplicates the first spell on the wand, sharing 1 canonical subgraph.",
    () => makeFormationGraph({ angles: [{ yaw: 0 }, { yaw: 0.06 }], bolt: { speed: 34, effects: [harm(0.55), rad(0.25), kin(0.2)] } }),
  ),
  entry(
    "Gamma",
    "Other",
    "other",
    "Host->Graph: copies last deck spell (shared subgraph)",
    "Greek letter Gamma: duplicates the final spell on the wand (infinite limited-charge trick).",
    () => makeFormationGraph({ angles: [{ yaw: -0.05 }, { yaw: 0.05 }], bolt: { carrierMeasure: "heat", speed: 22, burstRadius: 2.4, effects: [heat(0.55), harm(0.3), kin(0.15)] } }),
  ),
  entry(
    "Mu",
    "Other",
    "other",
    "Host->Graph: applies all wand modifiers to payload",
    "Greek letter Mu: stacks every modifier on the wand onto a single supercharged bolt.",
    () => bolt({ speed: 34, dur: 2.2, body: 0.12, radius: 2.2, gravity: 0, homing: 3.2, pierce: 4, effects: [harm(0.5), heat(0.25), elec(0.25)], trail: { effects: [heat(0.5), elec(0.5)], radius: 0.9 } }),
  ),
  entry(
    "Omega",
    "Other",
    "other",
    "Host->Graph: casts every spell on wand together via exact 1/3 split",
    "Greek letter Omega: fires every spell in the wand simultaneously as one multi-instance Graph.",
    () => {
      const share = dyadicShare(1, 3);
      return multiInstanceGraph({
        subgraphs: {
          s_kin: makeBoltSubgraph({ subgraphName: "s_kin", speed: 36, effects: [harm(0.6), kin(0.4)] }),
          s_heat: makeBoltSubgraph({ subgraphName: "s_heat", carrierMeasure: "heat", speed: 24, burstRadius: 2.4, effects: [heat(0.6), kin(0.4)] }),
          s_elec: makeBoltSubgraph({ subgraphName: "s_elec", carrierMeasure: "electricity", speed: 44, effects: [elec(0.7), rad(0.3)] }),
        },
        nodes: [makeEntryNode("mana", { name: "in" })],
        instances: [
          { graph: "s_kin", name: "s_0" },
          { graph: "s_heat", name: "s_1" },
          { graph: "s_elec", name: "s_2" },
        ],
        channels: [
          { from: "in", to: instEnd("s_0", "in"), weight: share },
          { from: "in", to: instEnd("s_1", "in"), weight: share },
          { from: "in", to: instEnd("s_2", "in"), weight: share },
        ],
      });
    },
    { featured: true },
  ),
  entry(
    "Phi",
    "Other",
    "other",
    "Host->Graph: echoes all projectiles on wand",
    "Greek letter Phi: copies every projectile spell in the wand into a parallel salvo.",
    () => makeFormationGraph({ angles: [{ yaw: -0.18 }, { yaw: 0 }, { yaw: 0.18 }], bolt: { speed: 32, effects: [harm(0.55), kin(0.45)] } }),
  ),
  entry(
    "Sigma",
    "Other",
    "other",
    "Host->Graph: echoes all static projectiles on wand",
    "Greek letter Sigma: copies every static AoE spell on the wand (free Circle of Vigour).",
    () => {
      const [wHeal, wShell] = dyadicBudgetPair(0.65, 1);
      const [wSh, wRad] = dyadicWeights([0.7, 0.3], wShell);
      return directGraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode("heal", "healing", "emit", emitParams({ radius: 3.6, upkeepRate: 20, falloff: 0.2 })),
          makeConceptNode("sh", "shield", "emit", emitParams({ radius: 3.6, shape: SHAPE.SHELL, upkeepRate: 20, falloff: 0.2 })),
          makeConceptNode("rad", "radiance", "emit", emitParams({ radius: 3.6, shape: SHAPE.SHELL, upkeepRate: 20, falloff: 0.2 })),
        ],
        [
          { from: "in", to: "heal", weight: wHeal },
          { from: "in", to: "sh", weight: wSh! },
          { from: "in", to: "rad", weight: wRad! },
        ],
      );
    },
  ),
  entry(
    "Tau",
    "Other",
    "other",
    "Host->Graph: copies the next 2 spells together",
    "Greek letter Tau: duplicates the next two spells on the wand in a twin cast.",
    () => makeFormationGraph({ angles: [{ yaw: -0.1 }, { yaw: 0.1 }], bolt: { speed: 28, burstRadius: 1.6, effects: [elec(0.5), heat(0.5)] } }),
  ),
  entry(
    "Zeta",
    "Other",
    "other",
    "Host->Graph: copies a spell from another wand",
    "Greek letter Zeta: echoes a cross-wand spell seamlessly as a sibling instance.",
    () => makeFormationGraph({ angles: [{ yaw: 0 }, { yaw: 0.12 }], bolt: { carrierMeasure: "frost", speed: 30, effects: [freeze(0.6), harm(0.4)] } }),
  ),
  entry(
    "Spell Duplication",
    "Other",
    "other",
    "Host->Graph: duplicates prior cast (shared subgraph)",
    "Duplicates the preceding spell cleanly via Graph multi-instance subgraph sharing.",
    () => makeFormationGraph({ angles: [{ yaw: -0.07 }, { yaw: 0.07 }], bolt: { speed: 34, effects: [harm(0.55), kin(0.45)] } }),
  ),
];
