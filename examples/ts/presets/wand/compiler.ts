/**
 * OGMR v1.0.0 Noita Deck-Wand Compiler (`examples/ts/presets/wand/compiler.ts`).
 *
 * Compiles linear Noita wand card decks across 106 genuine spells, modifiers,
 * multicasts, formations, static fields, materials, and world-sensor utilities
 * into canonical `ogmr-graph/1.0.0` documents targeting `ogmr.alchemy.v1`:
 * - Zero legacy v0.x concepts (`emit`, `modulate`, `sensor`, `contact`, `delay`,
 *   `periodic`, `thread`) and zero arbitrary enum mode-dispatch parameters;
 * - Genuine `FlowKind.PULSE` (LIF-shaped root bolts, single-shot translocation
 *   bolts, and slow moving singularities) vs `FlowKind.CONTINUOUS` (un-gated
 *   beams and cutters);
 * - Direct carrier exits (`--MATCH-->` impact triggers, `--FLOW-->` trails and
 *   orbits, `--REST-->` timer/expiry payloads) with structural subgraph reuse;
 * - Exact binary64 dyadic sub-Markov weight allocation (`2^-50` grid) and
 *   conversion-reachable measure routing for every valid card combination.
 */
import {
  composedGraph,
  directGraph,
  dyadicBudgetPair,
  dyadicShare,
  dyadicWeights,
  instEnd,
  makeChannel,
  makeConceptNode,
  makeEntryNode,
  makeLifNode,
  makeSubgraph,
  type AreaShaperConcept,
} from "../builders.ts";
import {
  ALCHEMY_LEXICON_ID,
  getConceptAllowedMeasures,
  projectileParams,
  type AlchemyMeasureName,
} from "../lexicon.ts";
import type {
  LexiconId,
  V1ChannelDoc,
  V1ExitKind,
  V1GraphDoc,
  V1InstanceDoc,
  V1NodeDoc,
  V1SubgraphDoc,
} from "../types.ts";

/* ========================================================================= */
/* 1. Card Model & Public Types                                              */
/* ========================================================================= */

export type CardGroup =
  | "multicast"
  | "projectile"
  | "modifier"
  | "static"
  | "utility";

export interface CompileWandOptions {
  id?: string;
  title?: string;
  lexicon?: LexiconId;
  spellsPerCast?: number;
}

export interface CompileWandResult {
  graph: V1GraphDoc;
  summary: string;
  dropped: string[];
  mana: number;
  subgraphCount: number;
  instanceCount: number;
}

interface LeafEffectSpec {
  concept: string;
  measure: AlchemyMeasureName;
  params?: Record<string, number>;
  weight: number;
}

type SubEffectSpec =
  | {
      kind: "leaf";
      concept: string;
      measure: AlchemyMeasureName;
      params?: Record<string, number>;
      weight: number;
      onMatch?: readonly SubEffectSpec[];
      onFlow?: readonly SubEffectSpec[];
    }
  | {
      kind: "area";
      shaper: AreaShaperConcept;
      shaperParams: Record<string, number>;
      effects: readonly LeafEffectSpec[];
      weight: number;
    }
  | {
      kind: "orbit";
      orbitParams: Record<string, number>;
      effects: readonly LeafEffectSpec[];
      weight: number;
    }
  | {
      kind: "chain";
      chainParams: Record<string, number>;
      effects: readonly LeafEffectSpec[];
      weight: number;
    };

interface ShotState {
  speedScale: number;
  gravityDelta: number;
  bounceAdd: number;
  pierceAdd: number;
  homingAdd: number;
  radiusScale: number;
  damageScale: number;
  addTrigger: "match" | "rest" | null;
  extraFlow: SubEffectSpec[];
  extraMatch: SubEffectSpec[];
  mana: number;
}

export interface MulticastCard {
  readonly kind: "multicast";
  readonly group: "multicast";
  readonly title: string;
  readonly mana: number;
  readonly doc: string;
  readonly mode:
    | "draw"
    | "scatter"
    | "formation"
    | "divide"
    | "alpha"
    | "gamma"
    | "tau"
    | "omega";
  readonly count: number;
  readonly spreadAngle?: number;
  readonly forwardDist?: number;
  readonly sides?: number;
  readonly radius?: number;
  readonly decay?: number;
  readonly interval?: number;
}

export interface ProjectileCard {
  readonly kind: "projectile";
  readonly group: "projectile";
  readonly title: string;
  readonly mana: number;
  readonly doc: string;
  readonly carrier: "projectile" | "boomerang" | "chain" | "wave" | "area_cone" | "raycast";
  readonly flowKind: "pulse" | "continuous";
  readonly lifThreshold?: number;
  /** When true, gates root casts via a single-shot hold(0.02s) instead of multi-fire LIF. */
  readonly singleShot?: boolean;
  /** Optional custom subgraph builder (e.g., ally/caster-safe healing-bolt). */
  readonly makeCustomSubgraph?: () => V1SubgraphDoc;
  readonly carrierParams: Record<string, number>;
  readonly impact: readonly SubEffectSpec[];
  readonly trail?: readonly SubEffectSpec[];
  readonly onExpire?: readonly SubEffectSpec[];
  readonly trigger?: "match" | "rest";
  readonly payloadDraws?: number;
}

export interface ModifierCard {
  readonly kind: "modifier";
  readonly group: "modifier";
  readonly title: string;
  readonly mana: number;
  readonly doc: string;
  readonly apply: (shot: ShotState) => void;
}

export interface StaticCard {
  readonly kind: "static";
  readonly group: "static";
  readonly title: string;
  readonly mana: number;
  readonly doc: string;
  readonly makeSubgraph: (aimed?: boolean) => V1SubgraphDoc;
}

export interface UtilityCard {
  readonly kind: "utility";
  readonly group: "utility";
  readonly title: string;
  readonly mana: number;
  readonly doc: string;
  readonly mode:
    | "proximity"
    | "wet"
    | "raycast"
    | "delay"
    | "caster"
    | "surface"
    | "motion";
}

export type Card =
  | MulticastCard
  | ProjectileCard
  | ModifierCard
  | StaticCard
  | UtilityCard;

/* ========================================================================= */
/* 2. Internal Subgraph Construction Helpers                                 */
/* ========================================================================= */

const leaf = (
  measure: AlchemyMeasureName,
  weight = 1,
  concept = "manifest",
  params?: Record<string, number>,
): SubEffectSpec => ({
  kind: "leaf",
  concept,
  measure,
  params,
  weight,
});

const leafEff = (
  measure: AlchemyMeasureName,
  weight = 1,
  concept = "manifest",
  params?: Record<string, number>,
): LeafEffectSpec => ({
  concept,
  measure,
  params,
  weight,
});

const areaEff = (
  shaper: AreaShaperConcept,
  shaperParams: Record<string, number>,
  effects: readonly LeafEffectSpec[],
  weight = 1,
): SubEffectSpec => ({
  kind: "area",
  shaper,
  shaperParams,
  effects,
  weight,
});

function appendLeafEffects(
  nodes: V1NodeDoc[],
  channels: V1ChannelDoc[],
  from: string,
  exit: V1ExitKind,
  effects: readonly LeafEffectSpec[],
  budget: number,
  prefix: string,
): void {
  if (effects.length === 0 || budget <= 0) return;
  const weights = dyadicWeights(
    effects.map((e) => e.weight),
    budget,
  );
  for (let i = 0; i < effects.length; i++) {
    const eff = effects[i]!;
    const w = weights[i]!;
    if (w <= 0) continue;
    const name = effects.length === 1 ? prefix : `${prefix}_${i}`;
    nodes.push(makeConceptNode(name, eff.concept, eff.params, eff.measure));
    channels.push(makeChannel(from, name, { exit, weight: w }));
  }
}

function appendSubEffect(
  nodes: V1NodeDoc[],
  channels: V1ChannelDoc[],
  from: string,
  exit: V1ExitKind,
  spec: SubEffectSpec,
  weight: number,
  prefix: string,
  radiusScale = 1,
): void {
  if (weight <= 0) return;
  switch (spec.kind) {
    case "leaf": {
      nodes.push(makeConceptNode(prefix, spec.concept, spec.params, spec.measure));
      channels.push(makeChannel(from, prefix, { exit, weight }));
      if (spec.onMatch && spec.onMatch.length > 0) {
        const mWeights = dyadicWeights(
          spec.onMatch.map((e) => e.weight),
          1,
        );
        for (let i = 0; i < spec.onMatch.length; i++) {
          appendSubEffect(
            nodes,
            channels,
            prefix,
            "match",
            spec.onMatch[i]!,
            mWeights[i]!,
            `${prefix}_m${i}`,
            radiusScale,
          );
        }
      }
      if (spec.onFlow && spec.onFlow.length > 0) {
        const fWeights = dyadicWeights(
          spec.onFlow.map((e) => e.weight),
          1,
        );
        for (let i = 0; i < spec.onFlow.length; i++) {
          appendSubEffect(
            nodes,
            channels,
            prefix,
            "flow",
            spec.onFlow[i]!,
            fWeights[i]!,
            `${prefix}_fl${i}`,
            radiusScale,
          );
        }
      }
      return;
    }
    case "area": {
      const scaledParams: Record<string, number> = { ...spec.shaperParams };
      if (radiusScale !== 1 && typeof scaledParams.radius === "number") {
        scaledParams.radius = Math.min(25, Math.max(0.2, scaledParams.radius * radiusScale));
      }
      if (radiusScale !== 1 && typeof scaledParams.range === "number") {
        scaledParams.range = Math.min(30, Math.max(0.5, scaledParams.range * radiusScale));
      }
      nodes.push(makeConceptNode(prefix, spec.shaper, scaledParams, "mana"));
      channels.push(makeChannel(from, prefix, { exit, weight }));
      appendLeafEffects(nodes, channels, prefix, "flow", spec.effects, 1, `${prefix}_e`);
      return;
    }
    case "orbit": {
      nodes.push(makeConceptNode(prefix, "orbit", spec.orbitParams, "mana"));
      channels.push(makeChannel(from, prefix, { exit, weight }));
      appendLeafEffects(nodes, channels, prefix, "flow", spec.effects, 1, `${prefix}_f`);
      appendLeafEffects(nodes, channels, prefix, "match", spec.effects, 1, `${prefix}_m`);
      return;
    }
    case "chain": {
      nodes.push(makeConceptNode(prefix, "chain", spec.chainParams, "mana"));
      channels.push(makeChannel(from, prefix, { exit, weight }));
      appendLeafEffects(nodes, channels, prefix, "match", spec.effects, 1, `${prefix}_h`);
      return;
    }
  }
}

function makeStaticRaycastAreaSubgraph(
  maxRange: number,
  shaper: AreaShaperConcept,
  shaperParams: Record<string, number>,
  effects: readonly LeafEffectSpec[],
): V1SubgraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("aim", "raycast", { maxRange }, "mana"),
    makeEntryNode("focus", "mana"),
    makeConceptNode("area", shaper, shaperParams, "mana"),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "aim", { weight: 1 }),
    makeChannel("aim", "focus", { exit: "match", weight: 1 }),
    makeChannel("aim", "focus", { exit: "rest", weight: 1 }),
    makeChannel("focus", "area", { weight: 1 }),
  ];
  appendLeafEffects(nodes, channels, "area", "flow", effects, 1, "eff");
  return makeSubgraph(nodes, channels);
}

function makeStaticAreaSubgraph(
  shaper: AreaShaperConcept,
  shaperParams: Record<string, number>,
  effects: readonly LeafEffectSpec[],
  bindCaster = false,
): V1SubgraphDoc {
  const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
  const channels: V1ChannelDoc[] = [];
  let cursor = "in";
  let cursorExit: V1ExitKind = "none";

  if (bindCaster) {
    nodes.push(makeConceptNode("caster", "bind_caster", undefined, "mana"));
    channels.push(makeChannel(cursor, "caster", { weight: 1 }));
    cursor = "caster";
    cursorExit = "flow";
  }

  nodes.push(makeConceptNode("area", shaper, shaperParams, "mana"));
  channels.push(makeChannel(cursor, "area", { exit: cursorExit, weight: 1 }));
  appendLeafEffects(nodes, channels, "area", "flow", effects, 1, "eff");
  return makeSubgraph(nodes, channels);
}

/* ========================================================================= */
/* 3. Complete 106-Card Noita Deck-Wand Vocabulary (`ogmr.alchemy.v1`)       */
/* ========================================================================= */

export const CARDS: Record<string, Card> = {
  // =========================================================================
  // Group 1: Multicast / Repeat / Formations (18)
  // =========================================================================
  "double-spell": {
    kind: "multicast",
    group: "multicast",
    title: "Double Spell",
    mana: 2,
    mode: "draw",
    count: 2,
    spreadAngle: 0.24,
    doc: "Casts 2 spells together, or fans a single spell via scatter(2).",
  },
  "triple-spell": {
    kind: "multicast",
    group: "multicast",
    title: "Triple Spell",
    mana: 4,
    mode: "draw",
    count: 3,
    spreadAngle: 0.36,
    doc: "Casts 3 spells together, or fans a single spell via scatter(3).",
  },
  "quadruple-spell": {
    kind: "multicast",
    group: "multicast",
    title: "Quadruple Spell",
    mana: 6,
    mode: "draw",
    count: 4,
    spreadAngle: 0.48,
    doc: "Casts 4 spells together, or fans a single spell via scatter(4).",
  },
  "hex-scatter": {
    kind: "multicast",
    group: "multicast",
    title: "Hex Scatter",
    mana: 8,
    mode: "scatter",
    count: 6,
    spreadAngle: 1.05,
    forwardDist: 0.2,
    doc: "Fans the following spell across 6 wide scatter loci.",
  },
  bifurcated: {
    kind: "multicast",
    group: "multicast",
    title: "Formation: Bifurcated",
    mana: 3,
    mode: "scatter",
    count: 2,
    spreadAngle: 0.65,
    forwardDist: 0,
    doc: "Splits launch heading into 2 symmetrical diagonal rays via scatter(2).",
  },
  trifurcated: {
    kind: "multicast",
    group: "multicast",
    title: "Formation: Trifurcated",
    mana: 5,
    mode: "scatter",
    count: 3,
    spreadAngle: 1.05,
    forwardDist: 0,
    doc: "Splits launch heading into 3 wide forward rays via scatter(3).",
  },
  "behind-your-back": {
    kind: "multicast",
    group: "multicast",
    title: "Formation: Behind Your Back",
    mana: 2,
    mode: "scatter",
    count: 2,
    spreadAngle: 2 * Math.PI,
    forwardDist: 0,
    doc: "Casts simultaneously ahead and directly behind via scatter(2, 2*pi).",
  },
  "pentagon-formation": {
    kind: "multicast",
    group: "multicast",
    title: "Formation: Pentagon",
    mana: 10,
    mode: "formation",
    count: 5,
    sides: 5,
    radius: 2.8,
    spreadAngle: 2 * Math.PI,
    doc: "Shapes a 5-sided area_polygon and fans 5 symmetric scatter rays.",
  },
  "hexagon-formation": {
    kind: "multicast",
    group: "multicast",
    title: "Formation: Hexagon",
    mana: 12,
    mode: "formation",
    count: 6,
    sides: 6,
    radius: 3.2,
    spreadAngle: 2 * Math.PI,
    doc: "Shapes a 6-sided area_polygon and fans 6 symmetric scatter rays.",
  },
  "octagon-formation": {
    kind: "multicast",
    group: "multicast",
    title: "Formation: Octagon",
    mana: 16,
    mode: "formation",
    count: 8,
    sides: 8,
    radius: 3.5,
    spreadAngle: 2 * Math.PI,
    doc: "Shapes an 8-sided area_polygon and fans 8 symmetric scatter rays.",
  },
  "divide-by-2": {
    kind: "multicast",
    group: "multicast",
    title: "Divide By 2",
    mana: 28,
    mode: "divide",
    count: 2,
    decay: 0.5,
    doc: "Duplicates the following spell through split_echo(2, 0.50).",
  },
  "divide-by-3": {
    kind: "multicast",
    group: "multicast",
    title: "Divide By 3",
    mana: 45,
    mode: "divide",
    count: 3,
    decay: 0.58,
    doc: "Triplicates the following spell through split_echo(3, 0.58).",
  },
  "divide-by-4": {
    kind: "multicast",
    group: "multicast",
    title: "Divide By 4",
    mana: 65,
    mode: "divide",
    count: 4,
    decay: 0.62,
    doc: "Quadruplicates the following spell through split_echo(4, 0.62).",
  },
  "divide-by-6": {
    kind: "multicast",
    group: "multicast",
    title: "Divide By 6",
    mana: 95,
    mode: "divide",
    count: 6,
    decay: 0.68,
    doc: "Emits 6 attenuated spell echoes through split_echo(6, 0.68).",
  },
  "alpha-echo": {
    kind: "multicast",
    group: "multicast",
    title: "Alpha Echo",
    mana: 35,
    mode: "alpha",
    count: 2,
    decay: 0.85,
    doc: "Greek Alpha: echoes the first spell in the wand via high-retention split_echo(2, 0.85).",
  },
  "gamma-repeat": {
    kind: "multicast",
    group: "multicast",
    title: "Gamma Repeat",
    mana: 40,
    mode: "gamma",
    count: 3,
    interval: 0.22,
    doc: "Greek Gamma: repeats the last spell in the wand via pulse_repeat(3).",
  },
  "tau-twin": {
    kind: "multicast",
    group: "multicast",
    title: "Tau Twin",
    mana: 55,
    mode: "tau",
    count: 2,
    interval: 0.14,
    doc: "Greek Tau: casts copies of the next 2 spells in parallel.",
  },
  "omega-burst": {
    kind: "multicast",
    group: "multicast",
    title: "Omega Burst",
    mana: 90,
    mode: "omega",
    count: 4,
    interval: 0.16,
    spreadAngle: 0.68,
    doc: "Greek Omega: fires a timed 4-wave scatter salvo via pulse_repeat + scatter.",
  },

  // =========================================================================
  // Group 2: Projectiles, Beams & Triggers (33)
  // =========================================================================
  "spark-bolt": {
    kind: "projectile",
    group: "projectile",
    title: "Spark Bolt",
    mana: 5,
    carrier: "projectile",
    flowKind: "pulse",
    lifThreshold: 110,
    carrierParams: { speed: 42, gravity: 0.2, bounce: 0, pierce: 0, homing: 0, radius: 0.08 },
    impact: [leaf("damage", 0.65), leaf("kinetic", 0.35)],
    doc: "Fast pulsed arcane bolt delivering focused kinetic and damage impact.",
  },
  "spark-bolt-trigger": {
    kind: "projectile",
    group: "projectile",
    title: "Spark Bolt With Trigger",
    mana: 10,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 40, gravity: 0.2, bounce: 0, pierce: 0, homing: 0, radius: 0.09 },
    impact: [leaf("kinetic", 0.55), leaf("damage", 0.45)],
    trigger: "match",
    payloadDraws: 1,
    doc: "Fast bolt releasing the next spell directly from its MATCH impact exit.",
  },
  "spark-bolt-timer": {
    kind: "projectile",
    group: "projectile",
    title: "Spark Bolt With Timer",
    mana: 10,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 38, gravity: 0.25, bounce: 0, pierce: 0, homing: 0, radius: 0.09 },
    impact: [leaf("kinetic", 0.55), leaf("damage", 0.45)],
    trigger: "rest",
    payloadDraws: 1,
    doc: "Fast bolt driving a timed hold(0.35s) impact fuse and REST expiry trigger for the next spell.",
  },
  "spark-double-trigger": {
    kind: "projectile",
    group: "projectile",
    title: "Spark Bolt Double Trigger",
    mana: 16,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 38, gravity: 0.2, bounce: 0, pierce: 0, homing: 0, radius: 0.1 },
    impact: [leaf("kinetic", 1)],
    trigger: "match",
    payloadDraws: 2,
    doc: "Bolt releasing two payload spells simultaneously on MATCH impact.",
  },
  "magic-arrow": {
    kind: "projectile",
    group: "projectile",
    title: "Magic Arrow",
    mana: 12,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 48, gravity: 1.8, bounce: 0, pierce: 0, homing: 0, radius: 0.07 },
    impact: [leaf("kinetic", 0.6), leaf("damage", 0.4)],
    doc: "High-velocity ballistic arrow with arcing gravity drop.",
  },
  "magic-bolt": {
    kind: "projectile",
    group: "projectile",
    title: "Magic Bolt",
    mana: 18,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 30, gravity: 0.8, bounce: 0, pierce: 0, homing: 0, radius: 0.14 },
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 1.5 }, [
        leafEff("damage", 0.6),
        leafEff("kinetic", 0.4),
      ]),
    ],
    doc: "Heavy arcane bolt bursting into a localized impact disk.",
  },
  "bouncing-burst": {
    kind: "projectile",
    group: "projectile",
    title: "Bouncing Burst",
    mana: 8,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 26, gravity: 1.5, bounce: 6, pierce: 0, homing: 0, radius: 0.1 },
    impact: [leaf("kinetic", 0.65), leaf("damage", 0.35)],
    doc: "High-ricochet projectile bouncing up to 6 times off surfaces.",
  },
  "energy-sphere": {
    kind: "projectile",
    group: "projectile",
    title: "Energy Sphere",
    mana: 22,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 18, gravity: 0.5, bounce: 3, pierce: 0, homing: 0, radius: 0.22 },
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 1.8 }, [
        leafEff("electric", 0.5),
        leafEff("radiance", 0.5),
      ]),
    ],
    doc: "Bouncing luminous plasma orb discharging electric and radiant energy.",
  },
  firebolt: {
    kind: "projectile",
    group: "projectile",
    title: "Firebolt",
    mana: 28,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 26, gravity: 1.2, bounce: 2, pierce: 0, homing: 0, radius: 0.14 },
    trail: [leaf("heat", 0.2)],
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 2.2 }, [
        leafEff("heat", 0.6),
        leafEff("damage", 0.4),
      ]),
    ],
    doc: "Incendiary bolt shedding a continuous FLOW heat trail before bursting.",
  },
  fireball: {
    kind: "projectile",
    group: "projectile",
    title: "Fireball",
    mana: 42,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 20, gravity: 1.4, bounce: 0, pierce: 0, homing: 0, radius: 0.22 },
    trail: [leaf("heat", 0.2)],
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 3.2 }, [
        leafEff("heat", 0.55),
        leafEff("kinetic", 0.25),
        leafEff("damage", 0.2),
      ]),
    ],
    doc: "Volatile thermal sphere detonating in a wide heat and kinetic blast.",
  },
  "ice-shard": {
    kind: "projectile",
    group: "projectile",
    title: "Ice Shard",
    mana: 16,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 34, gravity: 0.4, bounce: 0, pierce: 1, homing: 0, radius: 0.1 },
    impact: [
      leaf("frost", 0.55),
      leaf("ice", 0.2),
      leaf("damage", 0.25),
    ],
    doc: "Piercing crystalline shard chilling targets and depositing ice.",
  },
  "lightning-bolt": {
    kind: "projectile",
    group: "projectile",
    title: "Lightning Bolt",
    mana: 55,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 78, gravity: 0, bounce: 0, pierce: 2, homing: 0, radius: 0.12 },
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 2.6 }, [
        leafEff("electric", 0.65),
        leafEff("kinetic", 0.35),
      ]),
    ],
    doc: "Blistering high-voltage discharge tearing through targets and wet terrain.",
  },
  "chain-bolt": {
    kind: "projectile",
    group: "projectile",
    title: "Chain Bolt",
    mana: 45,
    carrier: "chain",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { maxHops: 5, jumpRange: 6.5 },
    impact: [leaf("electric", 0.65), leaf("damage", 0.35)],
    doc: "Arcing electric chain leaping across up to 5 distinct nearby targets.",
  },
  "acid-ball": {
    kind: "projectile",
    group: "projectile",
    title: "Acid Ball",
    mana: 32,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 18, gravity: 2.2, bounce: 0, pierce: 0, homing: 0, radius: 0.18 },
    trail: [leaf("acid", 0.2)],
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 2.3 }, [
        leafEff("acid", 0.65),
        leafEff("acid", 0.35, "excavate", { hardness: 3.5 }),
      ]),
    ],
    doc: "Corrosive globule dripping acid and dissolving stone on impact.",
  },
  "slime-ball": {
    kind: "projectile",
    group: "projectile",
    title: "Slime Ball",
    mana: 18,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 16, gravity: 2.4, bounce: 2, pierce: 0, homing: 0, radius: 0.2 },
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 2.2 }, [
        leafEff("slime", 0.5, "imbue", { duration: 6 }),
        leafEff("slime", 0.5, "damp", { factor: 0.35, upkeep: 8 }),
      ]),
    ],
    doc: "Sticky gelatinous ball coating targets in slime and imposing viscous drag.",
  },
  "spitter-bolt": {
    kind: "projectile",
    group: "projectile",
    title: "Spitter Bolt",
    mana: 6,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 36, gravity: 0.6, bounce: 0, pierce: 0, homing: 0, radius: 0.08, lifetime: 0.38 },
    impact: [leaf("damage", 0.55), leaf("kinetic", 0.45)],
    doc: "Low-cost short-range rapid bolt (lifetime=0.38s) tuned for high-tempo multicast bursts.",
  },
  "luminous-drill": {
    kind: "projectile",
    group: "projectile",
    title: "Luminous Drill",
    mana: 14,
    carrier: "raycast",
    flowKind: "continuous",
    carrierParams: { maxRange: 6.2 },
    impact: [
      leaf("radiance", 0.55, "excavate", { hardness: 12 }),
      leaf("radiance", 0.25),
      leaf("damage", 0.2),
    ],
    doc: "Short-range continuous coherent cutting laser (6.2m) carving dense rock without LIF gating.",
  },
  "plasma-beam": {
    kind: "projectile",
    group: "projectile",
    title: "Plasma Beam",
    mana: 28,
    carrier: "raycast",
    flowKind: "continuous",
    carrierParams: { maxRange: 9.0 },
    trail: [leaf("heat", 0.2)],
    impact: [leaf("heat", 0.55), leaf("radiance", 0.45)],
    doc: "Continuous thermal-radiant plasma cutting beam (9m) slicing across the line of fire.",
  },
  "plasma-cutter": {
    kind: "projectile",
    group: "projectile",
    title: "Plasma Cutter",
    mana: 36,
    carrier: "raycast",
    flowKind: "continuous",
    carrierParams: { maxRange: 6.2 },
    impact: [
      leaf("heat", 0.55, "excavate", { hardness: 14 }),
      leaf("heat", 0.3),
      leaf("damage", 0.15),
    ],
    doc: "Short-range continuous industrial excavation torch (6.2m) shearing steel and bedrock.",
  },
  chainsaw: {
    kind: "projectile",
    group: "projectile",
    title: "Chainsaw",
    mana: 4,
    carrier: "area_cone",
    flowKind: "continuous",
    carrierParams: { angle: 0.75, range: 2.6 },
    impact: [
      leaf("damage", 0.65),
      leaf("kinetic", 0.35, "excavate", { hardness: 4 }),
    ],
    doc: "Continuous close-quarters cutting cone shredding nearby targets and timber.",
  },
  "digging-bolt": {
    kind: "projectile",
    group: "projectile",
    title: "Digging Bolt",
    mana: 8,
    carrier: "raycast",
    flowKind: "continuous",
    carrierParams: { maxRange: 5.0 },
    impact: [
      leaf("kinetic", 0.75, "excavate", { hardness: 6.5 }),
      leaf("kinetic", 0.25),
    ],
    doc: "Short-range continuous kinetic auger (5m) boring tunnels through soil and stone.",
  },
  "black-hole": {
    kind: "projectile",
    group: "projectile",
    title: "Black Hole",
    mana: 140,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 5.5, gravity: 0, bounce: 0, pierce: 12, homing: 0, radius: 0.55 },
    trail: [
      areaEff(
        "area_polygon",
        { sides: 0, radius: 2.8 },
        [
          leafEff("mana", 0.5, "attract", { strength: 48, upkeep: 12 }),
          leafEff("mana", 0.5, "excavate", { hardness: 16 }),
        ],
        0.25,
      ),
    ],
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 2.8 }, [
        leafEff("mana", 0.55, "excavate", { hardness: 18 }),
        leafEff("mana", 0.25, "attract", { strength: 52, upkeep: 12 }),
        leafEff("damage", 0.2),
      ]),
    ],
    onExpire: [
      areaEff("area_polygon", { sides: 0, radius: 2.8 }, [
        leafEff("mana", 0.5, "excavate", { hardness: 18 }),
        leafEff("damage", 0.5),
      ]),
    ],
    doc: "Slow single-shot gravity singularity pulling bodies and carving a 2.8m bore on FLOW, MATCH, and REST.",
  },
  "teleport-bolt": {
    kind: "projectile",
    group: "projectile",
    title: "Teleport Bolt",
    mana: 26,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 42, gravity: 0, bounce: 0, pierce: 0, homing: 0, radius: 0.1, lifetime: 0.38 },
    impact: [
      {
        kind: "leaf",
        concept: "teleport",
        measure: "mana",
        params: { maxRange: 36 },
        weight: 1,
        onMatch: [
          areaEff(
            "area_polygon",
            { sides: 0, radius: 2.8 },
            [
              leafEff("mana", 0.55, "barrier", { strength: 65, upkeep: 12 }),
              leafEff("kinetic", 0.45, "repel", { strength: 32, upkeep: 10 }),
            ],
            1,
          ),
        ],
      },
    ],
    onExpire: [
      {
        kind: "leaf",
        concept: "teleport",
        measure: "mana",
        params: { maxRange: 36 },
        weight: 1,
        onMatch: [
          areaEff(
            "area_polygon",
            { sides: 0, radius: 2.8 },
            [
              leafEff("mana", 0.55, "barrier", { strength: 65, upkeep: 12 }),
              leafEff("kinetic", 0.45, "repel", { strength: 32, upkeep: 10 }),
            ],
            1,
          ),
        ],
      },
    ],
    doc: "Single-shot translocation bolt warping the caster to impact or expiry with a protective arrival ward.",
  },
  "swapper-bolt": {
    kind: "projectile",
    group: "projectile",
    title: "Swapper Bolt",
    mana: 30,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 40, gravity: 0, bounce: 0, pierce: 0, homing: 0, radius: 0.12 },
    impact: [
      {
        kind: "leaf",
        concept: "swap",
        measure: "mana",
        params: { maxRange: 24 },
        weight: 1,
        onMatch: [
          leaf("damage", 0.55),
          {
            kind: "leaf",
            concept: "bind_caster",
            measure: "mana",
            weight: 0.45,
            onFlow: [
              areaEff(
                "area_polygon",
                { sides: 0, radius: 3.6 },
                [
                  leafEff("kinetic", 0.55, "repel", { strength: 36, upkeep: 10 }),
                  leafEff("mana", 0.45, "barrier", { strength: 65, upkeep: 10 }),
                ],
                1,
              ),
            ],
          },
        ],
      },
    ],
    onExpire: [leaf("radiance", 1)],
    doc: "Single-shot swap bolt exchanging caster and target positions, striking the displaced foe and shielding caster.",
  },
  "boomerang-disc": {
    kind: "projectile",
    group: "projectile",
    title: "Boomerang Disc",
    mana: 22,
    carrier: "boomerang",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 22, returnDist: 10.5, radius: 0.32 },
    impact: [leaf("damage", 0.7), leaf("kinetic", 0.3)],
    onExpire: [
      areaEff("area_polygon", { sides: 0, radius: 3.2 }, [
        leafEff("radiance", 0.65),
        leafEff("kinetic", 0.35, "repel", { strength: 28, upkeep: 8 }),
      ]),
    ],
    doc: "Returning curved sawblade slicing targets on MATCH and discharging a radiant kinetic catch burst on REST.",
  },
  "shockwave-nova": {
    kind: "projectile",
    group: "projectile",
    title: "Shockwave Nova",
    mana: 38,
    carrier: "wave",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { expandSpeed: 14, maxRadius: 8.5 },
    impact: [
      leaf("kinetic", 0.5, "launch", { impulseScale: 10 }),
      leaf("damage", 0.5),
    ],
    doc: "Expanding circular shockfront hurling entities outward along its wavefront.",
  },
  "healing-bolt": {
    kind: "projectile",
    group: "projectile",
    title: "Healing Bolt",
    mana: 20,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 24, gravity: 0.3, bounce: 2, pierce: 0, homing: 0, radius: 0.16 },
    impact: [leaf("cohesion", 1)],
    makeCustomSubgraph: () => {
      const [wAlly, wSelf] = dyadicBudgetPair(0.55, 1);
      return makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("ally_zone", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
          makeConceptNode("find_ally", "sense_ally", { minCount: 1, timeout: 0 }, "mana"),
          makeConceptNode("hp_zone", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
          makeConceptNode("wounded", "sense_vitality", { hpRatio: 0.98, timeout: 0 }, "mana"),
          makeConceptNode("ally_heal", "manifest", { rate: 0 }, "cohesion"),
          makeConceptNode("self_fb_a", "bind_caster", undefined, "mana"),
          makeConceptNode("self_fb_a_zone", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
          makeConceptNode("self_fb_a_heal", "manifest", { rate: 0 }, "cohesion"),
          makeConceptNode("self_fb_b", "bind_caster", undefined, "mana"),
          makeConceptNode("self_fb_b_zone", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
          makeConceptNode("self_fb_b_heal", "manifest", { rate: 0 }, "cohesion"),
          makeConceptNode("self_direct", "bind_caster", undefined, "mana"),
          makeConceptNode("self_direct_zone", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
          makeConceptNode("self_direct_heal", "manifest", { rate: 0 }, "cohesion"),
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "ally_zone", { exit: "rest", weight: wAlly }),
          makeChannel("ally_zone", "find_ally", { exit: "flow", weight: 1 }),
          makeChannel("find_ally", "hp_zone", { exit: "match", weight: 1 }),
          makeChannel("hp_zone", "wounded", { exit: "flow", weight: 1 }),
          makeChannel("wounded", "ally_heal", { exit: "match", weight: 1 }),
          makeChannel("wounded", "self_fb_a", { exit: "rest", weight: 1 }),
          makeChannel("self_fb_a", "self_fb_a_zone", { exit: "flow", weight: 1 }),
          makeChannel("self_fb_a_zone", "self_fb_a_heal", { exit: "flow", weight: 1 }),
          makeChannel("find_ally", "self_fb_b", { exit: "rest", weight: 1 }),
          makeChannel("self_fb_b", "self_fb_b_zone", { exit: "flow", weight: 1 }),
          makeChannel("self_fb_b_zone", "self_fb_b_heal", { exit: "flow", weight: 1 }),
          makeChannel("gate", "self_direct", { exit: "rest", weight: wSelf }),
          makeChannel("self_direct", "self_direct_zone", { exit: "flow", weight: 1 }),
          makeChannel("self_direct_zone", "self_direct_heal", { exit: "flow", weight: 1 }),
        ],
      );
    },
    doc: "Ally-and-caster targeting restorative pulse mending wounded allies and caster cohesion without healing enemies.",
  },
  "oil-glob": {
    kind: "projectile",
    group: "projectile",
    title: "Oil Glob",
    mana: 16,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 17, gravity: 3.0, bounce: 0, pierce: 0, homing: 0, radius: 0.22 },
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 2.5 }, [
        leafEff("oil", 0.6),
        leafEff("oil", 0.4, "imbue", { duration: 8 }),
      ]),
    ],
    doc: "Heavy hydrocarbon globule slicking surfaces and priming targets for ignition.",
  },
  "lava-orb": {
    kind: "projectile",
    group: "projectile",
    title: "Lava Orb",
    mana: 38,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 14, gravity: 3.4, bounce: 0, pierce: 0, homing: 0, radius: 0.24 },
    trail: [leaf("heat", 0.2)],
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 2.6 }, [
        leafEff("lava", 0.65),
        leafEff("heat", 0.35),
      ]),
    ],
    doc: "Lobbed sphere of molten silicate pouring lava across the impact zone.",
  },
  "gunpowder-shell": {
    kind: "projectile",
    group: "projectile",
    title: "Gunpowder Shell",
    mana: 34,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 16, gravity: 3.8, bounce: 0, pierce: 0, homing: 0, radius: 0.24 },
    impact: [
      areaEff("area_polygon", { sides: 0, radius: 3.4 }, [
        leafEff("gunpowder", 0.5),
        leafEff("heat", 0.5, "catalyze", { boost: 3.2 }),
      ]),
    ],
    doc: "Mortar canister scattering volatile gunpowder and catalyzing immediate detonation.",
  },
  "frost-nova-wave": {
    kind: "projectile",
    group: "projectile",
    title: "Frost Nova Wave",
    mana: 32,
    carrier: "wave",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { expandSpeed: 11, maxRadius: 7.5 },
    impact: [leaf("frost", 0.65), leaf("ice", 0.35)],
    doc: "Expanding cryogenic wavefront freezing liquids and chilling targets in range.",
  },
  "holy-lance": {
    kind: "projectile",
    group: "projectile",
    title: "Holy Lance",
    mana: 34,
    carrier: "projectile",
    flowKind: "pulse",
    singleShot: true,
    carrierParams: { speed: 58, gravity: 0, bounce: 0, pierce: 4, homing: 0, radius: 0.1 },
    impact: [leaf("radiance", 0.5), leaf("damage", 0.5)],
    doc: "High-speed penetrating radiant spear piercing up to 4 targets.",
  },
  "flamethrower-stream": {
    kind: "projectile",
    group: "projectile",
    title: "Flamethrower Stream",
    mana: 24,
    carrier: "area_cone",
    flowKind: "continuous",
    carrierParams: { angle: 0.72, range: 7.5 },
    impact: [
      leaf("heat", 0.6, "manifest", { rate: 60 }),
      leaf("oil", 0.15, "imbue", { duration: 4 }),
      leaf("heat", 0.25, "catalyze", { boost: 2.2 }),
    ],
    doc: "Short-range continuous forward thermal cone (7.5m) streaming heat, oil mist, and catalyzed ignition.",
  },

  // =========================================================================
  // Group 3: Modifiers, Arcs & Trails (26)
  // =========================================================================
  "damage-plus": {
    kind: "modifier",
    group: "modifier",
    title: "Damage Plus",
    mana: 8,
    doc: "Adds focused structural damage to the next spell's impact.",
    apply: (s) => {
      s.damageScale *= 1.35;
      s.extraMatch.push(leaf("damage", 0.45));
    },
  },
  "heavy-shot": {
    kind: "modifier",
    group: "modifier",
    title: "Heavy Shot",
    mana: 10,
    doc: "Trades speed for larger caliber, kinetic knockback, and heavy trauma.",
    apply: (s) => {
      s.speedScale *= 0.6;
      s.radiusScale *= 1.4;
      s.damageScale *= 1.5;
      s.extraMatch.push(
        leaf("kinetic", 0.25, "launch", { impulseScale: 11 }),
        leaf("damage", 0.55),
      );
    },
  },
  "speed-up": {
    kind: "modifier",
    group: "modifier",
    title: "Speed Up",
    mana: 4,
    doc: "Accelerates carrier launch speed by 1.65x.",
    apply: (s) => {
      s.speedScale *= 1.65;
    },
  },
  homing: {
    kind: "modifier",
    group: "modifier",
    title: "Homing",
    mana: 40,
    doc: "Applies angular steering toward the nearest target in flight.",
    apply: (s) => {
      s.homingAdd += 6.5;
    },
  },
  piercing: {
    kind: "modifier",
    group: "modifier",
    title: "Piercing Shot",
    mana: 55,
    doc: "Grants +4 entity penetrations to the following projectile.",
    apply: (s) => {
      s.pierceAdd += 4;
    },
  },
  bouncing: {
    kind: "modifier",
    group: "modifier",
    title: "Bouncing Shot",
    mana: 8,
    doc: "Grants +5 surface reflections to the following projectile.",
    apply: (s) => {
      s.bounceAdd += 5;
    },
  },
  "gravity-arc": {
    kind: "modifier",
    group: "modifier",
    title: "Gravity Arc",
    mana: 6,
    doc: "Pulls projectile trajectory sharply downward for mortar arcs.",
    apply: (s) => {
      s.gravityDelta += 5.5;
    },
  },
  "anti-gravity-arc": {
    kind: "modifier",
    group: "modifier",
    title: "Anti-Gravity Arc",
    mana: 8,
    doc: "Applies negative gravity so projectiles climb upward along their path.",
    apply: (s) => {
      s.gravityDelta -= 4.5;
    },
  },
  "orbit-arc": {
    kind: "modifier",
    group: "modifier",
    title: "Orbit Arc",
    mana: 22,
    doc: "Attaches a revolving satellite orbit along the carrier's FLOW frame.",
    apply: (s) => {
      s.extraFlow.push({
        kind: "orbit",
        orbitParams: { radius: 2.0, angularSpeed: 5.5, phaseOffset: 0, duration: 4.0 },
        effects: [leafEff("radiance", 0.5), leafEff("damage", 0.5)],
        weight: 0.2,
      });
    },
  },
  "fire-trail": {
    kind: "modifier",
    group: "modifier",
    title: "Fire Trail",
    mana: 10,
    doc: "Emits a continuous FLOW trail of heat along flight.",
    apply: (s) => {
      s.extraFlow.push(leaf("heat", 0.2));
    },
  },
  "oil-trail": {
    kind: "modifier",
    group: "modifier",
    title: "Oil Trail",
    mana: 10,
    doc: "Emits a continuous FLOW trail of flammable oil along flight.",
    apply: (s) => {
      s.extraFlow.push(leaf("oil", 0.2));
    },
  },
  "acid-trail": {
    kind: "modifier",
    group: "modifier",
    title: "Acid Trail",
    mana: 16,
    doc: "Emits a continuous FLOW trail of corrosive acid along flight.",
    apply: (s) => {
      s.extraFlow.push(leaf("acid", 0.2));
    },
  },
  "water-trail": {
    kind: "modifier",
    group: "modifier",
    title: "Water Trail",
    mana: 8,
    doc: "Emits a continuous FLOW trail of conductive water along flight.",
    apply: (s) => {
      s.extraFlow.push(leaf("water", 0.2));
    },
  },
  "gunpowder-trail": {
    kind: "modifier",
    group: "modifier",
    title: "Gunpowder Trail",
    mana: 14,
    doc: "Emits a continuous FLOW fuse line of granular gunpowder along flight.",
    apply: (s) => {
      s.extraFlow.push(leaf("gunpowder", 0.2));
    },
  },
  "electric-arc": {
    kind: "modifier",
    group: "modifier",
    title: "Electric Arc",
    mana: 24,
    doc: "Forks a 3-hop electric chain out of every impact.",
    apply: (s) => {
      s.extraMatch.push({
        kind: "chain",
        chainParams: { maxHops: 3, jumpRange: 5.0 },
        effects: [leafEff("electric", 0.7), leafEff("damage", 0.3)],
        weight: 0.45,
      });
    },
  },
  "freeze-charge": {
    kind: "modifier",
    group: "modifier",
    title: "Freeze Charge",
    mana: 16,
    doc: "Infuses impact with cryogenic frost and an icy coating.",
    apply: (s) => {
      s.extraMatch.push(
        leaf("frost", 0.35),
        leaf("ice", 0.25, "imbue", { duration: 4.5 }),
      );
    },
  },
  "weakening-curse": {
    kind: "modifier",
    group: "modifier",
    title: "Weakening Curse",
    mana: 22,
    doc: "Projects a vulnerability field at impact amplifying incoming damage.",
    apply: (s) => {
      s.extraMatch.push(
        areaEff(
          "area_polygon",
          { sides: 0, radius: 2.4 },
          [leafEff("mana", 1, "weaken", { factor: 1.85, upkeep: 8 })],
          0.4,
        ),
      );
    },
  },
  "accelerate-boost": {
    kind: "modifier",
    group: "modifier",
    title: "Accelerate Boost",
    mana: 16,
    doc: "Boosts projectile speed and leaves a kinetic haste slipstream on FLOW.",
    apply: (s) => {
      s.speedScale *= 1.35;
      s.extraFlow.push(
        areaEff(
          "area_polygon",
          { sides: 0, radius: 1.9 },
          [leafEff("kinetic", 1, "accelerate", { factor: 1.8, upkeep: 8 })],
          0.2,
        ),
      );
    },
  },
  "damp-field": {
    kind: "modifier",
    group: "modifier",
    title: "Damp Field",
    mana: 16,
    doc: "Deploys a viscous drag field at impact slowing trapped bodies.",
    apply: (s) => {
      s.extraMatch.push(
        areaEff(
          "area_polygon",
          { sides: 0, radius: 2.6 },
          [leafEff("water", 1, "damp", { factor: 0.3, upkeep: 8 })],
          0.4,
        ),
      );
    },
  },
  "tether-hook": {
    kind: "modifier",
    group: "modifier",
    title: "Tether Hook",
    mana: 20,
    doc: "Binds struck targets with an elastic spring tether on impact.",
    apply: (s) => {
      s.extraMatch.push(
        leaf("kinetic", 0.4, "tether", { stiffness: 24, maxLength: 9, upkeep: 8 }),
      );
    },
  },
  "catalyze-spark": {
    kind: "modifier",
    group: "modifier",
    title: "Catalyze Spark",
    mana: 18,
    doc: "Accelerates thermal and explosive reagent reactions across the impact zone.",
    apply: (s) => {
      s.extraMatch.push(
        areaEff(
          "area_polygon",
          { sides: 0, radius: 2.8 },
          [leafEff("heat", 1, "catalyze", { boost: 3.2 })],
          0.45,
        ),
      );
    },
  },
  "imbue-oil": {
    kind: "modifier",
    group: "modifier",
    title: "Imbue Oil",
    mana: 12,
    doc: "Coats impacted entities and surfaces in flammable oil.",
    apply: (s) => {
      s.extraMatch.push(
        areaEff(
          "area_polygon",
          { sides: 0, radius: 2.2 },
          [leafEff("oil", 1, "imbue", { duration: 8 })],
          0.35,
        ),
      );
    },
  },
  "imbue-poison": {
    kind: "modifier",
    group: "modifier",
    title: "Imbue Poison",
    mana: 14,
    doc: "Coats impacted entities in persistent bio-active poison.",
    apply: (s) => {
      s.extraMatch.push(
        areaEff(
          "area_polygon",
          { sides: 0, radius: 2.2 },
          [leafEff("poison", 1, "imbue", { duration: 8 })],
          0.35,
        ),
      );
    },
  },
  "imbue-acid": {
    kind: "modifier",
    group: "modifier",
    title: "Imbue Acid",
    mana: 18,
    doc: "Coats impacted entities and armor in corrosive acid.",
    apply: (s) => {
      s.extraMatch.push(
        areaEff(
          "area_polygon",
          { sides: 0, radius: 2.2 },
          [leafEff("acid", 1, "imbue", { duration: 6 })],
          0.35,
        ),
      );
    },
  },
  "add-trigger": {
    kind: "modifier",
    group: "modifier",
    title: "Add Trigger",
    mana: 12,
    doc: "Attaches a MATCH impact trigger payload to the following projectile.",
    apply: (s) => {
      s.addTrigger = "match";
    },
  },
  "add-timer": {
    kind: "modifier",
    group: "modifier",
    title: "Add Timer",
    mana: 12,
    doc: "Attaches a REST timer expiry payload to the following projectile.",
    apply: (s) => {
      s.addTrigger = "rest";
    },
  },

  // =========================================================================
  // Group 4: Static Areas, Shields & Materials (22)
  // =========================================================================
  "circle-of-shielding": {
    kind: "static",
    group: "static",
    title: "Circle of Shielding",
    mana: 36,
    doc: "Caster-bound circular protective barrier absorbing incoming hazards.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph(
        "area_polygon",
        { sides: 0, radius: 3.2 },
        [leafEff("mana", 1, "barrier", { strength: 65, upkeep: 10 })],
        true,
      ),
  },
  "energy-shield": {
    kind: "static",
    group: "static",
    title: "Energy Shield",
    mana: 40,
    doc: "Caster-bound directional sector shield deflecting frontal assaults.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph(
        "area_cone",
        { angle: 1.4, range: 2.8 },
        [leafEff("mana", 1, "barrier", { strength: 80, upkeep: 12 })],
        true,
      ),
  },
  "square-barrier": {
    kind: "static",
    group: "static",
    title: "Square Barrier",
    mana: 34,
    doc: "Hardened 4-sided stone barrier perimeter.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph("area_polygon", { sides: 4, radius: 3.0 }, [
        leafEff("stone", 1, "barrier", { strength: 75, upkeep: 10 }),
      ]),
  },
  "wall-of-fire": {
    kind: "static",
    group: "static",
    title: "Wall of Fire",
    mana: 32,
    doc: "Raises a forward transverse blazing barrier via scatter(1, 0, 3.0) radiating heat and catalyzing nearby fuel.",
    makeSubgraph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode(
          "step",
          "scatter",
          { count: 1, spreadAngle: 0, forwardDist: 3.0 },
          "mana",
        ),
        makeConceptNode("area", "area_wall", { width: 6.0, thickness: 1.2 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "step", { weight: 1 }),
        makeChannel("step", "area", { exit: "match", weight: 1 }),
      ];
      appendLeafEffects(
        nodes,
        channels,
        "area",
        "flow",
        [
          leafEff("heat", 0.7, "manifest"),
          leafEff("heat", 0.3, "catalyze", { boost: 2.2 }),
        ],
        1,
        "eff",
      );
      return makeSubgraph(nodes, channels);
    },
  },
  "wall-of-stone": {
    kind: "static",
    group: "static",
    title: "Wall of Stone",
    mana: 30,
    doc: "Raises a forward transverse stone rampart via scatter(1, 0, 3.0) and tempers it via hold(0.08s) -> alloy.",
    makeSubgraph: () => {
      const [wBuild, wAlloy] = dyadicBudgetPair(0.78, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode(
          "step",
          "scatter",
          { count: 1, spreadAngle: 0, forwardDist: 3.0 },
          "mana",
        ),
        makeConceptNode("wall_zone", "area_wall", { width: 5.5, thickness: 1.4 }, "mana"),
        makeConceptNode("build_stone", "manifest", undefined, "stone"),
        makeConceptNode("temper_hold", "hold", { duration: 0.08 }, "mana"),
        makeConceptNode("alloy_zone", "area_wall", { width: 5.5, thickness: 1.4 }, "mana"),
        makeConceptNode("temper_alloy", "alloy", { temper: 2.5 }, "stone"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "step", { weight: 1 }),
        makeChannel("step", "wall_zone", { exit: "match", weight: wBuild }),
        makeChannel("wall_zone", "build_stone", { exit: "flow", weight: 1 }),
        makeChannel("step", "temper_hold", { exit: "match", weight: wAlloy }),
        makeChannel("temper_hold", "alloy_zone", { exit: "rest", weight: 1 }),
        makeChannel("alloy_zone", "temper_alloy", { exit: "flow", weight: 1 }),
      ];
      return makeSubgraph(nodes, channels);
    },
  },
  "circle-of-vigour": {
    kind: "static",
    group: "static",
    title: "Circle of Vigour",
    mana: 45,
    doc: "Restorative circular aura mending cohesion and radiant vitality.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph("area_polygon", { sides: 0, radius: 3.5 }, [
        leafEff("cohesion", 0.7, "manifest"),
        leafEff("radiance", 0.3, "manifest"),
      ]),
  },
  "circle-of-acid": {
    kind: "static",
    group: "static",
    title: "Circle of Acid",
    mana: 42,
    doc: "Traces raycast(9) downrange and floods the target zone with corrosive acid and acid coatings.",
    makeSubgraph: (aimed) =>
      aimed
        ? makeStaticAreaSubgraph("area_polygon", { sides: 0, radius: 3.4 }, [
            leafEff("acid", 0.7, "manifest"),
            leafEff("acid", 0.3, "imbue", { duration: 6 }),
          ])
        : makeStaticRaycastAreaSubgraph(9, "area_polygon", { sides: 0, radius: 3.4 }, [
            leafEff("acid", 0.7, "manifest"),
            leafEff("acid", 0.3, "imbue", { duration: 6 }),
          ]),
  },
  "circle-of-oil": {
    kind: "static",
    group: "static",
    title: "Circle of Oil",
    mana: 32,
    doc: "Drenches a circular zone in flammable oil ready for catalysis.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph("area_polygon", { sides: 0, radius: 3.6 }, [
        leafEff("oil", 0.65, "manifest"),
        leafEff("oil", 0.35, "imbue", { duration: 10 }),
      ]),
  },
  "sea-of-lava": {
    kind: "static",
    group: "static",
    title: "Sea of Lava",
    mana: 80,
    doc: "Traces raycast(10) downrange to unleash an expansive deluge of molten lava safely away from the caster.",
    makeSubgraph: (aimed) =>
      aimed
        ? makeStaticAreaSubgraph("area_polygon", { sides: 0, radius: 4.5 }, [
            leafEff("lava", 0.75, "manifest"),
            leafEff("heat", 0.25, "manifest"),
          ])
        : makeStaticRaycastAreaSubgraph(10, "area_polygon", { sides: 0, radius: 4.5 }, [
            leafEff("lava", 0.75, "manifest"),
            leafEff("heat", 0.25, "manifest"),
          ]),
  },
  "sea-of-water": {
    kind: "static",
    group: "static",
    title: "Sea of Water",
    mana: 48,
    doc: "Expansive aqueous flood soaking entities and priming electric arcs.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph("area_polygon", { sides: 0, radius: 5.5 }, [
        leafEff("water", 0.75, "manifest"),
        leafEff("water", 0.25, "imbue", { duration: 8 }),
      ]),
  },
  "transmute-oil": {
    kind: "static",
    group: "static",
    title: "Transmute Oil",
    mana: 38,
    doc: "Traces raycast(10) downrange and alchemically converts existing matter into oil.",
    makeSubgraph: () =>
      makeStaticRaycastAreaSubgraph(10, "area_polygon", { sides: 0, radius: 3.5 }, [
        leafEff("oil", 1, "transmute"),
      ]),
  },
  "transmute-ice": {
    kind: "static",
    group: "static",
    title: "Transmute Ice",
    mana: 38,
    doc: "Traces raycast(10) downrange and alchemically crystallizes existing matter into ice.",
    makeSubgraph: () =>
      makeStaticRaycastAreaSubgraph(10, "area_polygon", { sides: 0, radius: 3.5 }, [
        leafEff("ice", 1, "transmute"),
      ]),
  },
  "transmute-stone": {
    kind: "static",
    group: "static",
    title: "Transmute Stone",
    mana: 38,
    doc: "Traces raycast(10) downrange and alchemically petrifies existing matter into stone.",
    makeSubgraph: () =>
      makeStaticRaycastAreaSubgraph(10, "area_polygon", { sides: 0, radius: 3.5 }, [
        leafEff("stone", 1, "transmute"),
      ]),
  },
  "gravity-well": {
    kind: "static",
    group: "static",
    title: "Gravity Well",
    mana: 44,
    doc: "Reversible inward pull field collapsing bodies toward the center.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph("area_polygon", { sides: 0, radius: 4.5 }, [
        leafEff("mana", 1, "attract", { strength: 38, upkeep: 10 }),
      ]),
  },
  "repulsion-field": {
    kind: "static",
    group: "static",
    title: "Repulsion Field",
    mana: 40,
    doc: "Caster-bound reversible outward kinetic push field sweeping projectiles and foes back.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph(
        "area_polygon",
        { sides: 0, radius: 4.2 },
        [leafEff("kinetic", 1, "repel", { strength: 36, upkeep: 10 })],
        true,
      ),
  },
  "vortex-cyclone": {
    kind: "static",
    group: "static",
    title: "Vortex Cyclone",
    mana: 46,
    doc: "Annular tangential swirl field entraining bodies around a hollow eye.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph("area_ring", { innerRadius: 0.8, outerRadius: 4.8 }, [
        leafEff("kinetic", 1, "vortex", { strength: 42, upkeep: 10 }),
      ]),
  },
  "levitation-field": {
    kind: "static",
    group: "static",
    title: "Levitation Field",
    mana: 30,
    doc: "Reversible buoyant lift zone suspending bodies against gravity.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph("area_polygon", { sides: 0, radius: 4.0 }, [
        leafEff("mana", 1, "levitate", { lift: 22, upkeep: 8 }),
      ]),
  },
  "anchor-trap": {
    kind: "static",
    group: "static",
    title: "Anchor Trap",
    mana: 36,
    doc: "Hexagonal immobilization seal pinning entities in place.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph("area_polygon", { sides: 6, radius: 3.2 }, [
        leafEff("stone", 1, "anchor", { strength: 45, upkeep: 10 }),
      ]),
  },
  "cloak-field": {
    kind: "static",
    group: "static",
    title: "Cloak Field",
    mana: 32,
    doc: "Caster-bound concealment field masking presence from hostile sensors.",
    makeSubgraph: () =>
      makeStaticAreaSubgraph(
        "area_polygon",
        { sides: 0, radius: 2.8 },
        [leafEff("mana", 1, "cloak", { opacity: 0.2, upkeep: 8 })],
        true,
      ),
  },
  "dispel-pulse": {
    kind: "static",
    group: "static",
    title: "Dispel Pulse",
    mana: 34,
    doc: "Traces raycast(10) downrange to neutralize hostile barriers and sustained enchantments.",
    makeSubgraph: (aimed) =>
      aimed
        ? makeStaticAreaSubgraph("area_polygon", { sides: 0, radius: 4.5 }, [
            leafEff("mana", 1, "dispel", { strength: 35 }),
          ])
        : makeStaticRaycastAreaSubgraph(10, "area_polygon", { sides: 0, radius: 4.5 }, [
            leafEff("mana", 1, "dispel", { strength: 35 }),
          ]),
  },
  "distill-elixir": {
    kind: "static",
    group: "static",
    title: "Distill Elixir",
    mana: 28,
    doc: "Traces raycast(10) downrange to refine and concentrate aqueous reagents inside a circular alembic.",
    makeSubgraph: (aimed) =>
      aimed
        ? makeStaticAreaSubgraph("area_polygon", { sides: 0, radius: 3.6 }, [
            leafEff("water", 1, "distill", { purity: 2.5 }),
          ])
        : makeStaticRaycastAreaSubgraph(10, "area_polygon", { sides: 0, radius: 3.6 }, [
            leafEff("water", 1, "distill", { purity: 2.5 }),
          ]),
  },
  "forge-alloy": {
    kind: "static",
    group: "static",
    title: "Forge Alloy",
    mana: 36,
    doc: "Traces raycast(10) downrange to temper solid matter along a wall into hardened metallic alloy.",
    makeSubgraph: (aimed) =>
      aimed
        ? makeStaticAreaSubgraph("area_wall", { width: 4.2, thickness: 1.6 }, [
            leafEff("metal", 1, "alloy", { temper: 4.0 }),
          ])
        : makeStaticRaycastAreaSubgraph(10, "area_wall", { width: 4.2, thickness: 1.6 }, [
            leafEff("metal", 1, "alloy", { temper: 4.0 }),
          ]),
  },

  // =========================================================================
  // Group 5: Utilities & World Sensors (7)
  // =========================================================================
  "proximity-trigger": {
    kind: "utility",
    group: "utility",
    title: "Proximity Trigger",
    mana: 18,
    mode: "proximity",
    doc: "Seals via sense_hostile and unleashes the next spell when an enemy enters.",
  },
  "wet-trigger": {
    kind: "utility",
    group: "utility",
    title: "Wet Trigger",
    mana: 16,
    mode: "wet",
    doc: "Senses water via sense_substance to trigger wet shatter or prime lightning combos.",
  },
  "raycast-sight": {
    kind: "utility",
    group: "utility",
    title: "Raycast Sight",
    mana: 14,
    mode: "raycast",
    doc: "Traces an instant geometric raycast and casts the next spell at the hit point.",
  },
  "delay-fuse": {
    kind: "utility",
    group: "utility",
    title: "Delay Fuse",
    mana: 12,
    mode: "delay",
    doc: "Seals incoming energy inside a timed hold(1.2s) before unsealing to REST.",
  },
  "return-caster": {
    kind: "utility",
    group: "utility",
    title: "Return Caster",
    mana: 10,
    mode: "caster",
    doc: "Rebinds outLocus onto the caster via bind_caster before executing the next spell.",
  },
  "ground-anchor": {
    kind: "utility",
    group: "utility",
    title: "Ground Anchor",
    mana: 10,
    mode: "surface",
    doc: "Projects outLocus downward onto terrain via bind_surface before casting.",
  },
  "motion-tripwire": {
    kind: "utility",
    group: "utility",
    title: "Motion Tripwire",
    mana: 18,
    mode: "motion",
    doc: "Watches an annular ring via sense_motion and springs the next spell on fast movement.",
  },
};

const CARD_ALIASES: Record<string, string> = {
  spark: "spark-bolt",
  "spark-trigger": "spark-bolt-trigger",
  "spark-timer": "spark-bolt-timer",
  arrow: "magic-arrow",
  bolt: "magic-bolt",
  bubble: "bouncing-burst",
  orb: "energy-sphere",
  lightning: "lightning-bolt",
  slimeball: "slime-ball",
  spitter: "spitter-bolt",
  boomerang: "boomerang-disc",
  double: "double-spell",
  triple: "triple-spell",
  quadruple: "quadruple-spell",
  pentagon: "pentagon-formation",
  hexagon: "hexagon-formation",
  "divide-2": "divide-by-2",
  "divide-3": "divide-by-3",
  "divide-4": "divide-by-4",
  alpha: "alpha-echo",
  gamma: "gamma-repeat",
  tau: "tau-twin",
  omega: "omega-burst",
  bounce: "bouncing",
  pierce: "piercing",
  "healing-circle": "circle-of-vigour",
};

export const CARD_NAMES: readonly string[] = Object.keys(CARDS);

export const CARD_GROUPS: Record<CardGroup, string[]> = {
  multicast: Object.entries(CARDS)
    .filter(([, c]) => c.group === "multicast")
    .map(([k]) => k),
  projectile: Object.entries(CARDS)
    .filter(([, c]) => c.group === "projectile")
    .map(([k]) => k),
  modifier: Object.entries(CARDS)
    .filter(([, c]) => c.group === "modifier")
    .map(([k]) => k),
  static: Object.entries(CARDS)
    .filter(([, c]) => c.group === "static")
    .map(([k]) => k),
  utility: Object.entries(CARDS)
    .filter(([, c]) => c.group === "utility")
    .map(([k]) => k),
};

/* ========================================================================= */
/* 4. Compiled Unit Tree & Conversion Safety Helpers                         */
/* ========================================================================= */

interface CompiledLink {
  srcNode: string;
  exit: V1ExitKind;
  weight: number;
  target: CompiledUnit;
}

interface CompiledUnit {
  subgraph: V1SubgraphDoc;
  entryNode: string;
  mana: number;
  links: CompiledLink[];
  wantsPulse?: boolean;
  pulseThreshold?: number;
  singleShot?: boolean;
}

const WATER_REACHABLE_MEASURES: ReadonlySet<string> = new Set([
  "water",
  "ice",
  "frost",
  "slime",
  "damage",
]);

const WATER_NON_TERMINAL_MEASURES: ReadonlySet<string> = new Set([
  "water",
  "ice",
  "frost",
]);

const WATER_FALLBACK_ORDER: readonly AlchemyMeasureName[] = [
  "water",
  "ice",
  "frost",
  "slime",
  "damage",
];

const WATER_FIELD_CONCEPTS: ReadonlySet<string> = new Set([
  "attract",
  "repel",
  "levitate",
  "accelerate",
]);

const OFFENSIVE_ELEMENTAL_MEASURES: ReadonlySet<string> = new Set([
  "heat",
  "electric",
  "frost",
  "acid",
  "poison",
  "lava",
  "radiance",
]);

function applyDamageScaleToSpec(
  spec: SubEffectSpec,
  damageScale: number,
): { spec: SubEffectSpec; weight: number } {
  if (!(damageScale > 1.001)) {
    return { spec, weight: spec.weight };
  }
  switch (spec.kind) {
    case "leaf": {
      if (spec.measure === "damage" && spec.concept === "manifest") {
        return { spec, weight: spec.weight * damageScale };
      }
      if (spec.concept === "manifest" && OFFENSIVE_ELEMENTAL_MEASURES.has(spec.measure)) {
        return { spec, weight: spec.weight * Math.sqrt(damageScale) };
      }
      return { spec, weight: spec.weight / damageScale };
    }
    case "area": {
      let hasDamage = false;
      const scaledEffects: LeafEffectSpec[] = spec.effects.map((eff) => {
        if (eff.measure === "damage" && eff.concept === "manifest") {
          hasDamage = true;
          return { ...eff, weight: eff.weight * damageScale };
        }
        if (eff.concept === "manifest" && OFFENSIVE_ELEMENTAL_MEASURES.has(eff.measure)) {
          return { ...eff, weight: eff.weight * Math.sqrt(damageScale) };
        }
        return { ...eff, weight: eff.weight / damageScale };
      });
      return {
        spec: { ...spec, effects: scaledEffects },
        weight: hasDamage ? spec.weight * Math.sqrt(damageScale) : spec.weight,
      };
    }
    case "chain":
    case "orbit": {
      const scaledEffects: LeafEffectSpec[] = spec.effects.map((eff) =>
        eff.measure === "damage" && eff.concept === "manifest"
          ? { ...eff, weight: eff.weight * damageScale }
          : eff,
      );
      return {
        spec: { ...spec, effects: scaledEffects },
        weight: spec.weight,
      };
    }
  }
}

function freshShot(): ShotState {
  return {
    speedScale: 1,
    gravityDelta: 0,
    bounceAdd: 0,
    pierceAdd: 0,
    homingAdd: 0,
    radiusScale: 1,
    damageScale: 1,
    addTrigger: null,
    extraFlow: [],
    extraMatch: [],
    mana: 0,
  };
}

function cloneShot(s: ShotState): ShotState {
  return {
    speedScale: s.speedScale,
    gravityDelta: s.gravityDelta,
    bounceAdd: s.bounceAdd,
    pierceAdd: s.pierceAdd,
    homingAdd: s.homingAdd,
    radiusScale: s.radiusScale,
    damageScale: s.damageScale,
    addTrigger: s.addTrigger,
    extraFlow: [...s.extraFlow],
    extraMatch: [...s.extraMatch],
    mana: s.mana,
  };
}

function adaptUnitForWaterGate(unit: CompiledUnit): CompiledUnit {
  const adaptSub = (
    sub: V1SubgraphDoc,
    externalOutgoingSrcs: ReadonlySet<string>,
  ): { sub: V1SubgraphDoc; downgradedNodes: Set<string> } => {
    const rawChannels = sub.channels ?? [];
    const hasOutgoing = new Set<string>(externalOutgoingSrcs);
    for (const ch of rawChannels) {
      if (typeof ch.from === "string") hasOutgoing.add(ch.from);
    }

    const downgradedNodes = new Set<string>();
    const adaptedNodes: V1NodeDoc[] = (sub.nodes ?? []).map((n) => {
      const copy: V1NodeDoc = {
        ...n,
        ...(n.params && !Array.isArray(n.params) ? { params: { ...n.params } } : {}),
      };
      const name = typeof copy.name === "string" ? copy.name : "";
      const out = hasOutgoing.has(name);
      const m = typeof copy.measure === "string" ? copy.measure : "mana";
      const concept = typeof copy.concept === "string" ? copy.concept : null;

      if (!concept) {
        if (out) {
          copy.measure = WATER_NON_TERMINAL_MEASURES.has(m) ? m : "water";
        } else {
          copy.measure = WATER_REACHABLE_MEASURES.has(m) ? m : "water";
        }
        return copy;
      }

      const allowed = getConceptAllowedMeasures(concept);
      if (allowed.length === 0) {
        if (out) {
          copy.measure = WATER_NON_TERMINAL_MEASURES.has(m) ? m : "water";
        } else if (WATER_REACHABLE_MEASURES.has(m)) {
          copy.measure = m;
        } else if (concept === "manifest") {
          copy.measure = m === "radiance" ? "frost" : "damage";
        } else {
          copy.measure = "water";
        }
        return copy;
      }

      // Concept restricts allowedMeasures: pick a water-reachable allowed measure if one exists.
      const pool = out ? WATER_NON_TERMINAL_MEASURES : WATER_REACHABLE_MEASURES;
      if (pool.has(m) && allowed.includes(m)) {
        copy.measure = m;
        return copy;
      }
      const compatible = WATER_FALLBACK_ORDER.find(
        (cand) => pool.has(cand) && allowed.includes(cand),
      );
      if (compatible) {
        copy.measure = compatible;
        return copy;
      }

      // Concept cannot legally accept any water-reachable measure (e.g., teleport/swap/launch/attract/catalyze).
      downgradedNodes.add(name);
      if (WATER_FIELD_CONCEPTS.has(concept)) {
        copy.concept = "damp";
        copy.params = { factor: 0.3, upkeep: 8 };
        copy.measure = "water";
      } else {
        copy.concept = "manifest";
        copy.params = { rate: 0 };
        copy.measure = out ? "water" : "damage";
      }
      return copy;
    });

    // Drop any match/flow channels originating from downgraded leaf nodes and prune unreachable orphans.
    const filteredChannels: V1ChannelDoc[] = [];
    for (const ch of rawChannels) {
      if (typeof ch.from === "string" && downgradedNodes.has(ch.from)) {
        continue;
      }
      filteredChannels.push({ ...ch });
    }

    const reachable = new Set<string>();
    const entryNames = adaptedNodes.length > 0 && typeof adaptedNodes[0]!.name === "string"
      ? [adaptedNodes[0]!.name]
      : [];
    const queue = [...entryNames];
    for (const e of entryNames) reachable.add(e);
    while (queue.length > 0) {
      const cur = queue.shift()!;
      for (const ch of filteredChannels) {
        if (ch.from === cur && typeof ch.to === "string" && !reachable.has(ch.to)) {
          reachable.add(ch.to);
          queue.push(ch.to);
        }
      }
    }

    const keptNodes = adaptedNodes.filter(
      (n) => typeof n.name !== "string" || reachable.has(n.name),
    );
    const keptChannels = filteredChannels.filter(
      (ch) =>
        (typeof ch.from !== "string" || reachable.has(ch.from)) &&
        (typeof ch.to !== "string" || reachable.has(ch.to)),
    );

    const outSub: V1SubgraphDoc = {};
    if (sub.id) outSub.id = sub.id;
    if (sub.doc) outSub.doc = sub.doc;
    if (keptNodes.length > 0) outSub.nodes = keptNodes;
    if (sub.instances) outSub.instances = sub.instances.map((i) => ({ ...i }));
    if (keptChannels.length > 0) outSub.channels = keptChannels;
    if (sub.subgraphs) {
      outSub.subgraphs = {};
      for (const [k, v] of Object.entries(sub.subgraphs)) {
        outSub.subgraphs[k] = adaptSub(v, new Set()).sub;
      }
    }
    return { sub: outSub, downgradedNodes };
  };

  const extSrcs = new Set<string>(unit.links.map((l) => l.srcNode));
  const { sub, downgradedNodes } = adaptSub(unit.subgraph, extSrcs);
  const keptLinks: CompiledLink[] = [];
  for (const l of unit.links) {
    if (downgradedNodes.has(l.srcNode)) continue;
    keptLinks.push({
      ...l,
      target: adaptUnitForWaterGate(l.target),
    });
  }
  return {
    subgraph: sub,
    entryNode: unit.entryNode,
    mana: unit.mana,
    links: keptLinks,
    ...(unit.wantsPulse !== undefined ? { wantsPulse: unit.wantsPulse } : {}),
    ...(unit.pulseThreshold !== undefined ? { pulseThreshold: unit.pulseThreshold } : {}),
    ...(unit.singleShot !== undefined ? { singleShot: unit.singleShot } : {}),
  };
}

function makeWrapperUnit(
  nodes: V1NodeDoc[],
  channels: V1ChannelDoc[],
  links: CompiledLink[],
  mana: number,
  pulseMeta?: { wantsPulse?: boolean; pulseThreshold?: number; singleShot?: boolean },
): CompiledUnit {
  return {
    subgraph: makeSubgraph(nodes, channels),
    entryNode: "in",
    mana,
    links,
    ...(pulseMeta?.wantsPulse !== undefined ? { wantsPulse: pulseMeta.wantsPulse } : {}),
    ...(pulseMeta?.pulseThreshold !== undefined
      ? { pulseThreshold: pulseMeta.pulseThreshold }
      : {}),
    ...(pulseMeta?.singleShot !== undefined ? { singleShot: pulseMeta.singleShot } : {}),
  };
}

/* ========================================================================= */
/* 5. Deck-Wand Compiler (`compileWand`)                                     */
/* ========================================================================= */

export function compileWand(
  cardNames: readonly string[],
  opts?: CompileWandOptions | number,
): CompileWandResult {
  const options: CompileWandOptions =
    typeof opts === "number" ? { spellsPerCast: opts } : (opts ?? {});
  const lexicon: LexiconId = options.lexicon ?? ALCHEMY_LEXICON_ID;
  const spellsPerCast = Math.max(1, Math.floor(options.spellsPerCast ?? 1));

  const deck: string[] = [];
  const dropped: string[] = [];
  for (const raw of cardNames) {
    const trimmed = raw.trim();
    if (!trimmed) continue;
    const mapped = CARD_ALIASES[trimmed] ?? trimmed;
    if (CARDS[mapped]) deck.push(mapped);
    else dropped.push(trimmed);
  }

  let pos = 0;
  const draw = (): string | null => (pos < deck.length ? deck[pos++]! : null);

  const defaultSpark = (
    shot: ShotState,
    depth: number,
    isPulsed: boolean,
    isSplit: boolean,
  ): CompiledUnit =>
    compileProjectile(CARDS["spark-bolt"] as ProjectileCard, shot, depth, isPulsed, isSplit);

  const makeDefaultTriggerBurst = (): CompiledUnit =>
    makeWrapperUnit(
      [
        makeEntryNode("in", "mana"),
        makeConceptNode("area", "area_polygon", { sides: 0, radius: 1.9 }, "mana"),
        makeConceptNode("burst", "manifest", undefined, "heat"),
      ],
      [
        makeChannel("in", "area", { weight: 1 }),
        makeChannel("area", "burst", { exit: "flow", weight: 1 }),
      ],
      [],
      10,
    );

  const compileProjectile = (
    card: ProjectileCard,
    shot: ShotState,
    depth: number,
    isPulsed: boolean,
    isSplit: boolean,
  ): CompiledUnit => {
    if (card.makeCustomSubgraph) {
      const baseUnit: CompiledUnit = {
        subgraph: card.makeCustomSubgraph(),
        entryNode: "in",
        mana: card.mana,
        links: [],
      };
      return wrapUnitWithShot(baseUnit, shot, depth, true);
    }

    const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
    const channels: V1ChannelDoc[] = [];
    const links: CompiledLink[] = [];

    let entryToCarrier = "in";
    let entryExitToCarrier: V1ExitKind = "none";
    let carrierIsPulsed = isPulsed || card.carrier === "chain";
    let deferredPulse = false;

    if (card.flowKind === "pulse") {
      if (!isPulsed) {
        if (card.singleShot) {
          nodes.push(makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"));
          channels.push(makeChannel("in", "gate", { weight: 1 }));
          entryToCarrier = "gate";
          entryExitToCarrier = "rest";
        } else {
          const baseThreshold = card.lifThreshold ?? 50;
          const threshold = isSplit ? Math.min(25, baseThreshold) : Math.max(50, baseThreshold);
          nodes.push(makeLifNode("lif", "mana", threshold, 6.0));
          channels.push(makeChannel("in", "lif", { weight: 1 }));
          entryToCarrier = "lif";
        }
        carrierIsPulsed = true;
      } else {
        deferredPulse = true;
      }
    }

    // Build carrier node params applying active ShotState modifiers.
    let carrierParams: Record<string, number>;
    if (card.carrier === "projectile") {
      carrierParams = projectileParams({
        speed: (card.carrierParams.speed ?? 24) * shot.speedScale,
        gravity: (card.carrierParams.gravity ?? 0) + shot.gravityDelta,
        bounce: (card.carrierParams.bounce ?? 0) + shot.bounceAdd,
        pierce: (card.carrierParams.pierce ?? 0) + shot.pierceAdd,
        homing: (card.carrierParams.homing ?? 0) + shot.homingAdd,
        radius: (card.carrierParams.radius ?? 0.16) * shot.radiusScale,
        ...(card.carrierParams.lifetime !== undefined
          ? { lifetime: card.carrierParams.lifetime }
          : {}),
      });
    } else if (card.carrier === "boomerang") {
      carrierParams = {
        speed: (card.carrierParams.speed ?? 20) * shot.speedScale,
        returnDist: (card.carrierParams.returnDist ?? 10.5) * Math.sqrt(shot.speedScale),
        radius: (card.carrierParams.radius ?? 0.32) * shot.radiusScale,
      };
    } else if (card.carrier === "chain") {
      carrierParams = {
        maxHops: (card.carrierParams.maxHops ?? 4) + Math.floor(shot.pierceAdd / 2),
        jumpRange: (card.carrierParams.jumpRange ?? 6) * Math.max(0.8, Math.sqrt(shot.speedScale)),
      };
    } else if (card.carrier === "wave") {
      carrierParams = {
        expandSpeed: (card.carrierParams.expandSpeed ?? 12) * shot.speedScale,
        maxRadius: (card.carrierParams.maxRadius ?? 8) * shot.radiusScale,
      };
    } else if (card.carrier === "raycast") {
      const scaledRange =
        (card.carrierParams.maxRange ?? 6.0) *
        Math.max(0.7, Math.sqrt(shot.speedScale)) *
        shot.radiusScale;
      carrierParams = {
        maxRange: Math.min(60, Math.max(1.5, scaledRange)),
      };
    } else {
      // area_cone (e.g., chainsaw, flamethrower-stream)
      carrierParams = {
        angle: card.carrierParams.angle ?? 0.75,
        range: (card.carrierParams.range ?? 2.6) * shot.radiusScale,
      };
    }

    nodes.push(makeConceptNode("carrier", card.carrier, carrierParams, "mana"));
    channels.push(makeChannel(entryToCarrier, "carrier", { exit: entryExitToCarrier, weight: 1 }));

    const trigger = card.trigger ?? shot.addTrigger;
    const triggerPayloads: CompiledUnit[] = [];
    if (trigger) {
      const drawCount = card.payloadDraws ?? 1;
      const payloadPulsed =
        carrierIsPulsed || (card.carrier === "area_cone" && trigger === "rest");
      const payloadSplit = isSplit || drawCount > 1;
      for (let i = 0; i < drawCount; i++) {
        const drawn = drawUnit(freshShot(), depth + 1, payloadPulsed, payloadSplit, true);
        if (drawn.length > 0) {
          triggerPayloads.push(...drawn);
        }
      }
      if (triggerPayloads.length === 0) {
        triggerPayloads.push(makeDefaultTriggerBurst());
      }
    }

    // Cone cutter routes all effects and any add-trigger/add-timer payloads down its FLOW exit.
    if (card.carrier === "area_cone") {
      const rawConeEffects: SubEffectSpec[] = [
        ...card.impact,
        ...shot.extraFlow,
        ...shot.extraMatch,
      ];
      const scaledCone = rawConeEffects.map((e) => applyDamageScaleToSpec(e, shot.damageScale));
      const hasTrigger = trigger !== null && triggerPayloads.length > 0;
      const [wCut, wTrig] = hasTrigger ? dyadicBudgetPair(0.35, 1) : [1, 0];

      const cutWeights = dyadicWeights(
        scaledCone.map((e) => e.weight),
        wCut,
      );
      for (let i = 0; i < scaledCone.length; i++) {
        appendSubEffect(
          nodes,
          channels,
          "carrier",
          "flow",
          scaledCone[i]!.spec,
          cutWeights[i]!,
          `cut_${i}`,
          shot.radiusScale,
        );
      }
      if (hasTrigger && wTrig > 0) {
        if (trigger === "rest") {
          nodes.push(makeConceptNode("timer_fuse", "hold", { duration: 0.35 }, "mana"));
          channels.push(makeChannel("carrier", "timer_fuse", { exit: "flow", weight: wTrig }));
          const fuseShare = dyadicShare(1, triggerPayloads.length);
          for (const p of triggerPayloads) {
            links.push({ srcNode: "timer_fuse", exit: "rest", weight: fuseShare, target: p });
          }
        } else {
          const perPayload = dyadicShare(wTrig, triggerPayloads.length);
          for (const p of triggerPayloads) {
            links.push({ srcNode: "carrier", exit: "flow", weight: perPayload, target: p });
          }
        }
      }
      return {
        subgraph: makeSubgraph(nodes, channels),
        entryNode: "in",
        mana: card.mana * shot.damageScale + shot.mana,
        links,
      };
    }

    // 1. FLOW exit: trails, orbits, slipstreams, singularity aura (capped <= 0.25).
    const flowEffects: SubEffectSpec[] = [...(card.trail ?? []), ...shot.extraFlow];
    if (flowEffects.length > 0) {
      const rawSum = flowEffects.reduce((acc, e) => acc + e.weight, 0);
      const flowBudget = Math.min(0.25, Math.max(0.05, rawSum));
      const fWeights = dyadicWeights(
        flowEffects.map((e) => e.weight),
        flowBudget,
      );
      for (let i = 0; i < flowEffects.length; i++) {
        appendSubEffect(
          nodes,
          channels,
          "carrier",
          "flow",
          flowEffects[i]!,
          fWeights[i]!,
          `trail_${i}`,
          shot.radiusScale,
        );
      }
    }

    // 2. MATCH exit: card impact + modifier MATCH effects + MATCH trigger payloads (or REST timer fuse).
    type ExitItem =
      | { kind: "sub"; spec: SubEffectSpec; weight: number }
      | { kind: "link"; target: CompiledUnit; weight: number }
      | { kind: "timer_fuse"; weight: number };

    const hasMatchTrigger = trigger === "match" && triggerPayloads.length > 0;
    const hasRestTrigger = trigger === "rest" && triggerPayloads.length > 0;
    const hasAnyTrigger = hasMatchTrigger || hasRestTrigger;

    const rawSubEffects: SubEffectSpec[] = [...card.impact, ...shot.extraMatch];
    const scaledSubs = rawSubEffects.map((e) => applyDamageScaleToSpec(e, shot.damageScale));
    const subWeightSum = scaledSubs.reduce((acc, e) => acc + e.weight, 0);

    const matchItems: ExitItem[] = [];
    if (hasAnyTrigger) {
      // Preserve a dedicated 0.30 / 0.70 impact-vs-trigger split while honoring damageScale within impact.
      const normFactor = subWeightSum > 0 ? 0.3 / subWeightSum : 0;
      for (const s of scaledSubs) {
        matchItems.push({ kind: "sub", spec: s.spec, weight: s.weight * normFactor });
      }
      if (hasMatchTrigger) {
        const perPayload = 0.7 / triggerPayloads.length;
        for (const p of triggerPayloads) {
          matchItems.push({ kind: "link", target: p, weight: perPayload });
        }
      } else {
        // Wire a real short-fuse hold(0.35s) on MATCH so timer payloads fire cleanly on impact too.
        matchItems.push({ kind: "timer_fuse", weight: 0.7 });
      }
    } else {
      for (const s of scaledSubs) {
        matchItems.push({ kind: "sub", spec: s.spec, weight: s.weight });
      }
    }

    if (matchItems.length > 0) {
      const mWeights = dyadicWeights(
        matchItems.map((m) => m.weight),
        1,
      );
      let subIdx = 0;
      for (let i = 0; i < matchItems.length; i++) {
        const item = matchItems[i]!;
        const w = mWeights[i]!;
        if (w <= 0) continue;
        if (item.kind === "sub") {
          appendSubEffect(
            nodes,
            channels,
            "carrier",
            "match",
            item.spec,
            w,
            `hit_${subIdx++}`,
            shot.radiusScale,
          );
        } else if (item.kind === "timer_fuse") {
          nodes.push(makeConceptNode("timer_fuse", "hold", { duration: 0.35 }, "mana"));
          channels.push(makeChannel("carrier", "timer_fuse", { exit: "match", weight: w }));
          const fuseShare = dyadicShare(1, triggerPayloads.length);
          for (const p of triggerPayloads) {
            links.push({ srcNode: "timer_fuse", exit: "rest", weight: fuseShare, target: p });
          }
        } else {
          links.push({ srcNode: "carrier", exit: "match", weight: w, target: item.target });
        }
      }
    }

    // 3. REST exit: expiry bursts + REST timer trigger payloads.
    const restItems: ExitItem[] = [];
    for (const exp of card.onExpire ?? []) {
      const scaled = applyDamageScaleToSpec(exp, shot.damageScale);
      restItems.push({
        kind: "sub",
        spec: scaled.spec,
        weight: hasRestTrigger ? scaled.weight * 0.25 : scaled.weight,
      });
    }
    if (hasRestTrigger) {
      const perPayload = 0.75 / triggerPayloads.length;
      for (const p of triggerPayloads) {
        restItems.push({ kind: "link", target: p, weight: perPayload });
      }
    }

    if (restItems.length > 0) {
      const rWeights = dyadicWeights(
        restItems.map((r) => r.weight),
        1,
      );
      let expIdx = 0;
      for (let i = 0; i < restItems.length; i++) {
        const item = restItems[i]!;
        const w = rWeights[i]!;
        if (w <= 0) continue;
        if (item.kind === "sub") {
          appendSubEffect(
            nodes,
            channels,
            "carrier",
            "rest",
            item.spec,
            w,
            `exp_${expIdx++}`,
            shot.radiusScale,
          );
        } else if (item.kind === "link") {
          links.push({ srcNode: "carrier", exit: "rest", weight: w, target: item.target });
        }
      }
    }

    return {
      subgraph: makeSubgraph(nodes, channels),
      entryNode: "in",
      mana: card.mana * shot.damageScale + shot.mana,
      links,
      ...(deferredPulse
        ? {
            wantsPulse: true,
            pulseThreshold: card.lifThreshold ?? 50,
            singleShot: card.singleShot === true,
          }
        : {}),
    };
  };

  const wrapUnitWithShot = (
    baseUnit: CompiledUnit,
    shot: ShotState,
    depth: number,
    isPulsed: boolean,
  ): CompiledUnit => {
    const extraMods: SubEffectSpec[] = [...shot.extraFlow, ...shot.extraMatch];
    const trigger = shot.addTrigger;
    const triggerPayloads: CompiledUnit[] = [];
    if (trigger) {
      const payloadPulsed = isPulsed || trigger === "rest";
      const drawn = drawUnit(freshShot(), depth + 1, payloadPulsed, true);
      if (drawn.length > 0) triggerPayloads.push(...drawn);
      else triggerPayloads.push(makeDefaultTriggerBurst());
    }

    if (extraMods.length === 0 && triggerPayloads.length === 0) {
      if (shot.mana === 0) return baseUnit;
      return { ...baseUnit, mana: baseUnit.mana + shot.mana };
    }

    const scaledMods = extraMods.map((m) => applyDamageScaleToSpec(m, shot.damageScale));
    const hasTrigger = triggerPayloads.length > 0;
    const hasMods = scaledMods.length > 0;

    let baseWeightRaw = hasTrigger ? (hasMods ? 0.35 : 0.4) : 0.65;
    if (!hasTrigger && hasMods && shot.damageScale > 1.001) {
      baseWeightRaw = Math.max(0.35, 0.65 / Math.sqrt(shot.damageScale));
    }
    const modWeightRaw = hasMods ? (hasTrigger ? 0.2 : 1 - baseWeightRaw) : 0;
    const trigWeightRaw = hasTrigger ? (hasMods ? 0.45 : 0.6) : 0;

    const [wBase, wMods, wTrig] = dyadicWeights([baseWeightRaw, modWeightRaw, trigWeightRaw], 1);
    const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
    const channels: V1ChannelDoc[] = [];
    const links: CompiledLink[] = [
      { srcNode: "in", exit: "none", weight: wBase!, target: baseUnit },
    ];

    if (hasMods && wMods! > 0) {
      const mWeights = dyadicWeights(
        scaledMods.map((m) => m.weight),
        wMods!,
      );
      for (let i = 0; i < scaledMods.length; i++) {
        appendSubEffect(
          nodes,
          channels,
          "in",
          "none",
          scaledMods[i]!.spec,
          mWeights[i]!,
          `mod_${i}`,
          shot.radiusScale,
        );
      }
    }

    if (hasTrigger && wTrig! > 0) {
      if (trigger === "rest") {
        nodes.push(makeConceptNode("timer_fuse", "hold", { duration: 0.35 }, "mana"));
        channels.push(makeChannel("in", "timer_fuse", { weight: wTrig! }));
        const fuseShare = dyadicShare(1, triggerPayloads.length);
        for (const p of triggerPayloads) {
          links.push({ srcNode: "timer_fuse", exit: "rest", weight: fuseShare, target: p });
        }
      } else {
        const perPayload = dyadicShare(wTrig!, triggerPayloads.length);
        for (const p of triggerPayloads) {
          links.push({ srcNode: "in", exit: "none", weight: perPayload, target: p });
        }
      }
    }

    return makeWrapperUnit(nodes, channels, links, shot.mana, {
      ...(baseUnit.wantsPulse ? { wantsPulse: true } : {}),
      ...(baseUnit.pulseThreshold !== undefined ? { pulseThreshold: baseUnit.pulseThreshold } : {}),
      ...(baseUnit.singleShot ? { singleShot: true } : {}),
    });
  };

  const compileStatic = (
    card: StaticCard,
    shot: ShotState,
    depth: number,
    isPulsed: boolean,
    isAimed = false,
  ): CompiledUnit => {
    const baseUnit: CompiledUnit = {
      subgraph: card.makeSubgraph(isAimed),
      entryNode: "in",
      mana: card.mana,
      links: [],
    };
    return wrapUnitWithShot(baseUnit, shot, depth, isPulsed);
  };

  const compileUtility = (
    card: UtilityCard,
    shot: ShotState,
    depth: number,
    isPulsed: boolean,
    isSplit: boolean,
    isAimed = false,
  ): CompiledUnit => {
    // Timed sealed sensors (proximity, wet, motion) and delay (hold) convert continuous inflow
    // into discrete pulses; raycast, bind_caster, and bind_surface preserve isPulsed unchanged.
    const utilityPulses =
      card.mode === "delay" ||
      card.mode === "proximity" ||
      card.mode === "wet" ||
      card.mode === "motion";
    const nextPulsed = utilityPulses ? true : isPulsed;
    const nextSplit = card.mode === "wet" ? true : isSplit;
    const nextAimed = isAimed || card.mode === "raycast" || card.mode === "wet";
    const drawn = drawUnit(cloneShot(shot), depth + 1, nextPulsed, nextSplit, nextAimed);
    const makeDefaultPayload = (): CompiledUnit => {
      switch (card.mode) {
        case "caster":
          return compileStatic(
            CARDS["circle-of-vigour"] as StaticCard,
            cloneShot(shot),
            depth + 1,
            nextPulsed,
          );
        case "surface":
          return compileStatic(
            CARDS["wall-of-stone"] as StaticCard,
            cloneShot(shot),
            depth + 1,
            nextPulsed,
          );
        case "motion":
          return compileStatic(
            CARDS["anchor-trap"] as StaticCard,
            cloneShot(shot),
            depth + 1,
            nextPulsed,
          );
        case "delay":
          return compileProjectile(
            CARDS["shockwave-nova"] as ProjectileCard,
            cloneShot(shot),
            depth + 1,
            true,
            isSplit,
          );
        case "raycast":
          return wrapUnitWithShot(
            makeWrapperUnit(
              [
                makeEntryNode("in", "mana"),
                makeConceptNode("ping_rad", "manifest", undefined, "radiance"),
                makeConceptNode("ping_dmg", "manifest", undefined, "damage"),
              ],
              [
                makeChannel("in", "ping_rad", { weight: dyadicShare(1, 2) }),
                makeChannel("in", "ping_dmg", { weight: dyadicShare(1, 2) }),
              ],
              [],
              14,
            ),
            cloneShot(shot),
            depth + 1,
            nextPulsed,
          );
        case "wet":
          return wrapUnitWithShot(
            makeWrapperUnit(
              [
                makeEntryNode("in", "mana"),
                makeConceptNode("wet_hit", "manifest", undefined, "damage"),
              ],
              [makeChannel("in", "wet_hit", { weight: 1 })],
              [],
              14,
            ),
            cloneShot(shot),
            depth + 1,
            nextPulsed,
          );
        case "proximity":
        default:
          return wrapUnitWithShot(
            makeWrapperUnit(
              [
                makeEntryNode("in", "mana"),
                makeConceptNode("mine_area", "area_polygon", { sides: 0, radius: 3.0 }, "mana"),
                makeConceptNode("mine_dmg", "manifest", undefined, "damage"),
                makeConceptNode("mine_kin", "manifest", undefined, "kinetic"),
              ],
              [
                makeChannel("in", "mine_area", { weight: 1 }),
                makeChannel("mine_area", "mine_dmg", { exit: "flow", weight: dyadicShare(3, 5) }),
                makeChannel("mine_area", "mine_kin", { exit: "flow", weight: dyadicShare(2, 5) }),
              ],
              [],
              18,
            ),
            cloneShot(shot),
            depth + 1,
            nextPulsed,
          );
      }
    };

    const targets = drawn.length > 0 ? drawn : [makeDefaultPayload()];
    const propagatedPulseMeta = !utilityPulses && targets.some((t) => t.wantsPulse)
      ? {
          wantsPulse: true,
          pulseThreshold: Math.max(
            50,
            ...targets.filter((t) => t.wantsPulse).map((t) => t.pulseThreshold ?? 50),
          ),
          singleShot: targets.some((t) => t.singleShot),
        }
      : undefined;

    switch (card.mode) {
      case "proximity": {
        const nodes: V1NodeDoc[] = [
          makeEntryNode("in", "mana"),
          makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.5 }, "mana"),
          makeConceptNode("sense", "sense_hostile", { minCount: 1, timeout: 6 }, "mana"),
          makeConceptNode("expire_glow", "manifest", undefined, "radiance"),
        ];
        const channels: V1ChannelDoc[] = [
          makeChannel("in", "zone", { weight: 1 }),
          makeChannel("zone", "sense", { exit: "flow", weight: 1 }),
          makeChannel("sense", "expire_glow", { exit: "rest", weight: 1 }),
        ];
        const share = dyadicShare(1, targets.length);
        const links: CompiledLink[] = targets.map((t) => ({
          srcNode: "sense",
          exit: "match",
          weight: share,
          target: t,
        }));
        return makeWrapperUnit(nodes, channels, links, card.mana);
      }

      case "wet": {
        // Aim downrange via raycast(10) when not already aimed, then strictly gate ALL downstream
        // payloads behind sense_substance(water, timeout=2.5) --MATCH--> so dry arenas stay silent
        // and wet targets trigger a high-voltage shock chain cleanly.
        const waterTargets = targets.map(adaptUnitForWaterGate);
        const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
        const channels: V1ChannelDoc[] = [];
        if (!isAimed) {
          nodes.push(
            makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
            makeEntryNode("focus", "mana"),
            makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.2 }, "mana"),
          );
          channels.push(
            makeChannel("in", "aim", { weight: 1 }),
            makeChannel("aim", "focus", { exit: "match", weight: 1 }),
            makeChannel("aim", "focus", { exit: "rest", weight: 1 }),
            makeChannel("focus", "zone", { weight: 1 }),
          );
        } else {
          nodes.push(makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.2 }, "mana"));
          channels.push(makeChannel("in", "zone", { weight: 1 }));
        }
        nodes.push(
          makeConceptNode("sense", "sense_substance", { threshold: 0.5, timeout: 2.5 }, "water"),
          makeConceptNode("soak", "manifest", undefined, "water"),
        );
        channels.push(
          makeChannel("zone", "sense", { exit: "flow", weight: 1 }),
          makeChannel("sense", "soak", { exit: "rest", weight: 1 }),
        );
        const share = dyadicShare(1, waterTargets.length);
        const links: CompiledLink[] = waterTargets.map((t) => ({
          srcNode: "sense",
          exit: "match",
          weight: share,
          target: t,
        }));
        return makeWrapperUnit(nodes, channels, links, card.mana);
      }

      case "raycast": {
        const nodes: V1NodeDoc[] = [
          makeEntryNode("in", "mana"),
          makeConceptNode("ray", "raycast", { maxRange: 28 }, "mana"),
          makeConceptNode("miss_flash", "manifest", undefined, "radiance"),
        ];
        const channels: V1ChannelDoc[] = [
          makeChannel("in", "ray", { weight: 1 }),
          makeChannel("ray", "miss_flash", { exit: "rest", weight: 1 }),
        ];
        const share = dyadicShare(1, targets.length);
        const links: CompiledLink[] = targets.map((t) => ({
          srcNode: "ray",
          exit: "match",
          weight: share,
          target: t,
        }));
        return makeWrapperUnit(nodes, channels, links, card.mana, propagatedPulseMeta);
      }

      case "delay": {
        const nodes: V1NodeDoc[] = [
          makeEntryNode("in", "mana"),
          makeConceptNode("fuse", "hold", { duration: 1.2 }, "mana"),
        ];
        const channels: V1ChannelDoc[] = [makeChannel("in", "fuse", { weight: 1 })];
        const share = dyadicShare(1, targets.length);
        const links: CompiledLink[] = targets.map((t) => ({
          srcNode: "fuse",
          exit: "rest",
          weight: share,
          target: t,
        }));
        return makeWrapperUnit(nodes, channels, links, card.mana);
      }

      case "caster": {
        const nodes: V1NodeDoc[] = [
          makeEntryNode("in", "mana"),
          makeConceptNode("caster", "bind_caster", undefined, "mana"),
        ];
        const channels: V1ChannelDoc[] = [makeChannel("in", "caster", { weight: 1 })];
        const share = dyadicShare(1, targets.length);
        const links: CompiledLink[] = targets.map((t) => ({
          srcNode: "caster",
          exit: "flow",
          weight: share,
          target: t,
        }));
        return makeWrapperUnit(nodes, channels, links, card.mana, propagatedPulseMeta);
      }

      case "surface": {
        const nodes: V1NodeDoc[] = [
          makeEntryNode("in", "mana"),
          makeConceptNode("ground", "bind_surface", { maxDrop: 14 }, "mana"),
        ];
        const channels: V1ChannelDoc[] = [makeChannel("in", "ground", { weight: 1 })];
        const share = dyadicShare(1, targets.length);
        const links: CompiledLink[] = targets.map((t) => ({
          srcNode: "ground",
          exit: "flow",
          weight: share,
          target: t,
        }));
        return makeWrapperUnit(nodes, channels, links, card.mana, propagatedPulseMeta);
      }

      case "motion": {
        const nodes: V1NodeDoc[] = [
          makeEntryNode("in", "mana"),
          makeConceptNode("ring", "area_ring", { innerRadius: 1.2, outerRadius: 4.0 }, "mana"),
          makeConceptNode("trip", "sense_motion", { minSpeed: 2.6, timeout: 6 }, "mana"),
          makeConceptNode("expire_glow", "manifest", undefined, "radiance"),
        ];
        const channels: V1ChannelDoc[] = [
          makeChannel("in", "ring", { weight: 1 }),
          makeChannel("ring", "trip", { exit: "flow", weight: 1 }),
          makeChannel("trip", "expire_glow", { exit: "rest", weight: 1 }),
        ];
        const share = dyadicShare(1, targets.length);
        const links: CompiledLink[] = targets.map((t) => ({
          srcNode: "trip",
          exit: "match",
          weight: share,
          target: t,
        }));
        return makeWrapperUnit(nodes, channels, links, card.mana);
      }
    }
  };

  const attachUpstreamPulseGate = (
    nodes: V1NodeDoc[],
    channels: V1ChannelDoc[],
    targets: readonly CompiledUnit[],
    isPulsed: boolean,
    isSplit: boolean,
  ): {
    entry: string;
    entryExit: V1ExitKind;
    pulseMeta?: { wantsPulse?: boolean; pulseThreshold?: number; singleShot?: boolean };
  } => {
    const wantsPulse = targets.some((t) => t.wantsPulse);
    if (!wantsPulse) {
      return { entry: "in", entryExit: "none" };
    }
    const baseThreshold = Math.max(
      50,
      ...targets.filter((t) => t.wantsPulse).map((t) => t.pulseThreshold ?? 50),
    );
    const singleShot = targets.some((t) => t.singleShot) || isSplit;
    if (isPulsed) {
      // Upstream wrapper already handles pulsing (or will insert the outermost shared gate).
      return {
        entry: "in",
        entryExit: "none",
        pulseMeta: { wantsPulse: true, pulseThreshold: baseThreshold, singleShot },
      };
    }
    if (singleShot) {
      nodes.push(makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"));
      channels.push(makeChannel("in", "gate", { weight: 1 }));
      return { entry: "gate", entryExit: "rest" };
    }
    nodes.push(makeLifNode("lif", "mana", baseThreshold, 6.0));
    channels.push(makeChannel("in", "lif", { weight: 1 }));
    return { entry: "lif", entryExit: "none" };
  };

  const wrapScatter = (
    count: number,
    spreadAngle: number,
    forwardDist: number,
    targets: readonly CompiledUnit[],
    mana: number,
    isPulsed: boolean,
    isSplit: boolean,
  ): CompiledUnit => {
    const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
    const channels: V1ChannelDoc[] = [];
    const { entry, entryExit, pulseMeta } = attachUpstreamPulseGate(
      nodes,
      channels,
      targets,
      isPulsed,
      isSplit,
    );
    nodes.push(makeConceptNode("fan", "scatter", { count, spreadAngle, forwardDist }, "mana"));
    channels.push(makeChannel(entry, "fan", { exit: entryExit, weight: 1 }));
    const share = dyadicShare(1, targets.length);
    const links: CompiledLink[] = targets.map((t) => ({
      srcNode: "fan",
      exit: "match",
      weight: share,
      target: t,
    }));
    return makeWrapperUnit(nodes, channels, links, mana, pulseMeta);
  };

  const wrapFormation = (
    sides: number,
    radius: number,
    count: number,
    spreadAngle: number,
    targets: readonly CompiledUnit[],
    mana: number,
    isPulsed: boolean,
    isSplit: boolean,
  ): CompiledUnit => {
    const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
    const channels: V1ChannelDoc[] = [];
    const { entry, entryExit, pulseMeta } = attachUpstreamPulseGate(
      nodes,
      channels,
      targets,
      isPulsed,
      isSplit,
    );
    nodes.push(
      makeConceptNode("poly", "area_polygon", { sides, radius }, "mana"),
      makeConceptNode("fan", "scatter", { count, spreadAngle, forwardDist: 0 }, "mana"),
    );
    channels.push(
      makeChannel(entry, "poly", { exit: entryExit, weight: 1 }),
      makeChannel("poly", "fan", { exit: "flow", weight: 1 }),
    );
    const share = dyadicShare(1, targets.length);
    const links: CompiledLink[] = targets.map((t) => ({
      srcNode: "fan",
      exit: "match",
      weight: share,
      target: t,
    }));
    return makeWrapperUnit(nodes, channels, links, mana, pulseMeta);
  };

  const wrapSplitEcho = (
    count: number,
    decay: number,
    targets: readonly CompiledUnit[],
    mana: number,
    isPulsed: boolean,
    isSplit: boolean,
    restRadiance = false,
  ): CompiledUnit => {
    const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
    const channels: V1ChannelDoc[] = [];
    const { entry, entryExit, pulseMeta } = attachUpstreamPulseGate(
      nodes,
      channels,
      targets,
      isPulsed,
      true,
    );
    nodes.push(makeConceptNode("echo", "split_echo", { count, decay }, "mana"));
    channels.push(makeChannel(entry, "echo", { exit: entryExit, weight: 1 }));
    if (restRadiance) {
      nodes.push(makeConceptNode("echo_glow", "manifest", undefined, "radiance"));
      channels.push(makeChannel("echo", "echo_glow", { exit: "rest", weight: 1 }));
    }
    const share = dyadicShare(1, targets.length);
    const links: CompiledLink[] = [];
    for (const t of targets) {
      links.push({ srcNode: "echo", exit: "match", weight: share, target: t });
    }
    return makeWrapperUnit(nodes, channels, links, mana, pulseMeta);
  };

  const wrapPulseRepeat = (
    count: number,
    interval: number,
    targets: readonly CompiledUnit[],
    mana: number,
  ): CompiledUnit => {
    const nodes: V1NodeDoc[] = [
      makeEntryNode("in", "mana"),
      makeConceptNode("rep", "pulse_repeat", { count, interval }, "mana"),
    ];
    const channels: V1ChannelDoc[] = [makeChannel("in", "rep", { weight: 1 })];
    const share = dyadicShare(1, targets.length);
    const links: CompiledLink[] = targets.map((t) => ({
      srcNode: "rep",
      exit: "match",
      weight: share,
      target: t,
    }));
    return makeWrapperUnit(nodes, channels, links, mana);
  };

  const isNonGreekCard = (name: string): boolean => {
    const c = CARDS[name];
    if (!c) return false;
    if (
      c.kind === "multicast" &&
      (c.mode === "alpha" || c.mode === "gamma" || c.mode === "tau" || c.mode === "omega")
    ) {
      return false;
    }
    return true;
  };

  const isConcreteSpellCard = (name: string): boolean => {
    const c = CARDS[name];
    return c !== undefined && (c.kind === "projectile" || c.kind === "static");
  };

  const compileFromIndex = (
    idx: number,
    shot: ShotState,
    depth: number,
    isPulsed: boolean,
    isSplit: boolean,
  ): CompiledUnit[] => {
    if (idx < 0 || idx >= deck.length || depth > 10) return [];
    const savedPos = pos;
    pos = idx;
    try {
      return drawUnit(shot, depth + 1, isPulsed, isSplit);
    } finally {
      pos = savedPos;
    }
  };

  const findCopyTargetIndex = (fromEnd: boolean): number => {
    const indices = fromEnd
      ? Array.from({ length: deck.length }, (_, i) => deck.length - 1 - i)
      : Array.from({ length: deck.length }, (_, i) => i);
    for (const i of indices) {
      if (isConcreteSpellCard(deck[i]!)) return i;
    }
    for (const i of indices) {
      if (isNonGreekCard(deck[i]!)) return i;
    }
    return -1;
  };

  const compileMulticast = (
    card: MulticastCard,
    shot: ShotState,
    depth: number,
    isPulsed: boolean,
    isSplit: boolean,
    isAimed = false,
  ): CompiledUnit[] => {
    switch (card.mode) {
      case "draw": {
        const splitNext = isSplit || card.count > 1;
        const savedPos = pos;
        const drawn: CompiledUnit[] = [];
        for (let k = 0; k < card.count; k++) {
          drawn.push(...drawUnit(cloneShot(shot), depth + 1, isPulsed, splitNext, isAimed));
        }
        if (drawn.length === 0) {
          return [
            wrapScatter(
              card.count,
              card.spreadAngle ?? 0.28,
              0,
              [defaultSpark(shot, depth + 1, true, true)],
              card.mana,
              isPulsed,
              true,
            ),
          ];
        }
        if (drawn.length === 1) {
          // Recompile the single target with isPulsed=true so wrapScatter places the shared gate UPSTREAM.
          let target = drawn;
          if (!isPulsed) {
            pos = savedPos;
            target = drawUnit(cloneShot(shot), depth + 1, true, true, isAimed);
          }
          return [
            wrapScatter(
              card.count,
              card.spreadAngle ?? 0.28,
              0,
              target,
              card.mana,
              isPulsed,
              true,
            ),
          ];
        }
        // Multiple distinct spells cast together share mana across sibling instances.
        const extraPer = card.mana / drawn.length;
        for (const u of drawn) u.mana += extraPer;
        return drawn;
      }

      case "scatter": {
        // Pass isPulsed=true so child pulsed projectiles defer gate UPSTREAM of scatter.
        const drawn = drawUnit(cloneShot(shot), depth + 1, true, true, isAimed);
        const targets = drawn.length > 0 ? drawn : [defaultSpark(shot, depth + 1, true, true)];
        return [
          wrapScatter(
            card.count,
            card.spreadAngle ?? 0.65,
            card.forwardDist ?? 0,
            targets,
            card.mana,
            isPulsed,
            true,
          ),
        ];
      }

      case "formation": {
        // Pass isPulsed=true so child pulsed projectiles defer gate UPSTREAM of area_polygon -> scatter.
        const drawn = drawUnit(cloneShot(shot), depth + 1, true, true, isAimed);
        const targets = drawn.length > 0 ? drawn : [defaultSpark(shot, depth + 1, true, true)];
        return [
          wrapFormation(
            card.sides ?? card.count,
            card.radius ?? 3.0,
            card.count,
            card.spreadAngle ?? 2 * Math.PI,
            targets,
            card.mana,
            isPulsed,
            true,
          ),
        ];
      }

      case "divide": {
        // Pass isPulsed=true so child pulsed projectiles defer gate UPSTREAM of split_echo.
        const drawn = drawUnit(cloneShot(shot), depth + 1, true, true, isAimed);
        const targets = drawn.length > 0 ? drawn : [defaultSpark(shot, depth + 1, true, true)];
        return [wrapSplitEcho(card.count, card.decay ?? 0.58, targets, card.mana, isPulsed, true)];
      }

      case "alpha": {
        // Pass isPulsed=true so echoed child projectiles defer gate UPSTREAM of split_echo.
        // Solo alpha-echo defaults to echoing magic-bolt with high retention (0.85) + radiant
        // residual, keeping it cleanly distinct from solo divide-by-2 (spark-bolt, decay=0.50).
        const idx = findCopyTargetIndex(false);
        const targets = idx >= 0 ? compileFromIndex(idx, cloneShot(shot), depth, true, true) : [];
        const resolved =
          targets.length > 0
            ? targets
            : [
                compileProjectile(
                  CARDS["magic-bolt"] as ProjectileCard,
                  shot,
                  depth + 1,
                  true,
                  true,
                ),
              ];
        return [
          wrapSplitEcho(
            card.count,
            card.decay ?? 0.85,
            resolved,
            card.mana,
            isPulsed,
            true,
            targets.length === 0,
          ),
        ];
      }

      case "gamma": {
        // pulse_repeat sets isPulsed = true for its repeated MATCH bursts.
        const idx = findCopyTargetIndex(true);
        const targets = idx >= 0 ? compileFromIndex(idx, cloneShot(shot), depth, true, true) : [];
        const resolved = targets.length > 0 ? targets : [defaultSpark(shot, depth + 1, true, true)];
        return [wrapPulseRepeat(card.count, card.interval ?? 0.22, resolved, card.mana)];
      }

      case "tau": {
        const out: CompiledUnit[] = [];
        const savedPos = pos;
        try {
          for (let k = 0; k < 2 && pos < deck.length; k++) {
            const nextName = deck[pos]!;
            if (!isNonGreekCard(nextName)) {
              pos++;
              continue;
            }
            out.push(...drawUnit(cloneShot(shot), depth + 1, isPulsed, true));
          }
        } finally {
          pos = savedPos;
        }
        if (out.length >= 2) {
          const share = card.mana / out.length;
          for (const u of out) u.mana += share;
          return out;
        }
        // Fallback pulse_repeat sets isPulsed = true for single/empty target.
        const pulseFallback: CompiledUnit[] = [];
        if (out.length === 1) {
          const saved2 = pos;
          try {
            while (pos < deck.length && !isNonGreekCard(deck[pos]!)) pos++;
            if (pos < deck.length) {
              pulseFallback.push(...drawUnit(cloneShot(shot), depth + 1, true, true));
            }
          } finally {
            pos = saved2;
          }
        }
        const fallback =
          pulseFallback.length > 0 ? pulseFallback : [defaultSpark(shot, depth + 1, true, true)];
        return [wrapPulseRepeat(card.count, card.interval ?? 0.14, fallback, card.mana)];
      }

      case "omega": {
        // Top-level pulse_repeat sets isPulsed = true; scatter preserves isPulsed = true.
        const drawn = drawUnit(cloneShot(shot), depth + 1, true, true);
        const idx = drawn.length === 0 ? findCopyTargetIndex(false) : -1;
        const targets =
          drawn.length > 0
            ? drawn
            : idx >= 0
              ? compileFromIndex(idx, cloneShot(shot), depth, true, true)
              : [defaultSpark(shot, depth + 1, true, true)];
        const fanned = wrapScatter(
          card.count,
          card.spreadAngle ?? 1.57,
          0,
          targets,
          0,
          true,
          true,
        );
        return [wrapPulseRepeat(card.count, card.interval ?? 0.16, [fanned], card.mana)];
      }
    }
  };

  const resolveCard = (
    card: Card,
    shot: ShotState,
    depth: number,
    isPulsed: boolean,
    isSplit: boolean,
    isAimed = false,
  ): CompiledUnit[] => {
    switch (card.kind) {
      case "modifier": {
        card.apply(shot);
        shot.mana += card.mana;
        // Modifiers preserve isPulsed, isSplit, and isAimed unchanged.
        const next = drawUnit(shot, depth + 1, isPulsed, isSplit, isAimed);
        return next.length > 0 ? next : [defaultSpark(shot, depth + 1, isPulsed, isSplit)];
      }
      case "multicast":
        return compileMulticast(card, shot, depth, isPulsed, isSplit, isAimed);
      case "projectile":
        return [compileProjectile(card, shot, depth, isPulsed, isSplit)];
      case "static":
        return [compileStatic(card, shot, depth, isPulsed, isAimed)];
      case "utility":
        return [compileUtility(card, shot, depth, isPulsed, isSplit, isAimed)];
    }
  };

  const drawUnit = (
    shot: ShotState,
    depth = 0,
    isPulsed = false,
    isSplit = false,
    isAimed = false,
  ): CompiledUnit[] => {
    if (depth > 12) return [];
    const name = draw();
    if (!name) return [];
    const card = CARDS[name]!;
    return resolveCard(card, shot, depth, isPulsed, isSplit, isAimed);
  };

  const roots: CompiledUnit[] = [];
  const rootSplit = spellsPerCast > 1;
  for (let c = 0; c < spellsPerCast; c++) {
    roots.push(...drawUnit(freshShot(), 0, false, rootSplit));
  }
  if (roots.length === 0) {
    roots.push(defaultSpark(freshShot(), 0, false, false));
  }

  const subtreeMana = (u: CompiledUnit): number =>
    u.mana + u.links.reduce((acc, l) => acc + subtreeMana(l.target), 0);
  const totalMana = Math.round(roots.reduce((acc, u) => acc + subtreeMana(u), 0));
  const wandId = options.id ?? `wand:${deck.join("+") || "default"}`;
  const titlePrefix = options.title ? `${options.title}: ` : "";

  // Direct fast-path when there is a single unlinked unit (clean flat root graph).
  if (roots.length === 1 && roots[0]!.links.length === 0) {
    const sole = roots[0]!;
    const nodes = sole.subgraph.nodes ?? [makeEntryNode("in", "mana")];
    const channels = sole.subgraph.channels;
    const graph = directGraph(
      lexicon,
      nodes,
      channels,
      wandId,
      `${titlePrefix}Noita wand [${deck.join(", ")}] (direct graph, ${nodes.length} nodes, ${totalMana} mana)`,
    );
    const summary =
      `${deck.length} card${deck.length === 1 ? "" : "s"} -> ` +
      `direct graph (${nodes.length} nodes), ${totalMana} mana` +
      (dropped.length > 0 ? ` (dropped: ${dropped.join(", ")})` : "");
    return {
      graph,
      summary,
      dropped,
      mana: totalMana,
      subgraphCount: 0,
      instanceCount: 0,
    };
  }

  // Flatten multi-unit / linked tree into deduplicated inline subgraphs & instances.
  const subgraphs: Record<string, V1SubgraphDoc> = {};
  const sigToSubKey = new Map<string, string>();
  const instances: V1InstanceDoc[] = [];
  const graphChannels: V1ChannelDoc[] = [];
  let nextSubIdx = 0;
  let nextInstIdx = 0;

  const internSubgraph = (sub: V1SubgraphDoc, hint: string): string => {
    const clean: V1SubgraphDoc = {};
    if (sub.subgraphs && Object.keys(sub.subgraphs).length > 0) clean.subgraphs = sub.subgraphs;
    if (sub.nodes && sub.nodes.length > 0) clean.nodes = sub.nodes;
    if (sub.instances && sub.instances.length > 0) clean.instances = sub.instances;
    if (sub.channels && sub.channels.length > 0) clean.channels = sub.channels;
    const sig = JSON.stringify(clean);
    const existing = sigToSubKey.get(sig);
    if (existing) return existing;
    const key = `${hint}_${nextSubIdx++}`;
    subgraphs[key] = clean;
    sigToSubKey.set(sig, key);
    return key;
  };

  const emitUnit = (
    unit: CompiledUnit,
    hint: string,
  ): { instName: string; entryNode: string } => {
    const subKey = internSubgraph(unit.subgraph, hint);
    const instName = `u_${nextInstIdx++}`;
    instances.push({ graph: subKey, name: instName });

    for (const link of unit.links) {
      const child = emitUnit(link.target, `${hint}_${link.exit}`);
      graphChannels.push(
        makeChannel(
          instEnd(instName, link.srcNode),
          instEnd(child.instName, child.entryNode),
          { exit: link.exit, weight: link.weight },
        ),
      );
    }

    return { instName, entryNode: unit.entryNode };
  };

  const topEntries = roots.map((r) => emitUnit(r, "spell"));

  let rootNodes: V1NodeDoc[] | undefined;
  if (topEntries.length > 1) {
    rootNodes = [makeEntryNode("in", "mana")];
    const share = dyadicShare(1, topEntries.length);
    const fanout: V1ChannelDoc[] = topEntries.map((te) =>
      makeChannel("in", instEnd(te.instName, te.entryNode), { weight: share }),
    );
    graphChannels.unshift(...fanout);
  }

  const subgraphCount = Object.keys(subgraphs).length;
  const instanceCount = instances.length;

  const graph = composedGraph(
    lexicon,
    subgraphs,
    rootNodes,
    instances,
    graphChannels,
    wandId,
    `${titlePrefix}Noita wand [${deck.join(", ")}] (${subgraphCount} subgraphs, ${instanceCount} instances, ${totalMana} mana)`,
  );

  const summary =
    `${deck.length} card${deck.length === 1 ? "" : "s"} -> ` +
    `${subgraphCount} subgraph${subgraphCount === 1 ? "" : "s"}, ` +
    `${instanceCount} instance${instanceCount === 1 ? "" : "s"}, ${totalMana} mana` +
    (dropped.length > 0 ? ` (dropped: ${dropped.join(", ")})` : "");

  return {
    graph,
    summary,
    dropped,
    mana: totalMana,
    subgraphCount,
    instanceCount,
  };
}
