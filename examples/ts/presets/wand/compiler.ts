/**
 * OGMR v1.0.0 Noita Deck-Wand Compiler (`examples/ts/presets/wand/compiler.ts`).
 *
 * Compiles linear Noita wand card sequences across all 105 cards (`CARDS`)
 * directly into canonical `ogmr-graph/1.0.0` JSON (`V1GraphDoc`) over the
 * unified `ogmr.sandbox.v1` lexicon:
 * - Clean direct root graphs for single-unit unlinked casts (no fake wrapper
 *   subgraphs or instances);
 * - True inline subgraph structural reuse and mixed glue-node fan-out for
 *   `divide-*`, `formation-*`, `echo` (`alpha`), `mirror` (`gamma`), `tau`,
 *   and repeated multicast shots;
 * - Pure decoupled `projectile` + standalone `contact` (`IMPACT`, `PIERCE`,
 *   `BOUNCE`, `EXPIRE`) triggers: `projectile` NEVER uses a `MATCH` exit;
 * - Exact IEEE-754 dyadic sub-Markov weight allocation (`dyadicShare` /
 *   `dyadicWeights`) across every `(node, exit)` so ZERO sub-Markovian
 *   violations can ever occur under `ogmr.dll` exact-rational validation.
 */
import {
  dyadicShare,
  dyadicWeights,
  eff,
  harmEff,
  instEnd,
  makeBoltSubgraph,
  makeConceptNode,
  makeEntryNode,
  makeSubgraph,
  multiInstanceGraph,
  singleSubgraphToGraph,
  type EmitEffect,
} from "../builders.ts";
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
  type SandboxMeasureName,
} from "../lexicon.ts";
import type {
  V1ChannelDoc,
  V1ExitKind,
  V1GraphDoc,
  V1InstanceDoc,
  V1NodeDoc,
  V1SubgraphDoc,
} from "../types.ts";

/* ========================================================================= */
/* 1. Card Model & 105-Card Table                                            */
/* ========================================================================= */

interface PhysicsSpec {
  gravity?: number;
  thrust?: number;
  bounces?: number;
  pierce?: number;
  homing?: number;
  recall?: number;
  jitter?: number;
  pathMode?: number;
}

interface ExtraEmitSpec {
  exit: "flow" | "match" | "rest";
  weight: number;
  effects: readonly EmitEffect[];
  radius: number;
  shape?: number;
  falloff?: number;
  dirMode?: number;
  upkeepRate?: number;
}

interface ExtraUnitSpec {
  exit: "flow" | "match" | "rest";
  weight: number;
  makeUnit: () => CompiledUnit;
}

interface ShotState {
  speedScale: number;
  durationScale: number;
  damageScale: number;
  physics: PhysicsSpec;
  extraEmits: ExtraEmitSpec[];
  extraUnits: ExtraUnitSpec[];
  addTrigger: "contact" | "timer" | "expire" | null;
  copies: number;
  mana: number;
  orbitSatellite: boolean;
  bounceMod: boolean;
  pierceMod: boolean;
}

interface BaseBallistic {
  speed?: number;
  yaw?: number;
  pitch?: number;
  spread?: number;
  radius?: number;
  duration?: number;
  count?: number;
  upkeepRate?: number;
  carrierMeasure?: SandboxMeasureName;
}

export type ProjectileCard = {
  kind: "projectile";
  mana: number;
  base: BaseBallistic;
  physics?: PhysicsSpec;
  burst: readonly EmitEffect[];
  burstWhen?: "contact" | "rest";
  radius?: number;
  trail?: readonly EmitEffect[];
  trailRadius?: number;
  trigger?: "contact" | "timer" | "expire";
  payloadDraws?: number;
};

export type ModifierCard = {
  kind: "modifier";
  mana: number;
  apply: (shot: ShotState) => void;
};

export type StaticCard = {
  kind: "static";
  mana: number;
  makeSubgraph: () => V1SubgraphDoc;
};

export type MulticastCard = {
  kind: "multicast";
  mana: number;
  draws: number;
  yaws?: readonly number[];
  radialRing?: boolean;
};

export type DivideCard = {
  kind: "divide";
  mana: number;
  copies: number;
};

export type AddTriggerCard = {
  kind: "add-trigger";
  mana: number;
  trigger: "contact" | "timer" | "expire";
};

export type CopyCard = {
  kind: "copy";
  mana: number;
  which: "first" | "last" | "next2";
};

export type Card =
  | ProjectileCard
  | ModifierCard
  | StaticCard
  | MulticastCard
  | DivideCard
  | AddTriggerCard
  | CopyCard;

interface CompiledLink {
  srcNode: string;
  exit: "flow" | "match" | "rest";
  weight: number;
  target: CompiledUnit;
}

interface CompiledUnit {
  subgraph: V1SubgraphDoc;
  entryNode: string;
  exitNode: string;
  mana: number;
  /** Number of identical subgraph instances to emit for this unit (e.g., Divide By N). */
  copies: number;
  links: CompiledLink[];
}

const kin = (w = 1): EmitEffect => eff("kinetic", w);
const heat = (w = 1): EmitEffect => eff("heat", w);
const harm = (w = 1): EmitEffect => harmEff(w);
const rad = (w = 1): EmitEffect => eff("radiance", w);
const elec = (w = 1): EmitEffect => eff("electricity", w);
const frost = (w = 1): EmitEffect => eff("frost", w);

function appendEmitGroup(
  nodes: V1NodeDoc[],
  channels: V1ChannelDoc[],
  fromRef: string,
  exit: V1ExitKind | undefined,
  effects: readonly EmitEffect[],
  budget: number,
  prefix: string,
  defaults: {
    radius: number;
    shape?: number;
    upkeepRate?: number;
    falloff?: number;
    length?: number;
    growth?: number;
    dirMode?: number;
  },
): void {
  if (effects.length === 0 || budget <= 0) return;
  const weights = dyadicWeights(
    effects.map((e) => e.weight ?? 1),
    budget,
  );
  for (let i = 0; i < effects.length; i++) {
    const e = effects[i]!;
    const w = weights[i]!;
    if (w <= 0) continue;
    const nodeName = effects.length === 1 ? prefix : `${prefix}_${i}`;
    nodes.push(
      makeConceptNode(
        nodeName,
        e.measure,
        "emit",
        emitParams({
          radius: e.radius ?? defaults.radius,
          shape: e.shape ?? defaults.shape ?? SHAPE.SPHERE,
          upkeepRate: e.upkeepRate ?? defaults.upkeepRate ?? 0,
          falloff: e.falloff ?? defaults.falloff ?? 1,
          sign: e.sign ?? 1,
          length: e.length ?? defaults.length ?? 0,
          growth: e.growth ?? defaults.growth ?? 0,
          dirMode: e.dirMode ?? defaults.dirMode ?? DIR_MODE.RADIAL,
        }),
      ),
    );
    const ch: V1ChannelDoc = { from: fromRef, to: nodeName, weight: w };
    if (exit && exit !== "none") ch.exit = exit;
    channels.push(ch);
  }
}

function makeLeafEmitSubgraph(
  effects: readonly EmitEffect[],
  opts: {
    radius: number;
    shape?: number;
    upkeepRate?: number;
    falloff?: number;
    length?: number;
    growth?: number;
    dirMode?: number;
  },
): V1SubgraphDoc {
  const nodes: V1NodeDoc[] = [makeEntryNode("mana", { name: "in" })];
  const channels: V1ChannelDoc[] = [];
  appendEmitGroup(nodes, channels, "in", "none", effects, 1, "emit", opts);
  return makeSubgraph(nodes, channels);
}

function makePeriodicEmitSubgraph(
  cooldown: number,
  radius: number,
  sweepRate: number,
  branches: readonly {
    prefix: string;
    weight: number;
    effects: readonly EmitEffect[];
    radius: number;
    shape?: number;
    length?: number;
    falloff?: number;
  }[],
): V1SubgraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("mana", { name: "in" }),
    makeConceptNode(
      "periodic",
      "mana",
      "periodic",
      periodicParams({ rate: 32, cooldown, radius, sweepRate, orbitMode: 0 }),
    ),
  ];
  const channels: V1ChannelDoc[] = [{ from: "in", to: "periodic", weight: 1 }];
  const bWeights = dyadicWeights(
    branches.map((b) => b.weight),
    1,
  );
  for (let i = 0; i < branches.length; i++) {
    const b = branches[i]!;
    const bw = bWeights[i]!;
    if (bw <= 0) continue;
    appendEmitGroup(nodes, channels, "periodic", "match", b.effects, bw, `${b.prefix}_m`, {
      radius: b.radius,
      shape: b.shape,
      length: b.length,
      falloff: b.falloff ?? 0.4,
    });
    appendEmitGroup(nodes, channels, "periodic", "rest", b.effects, bw, `${b.prefix}_r`, {
      radius: b.radius,
      shape: b.shape,
      length: b.length,
      falloff: b.falloff ?? 0.4,
    });
  }
  return makeSubgraph(nodes, channels);
}

function makeSensorCritUnit(
  kind: number,
  effects: readonly EmitEffect[],
  radius: number,
  mana: number,
): CompiledUnit {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("mana", { name: "in" }),
    makeConceptNode(
      "sensor",
      "mana",
      "sensor",
      sensorParams({ kind, radius: 1.5, threshold: 1, holdMode: 0, gain: 0.85 }),
    ),
  ];
  const channels: V1ChannelDoc[] = [{ from: "in", to: "sensor", weight: 1 }];
  appendEmitGroup(nodes, channels, "sensor", "match", effects, 1, "crit", {
    radius,
    falloff: 1,
  });
  appendEmitGroup(nodes, channels, "sensor", "rest", [kin(0.7), harm(0.3)], 1, "dry_hit", {
    radius: Math.max(0.8, radius * 0.65),
    falloff: 1,
  });
  return {
    subgraph: makeSubgraph(nodes, channels),
    entryNode: "in",
    exitNode: "sensor",
    mana,
    copies: 1,
    links: [],
  };
}

function makeFireballThrowerUnit(): CompiledUnit {
  const radialSub = makeBoltSubgraph({
    carrierMeasure: "heat",
    speed: 12,
    duration: 0.7,
    gravity: 0.2,
    radius: 0.1,
    count: 4,
    spread: Math.PI,
    endBurst: {
      effects: [heat(0.6), kin(0.4)],
      radius: 1.8,
      falloff: 1,
    },
  });
  const radialUnit: CompiledUnit = {
    subgraph: radialSub,
    entryNode: "in",
    exitNode: "proj",
    mana: 40,
    copies: 1,
    links: [],
  };
  const emitterSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "periodic",
        "mana",
        "periodic",
        periodicParams({ rate: 35, cooldown: 0.35, radius: 1.0, sweepRate: 0, orbitMode: 0 }),
      ),
    ],
    [{ from: "in", to: "periodic", weight: 1 }],
  );
  return {
    subgraph: emitterSub,
    entryNode: "in",
    exitNode: "periodic",
    mana: 100,
    copies: 1,
    links: [
      { srcNode: "periodic", exit: "match", weight: 1, target: radialUnit },
      { srcNode: "periodic", exit: "rest", weight: 1, target: radialUnit },
    ],
  };
}

/**
 * Complete 105-card Noita deck-wand vocabulary compiled onto OGMR v1.0.0
 * (`ogmr.sandbox.v1`).
 */
export const CARDS: Record<string, Card> = {
  // ---- Projectiles (28) ----
  spark: {
    kind: "projectile",
    mana: 5,
    base: { speed: 40, duration: 1.2, radius: 0.05 },
    physics: { gravity: 0.05 },
    burst: [kin(0.7), harm(0.3)],
    radius: 0.6,
  },
  bolt: {
    kind: "projectile",
    mana: 15,
    base: { speed: 28, duration: 1.5, radius: 0.1 },
    physics: { gravity: 0.1 },
    burst: [kin(0.6), harm(0.4)],
    radius: 1.0,
  },
  spitter: {
    kind: "projectile",
    mana: 5,
    base: { speed: 34, duration: 0.38, radius: 0.06 },
    physics: { gravity: 0.15 },
    burst: [kin(0.6), harm(0.4)],
    radius: 0.55,
  },
  triplicate: {
    kind: "projectile",
    mana: 20,
    base: { speed: 36, duration: 1.1, spread: 0.16, count: 3, radius: 0.06 },
    physics: { gravity: 0.1 },
    burst: [kin(0.6), harm(0.4)],
    radius: 0.55,
  },
  fireball: {
    kind: "projectile",
    mana: 40,
    base: { speed: 18, duration: 2.0, radius: 0.2, upkeepRate: 12, carrierMeasure: "heat" },
    physics: { gravity: 0.3 },
    burst: [heat(0.5), kin(0.3), harm(0.2)],
    radius: 3.0,
    trail: [heat(1)],
  },
  firebolt: {
    kind: "projectile",
    mana: 30,
    base: { speed: 22, duration: 2.0, radius: 0.14, upkeepRate: 10, carrierMeasure: "heat" },
    physics: { gravity: 0.25, bounces: 2 },
    burst: [heat(0.55), kin(0.25), harm(0.2)],
    radius: 2.2,
    trail: [heat(1)],
  },
  bomb: {
    kind: "projectile",
    mana: 25,
    base: { speed: 8, duration: 3.0, radius: 0.25 },
    physics: { gravity: 0.9 },
    burst: [harm(0.7), kin(0.3)],
    radius: 4.0,
  },
  "holy-bomb": {
    kind: "projectile",
    mana: 150,
    base: { speed: 9, duration: 2.4, radius: 0.3, carrierMeasure: "radiance" },
    physics: { gravity: 0.8, bounces: 3 },
    burst: [harm(0.5), kin(0.3), rad(0.2)],
    radius: 6.5,
  },
  orb: {
    kind: "projectile",
    mana: 30,
    base: { speed: 6, duration: 4.0, radius: 0.4, carrierMeasure: "electricity" },
    physics: { gravity: 0 },
    burst: [kin(0.5), elec(0.5)],
    radius: 2.0,
  },
  arrow: {
    kind: "projectile",
    mana: 10,
    base: { speed: 30, duration: 2.0, radius: 0.05 },
    physics: { gravity: 0.8 },
    burst: [kin(0.8), harm(0.2)],
    radius: 0.4,
  },
  bubble: {
    kind: "projectile",
    mana: 6,
    base: { speed: 15, duration: 3.0, radius: 0.1 },
    physics: { gravity: 0.2, bounces: 6 },
    burst: [kin(1)],
    burstWhen: "contact",
    radius: 0.5,
  },
  lance: {
    kind: "projectile",
    mana: 30,
    base: { speed: 60, duration: 1.0, radius: 0.05 },
    physics: { gravity: 0, pierce: 3 },
    burst: [harm(0.6), kin(0.4)],
    burstWhen: "contact",
    radius: 0.5,
  },
  disc: {
    kind: "projectile",
    mana: 12,
    base: { speed: 20, duration: 2.5, radius: 0.15 },
    physics: { gravity: 0, bounces: 3 },
    burst: [harm(0.7), kin(0.3)],
    burstWhen: "contact",
    radius: 0.5,
  },
  "giga-disc": {
    kind: "projectile",
    mana: 40,
    base: { speed: 22, duration: 3.2, radius: 0.25 },
    physics: { gravity: 0, recall: 6, bounces: 4, pierce: 2, pathMode: PATH_MODE.BOOMERANG },
    burst: [harm(0.8), kin(0.2)],
    burstWhen: "contact",
    radius: 0.9,
  },
  pollen: {
    kind: "projectile",
    mana: 8,
    base: { speed: 6, duration: 5.0, radius: 0.05, carrierMeasure: "poison" },
    physics: { gravity: 0, homing: 2 },
    burst: [eff("poison", 1)],
    radius: 0.5,
  },
  "freezing-gaze": {
    kind: "projectile",
    mana: 50,
    base: { speed: 26, duration: 0.9, spread: 0.45, count: 10, radius: 0.06, carrierMeasure: "frost" },
    physics: { gravity: 0.05 },
    burst: [frost(0.7), kin(0.3)],
    radius: 0.6,
  },
  "propane-tank": {
    kind: "projectile",
    mana: 75,
    base: { speed: 12, duration: 2.2, radius: 0.25, carrierMeasure: "frost" },
    physics: { gravity: 0.5, thrust: 2.8, jitter: 0.85, pathMode: PATH_MODE.CHAOTIC },
    burst: [frost(0.45), harm(0.35), kin(0.2)],
    radius: 4.5,
  },
  "black-hole": {
    kind: "projectile",
    mana: 180,
    base: { speed: 3, duration: 4.0, radius: 0.5, upkeepRate: 16 },
    physics: { gravity: 0, pierce: 8 },
    burst: [harm(1)],
    radius: 2.0,
    trail: [harm(0.6), kin(0.4)],
    trailRadius: 1.6,
  },
  meteor: {
    kind: "projectile",
    mana: 110,
    base: { speed: 22, pitch: -0.2, duration: 2.4, radius: 0.3, upkeepRate: 12, carrierMeasure: "heat" },
    physics: { gravity: 0.9 },
    burst: [heat(0.45), harm(0.35), kin(0.2)],
    radius: 5.5,
    trail: [heat(0.7), eff("lava", 0.3)],
  },
  lightning: {
    kind: "projectile",
    mana: 70,
    base: { speed: 75, duration: 0.35, radius: 0.1, carrierMeasure: "electricity" },
    physics: { gravity: 0, pierce: 2 },
    burst: [elec(0.7), kin(0.3)],
    radius: 2.6,
  },
  slimeball: {
    kind: "projectile",
    mana: 20,
    base: { speed: 16, duration: 2.2, radius: 0.18, carrierMeasure: "slime" },
    physics: { gravity: 0.5, bounces: 3 },
    burst: [eff("slime", 0.6), harm(0.4)],
    radius: 1.5,
  },
  "magic-missile": {
    kind: "projectile",
    mana: 70,
    base: { speed: 18, duration: 2.5, radius: 0.18, upkeepRate: 10, carrierMeasure: "heat" },
    physics: { gravity: 0.1, thrust: 3.5 },
    burst: [harm(0.45), kin(0.35), heat(0.2)],
    radius: 4.0,
    trail: [heat(1)],
  },
  "long-distance": {
    kind: "projectile",
    mana: 0,
    base: { speed: 45, duration: 0.16, radius: 0.04, carrierMeasure: "radiance" },
    physics: { gravity: 0, pierce: 12 },
    burst: [rad(1)],
    radius: 0.3,
    trigger: "expire",
  },
  "spark-trigger": {
    kind: "projectile",
    mana: 10,
    base: { speed: 40, duration: 1.2, radius: 0.05 },
    physics: { gravity: 0.05 },
    burst: [kin(0.7), harm(0.3)],
    radius: 0.6,
    trigger: "contact",
  },
  "spark-double-trigger": {
    kind: "projectile",
    mana: 15,
    base: { speed: 40, duration: 1.2, radius: 0.05 },
    physics: { gravity: 0.05 },
    burst: [kin(1)],
    radius: 0.6,
    trigger: "contact",
    payloadDraws: 2,
  },
  "spark-timer": {
    kind: "projectile",
    mana: 10,
    base: { speed: 40, duration: 1.2, radius: 0.05 },
    physics: { gravity: 0.05 },
    burst: [kin(0.7), harm(0.3)],
    radius: 0.6,
    trigger: "timer",
  },
  "spark-expiry": {
    kind: "projectile",
    mana: 10,
    base: { speed: 40, duration: 0.6, radius: 0.05 },
    physics: { gravity: 0.05 },
    burst: [kin(0.7), harm(0.3)],
    radius: 0.6,
    trigger: "expire",
  },
  "orb-trigger": {
    kind: "projectile",
    mana: 40,
    base: { speed: 10, duration: 3.0, radius: 0.3, carrierMeasure: "electricity" },
    physics: { gravity: 0 },
    burst: [elec(0.6), kin(0.4)],
    radius: 1.8,
    trigger: "contact",
  },

  // ---- Modifiers (36) ----
  bounce: {
    kind: "modifier",
    mana: 0,
    apply: (s) => {
      s.physics.bounces = (s.physics.bounces ?? 0) + 10;
      s.bounceMod = true;
    },
  },
  "remove-bounce": {
    kind: "modifier",
    mana: 0,
    apply: (s) => {
      s.physics.bounces = 0;
      s.bounceMod = false;
    },
  },
  "explosive-bounce": {
    kind: "modifier",
    mana: 25,
    apply: (s) => {
      s.extraEmits.push({
        exit: "match",
        weight: 0.35,
        effects: [harm(0.6), kin(0.4)],
        radius: 2.0,
      });
    },
  },
  pierce: {
    kind: "modifier",
    mana: 75,
    apply: (s) => {
      s.physics.pierce = (s.physics.pierce ?? 0) + 5;
      s.pierceMod = true;
    },
  },
  homing: {
    kind: "modifier",
    mana: 70,
    apply: (s) => {
      s.physics.homing = Math.max(s.physics.homing ?? 0, 3);
    },
  },
  boomerang: {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.physics.recall = 5;
      s.physics.pathMode = PATH_MODE.BOOMERANG;
    },
  },
  "chaotic-path": {
    kind: "modifier",
    mana: 0,
    apply: (s) => {
      s.physics.jitter = 0.85;
      s.physics.pathMode = PATH_MODE.CHAOTIC;
    },
  },
  "speed-up": {
    kind: "modifier",
    mana: 3,
    apply: (s) => {
      s.speedScale *= 1.75;
    },
  },
  "heavy-shot": {
    kind: "modifier",
    mana: 7,
    apply: (s) => {
      s.speedScale *= 0.5;
      s.damageScale *= 1.6;
    },
  },
  "light-shot": {
    kind: "modifier",
    mana: 5,
    apply: (s) => {
      s.speedScale *= 1.6;
      s.damageScale *= 0.6;
    },
  },
  "damage-plus": {
    kind: "modifier",
    mana: 5,
    apply: (s) => {
      s.damageScale *= 1.5;
    },
  },
  "increase-lifetime": {
    kind: "modifier",
    mana: 40,
    apply: (s) => {
      s.durationScale *= 2;
    },
  },
  "reduce-lifetime": {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.durationScale *= 0.5;
    },
  },
  accelerate: {
    kind: "modifier",
    mana: 20,
    apply: (s) => {
      s.physics.thrust = (s.physics.thrust ?? 0) + 1.5;
      s.speedScale *= 1.35;
    },
  },
  decelerate: {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.physics.thrust = (s.physics.thrust ?? 0) - 1.5;
      s.speedScale *= 0.65;
    },
  },
  "anti-gravity": {
    kind: "modifier",
    mana: 15,
    apply: (s) => {
      s.physics.gravity = -0.6;
    },
  },
  gravity: {
    kind: "modifier",
    mana: 15,
    apply: (s) => {
      s.physics.gravity = 2.0;
    },
  },
  "fire-trail": {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.extraEmits.push({
        exit: "flow",
        weight: 0.25,
        effects: [heat(1)],
        radius: 0.8,
      });
    },
  },
  "water-trail": {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.extraEmits.push({
        exit: "flow",
        weight: 0.25,
        effects: [eff("liquid", 1)],
        radius: 0.8,
      });
    },
  },
  "oil-trail": {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.extraEmits.push({
        exit: "flow",
        weight: 0.25,
        effects: [eff("oil", 1)],
        radius: 0.8,
      });
    },
  },
  "acid-trail": {
    kind: "modifier",
    mana: 15,
    apply: (s) => {
      s.extraEmits.push({
        exit: "flow",
        weight: 0.25,
        effects: [eff("acid", 1)],
        radius: 0.85,
      });
    },
  },
  "poison-trail": {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.extraEmits.push({
        exit: "flow",
        weight: 0.25,
        effects: [eff("poison", 1)],
        radius: 0.8,
      });
    },
  },
  "damage-field": {
    kind: "modifier",
    mana: 25,
    apply: (s) => {
      s.extraEmits.push({
        exit: "flow",
        weight: 0.35,
        effects: [harm(0.75), heat(0.25)],
        radius: 2.2,
        falloff: 0.5,
      });
    },
  },
  "matter-eater": {
    kind: "modifier",
    mana: 60,
    apply: (s) => {
      s.physics.pierce = Math.max(s.physics.pierce ?? 0, 6);
      s.extraEmits.push({
        exit: "flow",
        weight: 0.35,
        effects: [harm(1)],
        radius: 1.2,
        falloff: 0,
      });
    },
  },
  "fireball-thrower": {
    kind: "modifier",
    mana: 100,
    apply: (s) => {
      s.extraUnits.push({
        exit: "flow",
        weight: 0.65,
        makeUnit: makeFireballThrowerUnit,
      });
    },
  },
  "freeze-charge": {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.extraEmits.push({
        exit: "match",
        weight: 0.3,
        effects: [frost(1)],
        radius: 1.4,
      });
    },
  },
  "electric-charge": {
    kind: "modifier",
    mana: 20,
    apply: (s) => {
      s.extraEmits.push({
        exit: "match",
        weight: 0.3,
        effects: [elec(1)],
        radius: 1.8,
      });
    },
  },
  explosive: {
    kind: "modifier",
    mana: 30,
    apply: (s) => {
      s.extraEmits.push({
        exit: "rest",
        weight: 0.35,
        effects: [harm(0.6), kin(0.4)],
        radius: 3.0,
        falloff: 1.5,
      });
    },
  },
  knockback: {
    kind: "modifier",
    mana: 5,
    apply: (s) => {
      s.extraEmits.push({
        exit: "match",
        weight: 0.25,
        effects: [kin(1)],
        radius: 1.5,
        dirMode: DIR_MODE.FORWARD,
      });
    },
  },
  "crit-on-wet": {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.extraUnits.push({
        exit: "match",
        weight: 0.5,
        makeUnit: () => makeSensorCritUnit(SENSOR_KIND.WET, [harm(0.7), elec(0.3)], 1.6, 10),
      });
    },
  },
  "crit-on-burning": {
    kind: "modifier",
    mana: 10,
    apply: (s) => {
      s.extraUnits.push({
        exit: "match",
        weight: 0.5,
        makeUnit: () => makeSensorCritUnit(SENSOR_KIND.BURNING, [harm(0.7), heat(0.3)], 1.8, 10),
      });
    },
  },
  drag: {
    kind: "modifier",
    mana: 5,
    apply: (s) => {
      s.speedScale *= 0.72;
      if (s.physics.pathMode === undefined) s.physics.pathMode = PATH_MODE.FLOATING;
    },
  },
  wave: {
    kind: "modifier",
    mana: 0,
    apply: (s) => {
      s.physics.pathMode = PATH_MODE.SPIRAL;
    },
  },
  orbit: {
    kind: "modifier",
    mana: 0,
    apply: (s) => {
      s.physics.pathMode = PATH_MODE.ORBIT;
      s.orbitSatellite = true;
    },
  },
  "ping-pong": {
    kind: "modifier",
    mana: 0,
    apply: (s) => {
      s.physics.pathMode = PATH_MODE.PING_PONG;
    },
  },
  spiral: {
    kind: "modifier",
    mana: 0,
    apply: (s) => {
      s.physics.pathMode = PATH_MODE.SPIRAL;
    },
  },

  // ---- Static Projectiles, Beams, Clouds & Materials (22) ----
  chainsaw: {
    kind: "static",
    mana: 1,
    makeSubgraph: () =>
      makeLeafEmitSubgraph([harm(0.7), kin(0.3)], {
        radius: 1.8,
        shape: SHAPE.CONE,
        falloff: 0.5,
        length: 1.8,
        dirMode: DIR_MODE.FORWARD,
      }),
  },
  "luminous-drill": {
    kind: "static",
    mana: 10,
    makeSubgraph: () =>
      makeLeafEmitSubgraph([harm(0.65), rad(0.2), kin(0.15)], {
        radius: 0.25,
        shape: SHAPE.LINE,
        length: 3.5,
        falloff: 0.4,
        dirMode: DIR_MODE.FORWARD,
      }),
  },
  "plasma-beam": {
    kind: "static",
    mana: 40,
    makeSubgraph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("mana", { name: "in" }),
        makeConceptNode("delay", "mana", "delay", delayParams({ duration: 0.2, radius: 0.5 })),
      ];
      const channels: V1ChannelDoc[] = [{ from: "in", to: "delay", weight: 1 }];
      appendEmitGroup(nodes, channels, "delay", "rest", [heat(0.5), harm(0.35), rad(0.15)], 1, "beam", {
        radius: 0.28,
        shape: SHAPE.LINE,
        length: 11,
        upkeepRate: 45,
        falloff: 0.3,
        dirMode: DIR_MODE.FORWARD,
      });
      return makeSubgraph(nodes, channels);
    },
  },
  "plasma-beam-cross": {
    kind: "static",
    mana: 65,
    makeSubgraph: () =>
      makePeriodicEmitSubgraph(0.12, 1.0, 2.4, [
        {
          prefix: "arm",
          weight: 1,
          effects: [heat(0.45), harm(0.4), rad(0.15)],
          radius: 0.24,
          shape: SHAPE.LINE,
          length: 7.5,
          falloff: 0.4,
        },
      ]),
  },
  "death-cross": {
    kind: "static",
    mana: 40,
    makeSubgraph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("mana", { name: "in" }),
        makeConceptNode(
          "warn",
          "radiance",
          "emit",
          emitParams({ radius: 0.9, upkeepRate: 12, falloff: 1 }),
        ),
        makeConceptNode("delay", "mana", "delay", delayParams({ duration: 0.75, radius: 1.0 })),
      ];
      const [wWarn, wDelay] = dyadicWeights([0.08, 0.92], 1);
      const channels: V1ChannelDoc[] = [
        { from: "in", to: "warn", weight: wWarn! },
        { from: "in", to: "delay", weight: wDelay! },
      ];
      const [wLine, wWall] = dyadicWeights([0.5, 0.5], 1);
      const crossEffects = [harm(0.6), kin(0.25), heat(0.15)];
      appendEmitGroup(nodes, channels, "delay", "rest", crossEffects, wLine!, "cross_line", {
        radius: 0.4,
        shape: SHAPE.LINE,
        length: 6.5,
        falloff: 0.5,
      });
      appendEmitGroup(nodes, channels, "delay", "rest", crossEffects, wWall!, "cross_wall", {
        radius: 0.5,
        shape: SHAPE.WALL,
        length: 6.5,
        falloff: 0.5,
      });
      return makeSubgraph(nodes, channels);
    },
  },
  "unstable-crystal": {
    kind: "static",
    mana: 20,
    makeSubgraph: () => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("mana", { name: "in" }),
        makeConceptNode(
          "sensor",
          "mana",
          "sensor",
          sensorParams({
            kind: SENSOR_KIND.PROXIMITY,
            radius: 3.2,
            threshold: 10,
            holdMode: 1,
            gain: 1,
          }),
        ),
      ];
      const channels: V1ChannelDoc[] = [{ from: "in", to: "sensor", weight: 1 }];
      appendEmitGroup(nodes, channels, "sensor", "match", [harm(0.55), kin(0.45)], 1, "boom_m", {
        radius: 3.8,
        falloff: 1.2,
      });
      appendEmitGroup(nodes, channels, "sensor", "rest", [harm(0.55), kin(0.45)], 1, "boom_r", {
        radius: 3.8,
        falloff: 1.2,
      });
      return makeSubgraph(nodes, channels);
    },
  },
  "rain-cloud": {
    kind: "static",
    mana: 20,
    makeSubgraph: () =>
      makePeriodicEmitSubgraph(0.4, 3.0, 0, [
        { prefix: "rain", weight: 1, effects: [eff("liquid", 1)], radius: 3.2, falloff: 0.5 },
      ]),
  },
  thundercloud: {
    kind: "static",
    mana: 50,
    makeSubgraph: () =>
      makePeriodicEmitSubgraph(0.75, 3.5, 0, [
        { prefix: "rain", weight: 0.4, effects: [eff("liquid", 1)], radius: 3.5, falloff: 0.5 },
        {
          prefix: "bolt",
          weight: 0.6,
          effects: [elec(0.75), kin(0.25)],
          radius: 0.4,
          shape: SHAPE.LINE,
          length: 5.5,
          falloff: 0.5,
        },
      ]),
  },
  nuke: {
    kind: "static",
    mana: 200,
    makeSubgraph: () => {
      const nodes: V1NodeDoc[] = [makeEntryNode("mana", { name: "in" })];
      const channels: V1ChannelDoc[] = [];
      const [wGrow, wWave, wFall] = dyadicWeights([0.35, 0.5, 0.15], 1);
      appendEmitGroup(nodes, channels, "in", "none", [heat(0.45), harm(0.35), kin(0.2)], wGrow!, "fireball", {
        radius: 2.5,
        growth: 4.5,
        upkeepRate: 40,
        falloff: 1,
      });
      appendEmitGroup(nodes, channels, "in", "none", [harm(0.45), kin(0.4), rad(0.15)], wWave!, "wave", {
        radius: 9.0,
        falloff: 1.5,
      });
      nodes.push(makeConceptNode("after", "mana", "delay", delayParams({ duration: 0.85, radius: 6.0 })));
      channels.push({ from: "in", to: "after", weight: wFall! });
      appendEmitGroup(nodes, channels, "after", "rest", [eff("granular", 0.6), heat(0.4)], 1, "fallout", {
        radius: 8.0,
        upkeepRate: 30,
        falloff: 0.5,
      });
      return makeSubgraph(nodes, channels);
    },
  },
  explosion: {
    kind: "static",
    mana: 80,
    makeSubgraph: () =>
      makeLeafEmitSubgraph([harm(0.5), kin(0.3), heat(0.2)], {
        radius: 4.0,
        falloff: 1.5,
      }),
  },
  "circle-of-fire": {
    kind: "static",
    mana: 20,
    makeSubgraph: () =>
      makeLeafEmitSubgraph([heat(1)], { radius: 3.0, upkeepRate: 25, falloff: 0 }),
  },
  "circle-of-acid": {
    kind: "static",
    mana: 40,
    makeSubgraph: () =>
      makeLeafEmitSubgraph([eff("acid", 1)], {
        radius: 1.5,
        growth: 2.5,
        upkeepRate: 30,
        falloff: 0.5,
      }),
  },
  "circle-of-stillness": {
    kind: "static",
    mana: 40,
    makeSubgraph: () =>
      makeLeafEmitSubgraph([frost(1)], { radius: 4.5, upkeepRate: 25, falloff: 0.5 }),
  },
  "summon-wall": {
    kind: "static",
    mana: 25,
    makeSubgraph: () =>
      makeLeafEmitSubgraph([eff("solid", 1)], {
        radius: 0.6,
        shape: SHAPE.WALL,
        length: 5.5,
        falloff: 0,
      }),
  },
  "expanding-sphere": {
    kind: "static",
    mana: 70,
    makeSubgraph: () =>
      makeLeafEmitSubgraph([kin(0.5), harm(0.5)], {
        radius: 0.5,
        growth: 8.0,
        upkeepRate: 30,
        falloff: 1,
      }),
  },
  "low-gravity-field": {
    kind: "static",
    mana: 30,
    makeSubgraph: () =>
      makeSubgraph(
        [
          makeEntryNode("mana", { name: "in" }),
          makeConceptNode(
            "mod",
            "mana",
            "modulate",
            modulateParams({
              kind: MOD_KIND.GRAVITY,
              radius: 4.0,
              strength: -0.4,
              upkeepRate: 18,
            }),
          ),
        ],
        [{ from: "in", to: "mod", weight: 1 }],
      ),
  },
  water: {
    kind: "static",
    mana: 10,
    makeSubgraph: () => makeLeafEmitSubgraph([eff("liquid", 1)], { radius: 1.2, upkeepRate: 30 }),
  },
  oil: {
    kind: "static",
    mana: 10,
    makeSubgraph: () => makeLeafEmitSubgraph([eff("oil", 1)], { radius: 1.2, upkeepRate: 30 }),
  },
  acid: {
    kind: "static",
    mana: 15,
    makeSubgraph: () => makeLeafEmitSubgraph([eff("acid", 1)], { radius: 1.2, upkeepRate: 30 }),
  },
  lava: {
    kind: "static",
    mana: 25,
    makeSubgraph: () => makeLeafEmitSubgraph([eff("lava", 1)], { radius: 1.8, upkeepRate: 35, falloff: 0.5 }),
  },
  "healing-circle": {
    kind: "static",
    mana: 30,
    makeSubgraph: () => makeLeafEmitSubgraph([eff("healing", 1)], { radius: 3.0, upkeepRate: 20, falloff: 0 }),
  },
  "summon-creature": {
    kind: "static",
    mana: 60,
    makeSubgraph: () => makeLeafEmitSubgraph([eff("creature", 1)], { radius: 1.0, falloff: 1 }),
  },

  // ---- Multicasts & Formations (9) ----
  double: { kind: "multicast", mana: 0, draws: 2 },
  triple: { kind: "multicast", mana: 2, draws: 3 },
  quadruple: { kind: "multicast", mana: 5, draws: 4 },
  "scatter-triple": { kind: "multicast", mana: 1, draws: 3, yaws: [-0.35, 0, 0.35] },
  "quadruple-scatter": { kind: "multicast", mana: 2, draws: 4, yaws: [-0.45, -0.15, 0.15, 0.45] },
  bifurcated: { kind: "multicast", mana: 1, draws: 1, yaws: [-0.32, 0.32] },
  "behind-your-back": { kind: "multicast", mana: 0, draws: 1, yaws: [0, Math.PI] },
  pentagon: { kind: "multicast", mana: 5, draws: 1, radialRing: true, yaws: [0, 0, 0, 0, 0] },
  hexagon: { kind: "multicast", mana: 8, draws: 1, radialRing: true, yaws: [0, 0, 0, 0, 0, 0] },

  // ---- Divide, Trigger Adders & Greek Copies (10) ----
  "divide-2": { kind: "divide", mana: 35, copies: 2 },
  "divide-3": { kind: "divide", mana: 50, copies: 3 },
  "divide-4": { kind: "divide", mana: 70, copies: 4 },
  "divide-10": { kind: "divide", mana: 200, copies: 10 },
  "add-trigger": { kind: "add-trigger", mana: 10, trigger: "contact" },
  "add-timer": { kind: "add-trigger", mana: 10, trigger: "timer" },
  "add-expiry": { kind: "add-trigger", mana: 10, trigger: "expire" },
  echo: { kind: "copy", mana: 30, which: "first" },
  mirror: { kind: "copy", mana: 30, which: "last" },
  tau: { kind: "copy", mana: 90, which: "next2" },
};

const CARD_ALIASES: Record<string, string> = {
  alpha: "echo",
  gamma: "mirror",
};

export const CARD_NAMES: readonly string[] = Object.keys(CARDS);

export const CARD_GROUPS: Record<string, string[]> = {
  projectile: Object.entries(CARDS)
    .filter(([, c]) => c.kind === "projectile")
    .map(([k]) => k),
  static: Object.entries(CARDS)
    .filter(([, c]) => c.kind === "static")
    .map(([k]) => k),
  modifier: Object.entries(CARDS)
    .filter(([, c]) => c.kind === "modifier")
    .map(([k]) => k),
  multicast: Object.entries(CARDS)
    .filter(([, c]) => c.kind === "multicast" || c.kind === "divide")
    .map(([k]) => k),
  trigger: Object.entries(CARDS)
    .filter(([, c]) => c.kind === "add-trigger" || c.kind === "copy")
    .map(([k]) => k),
};

/* ========================================================================= */
/* 2. v1.0 Deck-Wand Compiler -> Canonical `ogmr-graph/1.0.0`                */
/* ========================================================================= */

export interface CompileWandResult {
  graph: V1GraphDoc;
  summary: string;
  dropped: string[];
  mana: number;
  subgraphCount: number;
  instanceCount: number;
}

const wrapAngle = (a: number): number => {
  const w = Math.atan2(Math.sin(a), Math.cos(a));
  return Math.max(-3.1415, Math.min(3.1415, w));
};

function freshShot(): ShotState {
  return {
    speedScale: 1,
    durationScale: 1,
    damageScale: 1,
    physics: {},
    extraEmits: [],
    extraUnits: [],
    addTrigger: null,
    copies: 1,
    mana: 0,
    orbitSatellite: false,
    bounceMod: false,
    pierceMod: false,
  };
}

function cloneShot(s: ShotState): ShotState {
  return {
    speedScale: s.speedScale,
    durationScale: s.durationScale,
    damageScale: s.damageScale,
    physics: { ...s.physics },
    extraEmits: [...s.extraEmits],
    extraUnits: [...s.extraUnits],
    addTrigger: s.addTrigger,
    copies: s.copies,
    mana: s.mana,
    orbitSatellite: s.orbitSatellite,
    bounceMod: s.bounceMod,
    pierceMod: s.pierceMod,
  };
}

function cloneUnitWithYaw(u: CompiledUnit, yawOffset: number): CompiledUnit {
  const sub = structuredClone(u.subgraph);
  const projNode = sub.nodes?.find((n) => n.concept === "projectile");
  if (projNode && projNode.params && !Array.isArray(projNode.params)) {
    const curYaw = projNode.params.yaw ?? 0;
    projNode.params.yaw = wrapAngle(curYaw + yawOffset);
  }
  return {
    ...u,
    subgraph: sub,
    links: u.links.map((l) => ({ ...l })),
  };
}

/**
 * Compiles a linear Noita wand deck into a schema-valid `ogmr-graph/1.0.0`
 * document over `ogmr.sandbox.v1` with structural subgraph deduplication and
 * exact dyadic sub-Markov weights.
 */
export function compileWand(
  cards: readonly string[],
  spellsPerCast = 1,
): CompileWandResult {
  const deck: string[] = [];
  const dropped: string[] = [];
  for (const raw of cards) {
    const mapped = CARD_ALIASES[raw] ?? raw;
    if (CARDS[mapped]) deck.push(mapped);
    else dropped.push(raw);
  }

  let pos = 0;
  const draw = (): string | null => (pos < deck.length ? deck[pos++]! : null);

  const compileProjectile = (
    card: ProjectileCard,
    shot: ShotState,
    depth: number,
  ): CompiledUnit => {
    const physics: PhysicsSpec = { ...card.physics, ...shot.physics };
    const carrierMeasure: SandboxMeasureName = card.base.carrierMeasure ?? "mana";
    const speed = Math.min(120, Math.max(0.5, (card.base.speed ?? 24) * shot.speedScale));
    const fullDur = Math.min(30, Math.max(0.05, (card.base.duration ?? 1.2) * shot.durationScale));
    const trigger = card.trigger ?? shot.addTrigger;
    const isTimer = trigger === "timer";
    const isExpire = trigger === "expire";
    const carrierDur = isTimer ? Math.min(fullDur, 0.5) : fullDur;
    const copies = Math.min(24, Math.max(1, shot.copies));
    const baseCount = card.base.count ?? 1;
    const extraCountFactor = shot.copies > 24 ? Math.ceil(shot.copies / 24) : 1;
    const count = Math.min(16, baseCount * extraCountFactor);
    const spread = card.base.spread ?? (copies > 1 || count > 1 ? 0.15 : 0);
    const pierceCount = physics.pierce ?? 0;
    const bounceCount = physics.bounces ?? 0;
    const isMidFlight = pierceCount > 0 || bounceCount > 0;

    // Draw trigger payloads before assembling node edges so exit budgets are exact.
    const triggerPayloads: CompiledUnit[] = [];
    if (trigger) {
      const draws = card.payloadDraws ?? 1;
      for (let d = 0; d < draws; d++) {
        triggerPayloads.push(...drawUnit(freshShot(), depth + 1));
      }
    }

    const burstRadius = Math.min(
      20,
      Math.max(
        0.1,
        (card.radius ?? 1.0) *
          (shot.damageScale > 1 ? Math.min(1.8, Math.sqrt(shot.damageScale)) : 1),
      ),
    );

    type ExitEntry =
      | {
          kind: "emit";
          weight: number;
          effects: readonly EmitEffect[];
          radius: number;
          falloff?: number;
          dirMode?: number;
        }
      | { kind: "unit"; weight: number; target: CompiledUnit };

    // Collect contact-triggered effects/payloads (routed through standalone `contact`, NEVER `proj.MATCH`).
    const matchEntries: ExitEntry[] = [];
    const wantContactBurst =
      card.burstWhen === "contact" ||
      trigger === "contact" ||
      (bounceCount > 0 && shot.bounceMod) ||
      (pierceCount > 0 && shot.pierceMod);
    if (wantContactBurst) {
      matchEntries.push({
        kind: "emit",
        weight: trigger === "contact" && triggerPayloads.length > 0 ? 0.25 : 0.65,
        effects: card.burst,
        radius: burstRadius,
      });
    }
    for (const ex of shot.extraEmits) {
      if (ex.exit === "match") {
        matchEntries.push({
          kind: "emit",
          weight: ex.weight,
          effects: ex.effects,
          radius: ex.radius,
          falloff: ex.falloff,
          dirMode: ex.dirMode,
        });
      }
    }
    for (const eu of shot.extraUnits) {
      if (eu.exit === "match") {
        matchEntries.push({ kind: "unit", weight: eu.weight, target: eu.makeUnit() });
      }
    }
    if (trigger === "contact" && triggerPayloads.length > 0) {
      const share = 0.75 / triggerPayloads.length;
      for (const p of triggerPayloads) {
        matchEntries.push({ kind: "unit", weight: share, target: p });
      }
    }

    const hasMidFlightContact = matchEntries.length > 0 && isMidFlight;
    const hasImpactContact = matchEntries.length > 0 && !isMidFlight;
    const hasExpireContact = isExpire && !hasImpactContact;

    const nodes: V1NodeDoc[] = [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "proj",
        carrierMeasure,
        "projectile",
        projectileParams({
          speed,
          upkeepRate:
            card.base.upkeepRate ??
            (card.trail ||
            hasMidFlightContact ||
            shot.extraEmits.some((e) => e.exit === "flow") ||
            shot.orbitSatellite
              ? 14
              : 6),
          duration: carrierDur,
          gravity: physics.gravity ?? 0.1,
          radius: card.base.radius ?? 0.1,
          pierce: pierceCount,
          bounce: bounceCount,
          homing: physics.homing ?? 0,
          yaw: card.base.yaw ?? 0,
          pitch: card.base.pitch ?? 0,
          pathMode: physics.pathMode ?? PATH_MODE.BALLISTIC,
          count,
          spread,
        }),
      ),
    ];
    const channels: V1ChannelDoc[] = [{ from: "in", to: "proj", weight: 1 }];
    const links: CompiledLink[] = [];

    // ---- 1. FLOW exit allocation (trails + orbit + throwers + mid-flight contact(PIERCE|BOUNCE)) ----
    type FlowEntry =
      | { kind: "emit"; weight: number; effects: readonly EmitEffect[]; radius: number; falloff?: number }
      | { kind: "orbit"; weight: number }
      | { kind: "contact"; weight: number }
      | { kind: "unit"; weight: number; target: CompiledUnit };
    const flowEntries: FlowEntry[] = [];
    if (card.trail && card.trail.length > 0) {
      flowEntries.push({
        kind: "emit",
        weight: 0.25,
        effects: card.trail,
        radius: card.trailRadius ?? 0.85,
      });
    }
    for (const ex of shot.extraEmits) {
      if (ex.exit === "flow") {
        flowEntries.push({
          kind: "emit",
          weight: ex.weight,
          effects: ex.effects,
          radius: ex.radius,
          falloff: ex.falloff,
        });
      }
    }
    if (shot.orbitSatellite) {
      flowEntries.push({ kind: "orbit", weight: 0.35 });
    }
    for (const eu of shot.extraUnits) {
      if (eu.exit === "flow") {
        flowEntries.push({ kind: "unit", weight: eu.weight, target: eu.makeUnit() });
      }
    }
    if (hasMidFlightContact) {
      flowEntries.push({ kind: "contact", weight: 0.55 });
    }

    if (flowEntries.length > 0) {
      const flowBudget = Math.min(0.85, flowEntries.reduce((a, e) => a + e.weight, 0));
      const fWeights = dyadicWeights(
        flowEntries.map((e) => e.weight),
        flowBudget,
      );
      for (let i = 0; i < flowEntries.length; i++) {
        const fe = flowEntries[i]!;
        const fw = fWeights[i]!;
        if (fw <= 0) continue;
        if (fe.kind === "emit") {
          appendEmitGroup(nodes, channels, "proj", "flow", fe.effects, fw, `trail_${i}`, {
            radius: fe.radius,
            falloff: fe.falloff ?? 1,
          });
        } else if (fe.kind === "orbit") {
          nodes.push(
            makeConceptNode(
              `orbit_${i}`,
              "mana",
              "periodic",
              periodicParams({ rate: 28, cooldown: 0.25, radius: 1.8, sweepRate: 4.0, orbitMode: 1 }),
            ),
          );
          channels.push({ from: "proj", to: `orbit_${i}`, exit: "flow", weight: fw });
          appendEmitGroup(nodes, channels, `orbit_${i}`, "match", card.burst, 1, `orbit_m_${i}`, {
            radius: Math.max(0.7, burstRadius * 0.8),
          });
          appendEmitGroup(nodes, channels, `orbit_${i}`, "rest", card.burst, 1, `orbit_r_${i}`, {
            radius: Math.max(0.7, burstRadius * 0.8),
          });
        } else if (fe.kind === "contact") {
          const contactMode = pierceCount > 0 ? CONTACT_MODE.PIERCE : CONTACT_MODE.BOUNCE;
          nodes.push(
            makeConceptNode(
              "contact",
              carrierMeasure,
              "contact",
              contactParams({ mode: contactMode, gain: 1 }),
            ),
          );
          channels.push({ from: "proj", to: "contact", exit: "flow", weight: fw });
        } else {
          links.push({ srcNode: "proj", exit: "flow", weight: fw, target: fe.target });
        }
      }
    }

    // Wire mid-flight contact MATCH exits (`contact(PIERCE|BOUNCE) --MATCH--> ...`)
    if (hasMidFlightContact) {
      const mWeights = dyadicWeights(
        matchEntries.map((e) => e.weight),
        1,
      );
      for (let i = 0; i < matchEntries.length; i++) {
        const me = matchEntries[i]!;
        const mw = mWeights[i]!;
        if (mw <= 0) continue;
        if (me.kind === "emit") {
          appendEmitGroup(nodes, channels, "contact", "match", me.effects, mw, `hit_${i}`, {
            radius: me.radius,
            falloff: me.falloff ?? 1,
            dirMode: me.dirMode ?? DIR_MODE.RADIAL,
          });
        } else {
          links.push({ srcNode: "contact", exit: "match", weight: mw, target: me.target });
        }
      }
    }

    // ---- 2. REST exit allocation (decoupled contact(IMPACT|EXPIRE) or direct plain REST) ----
    type RestEntry = ExitEntry | { kind: "self-loop"; weight: number };

    if (hasImpactContact) {
      // Terminal impact trigger: `proj --REST(1)--> contact(IMPACT, gain=1) --MATCH/REST--> ...`
      nodes.push(
        makeConceptNode(
          "contact",
          carrierMeasure,
          "contact",
          contactParams({ mode: CONTACT_MODE.IMPACT, gain: 1 }),
        ),
      );
      channels.push({ from: "proj", to: "contact", exit: "rest", weight: 1 });

      const mWeights = dyadicWeights(
        matchEntries.map((e) => e.weight),
        1,
      );
      for (let i = 0; i < matchEntries.length; i++) {
        const me = matchEntries[i]!;
        const mw = mWeights[i]!;
        if (mw <= 0) continue;
        if (me.kind === "emit") {
          appendEmitGroup(nodes, channels, "contact", "match", me.effects, mw, `hit_${i}`, {
            radius: me.radius,
            falloff: me.falloff ?? 1,
            dirMode: me.dirMode ?? DIR_MODE.RADIAL,
          });
        } else {
          links.push({ srcNode: "contact", exit: "match", weight: mw, target: me.target });
        }
      }

      const restEntries: ExitEntry[] = [];
      const restPayloads =
        (isExpire || isTimer) && triggerPayloads.length > 0 ? triggerPayloads : [];
      restEntries.push({
        kind: "emit",
        weight: restPayloads.length > 0 ? 0.2 : 0.65,
        effects: card.burst,
        radius: burstRadius,
      });
      for (const ex of shot.extraEmits) {
        if (ex.exit === "rest") {
          restEntries.push({
            kind: "emit",
            weight: ex.weight,
            effects: ex.effects,
            radius: ex.radius,
            falloff: ex.falloff,
            dirMode: ex.dirMode,
          });
        }
      }
      for (const eu of shot.extraUnits) {
        if (eu.exit === "rest") {
          restEntries.push({ kind: "unit", weight: eu.weight, target: eu.makeUnit() });
        }
      }
      if (restPayloads.length > 0) {
        const share = (isTimer ? 0.6 : 0.8) / restPayloads.length;
        for (const p of restPayloads) {
          restEntries.push({ kind: "unit", weight: share, target: p });
        }
      }
      if (isTimer && fullDur > carrierDur + 0.05) {
        const contSub = makeBoltSubgraph({
          carrierMeasure,
          speed,
          duration: Math.max(0.1, fullDur - carrierDur),
          gravity: physics.gravity ?? 0.1,
          radius: card.base.radius ?? 0.1,
          pierce: pierceCount,
          bounce: bounceCount,
          homing: physics.homing ?? 0,
          yaw: card.base.yaw ?? 0,
          pitch: card.base.pitch ?? 0,
          pathMode: physics.pathMode ?? PATH_MODE.BALLISTIC,
          endBurst: { effects: card.burst, radius: burstRadius },
        });
        restEntries.push({
          kind: "unit",
          weight: 0.2,
          target: {
            subgraph: contSub,
            entryNode: "in",
            exitNode: "proj",
            mana: card.mana * 0.3,
            copies: 1,
            links: [],
          },
        });
      }

      const rWeights = dyadicWeights(
        restEntries.map((e) => e.weight),
        1,
      );
      for (let i = 0; i < restEntries.length; i++) {
        const re = restEntries[i]!;
        const rw = rWeights[i]!;
        if (rw <= 0) continue;
        if (re.kind === "emit") {
          appendEmitGroup(nodes, channels, "contact", "rest", re.effects, rw, `burst_${i}`, {
            radius: re.radius,
            falloff: re.falloff ?? 1,
            dirMode: re.dirMode ?? DIR_MODE.RADIAL,
          });
        } else {
          links.push({ srcNode: "contact", exit: "rest", weight: rw, target: re.target });
        }
      }
    } else if (hasExpireContact) {
      // Expiry trigger: `proj --REST(1)--> contact(EXPIRE, gain=1) --MATCH--> payload(s)`
      const expireNode = hasMidFlightContact ? "contact_expire" : "contact";
      nodes.push(
        makeConceptNode(
          expireNode,
          carrierMeasure,
          "contact",
          contactParams({ mode: CONTACT_MODE.EXPIRE, gain: 1 }),
        ),
      );
      channels.push({ from: "proj", to: expireNode, exit: "rest", weight: 1 });

      const expireMatchEntries: ExitEntry[] = [];
      if (triggerPayloads.length > 0) {
        expireMatchEntries.push({
          kind: "emit",
          weight: 0.2,
          effects: card.burst,
          radius: burstRadius,
        });
        const share = 0.8 / triggerPayloads.length;
        for (const p of triggerPayloads) {
          expireMatchEntries.push({ kind: "unit", weight: share, target: p });
        }
      } else {
        expireMatchEntries.push({
          kind: "emit",
          weight: 0.65,
          effects: card.burst,
          radius: burstRadius,
        });
      }
      for (const ex of shot.extraEmits) {
        if (ex.exit === "rest") {
          expireMatchEntries.push({
            kind: "emit",
            weight: ex.weight,
            effects: ex.effects,
            radius: ex.radius,
            falloff: ex.falloff,
            dirMode: ex.dirMode,
          });
        }
      }
      for (const eu of shot.extraUnits) {
        if (eu.exit === "rest") {
          expireMatchEntries.push({ kind: "unit", weight: eu.weight, target: eu.makeUnit() });
        }
      }

      const emWeights = dyadicWeights(
        expireMatchEntries.map((e) => e.weight),
        1,
      );
      for (let i = 0; i < expireMatchEntries.length; i++) {
        const ee = expireMatchEntries[i]!;
        const ew = emWeights[i]!;
        if (ew <= 0) continue;
        if (ee.kind === "emit") {
          appendEmitGroup(nodes, channels, expireNode, "match", ee.effects, ew, `exp_m_${i}`, {
            radius: ee.radius,
            falloff: ee.falloff ?? 1,
            dirMode: ee.dirMode ?? DIR_MODE.RADIAL,
          });
        } else {
          links.push({ srcNode: expireNode, exit: "match", weight: ew, target: ee.target });
        }
      }

      // Fallback burst on early non-expiry impact (`contact(EXPIRE) --REST--> burst`)
      appendEmitGroup(nodes, channels, expireNode, "rest", card.burst, 1, "exp_r", {
        radius: burstRadius,
        falloff: 1,
        dirMode: DIR_MODE.RADIAL,
      });
    } else {
      // Plain bolt or mid-flight piercing/bouncing bolt: `proj --REST-->` directly (0% MatchSpill)
      const restEntries: RestEntry[] = [];
      const enablePierceLoop = pierceCount > 0 && !isTimer;
      if (enablePierceLoop) {
        restEntries.push({ kind: "self-loop", weight: 0.75 });
      }
      const timerPayloads = isTimer && triggerPayloads.length > 0 ? triggerPayloads : [];
      restEntries.push({
        kind: "emit",
        weight: timerPayloads.length > 0 ? 0.2 : 0.65,
        effects: card.burst,
        radius: burstRadius,
      });
      for (const ex of shot.extraEmits) {
        if (ex.exit === "rest") {
          restEntries.push({
            kind: "emit",
            weight: ex.weight,
            effects: ex.effects,
            radius: ex.radius,
            falloff: ex.falloff,
            dirMode: ex.dirMode,
          });
        }
      }
      for (const eu of shot.extraUnits) {
        if (eu.exit === "rest") {
          restEntries.push({ kind: "unit", weight: eu.weight, target: eu.makeUnit() });
        }
      }
      if (timerPayloads.length > 0) {
        const share = 0.6 / timerPayloads.length;
        for (const p of timerPayloads) {
          restEntries.push({ kind: "unit", weight: share, target: p });
        }
      }
      if (isTimer && fullDur > carrierDur + 0.05) {
        const contSub = makeBoltSubgraph({
          carrierMeasure,
          speed,
          duration: Math.max(0.1, fullDur - carrierDur),
          gravity: physics.gravity ?? 0.1,
          radius: card.base.radius ?? 0.1,
          pierce: pierceCount,
          bounce: bounceCount,
          homing: physics.homing ?? 0,
          yaw: card.base.yaw ?? 0,
          pitch: card.base.pitch ?? 0,
          pathMode: physics.pathMode ?? PATH_MODE.BALLISTIC,
          endBurst: { effects: card.burst, radius: burstRadius },
        });
        restEntries.push({
          kind: "unit",
          weight: 0.2,
          target: {
            subgraph: contSub,
            entryNode: "in",
            exitNode: "proj",
            mana: card.mana * 0.3,
            copies: 1,
            links: [],
          },
        });
      }

      const rWeights = dyadicWeights(
        restEntries.map((e) => e.weight),
        1,
      );
      for (let i = 0; i < restEntries.length; i++) {
        const re = restEntries[i]!;
        const rw = rWeights[i]!;
        if (rw <= 0) continue;
        if (re.kind === "self-loop") {
          channels.push({ from: "proj", to: "proj", exit: "rest", weight: rw });
        } else if (re.kind === "emit") {
          appendEmitGroup(nodes, channels, "proj", "rest", re.effects, rw, `burst_${i}`, {
            radius: re.radius,
            falloff: re.falloff ?? 1,
            dirMode: re.dirMode ?? DIR_MODE.RADIAL,
          });
        } else {
          links.push({ srcNode: "proj", exit: "rest", weight: rw, target: re.target });
        }
      }
    }

    return {
      subgraph: makeSubgraph(nodes, channels),
      entryNode: "in",
      exitNode: "proj",
      mana: card.mana * shot.damageScale + shot.mana,
      copies,
      links,
    };
  };

  const resolveCard = (card: Card, shot: ShotState, depth: number): CompiledUnit[] => {
    switch (card.kind) {
      case "modifier":
        card.apply(shot);
        shot.mana += card.mana;
        return drawUnit(shot, depth + 1);
      case "add-trigger":
        shot.addTrigger = card.trigger;
        shot.mana += card.mana;
        return drawUnit(shot, depth + 1);
      case "divide":
        shot.copies = Math.min(64, shot.copies * card.copies);
        shot.mana += card.mana;
        return drawUnit(shot, depth + 1);
      case "multicast": {
        const out: CompiledUnit[] = [];
        const yaws = card.yaws ?? [];
        const draws = yaws.length > 0 && card.draws === 1 ? 1 : card.draws;
        for (let k = 0; k < draws; k++) {
          out.push(...drawUnit(cloneShot(shot), depth + 1));
        }
        if (yaws.length > 0 && card.draws === 1 && out[0]) {
          const first = out[0];
          const formed = yaws.map((yaw, k) =>
            cloneUnitWithYaw(
              first,
              card.radialRing ? wrapAngle((2 * Math.PI * k) / yaws.length) : yaw,
            ),
          );
          const perMana = (first.mana + card.mana) / formed.length;
          return formed.map((u) => ({ ...u, mana: perMana }));
        }
        if (yaws.length > 0) {
          for (let k = 0; k < out.length; k++) {
            out[k] = cloneUnitWithYaw(out[k]!, yaws[k] ?? 0);
          }
        }
        const addMana = card.mana / Math.max(1, out.length);
        for (const u of out) u.mana += addMana;
        return out;
      }
      case "static": {
        const sub = card.makeSubgraph();
        const exitNode =
          sub.nodes?.find((n) => typeof n.concept === "string")?.name ?? "in";
        return [
          {
            subgraph: sub,
            entryNode: "in",
            exitNode,
            mana: card.mana + shot.mana,
            copies: Math.min(16, Math.max(1, shot.copies)),
            links: [],
          },
        ];
      }
      case "projectile":
        return [compileProjectile(card, shot, depth)];
      case "copy":
        return [];
    }
  };

  const drawUnit = (shot: ShotState, depth = 0): CompiledUnit[] => {
    if (depth > 14) return [];
    const name = draw();
    if (!name) return [];
    const card = CARDS[name]!;
    if (card.kind === "copy") {
      if (card.which === "next2") {
        const out: CompiledUnit[] = [];
        for (let k = 0; k < 2 && pos + k < deck.length; k++) {
          const targetName = deck[pos + k]!;
          const tc = CARDS[targetName];
          if (tc && tc.kind !== "copy") {
            out.push(...resolveCard(tc, cloneShot(shot), depth + 1));
          }
        }
        const share = card.mana / Math.max(1, out.length);
        for (const u of out) u.mana += share;
        return out;
      }
      const targetName =
        card.which === "first"
          ? deck.find((c) => CARDS[c]?.kind !== "copy")
          : [...deck].reverse().find((c) => CARDS[c]?.kind !== "copy");
      if (!targetName) return [];
      shot.mana += card.mana;
      return resolveCard(CARDS[targetName]!, shot, depth + 1);
    }
    return resolveCard(card, shot, depth);
  };

  const roots: CompiledUnit[] = [];
  const casts = Math.max(1, Math.floor(spellsPerCast));
  for (let c = 0; c < casts; c++) {
    roots.push(...drawUnit(freshShot(), 0));
  }

  // Graceful fallback if only modifiers or unknown cards were passed.
  if (roots.length === 0) {
    roots.push(compileProjectile(CARDS.spark as ProjectileCard, freshShot(), 0));
  }

  const subtreeMana = (u: CompiledUnit): number =>
    u.mana * u.copies + u.links.reduce((acc, l) => acc + subtreeMana(l.target), 0);
  const totalMana = Math.round(roots.reduce((acc, u) => acc + subtreeMana(u), 0));
  const wandId = `wand:${deck.join("+") || "default"}`;

  // Fast path: a single unlinked single-copy spell emits a clean direct `ogmr-graph/1.0.0`
  // with top-level `nodes` and `channels` (no fake wrapper subgraph/instance).
  if (roots.length === 1 && roots[0]!.copies === 1 && roots[0]!.links.length === 0) {
    const sole = roots[0]!;
    const nodeCount = sole.subgraph.nodes?.length ?? 0;
    const graph = singleSubgraphToGraph(sole.subgraph, {
      id: wandId,
      doc: `Noita wand deck [${cards.join(", ")}] (direct graph, ${nodeCount} nodes, ${totalMana} mana)`,
    });
    const summary =
      `${deck.length} card${deck.length === 1 ? "" : "s"} -> ` +
      `direct graph (${nodeCount} nodes), ` +
      `${totalMana} mana` +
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

  // ---- Flatten CompiledUnit tree into deduplicated `subgraphs`, optional glue `nodes`, `instances`, `channels` ----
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
  ): { instNames: string[]; entryNode: string } => {
    const subKey = internSubgraph(unit.subgraph, hint);
    const instNames: string[] = [];
    for (let c = 0; c < unit.copies; c++) {
      const name = `u_${nextInstIdx++}`;
      instances.push({ graph: subKey, name });
      instNames.push(name);
    }

    // Group outgoing links by (srcNode, exit) so weights across multi-copy targets stay strictly <= link.weight
    const bySlot = new Map<string, { srcNode: string; exit: "flow" | "match" | "rest"; links: CompiledLink[] }>();
    for (const l of unit.links) {
      const slotKey = `${l.srcNode}|${l.exit}`;
      let slot = bySlot.get(slotKey);
      if (!slot) {
        slot = { srcNode: l.srcNode, exit: l.exit, links: [] };
        bySlot.set(slotKey, slot);
      }
      slot.links.push(l);
    }

    for (const { srcNode, exit, links: exitLinks } of bySlot.values()) {
      // Emit each target subtree once and share across this unit's carrier copies.
      const resolvedTargets: Array<{
        instNames: string[];
        entryNode: string;
        weight: number;
      }> = [];
      for (let i = 0; i < exitLinks.length; i++) {
        const l = exitLinks[i]!;
        const child = emitUnit(l.target, `${hint}_${exit}`);
        resolvedTargets.push({ ...child, weight: l.weight });
      }

      for (const srcInst of instNames) {
        for (const rt of resolvedTargets) {
          const perTargetInstW = dyadicShare(rt.weight, rt.instNames.length);
          if (perTargetInstW <= 0) continue;
          for (const dstInst of rt.instNames) {
            graphChannels.push({
              from: instEnd(srcInst, srcNode),
              to: instEnd(dstInst, rt.entryNode),
              exit,
              weight: perTargetInstW,
            });
          }
        }
      }
    }

    return { instNames, entryNode: unit.entryNode };
  };

  const topEntries: Array<{ instName: string; entryNode: string }> = [];
  for (let i = 0; i < roots.length; i++) {
    const emitted = emitUnit(roots[i]!, "spell");
    for (const instName of emitted.instNames) {
      topEntries.push({ instName, entryNode: emitted.entryNode });
    }
  }

  // Fan out multiple top-level shots from a direct local glue `in` node using exact dyadic shares.
  let rootNodes: V1NodeDoc[] | undefined;
  if (topEntries.length > 1) {
    rootNodes = [makeEntryNode("mana", { name: "in" })];
    const share = dyadicShare(1, topEntries.length);
    const fanoutChannels: V1ChannelDoc[] = topEntries.map((te) => ({
      from: "in",
      to: instEnd(te.instName, te.entryNode),
      weight: share,
    }));
    graphChannels.unshift(...fanoutChannels);
  }

  const subgraphCount = Object.keys(subgraphs).length;
  const instanceCount = instances.length;

  const graph = multiInstanceGraph({
    subgraphs,
    nodes: rootNodes,
    instances,
    channels: graphChannels,
    id: wandId,
    doc: `Noita wand deck [${cards.join(", ")}] (${subgraphCount} subgraphs, ${instanceCount} instances, ${totalMana} mana)`,
  });

  const summary =
    `${deck.length} card${deck.length === 1 ? "" : "s"} -> ` +
    `${subgraphCount} subgraph${subgraphCount === 1 ? "" : "s"}, ` +
    `${instanceCount} instance${instanceCount === 1 ? "" : "s"}, ` +
    `${totalMana} mana` +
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
