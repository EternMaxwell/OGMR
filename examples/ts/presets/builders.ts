/**
 * Declarative OGMR v1.0.0 `ogmr-graph/1.0.0` builders covering all 17 Noita
 * catalog archetypes, Gallery showcases, Composed multi-instance topologies,
 * and native 0D Social / Occult graph spells.
 *
 * Every builder emits strict Draft 2020-12 schema-valid JSON backed by exact
 * dyadic sub-Markov weights (`2^-50` grid) so every generated graph compiles
 * cleanly through `GraphBuilder.loadJson()` on `ogmr.dll`.
 */
import {
  CONTACT_MODE,
  DIR_MODE,
  MOD_KIND,
  PATH_MODE,
  SANDBOX_LEXICON_NAME,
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
  type DelayParamInput,
  type EmitParamInput,
  type ModulateParamInput,
  type PeriodicParamInput,
  type ProjectileParamInput,
  type SandboxConceptName,
  type SandboxMeasureName,
  type SensorParamInput,
  type ThreadParamInput,
} from "./lexicon.ts";
import type {
  V1ChannelDoc,
  V1EndpointDoc,
  V1ExitKind,
  V1GraphDoc,
  V1InstanceDoc,
  V1LocalRef,
  V1NodeDoc,
  V1SubgraphDoc,
} from "./types.ts";

/* ========================================================================= */
/* 1. Exact Dyadic Weight Arithmetic (Sub-Markov Exact-Rational Safe)        */
/* ========================================================================= */

const DYADIC_SCALE = 1125899906842624; // 2^50 (exact integer < 2^53)

/**
 * Splits `budget` equally into `count` exact IEEE-754 dyadic weights on the
 * `2^-50` grid so `count * w <= budget` holds in exact rational arithmetic
 * under Core's sub-Markovian validator for every `count >= 1`.
 */
export function dyadicShare(budget: number, count: number): number {
  if (!Number.isFinite(budget) || budget <= 0 || count <= 0) return 0;
  const clamped = Math.min(1, budget);
  const n = Math.floor(count);
  if (n <= 0) return 0;
  return Math.floor((clamped * DYADIC_SCALE) / n) / DYADIC_SCALE;
}

/**
 * Normalizes an arbitrary positive weight array onto the exact `2^-50` dyadic
 * grid so the exact rational sum of all returned weights is guaranteed
 * `<= budget <= 1`.
 */
export function dyadicWeights(weights: readonly number[], budget = 1): number[] {
  if (weights.length === 0) return [];
  const clampedBudget = !Number.isFinite(budget) ? 0 : Math.max(0, Math.min(1, budget));
  const budgetUnits = Math.floor(clampedBudget * DYADIC_SCALE);
  if (budgetUnits <= 0) return weights.map(() => 0);

  let rawSum = 0;
  for (const w of weights) {
    if (Number.isFinite(w) && w > 0) rawSum += w;
  }
  if (rawSum <= 0) return weights.map(() => 0);

  let totalUnits = 0;
  const units = weights.map((raw) => {
    const w = Number.isFinite(raw) && raw > 0 ? raw : 0;
    const u = Math.floor((w / rawSum) * budgetUnits);
    totalUnits += u;
    return u;
  });

  while (totalUnits > budgetUnits) {
    let bestIdx = 0;
    for (let i = 1; i < units.length; i++) {
      if (units[i]! > units[bestIdx]!) bestIdx = i;
    }
    if (units[bestIdx]! <= 0) break;
    units[bestIdx]!--;
    totalUnits--;
  }

  return units.map((u) => u / DYADIC_SCALE);
}

/**
 * Splits `totalBudget` into two exact dyadic weights `[first, remainder]`
 * satisfying `first + remainder <= totalBudget <= 1` in exact rationals.
 */
export function dyadicBudgetPair(firstShare: number, totalBudget = 1): [number, number] {
  const clampedTotal = Math.max(0, Math.min(1, Number.isFinite(totalBudget) ? totalBudget : 1));
  const totalUnits = Math.floor(clampedTotal * DYADIC_SCALE);
  const clampedFirst = Math.max(0, Math.min(clampedTotal, Number.isFinite(firstShare) ? firstShare : 0));
  const firstUnits = Math.min(totalUnits, Math.floor(clampedFirst * DYADIC_SCALE));
  const remUnits = totalUnits - firstUnits;
  return [firstUnits / DYADIC_SCALE, remUnits / DYADIC_SCALE];
}

/* ========================================================================= */
/* 2. Core Subgraph & Graph Document Constructors                            */
/* ========================================================================= */

export interface GraphDocMeta {
  id?: string;
  doc?: string;
  lexicon?: string;
}

export interface CompositeSubgraphSpec {
  id?: string;
  doc?: string;
  subgraphs?: Record<string, V1SubgraphDoc>;
  nodes?: V1NodeDoc[];
  instances?: V1InstanceDoc[];
  channels?: V1ChannelDoc[];
}

export interface MultiInstanceGraphSpec extends GraphDocMeta {
  subgraphs: Record<string, V1SubgraphDoc>;
  nodes?: V1NodeDoc[];
  instances: V1InstanceDoc[];
  channels?: V1ChannelDoc[];
}

export interface EmitEffect extends EmitParamInput {
  measure: SandboxMeasureName;
  weight?: number;
}

/** Convenience helper for an `EmitEffect` entry. */
export function eff(
  measure: SandboxMeasureName,
  weight = 1,
  opts?: EmitParamInput,
): EmitEffect {
  return { measure, weight, ...opts };
}

/** Convenience helper for negative cohesion (structural / HP damage). */
export function harmEff(weight = 1, opts?: EmitParamInput): EmitEffect {
  return { measure: "cohesion", weight, sign: -1, ...opts };
}

/** Creates an instance-qualified channel endpoint `{ instance, node }`. */
export function instEnd(instance: V1LocalRef, node: V1LocalRef): V1EndpointDoc {
  return { instance, node };
}

/** Type guard distinguishing a `V1SubgraphDoc` from option records and effect arrays. */
export function isSubgraphDoc(x: unknown): x is V1SubgraphDoc {
  return (
    !Array.isArray(x) &&
    typeof x === "object" &&
    x !== null &&
    (("nodes" in x && Array.isArray((x as V1SubgraphDoc).nodes)) ||
      ("instances" in x && Array.isArray((x as V1SubgraphDoc).instances)))
  );
}

/** Creates a conceptless entry, router, or LIF node (no `params` key). */
export function makeEntryNode(
  measure: SandboxMeasureName,
  opts?: { name?: string; threshold?: number; leak?: number },
): V1NodeDoc {
  const node: V1NodeDoc = { measure };
  if (opts?.name) node.name = opts.name;
  if (opts?.threshold !== undefined && opts.threshold > 0) node.threshold = opts.threshold;
  if (opts?.leak !== undefined && opts.leak > 0) node.leak = opts.leak;
  return node;
}

/** Creates a bounded concept node with named parameters. */
export function makeConceptNode(
  name: string,
  measure: SandboxMeasureName,
  concept: SandboxConceptName,
  params: Record<string, number>,
  opts?: { threshold?: number; leak?: number },
): V1NodeDoc {
  const node: V1NodeDoc = { name, measure, concept, params };
  if (opts?.threshold !== undefined && opts.threshold > 0) node.threshold = opts.threshold;
  if (opts?.leak !== undefined && opts.leak > 0) node.leak = opts.leak;
  return node;
}

/**
 * Creates a clean inline reusable `V1SubgraphDoc` omitting redundant inner
 * `format` and `lexicon` metadata (Choice 2A).
 */
export function makeSubgraph(
  nodes: V1NodeDoc[],
  channels?: V1ChannelDoc[],
  meta?: GraphDocMeta,
): V1SubgraphDoc {
  const sub: V1SubgraphDoc = { nodes };
  if (meta?.id) sub.id = meta.id;
  if (meta?.doc) sub.doc = meta.doc;
  if (channels && channels.length > 0) sub.channels = channels;
  return sub;
}

/**
 * Creates a composite inline `V1SubgraphDoc` combining optional nested
 * `subgraphs`, direct local `nodes`, child `instances`, and symmetric
 * `channels`, omitting redundant inner `format` and `lexicon` (Choice 2A).
 */
export function makeCompositeSubgraph(spec: CompositeSubgraphSpec): V1SubgraphDoc {
  const sub: V1SubgraphDoc = {};
  if (spec.id) sub.id = spec.id;
  if (spec.doc) sub.doc = spec.doc;
  if (spec.subgraphs && Object.keys(spec.subgraphs).length > 0) sub.subgraphs = spec.subgraphs;
  if (spec.nodes && spec.nodes.length > 0) sub.nodes = spec.nodes;
  if (spec.instances && spec.instances.length > 0) sub.instances = spec.instances;
  if (spec.channels && spec.channels.length > 0) sub.channels = spec.channels;
  return sub;
}

/**
 * Builds a clean direct root `ogmr-graph/1.0.0` document with top-level
 * `nodes` and `channels` (no wrapper subgraph or instance).
 */
export function directGraph(
  nodes: V1NodeDoc[],
  channels?: V1ChannelDoc[],
  meta?: GraphDocMeta,
): V1GraphDoc {
  const doc: V1GraphDoc = {
    format: "ogmr-graph/1.0.0",
    lexicon: meta?.lexicon ?? SANDBOX_LEXICON_NAME,
    nodes,
  };
  if (meta?.id) doc.id = meta.id;
  if (meta?.doc) doc.doc = meta.doc;
  if (channels && channels.length > 0) doc.channels = channels;
  return doc;
}

/**
 * Promotes a `V1SubgraphDoc` directly into a standalone root `ogmr-graph/1.0.0`
 * document without adding a fake wrapper subgraph or instance.
 */
export function singleSubgraphToGraph(
  sub: V1SubgraphDoc,
  meta?: GraphDocMeta,
): V1GraphDoc {
  const doc: V1GraphDoc = {
    format: "ogmr-graph/1.0.0",
    lexicon: meta?.lexicon ?? sub.lexicon ?? SANDBOX_LEXICON_NAME,
  };
  const id = meta?.id ?? sub.id;
  const docStr = meta?.doc ?? sub.doc;
  if (id) doc.id = id;
  if (docStr) doc.doc = docStr;
  if (sub.subgraphs && Object.keys(sub.subgraphs).length > 0) doc.subgraphs = sub.subgraphs;
  if (sub.nodes && sub.nodes.length > 0) doc.nodes = sub.nodes;
  if (sub.instances && sub.instances.length > 0) doc.instances = sub.instances;
  if (sub.channels && sub.channels.length > 0) doc.channels = sub.channels;
  return doc;
}

/**
 * Assembles a multi-instance `ogmr-graph/1.0.0` document supporting recursive
 * inline `subgraphs`, optional direct glue `nodes`, child `instances`, and
 * symmetric `channels`.
 */
export function multiInstanceGraph(spec: MultiInstanceGraphSpec): V1GraphDoc {
  const doc: V1GraphDoc = {
    format: "ogmr-graph/1.0.0",
    lexicon: spec.lexicon ?? SANDBOX_LEXICON_NAME,
  };
  if (spec.id) doc.id = spec.id;
  if (spec.doc) doc.doc = spec.doc;
  if (Object.keys(spec.subgraphs).length > 0) doc.subgraphs = spec.subgraphs;
  if (spec.nodes && spec.nodes.length > 0) doc.nodes = spec.nodes;
  if (spec.instances.length > 0) doc.instances = spec.instances;
  if (spec.channels && spec.channels.length > 0) doc.channels = spec.channels;
  return doc;
}

function appendEmitEffects(
  nodes: V1NodeDoc[],
  channels: V1ChannelDoc[],
  fromRef: V1LocalRef,
  exit: V1ExitKind | undefined,
  effects: readonly EmitEffect[],
  totalWeight: number,
  prefix: string,
  defaults?: EmitParamInput,
): string[] {
  if (effects.length === 0 || totalWeight <= 0) return [];
  const weights = dyadicWeights(
    effects.map((e) => e.weight ?? 1),
    totalWeight,
  );
  const created: string[] = [];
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
          ...defaults,
          radius: e.radius ?? defaults?.radius,
          shape: e.shape ?? defaults?.shape,
          upkeepRate: e.upkeepRate ?? defaults?.upkeepRate,
          falloff: e.falloff ?? defaults?.falloff,
          sign: e.sign ?? defaults?.sign,
          length: e.length ?? defaults?.length,
          growth: e.growth ?? defaults?.growth,
          dirMode: e.dirMode ?? defaults?.dirMode,
        }),
      ),
    );
    const ch: V1ChannelDoc = { from: fromRef, to: nodeName, weight: w };
    if (exit && exit !== "none") ch.exit = exit;
    channels.push(ch);
    created.push(nodeName);
  }
  return created;
}

const DEFAULT_BOLT_EFFECTS: readonly EmitEffect[] = [
  { measure: "kinetic", weight: 0.6 },
  { measure: "cohesion", weight: 0.4, sign: -1 },
];

function findNodeInSubgraph(subgraph: V1SubgraphDoc, ref: V1LocalRef): V1NodeDoc | undefined {
  const nodes = subgraph.nodes ?? [];
  if (typeof ref === "number") return nodes[ref - 1];
  return nodes.find((n) => n.name === ref);
}

function defaultEntryRef(subgraph: V1SubgraphDoc): V1LocalRef {
  const nodes = subgraph.nodes ?? [];
  if (nodes.some((n) => n.name === "in")) return "in";
  return 1;
}

function defaultExitRef(subgraph: V1SubgraphDoc): V1LocalRef {
  const nodes = subgraph.nodes ?? [];
  for (const preferred of ["proj", "contact", "delay", "sensor", "periodic", "thread", "mod"]) {
    if (nodes.some((n) => n.name === preferred)) return preferred;
  }
  const lastConcept = [...nodes].reverse().find((n) => typeof n.concept === "string");
  if (lastConcept?.name) return lastConcept.name;
  const last = nodes[nodes.length - 1];
  return last?.name ?? nodes.length;
}

/* ========================================================================= */
/* 3. Projectile Bolt & Continuous Beam / Flamethrower Builders              */
/* ========================================================================= */

export interface EmitGroupSpec extends EmitParamInput {
  effects: readonly EmitEffect[];
  weight?: number;
}

export interface BoltOptions extends ProjectileParamInput, GraphDocMeta {
  subgraphName?: string;
  entryMeasure?: SandboxMeasureName;
  carrierMeasure?: SandboxMeasureName;
  pulseThreshold?: number;
  pulseLeak?: number;
  /** Emitted continuously along the projectile's flight via `FLOW`. */
  trail?: EmitGroupSpec;
  /** Emitted on each target/surface hit via `MATCH`. */
  contactHit?: EmitGroupSpec;
  /** Emitted when the projectile expires or closes via `REST`. */
  endBurst?: EmitGroupSpec;
  /** Shorthand for `endBurst.effects` when `endBurst` is omitted. */
  effects?: readonly EmitEffect[];
  burstRadius?: number;
  burstFalloff?: number;
  burstShape?: number;
  burstDirMode?: number;
  burstUpkeepRate?: number;
  /** Wires `proj --REST--> proj` so piercing projectiles continue reusing their entity. */
  pierceSelfLoop?: boolean | { weight?: number };
  /** Omit default `endBurst` when carrier delegates `REST` to a downstream instance. */
  suppressDefaultBurst?: boolean;
}

/**
 * Builds a reusable inline `V1SubgraphDoc` projectile bolt subgraph.
 *
 * `projectile` is a pure flight carrier and NEVER uses a `MATCH` exit directly:
 * - Plain bolt (no `contactHit`): `proj --REST--> endBurst` (zero `contact` node, 0% spill).
 * - Mid-flight piercing/bouncing hit (`pierce > 0 || bounce > 0` with `contactHit`):
 *   `proj --FLOW--> contact(PIERCE|BOUNCE, gain=1) --MATCH--> hit`, while `proj --REST-->`
 *   remains independent for `pierceSelfLoop` / `endBurst`.
 * - Terminal impact hit (`pierce === 0 && bounce === 0` with `contactHit`):
 *   `proj --REST--> contact(IMPACT, gain=1) --MATCH--> hit` (and `contact --REST--> endBurst`
 *   on mid-air expiry).
 */
export function makeBoltSubgraph(opts: BoltOptions = {}): V1SubgraphDoc {
  const entryMeasure = opts.entryMeasure ?? "mana";
  const carrierMeasure = opts.carrierMeasure ?? "mana";
  const hasLoop = Boolean(opts.pierceSelfLoop);
  const loopWeightRaw =
    typeof opts.pierceSelfLoop === "object" ? (opts.pierceSelfLoop.weight ?? 1) : 1;
  const pierceCount = opts.pierce ?? (hasLoop ? 3 : 0);
  const bounceCount = opts.bounce ?? 0;

  const hasTrail = Boolean(opts.trail && opts.trail.effects.length > 0);
  const hasContactHit = Boolean(opts.contactHit && opts.contactHit.effects.length > 0);
  const isMidFlightContact = hasContactHit && (pierceCount > 0 || bounceCount > 0 || hasLoop);
  const isImpactContact = hasContactHit && !isMidFlightContact;

  const nodes: V1NodeDoc[] = [
    makeEntryNode(entryMeasure, {
      name: "in",
      threshold: opts.pulseThreshold,
      leak: opts.pulseLeak,
    }),
    makeConceptNode(
      "proj",
      carrierMeasure,
      "projectile",
      projectileParams({
        speed: opts.speed ?? 32,
        upkeepRate: opts.upkeepRate ?? 6,
        duration: opts.duration ?? 1.2,
        gravity: opts.gravity ?? 0.1,
        radius: opts.radius ?? 0.08,
        pierce: pierceCount,
        bounce: bounceCount,
        homing: opts.homing ?? 0,
        yaw: opts.yaw ?? 0,
        pitch: opts.pitch ?? 0,
        pathMode: opts.pathMode ?? PATH_MODE.BALLISTIC,
        count: opts.count ?? 1,
        spread: opts.spread ?? 0,
      }),
    ),
  ];

  const channels: V1ChannelDoc[] = [{ from: "in", to: "proj", weight: 1 }];

  const hitDefaults: EmitParamInput = {
    radius: opts.contactHit?.radius ?? opts.burstRadius ?? 0.9,
    shape: opts.contactHit?.shape ?? opts.burstShape ?? SHAPE.SPHERE,
    upkeepRate: opts.contactHit?.upkeepRate ?? 0,
    falloff: opts.contactHit?.falloff ?? opts.burstFalloff ?? 1,
    dirMode: opts.contactHit?.dirMode ?? opts.burstDirMode ?? DIR_MODE.RADIAL,
  };

  const endDefaults: EmitParamInput = {
    radius: opts.endBurst?.radius ?? opts.burstRadius ?? 0.8,
    shape: opts.endBurst?.shape ?? opts.burstShape ?? SHAPE.SPHERE,
    upkeepRate: opts.endBurst?.upkeepRate ?? opts.burstUpkeepRate ?? 0,
    falloff: opts.endBurst?.falloff ?? opts.burstFalloff ?? 1,
    length: opts.endBurst?.length,
    growth: opts.endBurst?.growth,
    dirMode: opts.endBurst?.dirMode ?? opts.burstDirMode ?? DIR_MODE.RADIAL,
  };

  // FLOW branch: optional trail and/or mid-flight contact(PIERCE|BOUNCE) gate
  if (isMidFlightContact) {
    const contactMode = pierceCount > 0 || hasLoop ? CONTACT_MODE.PIERCE : CONTACT_MODE.BOUNCE;
    nodes.push(
      makeConceptNode(
        "contact",
        carrierMeasure,
        "contact",
        contactParams({ mode: contactMode, gain: 1 }),
      ),
    );

    if (hasTrail) {
      const trailWant = opts.trail!.weight ?? 0.25;
      const contactWant = Math.min(0.75, opts.contactHit!.weight ?? 0.55);
      const [wTrail, wContactFlow] = dyadicWeights(
        [trailWant, contactWant],
        Math.min(0.9, trailWant + contactWant),
      );
      appendEmitEffects(nodes, channels, "proj", "flow", opts.trail!.effects, wTrail!, "trail", {
        radius: opts.trail!.radius ?? 0.85,
        shape: opts.trail!.shape ?? SHAPE.SPHERE,
        upkeepRate: opts.trail!.upkeepRate ?? 0,
        falloff: opts.trail!.falloff ?? 1,
        dirMode: opts.trail!.dirMode ?? DIR_MODE.RADIAL,
      });
      channels.push({ from: "proj", to: "contact", exit: "flow", weight: wContactFlow! });
    } else {
      const wContactFlow = dyadicShare(Math.min(0.8, opts.contactHit!.weight ?? 0.75), 1);
      channels.push({ from: "proj", to: "contact", exit: "flow", weight: wContactFlow });
    }

    appendEmitEffects(nodes, channels, "contact", "match", opts.contactHit!.effects, 1, "hit", hitDefaults);
  } else if (hasTrail) {
    const trailBudget = dyadicShare(opts.trail!.weight ?? 0.25, 1);
    appendEmitEffects(nodes, channels, "proj", "flow", opts.trail!.effects, trailBudget, "trail", {
      radius: opts.trail!.radius ?? 0.85,
      shape: opts.trail!.shape ?? SHAPE.SPHERE,
      upkeepRate: opts.trail!.upkeepRate ?? 0,
      falloff: opts.trail!.falloff ?? 1,
      dirMode: opts.trail!.dirMode ?? DIR_MODE.RADIAL,
    });
  }

  // REST branch:
  // - Impact-contact bolt routes `proj --REST--> contact(IMPACT) --MATCH/REST--> hit / burst`
  // - Plain or mid-flight-contact bolt routes `proj --REST--> pierceSelfLoop / endBurst` directly
  const resolvedEndEffects: readonly EmitEffect[] | undefined =
    opts.endBurst?.effects ??
    opts.effects ??
    (!hasLoop && !hasContactHit && !opts.suppressDefaultBurst ? DEFAULT_BOLT_EFFECTS : undefined);

  const hasEndBurst = Boolean(resolvedEndEffects && resolvedEndEffects.length > 0);

  if (isImpactContact) {
    nodes.push(
      makeConceptNode(
        "contact",
        carrierMeasure,
        "contact",
        contactParams({ mode: CONTACT_MODE.IMPACT, gain: 1 }),
      ),
    );
    channels.push({ from: "proj", to: "contact", exit: "rest", weight: 1 });

    const hitBudget = dyadicShare(opts.contactHit!.weight ?? 1, 1);
    appendEmitEffects(nodes, channels, "contact", "match", opts.contactHit!.effects, hitBudget, "hit", hitDefaults);

    if (hasEndBurst) {
      const endBudget = dyadicShare(opts.endBurst?.weight ?? 1, 1);
      appendEmitEffects(nodes, channels, "contact", "rest", resolvedEndEffects!, endBudget, "burst", endDefaults);
    }
  } else if (hasLoop && hasEndBurst) {
    const [wLoop, wEnd] = dyadicBudgetPair(
      Math.min(0.95, Math.max(0.05, loopWeightRaw === 1 ? 0.8 : loopWeightRaw)),
      1,
    );
    channels.push({ from: "proj", to: "proj", exit: "rest", weight: wLoop });
    appendEmitEffects(nodes, channels, "proj", "rest", resolvedEndEffects!, wEnd, "burst", endDefaults);
  } else if (hasLoop) {
    const wLoop = dyadicShare(loopWeightRaw, 1);
    channels.push({ from: "proj", to: "proj", exit: "rest", weight: wLoop });
  } else if (hasEndBurst) {
    const endBudget = dyadicShare(opts.endBurst?.weight ?? 1, 1);
    appendEmitEffects(nodes, channels, "proj", "rest", resolvedEndEffects!, endBudget, "burst", endDefaults);
  }

  return makeSubgraph(nodes, channels, { id: opts.subgraphName, doc: opts.doc });
}

/** Builds a clean standalone direct `ogmr-graph/1.0.0` projectile bolt graph. */
export function makeBoltGraph(opts: BoltOptions = {}): V1GraphDoc {
  const sub = makeBoltSubgraph({ ...opts, subgraphName: undefined });
  return singleSubgraphToGraph(sub, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface BeamOrFlamethrowerOptions extends GraphDocMeta {
  /** `'projectile'` wires `IN -> projectile` (flamethrower jet); `'emit'` wires `IN -> emit` (laser/plasma beam). */
  mode?: "projectile" | "emit";
  entryMeasure?: SandboxMeasureName;
  measure?: SandboxMeasureName;
  /** Used in `'emit'` mode when splitting a beam across multiple measures. */
  effects?: readonly EmitEffect[];
  /** Projectile parameters in `'projectile'` mode (`upkeepRate` defaults to 0 for `B_eff = +Inf`). */
  projectile?: ProjectileParamInput;
  /** Emit parameters in `'emit'` mode (defaults to `SHAPE.LINE`, `length: 14`, `dirMode: DIR_MODE.FORWARD`). */
  emit?: EmitParamInput;
  trail?: EmitGroupSpec;
  contactHit?: EmitGroupSpec;
  endBurst?: EmitGroupSpec;
}

/**
 * Builds a pure `FlowKind.CONTINUOUS` beam or flamethrower graph (`IN -> projectile`
 * or `IN -> emit`) with ZERO LIF accumulator.
 */
export function makeBeamOrFlamethrowerGraph(
  opts: BeamOrFlamethrowerOptions = {},
): V1GraphDoc {
  const mode = opts.mode ?? "projectile";
  const measure = opts.measure ?? "heat";
  const entryMeasure = opts.entryMeasure ?? measure;

  if (mode === "emit") {
    const nodes: V1NodeDoc[] = [makeEntryNode(entryMeasure, { name: "in" })];
    const channels: V1ChannelDoc[] = [];
    const effects = opts.effects && opts.effects.length > 0 ? opts.effects : [{ measure, weight: 1 }];
    appendEmitEffects(nodes, channels, "in", "none", effects, 1, "beam", {
      radius: opts.emit?.radius ?? 0.45,
      shape: opts.emit?.shape ?? SHAPE.LINE,
      upkeepRate: opts.emit?.upkeepRate ?? 0,
      falloff: opts.emit?.falloff ?? 0.4,
      sign: opts.emit?.sign ?? 1,
      length: opts.emit?.length ?? 14,
      growth: opts.emit?.growth ?? 0,
      dirMode: opts.emit?.dirMode ?? DIR_MODE.FORWARD,
    });
    return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
  }

  // `mode === "projectile"`: direct `IN -> projectile` with ZERO LIF and `upkeepRate = 0` (`FlowKind.CONTINUOUS`).
  const sub = makeBoltSubgraph({
    entryMeasure,
    carrierMeasure: measure,
    speed: opts.projectile?.speed ?? 18,
    upkeepRate: opts.projectile?.upkeepRate ?? 0,
    duration: opts.projectile?.duration ?? 1.5,
    gravity: opts.projectile?.gravity ?? 0,
    radius: opts.projectile?.radius ?? 0.35,
    pierce: opts.projectile?.pierce ?? 0,
    bounce: opts.projectile?.bounce ?? 0,
    homing: opts.projectile?.homing ?? 0,
    yaw: opts.projectile?.yaw ?? 0,
    pitch: opts.projectile?.pitch ?? 0,
    pathMode: opts.projectile?.pathMode ?? PATH_MODE.BALLISTIC,
    count: opts.projectile?.count ?? 1,
    spread: opts.projectile?.spread ?? 0,
    trail: opts.trail,
    contactHit: opts.contactHit,
    endBurst: opts.endBurst,
    suppressDefaultBurst: true,
  });

  return singleSubgraphToGraph(sub, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

/* ========================================================================= */
/* 4. Modular Multi-Instance Chains, Relays & Formations                     */
/* ========================================================================= */

export interface ChainStage {
  subgraphName: string;
  subgraph: V1SubgraphDoc;
  instanceName?: string;
  entryNode?: V1LocalRef;
  exitNode?: V1LocalRef;
  exit?: V1ExitKind;
  weight?: number;
  bandwidth?: number | null;
}

/**
 * Chains 2+ reusable `V1SubgraphDoc` stages via inter-instance `REST` / `MATCH`
 * (or `FLOW` / `NONE`) channels, automatically deduplicating shared `subgraphName`s.
 */
export function chainSubgraphs(
  stages: readonly ChainStage[],
  opts?: GraphDocMeta,
): V1GraphDoc {
  if (stages.length === 0) {
    return makeBoltGraph({ id: opts?.id, doc: opts?.doc, lexicon: opts?.lexicon });
  }

  const subgraphs: Record<string, V1SubgraphDoc> = {};
  const instances: V1InstanceDoc[] = [];
  const channels: V1ChannelDoc[] = [];

  for (let i = 0; i < stages.length; i++) {
    const st = stages[i]!;
    if (!(st.subgraphName in subgraphs)) {
      subgraphs[st.subgraphName] = st.subgraph;
    }
    instances.push({
      graph: st.subgraphName,
      name: st.instanceName ?? `stage_${i}`,
    });
  }

  for (let i = 0; i < stages.length - 1; i++) {
    const cur = stages[i]!;
    const nxt = stages[i + 1]!;
    const fromInst = instances[i]!.name!;
    const toInst = instances[i + 1]!.name!;
    const srcRef = cur.exitNode ?? defaultExitRef(cur.subgraph);
    const dstRef = nxt.entryNode ?? defaultEntryRef(nxt.subgraph);
    const srcNodeDoc = findNodeInSubgraph(cur.subgraph, srcRef);
    const isConcept = typeof srcNodeDoc?.concept === "string";
    const resolvedExit: V1ExitKind = cur.exit ?? (isConcept ? "rest" : "none");

    const ch: V1ChannelDoc = {
      from: instEnd(fromInst, srcRef),
      to: instEnd(toInst, dstRef),
      weight: dyadicShare(cur.weight ?? 1, 1),
    };
    if (isConcept) ch.exit = resolvedExit;
    if (cur.bandwidth !== undefined) ch.bandwidth = cur.bandwidth;
    channels.push(ch);
  }

  return multiInstanceGraph({
    subgraphs,
    instances,
    channels,
    id: opts?.id,
    doc: opts?.doc,
    lexicon: opts?.lexicon,
  });
}

export type RelayPayloadSpec = V1SubgraphDoc | BoltOptions | readonly EmitEffect[];

export interface RelayOptions extends GraphDocMeta {
  carrier?: BoltOptions;
  /**
   * Trigger condition for launching payload(s):
   * - `'match'` / `'contact'`: impact trigger via `proj --REST--> contact(IMPACT) --MATCH--> payload`
   * - `'expire'`: mid-air expiry trigger via `proj --REST--> contact(EXPIRE) --MATCH--> payload`
   * - `'rest'` / `'end'`: unconditional end trigger via `proj --REST--> payload`
   */
  triggerOn?: "match" | "contact" | "expire" | "rest" | "end";
  /** Optional explicit trigger event alias (`'contact' | 'expire' | 'end'`). */
  event?: "contact" | "expire" | "end";
  /** Fraction kept for the carrier's own impact burst on the trigger exit (default `0.25`, leaving `0.75` for payloads). */
  carrierHitWeight?: number;
  payload?: RelayPayloadSpec;
  payloads?: readonly RelayPayloadSpec[];
}

function normalizePayloadSubgraph(spec: RelayPayloadSpec, name: string): V1SubgraphDoc {
  if (isSubgraphDoc(spec)) return spec;
  if (Array.isArray(spec)) {
    const nodes: V1NodeDoc[] = [makeEntryNode("mana", { name: "in" })];
    const channels: V1ChannelDoc[] = [];
    appendEmitEffects(nodes, channels, "in", "none", spec, 1, "payload", {
      radius: 2.2,
      falloff: 1.2,
      dirMode: DIR_MODE.RADIAL,
    });
    return makeSubgraph(nodes, channels, { id: name });
  }
  return makeBoltSubgraph({ ...(spec as BoltOptions), subgraphName: name });
}

function buildCarrierWithContactSubgraph(
  subgraphName: string,
  cOpts: BoltOptions,
  contactMode: number,
  matchSelfWeight: number,
  selfEffects: readonly EmitEffect[],
  selfRadius: number,
): V1SubgraphDoc {
  const entryMeasure = cOpts.entryMeasure ?? "mana";
  const carrierMeasure = cOpts.carrierMeasure ?? "mana";
  const nodes: V1NodeDoc[] = [
    makeEntryNode(entryMeasure, {
      name: "in",
      threshold: cOpts.pulseThreshold,
      leak: cOpts.pulseLeak,
    }),
    makeConceptNode(
      "proj",
      carrierMeasure,
      "projectile",
      projectileParams({
        speed: cOpts.speed ?? 36,
        upkeepRate: cOpts.upkeepRate ?? 6,
        duration: cOpts.duration ?? 1.0,
        gravity: cOpts.gravity ?? 0.08,
        radius: cOpts.radius ?? 0.07,
        pierce: cOpts.pierce ?? 0,
        bounce: cOpts.bounce ?? 0,
        homing: cOpts.homing ?? 0,
        yaw: cOpts.yaw ?? 0,
        pitch: cOpts.pitch ?? 0,
        pathMode: cOpts.pathMode ?? PATH_MODE.BALLISTIC,
        count: cOpts.count ?? 1,
        spread: cOpts.spread ?? 0,
      }),
    ),
    makeConceptNode(
      "contact",
      carrierMeasure,
      "contact",
      contactParams({ mode: contactMode, gain: 1 }),
    ),
  ];

  const channels: V1ChannelDoc[] = [
    { from: "in", to: "proj", weight: 1 },
    { from: "proj", to: "contact", exit: "rest", weight: 1 },
  ];

  if (cOpts.trail && cOpts.trail.effects.length > 0) {
    const trailBudget = dyadicShare(cOpts.trail.weight ?? 0.25, 1);
    appendEmitEffects(nodes, channels, "proj", "flow", cOpts.trail.effects, trailBudget, "trail", {
      radius: cOpts.trail.radius ?? 0.85,
      shape: cOpts.trail.shape ?? SHAPE.SPHERE,
      upkeepRate: cOpts.trail.upkeepRate ?? 0,
      falloff: cOpts.trail.falloff ?? 1,
      dirMode: cOpts.trail.dirMode ?? DIR_MODE.RADIAL,
    });
  }

  if (matchSelfWeight > 0 && selfEffects.length > 0) {
    appendEmitEffects(nodes, channels, "contact", "match", selfEffects, matchSelfWeight, "hit", {
      radius: cOpts.contactHit?.radius ?? selfRadius,
      shape: cOpts.contactHit?.shape ?? cOpts.burstShape ?? SHAPE.SPHERE,
      falloff: cOpts.contactHit?.falloff ?? cOpts.burstFalloff ?? 1,
      dirMode: cOpts.contactHit?.dirMode ?? cOpts.burstDirMode ?? DIR_MODE.RADIAL,
    });
  }

  const restEffects = cOpts.endBurst?.effects ?? selfEffects;
  if (restEffects.length > 0) {
    appendEmitEffects(nodes, channels, "contact", "rest", restEffects, 1, "burst", {
      radius: cOpts.endBurst?.radius ?? selfRadius,
      shape: cOpts.endBurst?.shape ?? cOpts.burstShape ?? SHAPE.SPHERE,
      falloff: cOpts.endBurst?.falloff ?? cOpts.burstFalloff ?? 1,
      dirMode: cOpts.endBurst?.dirMode ?? cOpts.burstDirMode ?? DIR_MODE.RADIAL,
    });
  }

  return makeSubgraph(nodes, channels, { id: subgraphName });
}

/**
 * Builds a 2+ instance trigger / timer / expiration-trigger relay graph:
 * - `'contact'` (`'match'`): `carrier.proj --REST--> carrier.contact(IMPACT) --MATCH--> payload(s)`
 * - `'expire'`: `carrier.proj --REST--> carrier.contact(EXPIRE) --MATCH--> payload(s)`
 * - `'end'` (`'rest'`): `carrier.proj --REST--> payload(s)`
 */
export function makeRelayGraph(opts: RelayOptions): V1GraphDoc {
  const resolvedEvent: "contact" | "expire" | "end" =
    opts.event ??
    (opts.triggerOn === "expire"
      ? "expire"
      : opts.triggerOn === "rest" || opts.triggerOn === "end"
        ? "end"
        : "contact");

  const rawPayloads: readonly RelayPayloadSpec[] =
    opts.payloads && opts.payloads.length > 0
      ? opts.payloads
      : opts.payload
        ? [opts.payload]
        : [
            [
              { measure: "heat", weight: 0.45 },
              { measure: "cohesion", weight: 0.35, sign: -1 },
              { measure: "kinetic", weight: 0.2 },
            ],
          ];

  const [carrierShare, relayShare] = dyadicBudgetPair(opts.carrierHitWeight ?? 0.25, 1);
  const cOpts = opts.carrier ?? {};
  const carrierHitEffects = cOpts.contactHit?.effects ?? cOpts.effects ?? DEFAULT_BOLT_EFFECTS;
  const carrierRadius = cOpts.burstRadius ?? 0.65;

  const useContactGate = resolvedEvent === "contact" || resolvedEvent === "expire";
  const carrierSubgraph = useContactGate
    ? buildCarrierWithContactSubgraph(
        "carrier",
        cOpts,
        resolvedEvent === "expire" ? CONTACT_MODE.EXPIRE : CONTACT_MODE.IMPACT,
        carrierShare,
        carrierHitEffects,
        carrierRadius,
      )
    : makeBoltSubgraph({
        speed: 36,
        duration: 1.0,
        gravity: 0.08,
        radius: 0.07,
        ...cOpts,
        contactHit: undefined,
        subgraphName: "carrier",
        suppressDefaultBurst: true,
        endBurst:
          carrierShare > 0
            ? {
                effects: cOpts.endBurst?.effects ?? carrierHitEffects,
                weight: carrierShare,
                radius: cOpts.endBurst?.radius ?? carrierRadius,
              }
            : undefined,
      });

  const subgraphs: Record<string, V1SubgraphDoc> = { carrier: carrierSubgraph };
  const instances: V1InstanceDoc[] = [{ graph: "carrier", name: "carrier" }];
  const channels: V1ChannelDoc[] = [];

  const perPayloadWeight = dyadicShare(relayShare, rawPayloads.length);

  for (let i = 0; i < rawPayloads.length; i++) {
    const subKey = rawPayloads.length === 1 ? "payload" : `payload_${i}`;
    const sub = normalizePayloadSubgraph(rawPayloads[i]!, subKey);
    subgraphs[subKey] = sub;
    const instName = rawPayloads.length === 1 ? "payload" : `payload_${i}`;
    instances.push({ graph: subKey, name: instName });
    channels.push({
      from: instEnd("carrier", useContactGate ? "contact" : "proj"),
      to: instEnd(instName, defaultEntryRef(sub)),
      exit: useContactGate ? "match" : "rest",
      weight: perPayloadWeight,
    });
  }

  return multiInstanceGraph({
    subgraphs,
    instances,
    channels,
    id: opts.id,
    doc: opts.doc,
    lexicon: opts.lexicon,
  });
}

export interface FormationAngle {
  yaw?: number;
  pitch?: number;
}

export interface FormationOptions extends GraphDocMeta {
  /** Explicit per-branch aim angles (e.g., Bifurcated, Pentagon, Hexagon). */
  angles?: readonly FormationAngle[];
  /** Number of identical subgraph instances to share (e.g., Divide By 3 / 4 / 10). */
  copies?: number;
  entryMeasure?: SandboxMeasureName;
  pulseThreshold?: number;
  pulseLeak?: number;
  bolt?: BoltOptions;
}

/**
 * Builds a multi-instance parallel formation or multicast graph combining a
 * direct local `in` glue node with shared branch subgraphs and exact
 * `dyadicShare(1, N)` fan-out. Identical `(yaw, pitch)` branches automatically
 * share one compiled subgraph.
 */
export function makeFormationGraph(opts: FormationOptions = {}): V1GraphDoc {
  const angles: readonly FormationAngle[] =
    opts.angles && opts.angles.length > 0
      ? opts.angles
      : Array.from({ length: Math.max(2, opts.copies ?? 2) }, () => ({ yaw: 0, pitch: 0 }));

  const rootNodes: V1NodeDoc[] = [
    makeEntryNode(opts.entryMeasure ?? "mana", {
      name: "in",
      threshold: opts.pulseThreshold,
      leak: opts.pulseLeak,
    }),
  ];

  const subgraphs: Record<string, V1SubgraphDoc> = {};
  const instances: V1InstanceDoc[] = [];
  const channels: V1ChannelDoc[] = [];
  const angleToSubgraphKey = new Map<string, string>();
  const share = dyadicShare(1, angles.length);

  for (let i = 0; i < angles.length; i++) {
    const yaw = angles[i]!.yaw ?? 0;
    const pitch = angles[i]!.pitch ?? 0;
    const sig = `${yaw.toFixed(6)}|${pitch.toFixed(6)}`;
    let subKey = angleToSubgraphKey.get(sig);
    if (!subKey) {
      subKey = angleToSubgraphKey.size === 0 ? "branch" : `branch_${angleToSubgraphKey.size}`;
      angleToSubgraphKey.set(sig, subKey);
      subgraphs[subKey] = makeBoltSubgraph({
        speed: 34,
        duration: 1.1,
        ...opts.bolt,
        subgraphName: subKey,
        pulseThreshold: undefined,
        yaw,
        pitch,
      });
    }
    const instName = `shot_${i}`;
    instances.push({ graph: subKey, name: instName });
    channels.push({
      from: "in",
      to: instEnd(instName, "in"),
      weight: share,
    });
  }

  return multiInstanceGraph({
    subgraphs,
    nodes: rootNodes,
    instances,
    channels,
    id: opts.id,
    doc: opts.doc,
    lexicon: opts.lexicon,
  });
}

/* ========================================================================= */
/* 5. Noita Catalog & Spatial Archetype Builders (17 Archetypes)             */
/* ========================================================================= */

export interface CircleOptions extends GraphDocMeta {
  effects: readonly EmitEffect[];
  entryMeasure?: SandboxMeasureName;
  radius?: number;
  shape?: number;
  upkeepRate?: number;
  falloff?: number;
  growth?: number;
  length?: number;
  dirMode?: number;
  /** Optional lobbed carrier that deploys the circle at its landing locus. */
  lob?: BoltOptions;
}

/** Builds a sustained Circle / Sanctuary area-emission graph. */
export function makeCircleGraph(opts: CircleOptions): V1GraphDoc {
  const emitDefaults: EmitParamInput = {
    radius: opts.radius ?? 4.0,
    shape: opts.shape ?? SHAPE.SPHERE,
    upkeepRate: opts.upkeepRate ?? 45,
    falloff: opts.falloff ?? 0.35,
    growth: opts.growth ?? 0,
    length: opts.length ?? 0,
    dirMode: opts.dirMode ?? DIR_MODE.RADIAL,
  };

  if (opts.lob) {
    const nodes: V1NodeDoc[] = [
      makeEntryNode(opts.entryMeasure ?? "mana", { name: "in" }),
      makeConceptNode(
        "proj",
        opts.lob.carrierMeasure ?? "mana",
        "projectile",
        projectileParams({
          speed: opts.lob.speed ?? 10,
          duration: opts.lob.duration ?? 0.6,
          gravity: opts.lob.gravity ?? 0.3,
          radius: opts.lob.radius ?? 0.16,
          ...opts.lob,
        }),
      ),
    ];
    const channels: V1ChannelDoc[] = [{ from: "in", to: "proj", weight: 1 }];
    appendEmitEffects(nodes, channels, "proj", "rest", opts.effects, 1, "circle", emitDefaults);
    return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
  }

  const nodes: V1NodeDoc[] = [makeEntryNode(opts.entryMeasure ?? "mana", { name: "in" })];
  const channels: V1ChannelDoc[] = [];
  appendEmitEffects(nodes, channels, "in", "none", opts.effects, 1, "circle", emitDefaults);
  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface BounceOptions extends GraphDocMeta {
  bounces?: number;
  speed?: number;
  duration?: number;
  gravity?: number;
  radius?: number;
  upkeepRate?: number;
  carrierMeasure?: SandboxMeasureName;
  contactEffects?: readonly EmitEffect[];
  contactRadius?: number;
  endEffects?: readonly EmitEffect[];
  endRadius?: number;
  /** Optional sub-projectile launched on every surface bounce via a 2-instance graph. */
  subBolt?: BoltOptions;
}

/**
 * Builds a ricocheting bounce-modifier graph routed through standalone
 * `contact(BOUNCE, gain=1)` on `proj`'s `FLOW` exit (`proj` never uses `MATCH`):
 * - 2-instance (`subBolt`): `carrier.proj --FLOW--> carrier.contact(BOUNCE) --MATCH--> spawn.in`
 * - 1-instance (`contactEffects`): `proj --FLOW--> contact(BOUNCE) --MATCH--> hit`
 */
export function makeBounceGraph(opts: BounceOptions = {}): V1GraphDoc {
  const bounces = opts.bounces ?? 6;
  const endEffects = opts.endEffects ?? opts.contactEffects ?? DEFAULT_BOLT_EFFECTS;
  const carrierMeasure = opts.carrierMeasure ?? "mana";

  if (opts.subBolt) {
    const carrierNodes: V1NodeDoc[] = [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "proj",
        carrierMeasure,
        "projectile",
        projectileParams({
          speed: opts.speed ?? 22,
          upkeepRate: opts.upkeepRate ?? 5,
          duration: opts.duration ?? 3.0,
          gravity: opts.gravity ?? 0.3,
          radius: opts.radius ?? 0.08,
          bounce: bounces,
        }),
      ),
      makeConceptNode(
        "contact",
        carrierMeasure,
        "contact",
        contactParams({ mode: CONTACT_MODE.BOUNCE, gain: 1 }),
      ),
    ];
    const carrierChannels: V1ChannelDoc[] = [
      { from: "in", to: "proj", weight: 1 },
      { from: "proj", to: "contact", exit: "flow", weight: 0.75 },
    ];
    appendEmitEffects(carrierNodes, carrierChannels, "proj", "rest", endEffects, 1, "burst", {
      radius: opts.endRadius ?? 1.1,
      shape: SHAPE.SPHERE,
      upkeepRate: 0,
      falloff: 1,
      dirMode: DIR_MODE.RADIAL,
    });
    const carrierSub = makeSubgraph(carrierNodes, carrierChannels, { id: "bounce_carrier" });

    const subSub = makeBoltSubgraph({
      speed: 20,
      duration: 0.9,
      gravity: 0.15,
      ...opts.subBolt,
      subgraphName: "bounce_spawn",
    });
    return multiInstanceGraph({
      subgraphs: { bounce_carrier: carrierSub, bounce_spawn: subSub },
      instances: [
        { graph: "bounce_carrier", name: "carrier" },
        { graph: "bounce_spawn", name: "spawn" },
      ],
      channels: [
        {
          from: instEnd("carrier", "contact"),
          to: instEnd("spawn", "in"),
          exit: "match",
          weight: 1,
        },
      ],
      id: opts.id,
      doc: opts.doc,
      lexicon: opts.lexicon,
    });
  }

  return makeBoltGraph({
    id: opts.id,
    doc: opts.doc,
    lexicon: opts.lexicon,
    carrierMeasure,
    speed: opts.speed ?? 22,
    duration: opts.duration ?? 3.0,
    gravity: opts.gravity ?? 0.3,
    radius: opts.radius ?? 0.08,
    upkeepRate: opts.upkeepRate ?? 5,
    bounce: bounces,
    contactHit: {
      effects: opts.contactEffects ?? DEFAULT_BOLT_EFFECTS,
      weight: 0.75,
      radius: opts.contactRadius ?? 1.0,
    },
    endBurst: {
      effects: endEffects,
      weight: 1,
      radius: opts.endRadius ?? 1.0,
    },
  });
}

export interface TargetSenseOptions extends GraphDocMeta {
  sensorKind?: number;
  sensorMeasure?: SandboxMeasureName;
  entryMeasure?: SandboxMeasureName;
  radius?: number;
  threshold?: number;
  holdMode?: number;
  gain?: number;
  pulseThreshold?: number;
  pulseLeak?: number;
  critEffects?: readonly EmitEffect[];
  critRadius?: number;
  fallbackEffects?: readonly EmitEffect[];
  fallbackRadius?: number;
  /** Optional carrier projectile delivering the sensor on contact (2-instance graph). */
  carrier?: BoltOptions;
  carrierHitWeight?: number;
}

/**
 * Builds a conditional target-state sensor graph (Critical on Wet/Burning/Bloody/Oiled,
 * Proximity Mine, Crystal Mine, or Reactive Ward).
 */
export function makeTargetSenseGraph(opts: TargetSenseOptions = {}): V1GraphDoc {
  const sensorKind = opts.sensorKind ?? SENSOR_KIND.PROXIMITY;
  const sensorMeasure = opts.sensorMeasure ?? "mana";
  const critEffects = opts.critEffects ?? [
    { measure: "electricity", weight: 0.65 },
    { measure: "cohesion", weight: 0.35, sign: -1 },
  ];

  if (opts.carrier) {
    const [baseShare, senseShare] = dyadicBudgetPair(opts.carrierHitWeight ?? 0.25, 1);
    const carrierSub = buildCarrierWithContactSubgraph(
      "sense_carrier",
      {
        speed: 28,
        duration: 1.8,
        gravity: 0.1,
        radius: 0.09,
        ...opts.carrier,
      },
      CONTACT_MODE.IMPACT,
      baseShare,
      opts.carrier.effects ?? DEFAULT_BOLT_EFFECTS,
      opts.carrier.burstRadius ?? 0.9,
    );

    const senseNodes: V1NodeDoc[] = [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "sensor",
        sensorMeasure,
        "sensor",
        sensorParams({
          kind: sensorKind,
          radius: opts.radius ?? 1.8,
          threshold: opts.threshold ?? 1,
          holdMode: opts.holdMode ?? 0,
          gain: opts.gain ?? 0.75,
        }),
      ),
    ];
    const senseChannels: V1ChannelDoc[] = [{ from: "in", to: "sensor", weight: 1 }];
    appendEmitEffects(senseNodes, senseChannels, "sensor", "match", critEffects, 1, "crit", {
      radius: opts.critRadius ?? 1.8,
      falloff: 1.1,
      dirMode: DIR_MODE.RADIAL,
    });
    if (opts.fallbackEffects && opts.fallbackEffects.length > 0) {
      appendEmitEffects(
        senseNodes,
        senseChannels,
        "sensor",
        "rest",
        opts.fallbackEffects,
        1,
        "fallback",
        { radius: opts.fallbackRadius ?? 1.2, falloff: 1 },
      );
    }
    const senseSub = makeSubgraph(senseNodes, senseChannels, { id: "sense_stage" });

    return multiInstanceGraph({
      subgraphs: { sense_carrier: carrierSub, sense_stage: senseSub },
      instances: [
        { graph: "sense_carrier", name: "carrier" },
        { graph: "sense_stage", name: "sense" },
      ],
      channels: [
        {
          from: instEnd("carrier", "contact"),
          to: instEnd("sense", "in"),
          exit: "match",
          weight: senseShare,
        },
      ],
      id: opts.id,
      doc: opts.doc,
      lexicon: opts.lexicon,
    });
  }

  // Stationary proximity mine / ward (`holdMode` defaults to 1 = sealed hold until triggered).
  const nodes: V1NodeDoc[] = [
    makeEntryNode(opts.entryMeasure ?? sensorMeasure, {
      name: "in",
      threshold: opts.pulseThreshold,
      leak: opts.pulseLeak,
    }),
    makeConceptNode(
      "sensor",
      sensorMeasure,
      "sensor",
      sensorParams({
        kind: sensorKind,
        radius: opts.radius ?? 3.0,
        threshold: opts.threshold ?? 1,
        holdMode: opts.holdMode ?? 1,
        gain: opts.gain ?? 1,
      }),
    ),
  ];
  const channels: V1ChannelDoc[] = [{ from: "in", to: "sensor", weight: 1 }];
  appendEmitEffects(nodes, channels, "sensor", "match", critEffects, 1, "trigger", {
    radius: opts.critRadius ?? 3.8,
    falloff: 1.3,
    dirMode: DIR_MODE.RADIAL,
  });
  if (opts.fallbackEffects && opts.fallbackEffects.length > 0) {
    appendEmitEffects(nodes, channels, "sensor", "rest", opts.fallbackEffects, 1, "rest_emit", {
      radius: opts.fallbackRadius ?? 2.5,
      falloff: 1,
    });
  } else {
    // Also release on REST when sensor closes by trigger/world.
    appendEmitEffects(nodes, channels, "sensor", "rest", critEffects, 1, "unseal", {
      radius: opts.critRadius ?? 3.8,
      falloff: 1.3,
      dirMode: DIR_MODE.RADIAL,
    });
  }

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface TouchOfOptions extends GraphDocMeta {
  material: SandboxMeasureName;
  extraEffects?: readonly EmitEffect[];
  radius?: number;
  falloff?: number;
  transmuteWeight?: number;
}

/** Builds an alchemical Touch of X transmutation burst graph. */
export function makeTouchOfGraph(opts: TouchOfOptions): V1GraphDoc {
  const tw = opts.transmuteWeight ?? 0.35;
  const effects: EmitEffect[] = [
    { measure: "transmute", weight: tw },
    { measure: opts.material, weight: Math.max(0.05, 1 - tw) },
    ...(opts.extraEffects ?? []),
  ];
  const nodes: V1NodeDoc[] = [makeEntryNode("mana", { name: "in" })];
  const channels: V1ChannelDoc[] = [];
  appendEmitEffects(nodes, channels, "in", "none", effects, 1, "touch", {
    radius: opts.radius ?? 2.8,
    shape: SHAPE.SPHERE,
    upkeepRate: 0,
    falloff: opts.falloff ?? 0.25,
    dirMode: DIR_MODE.RADIAL,
  });
  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface SeaOptions extends GraphDocMeta {
  effects: readonly EmitEffect[];
  outerRadius?: number;
  innerRadius?: number;
  upkeepRate?: number;
  outerWeight?: number;
}

/** Builds a Sea of Material dual-zone deluge (`SHELL` outer ring + `SPHERE` core). */
export function makeSeaGraph(opts: SeaOptions): V1GraphDoc {
  const [outerW, innerW] = dyadicBudgetPair(opts.outerWeight ?? 0.62, 1);
  const upkeep = opts.upkeepRate ?? 60;
  const nodes: V1NodeDoc[] = [makeEntryNode("mana", { name: "in" })];
  const channels: V1ChannelDoc[] = [];

  appendEmitEffects(nodes, channels, "in", "none", opts.effects, outerW, "sea_ring", {
    radius: opts.outerRadius ?? 4.6,
    shape: SHAPE.SHELL,
    upkeepRate: upkeep,
    falloff: 0.4,
    dirMode: DIR_MODE.RADIAL,
  });
  appendEmitEffects(nodes, channels, "in", "none", opts.effects, innerW, "sea_core", {
    radius: opts.innerRadius ?? 3.0,
    shape: SHAPE.SPHERE,
    upkeepRate: upkeep,
    falloff: 0.5,
    dirMode: DIR_MODE.RADIAL,
  });

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface ExplosionOptions extends GraphDocMeta {
  effects?: readonly EmitEffect[];
  entryMeasure?: SandboxMeasureName;
  radius?: number;
  falloff?: number;
  growth?: number;
  upkeepRate?: number;
  dirMode?: number;
  /** Optional lobbed carrier (e.g. Bomb, Nuke, Holy Bomb). */
  carrier?: BoltOptions;
  /** Optional delayed fallout/aftershock stage via a `delay` node. */
  aftershock?: {
    delay: number;
    effects: readonly EmitEffect[];
    weight?: number;
    radius?: number;
    upkeepRate?: number;
  };
}

/** Builds an instantaneous radial Explosion graph with optional lobbed carrier and delayed aftershock. */
export function makeExplosionGraph(opts: ExplosionOptions = {}): V1GraphDoc {
  const effects = opts.effects ?? [
    { measure: "heat", weight: 0.45 },
    { measure: "cohesion", weight: 0.35, sign: -1 },
    { measure: "kinetic", weight: 0.2 },
  ];
  const blastDefaults: EmitParamInput = {
    radius: opts.radius ?? 3.6,
    shape: SHAPE.SPHERE,
    upkeepRate: opts.upkeepRate ?? 0,
    falloff: opts.falloff ?? 1.2,
    growth: opts.growth ?? 0,
    dirMode: opts.dirMode ?? DIR_MODE.RADIAL,
  };

  const nodes: V1NodeDoc[] = [makeEntryNode(opts.entryMeasure ?? "mana", { name: "in" })];
  const channels: V1ChannelDoc[] = [];
  let sourceRef: V1LocalRef = "in";
  let sourceExit: V1ExitKind = "none";

  if (opts.carrier) {
    nodes.push(
      makeConceptNode(
        "proj",
        opts.carrier.carrierMeasure ?? "mana",
        "projectile",
        projectileParams({
          speed: opts.carrier.speed ?? 12,
          upkeepRate: opts.carrier.upkeepRate ?? 4,
          duration: opts.carrier.duration ?? 2.0,
          gravity: opts.carrier.gravity ?? 0.85,
          radius: opts.carrier.radius ?? 0.24,
          ...opts.carrier,
        }),
      ),
    );
    channels.push({ from: "in", to: "proj", weight: 1 });
    sourceRef = "proj";
    sourceExit = "rest";
  }

  if (opts.aftershock && opts.aftershock.effects.length > 0) {
    const [afterW, blastW] = dyadicBudgetPair(opts.aftershock.weight ?? 0.2, 1);
    appendEmitEffects(nodes, channels, sourceRef, sourceExit, effects, blastW, "blast", blastDefaults);
    nodes.push(
      makeConceptNode(
        "after_delay",
        "mana",
        "delay",
        delayParams({ duration: opts.aftershock.delay, radius: opts.aftershock.radius ?? 4.0 }),
      ),
    );
    const delayCh: V1ChannelDoc = { from: sourceRef, to: "after_delay", weight: afterW };
    if (sourceExit !== "none") delayCh.exit = sourceExit;
    channels.push(delayCh);
    appendEmitEffects(
      nodes,
      channels,
      "after_delay",
      "rest",
      opts.aftershock.effects,
      1,
      "fallout",
      {
        radius: opts.aftershock.radius ?? 6.0,
        shape: SHAPE.SPHERE,
        upkeepRate: opts.aftershock.upkeepRate ?? 20,
        falloff: 0.6,
      },
    );
  } else {
    appendEmitEffects(nodes, channels, sourceRef, sourceExit, effects, 1, "blast", blastDefaults);
  }

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface MaterialSplashOptions extends GraphDocMeta {
  material: SandboxMeasureName;
  extraEffects?: readonly EmitEffect[];
  speed?: number;
  duration?: number;
  gravity?: number;
  splashRadius?: number;
  falloff?: number;
}

/** Builds a lobbed material dollop / splash graph (Water, Acid, Lava, Oil, Blood, Cement, etc.). */
export function makeMaterialSplashGraph(opts: MaterialSplashOptions): V1GraphDoc {
  const effects: EmitEffect[] = [
    { measure: opts.material, weight: 1 },
    ...(opts.extraEffects ?? []),
  ];
  const r = opts.splashRadius ?? 1.8;
  const f = opts.falloff ?? 0.4;
  return makeBoltGraph({
    id: opts.id,
    doc: opts.doc,
    lexicon: opts.lexicon,
    carrierMeasure: opts.material,
    speed: opts.speed ?? 14,
    duration: opts.duration ?? 1.2,
    gravity: opts.gravity ?? 0.85,
    radius: 0.12,
    upkeepRate: 4,
    endBurst: { effects, weight: 1, radius: r, falloff: f },
  });
}

export interface ThrowerOptions extends GraphDocMeta {
  carrier?: BoltOptions;
  subBolt?: BoltOptions;
  /** Fraction of carrier `FLOW` feeding the periodic thrower (default `0.75`). */
  emitterWeight?: number;
  rate?: number;
  cooldown?: number;
  sweepRate?: number;
  radius?: number;
}

/**
 * Builds a 3-instance Periodic Thrower / Larpa graph
 * (`carrier --FLOW--> periodic --MATCH/REST--> sub_projectile`).
 */
export function makeThrowerGraph(opts: ThrowerOptions = {}): V1GraphDoc {
  const hasCarrierTrail = Boolean(opts.carrier?.trail && opts.carrier.trail.effects.length > 0);
  const [trailW, remFlow] = hasCarrierTrail
    ? dyadicBudgetPair(opts.carrier!.trail!.weight ?? 0.25, 1)
    : [0, 1];

  const carrierSub = makeBoltSubgraph({
    speed: 9,
    duration: 3.2,
    gravity: 0.05,
    radius: 0.14,
    upkeepRate: 24,
    ...opts.carrier,
    contactHit: undefined,
    ...(hasCarrierTrail
      ? { trail: { ...opts.carrier!.trail!, weight: trailW } }
      : {}),
    subgraphName: "thrower_carrier",
  });

  const emitterSub = makeSubgraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "periodic",
        "mana",
        "periodic",
        periodicParams({
          rate: opts.rate ?? 35,
          cooldown: opts.cooldown ?? 0.3,
          radius: opts.radius ?? 1.0,
          sweepRate: opts.sweepRate ?? 0,
          orbitMode: 0,
        }),
      ),
    ],
    [{ from: "in", to: "periodic", weight: 1 }],
    { id: "thrower_emitter" },
  );

  const subSub = makeBoltSubgraph({
    speed: 18,
    duration: 1.0,
    gravity: 0.25,
    radius: 0.09,
    ...opts.subBolt,
    subgraphName: "thrower_sub",
  });

  const flowW = dyadicShare(Math.min(remFlow, opts.emitterWeight ?? 0.75), 1);

  return multiInstanceGraph({
    subgraphs: {
      thrower_carrier: carrierSub,
      thrower_emitter: emitterSub,
      thrower_sub: subSub,
    },
    instances: [
      { graph: "thrower_carrier", name: "carrier" },
      { graph: "thrower_emitter", name: "emitter" },
      { graph: "thrower_sub", name: "sub" },
    ],
    channels: [
      {
        from: instEnd("carrier", "proj"),
        to: instEnd("emitter", "in"),
        exit: "flow",
        weight: flowW,
      },
      {
        from: instEnd("emitter", "periodic"),
        to: instEnd("sub", "in"),
        exit: "match",
        weight: 1,
      },
      {
        from: instEnd("emitter", "periodic"),
        to: instEnd("sub", "in"),
        exit: "rest",
        weight: 1,
      },
    ],
    id: opts.id,
    doc: opts.doc,
    lexicon: opts.lexicon,
  });
}

export interface TransmuteOptions extends GraphDocMeta {
  resultMeasure: SandboxMeasureName;
  extraEffects?: readonly EmitEffect[];
  radius?: number;
  speed?: number;
  duration?: number;
  gravity?: number;
  trailWeight?: number;
}

/** Builds a Material Transmutation carrier graph (`transmute` + `resultMeasure` on `FLOW` & `REST`). */
export function makeTransmuteGraph(opts: TransmuteOptions): V1GraphDoc {
  const effects: EmitEffect[] = [
    { measure: "transmute", weight: 0.45 },
    { measure: opts.resultMeasure, weight: 0.55 },
    ...(opts.extraEffects ?? []),
  ];
  const radius = opts.radius ?? 2.6;
  return makeBoltGraph({
    id: opts.id,
    doc: opts.doc,
    lexicon: opts.lexicon,
    carrierMeasure: "mana",
    speed: opts.speed ?? 20,
    duration: opts.duration ?? 2.0,
    gravity: opts.gravity ?? 0.15,
    radius: 0.1,
    upkeepRate: 18,
    trail: {
      effects,
      weight: opts.trailWeight ?? 0.5,
      radius,
      falloff: 0.35,
      upkeepRate: 0,
    },
    endBurst: {
      effects,
      weight: 1,
      radius,
      falloff: 0.35,
      upkeepRate: 25,
    },
  });
}

export interface SpellsToOptions extends GraphDocMeta {
  effects: readonly EmitEffect[];
  radius?: number;
  upkeepRate?: number;
  dirMode?: number;
  transmuteWeight?: number;
}

/** Builds a wide-area Spells-To-X conversion field graph. */
export function makeSpellsToGraph(opts: SpellsToOptions): V1GraphDoc {
  const tw = opts.transmuteWeight ?? 0.35;
  const [wTransmute, wPayload] = dyadicBudgetPair(tw, 1);
  const nodes: V1NodeDoc[] = [makeEntryNode("mana", { name: "in" })];
  const channels: V1ChannelDoc[] = [];
  const defaults: EmitParamInput = {
    radius: opts.radius ?? 6.5,
    shape: SHAPE.SPHERE,
    upkeepRate: opts.upkeepRate ?? 40,
    falloff: 0.3,
    dirMode: opts.dirMode ?? DIR_MODE.RADIAL,
  };

  appendEmitEffects(
    nodes,
    channels,
    "in",
    "none",
    [{ measure: "transmute", weight: 1 }],
    wTransmute,
    "convert",
    defaults,
  );
  appendEmitEffects(nodes, channels, "in", "none", opts.effects, wPayload, "payload", defaults);

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface CurseOptions extends GraphDocMeta {
  extraEffects?: readonly EmitEffect[];
  curseWeight?: number;
  speed?: number;
  duration?: number;
  radius?: number;
  upkeepRate?: number;
}

/** Builds a Weakening / Venomous / Elemental Curse carrier graph. */
export function makeCurseGraph(opts: CurseOptions = {}): V1GraphDoc {
  const cw = opts.curseWeight ?? 0.65;
  const effects: EmitEffect[] = [
    { measure: "curse", weight: cw },
    ...(opts.extraEffects && opts.extraEffects.length > 0
      ? opts.extraEffects
      : [{ measure: "cohesion" as const, weight: Math.max(0.05, 1 - cw), sign: -1 }]),
  ];
  const burst: EmitGroupSpec = {
    effects,
    weight: 1,
    radius: opts.radius ?? 1.8,
    falloff: 0.5,
    upkeepRate: opts.upkeepRate ?? 25,
  };
  return makeBoltGraph({
    id: opts.id,
    doc: opts.doc,
    lexicon: opts.lexicon,
    carrierMeasure: "curse",
    speed: opts.speed ?? 30,
    duration: opts.duration ?? 1.6,
    gravity: 0.08,
    radius: 0.08,
    upkeepRate: 6,
    endBurst: burst,
  });
}

export interface CloudOptions extends GraphDocMeta {
  effects: readonly EmitEffect[];
  entryMeasure?: SandboxMeasureName;
  radius?: number;
  rate?: number;
  cooldown?: number;
  sweepRate?: number;
  falloff?: number;
}

/** Builds a periodic Cloud spell pouring material or elemental strikes over an area. */
export function makeCloudGraph(opts: CloudOptions): V1GraphDoc {
  const radius = opts.radius ?? 3.4;
  const nodes: V1NodeDoc[] = [
    makeEntryNode(opts.entryMeasure ?? "mana", { name: "in" }),
    makeConceptNode(
      "periodic",
      "mana",
      "periodic",
      periodicParams({
        rate: opts.rate ?? 30,
        cooldown: opts.cooldown ?? 0.35,
        radius,
        sweepRate: opts.sweepRate ?? 0,
        orbitMode: 0,
      }),
    ),
  ];
  const channels: V1ChannelDoc[] = [{ from: "in", to: "periodic", weight: 1 }];
  const emitDefaults: EmitParamInput = {
    radius: radius + 0.2,
    shape: SHAPE.SPHERE,
    upkeepRate: 0,
    falloff: opts.falloff ?? 0.4,
  };

  appendEmitEffects(nodes, channels, "periodic", "match", opts.effects, 1, "rain", emitDefaults);
  appendEmitEffects(nodes, channels, "periodic", "rest", opts.effects, 1, "rain_end", emitDefaults);

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface OrbitOptions extends GraphDocMeta {
  entryMeasure?: SandboxMeasureName;
  carrierMeasure?: SandboxMeasureName;
  orbitMeasure?: SandboxMeasureName;
  pulseThreshold?: number;
  carrier?: BoltOptions;
  /** Fraction of carrier `FLOW` feeding the orbiting satellites (default `0.5`). */
  orbitWeight?: number;
  orbitRadius?: number;
  angularSpeed?: number;
  orbitRate?: number;
  orbitCooldown?: number;
  satelliteEffects?: readonly EmitEffect[];
  satelliteRadius?: number;
  endEffects?: readonly EmitEffect[];
  endRadius?: number;
}

/**
 * Builds an Orbit carrier + satellite graph (`proj --FLOW--> periodic(orbitMode=1)`)
 * preserving `x_in _|_ x_out` locus isolation and cross-measure APSP conversions.
 */
export function makeOrbitGraph(opts: OrbitOptions = {}): V1GraphDoc {
  const carrierMeasure = opts.carrierMeasure ?? "heat";
  const orbitMeasure = opts.orbitMeasure ?? "frost";
  const entryMeasure = opts.entryMeasure ?? carrierMeasure;

  const nodes: V1NodeDoc[] = [
    makeEntryNode(entryMeasure, {
      name: "in",
      threshold: opts.pulseThreshold,
    }),
    makeConceptNode(
      "proj",
      carrierMeasure,
      "projectile",
      projectileParams({
        speed: opts.carrier?.speed ?? 12,
        upkeepRate: opts.carrier?.upkeepRate ?? 16,
        duration: opts.carrier?.duration ?? 2.8,
        gravity: opts.carrier?.gravity ?? 0.05,
        radius: opts.carrier?.radius ?? 0.12,
        ...opts.carrier,
      }),
    ),
    makeConceptNode(
      "orbit",
      orbitMeasure,
      "periodic",
      periodicParams({
        rate: opts.orbitRate ?? 28,
        cooldown: opts.orbitCooldown ?? 0.25,
        radius: opts.orbitRadius ?? 2.0,
        sweepRate: opts.angularSpeed ?? 4.0,
        orbitMode: 1,
      }),
    ),
  ];

  const channels: V1ChannelDoc[] = [
    { from: "in", to: "proj", weight: 1 },
    {
      from: "proj",
      to: "orbit",
      exit: "flow",
      weight: dyadicShare(opts.orbitWeight ?? 0.5, 1),
    },
  ];

  const satEffects = opts.satelliteEffects ?? [{ measure: orbitMeasure, weight: 1 }];
  const satDefaults: EmitParamInput = {
    radius: opts.satelliteRadius ?? 1.2,
    shape: SHAPE.SPHERE,
    upkeepRate: 0,
    falloff: 1,
  };
  appendEmitEffects(nodes, channels, "orbit", "match", satEffects, 1, "sat_hit", satDefaults);
  appendEmitEffects(nodes, channels, "orbit", "rest", satEffects, 1, "sat_end", satDefaults);

  const endEffects = opts.endEffects ?? [{ measure: carrierMeasure, weight: 1 }];
  appendEmitEffects(nodes, channels, "proj", "rest", endEffects, 1, "burst", {
    radius: opts.endRadius ?? 3.2,
    shape: SHAPE.SPHERE,
    upkeepRate: 0,
    falloff: 1.1,
    dirMode: DIR_MODE.RADIAL,
  });

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

/* ========================================================================= */
/* 6. Field Modulators, Delays, Coincidence LIF & 0D Graph Spells            */
/* ========================================================================= */

export interface ModulateOptions extends ModulateParamInput, GraphDocMeta {
  measure?: SandboxMeasureName;
  entryMeasure?: SandboxMeasureName;
  pulseThreshold?: number;
  /** Optional lobbed carrier deploying the field ahead. */
  carrier?: BoltOptions;
  /** Optional recoil burst emitted via `REST` when a shield/field shatters early. */
  recoil?: readonly EmitEffect[];
  recoilRadius?: number;
  /** Optional parallel effects running alongside the modulator from `in`. */
  companionEffects?: readonly EmitEffect[];
  companionWeight?: number;
  companionRadius?: number;
  companionUpkeepRate?: number;
}

/** Builds a field-modulation graph (Gravity, Haste/Slow, Friction, Arcane Shield, Silence, Ward-Seal). */
export function makeModulateGraph(opts: ModulateOptions): V1GraphDoc {
  const measure = opts.measure ?? "mana";
  const entryMeasure = opts.entryMeasure ?? measure;
  const nodes: V1NodeDoc[] = [
    makeEntryNode(entryMeasure, {
      name: "in",
      threshold: opts.pulseThreshold,
    }),
  ];
  const channels: V1ChannelDoc[] = [];

  let sourceRef: V1LocalRef = "in";
  let sourceExit: V1ExitKind = "none";

  if (opts.carrier) {
    nodes.push(
      makeConceptNode(
        "proj",
        opts.carrier.carrierMeasure ?? entryMeasure,
        "projectile",
        projectileParams({
          speed: opts.carrier.speed ?? 10,
          duration: opts.carrier.duration ?? 0.6,
          gravity: opts.carrier.gravity ?? 0.3,
          radius: opts.carrier.radius ?? 0.16,
          ...opts.carrier,
        }),
      ),
    );
    channels.push({ from: "in", to: "proj", weight: 1 });
    sourceRef = "proj";
    sourceExit = "rest";
  }

  const hasCompanion = Boolean(opts.companionEffects && opts.companionEffects.length > 0);
  const compShare = Math.min(0.95, Math.max(0.05, opts.companionWeight ?? 0.5));
  const [modWeight, compWeight] = hasCompanion
    ? dyadicBudgetPair(1 - compShare, 1)
    : [1, 0];

  nodes.push(
    makeConceptNode(
      "mod",
      measure,
      "modulate",
      modulateParams({
        kind: opts.kind ?? MOD_KIND.GRAVITY,
        radius: opts.radius ?? 3.5,
        strength: opts.strength ?? 1,
        upkeepRate: opts.upkeepRate ?? 20,
        shatterRatio: opts.shatterRatio ?? 0,
      }),
    ),
  );
  const modCh: V1ChannelDoc = { from: sourceRef, to: "mod", weight: modWeight };
  if (sourceExit !== "none") modCh.exit = sourceExit;
  channels.push(modCh);

  if (hasCompanion) {
    appendEmitEffects(
      nodes,
      channels,
      sourceRef,
      sourceExit,
      opts.companionEffects!,
      compWeight,
      "companion",
      {
        radius: opts.companionRadius ?? opts.radius ?? 3.5,
        upkeepRate: opts.companionUpkeepRate ?? 20,
        falloff: 0.5,
      },
    );
  }

  if (opts.recoil && opts.recoil.length > 0) {
    appendEmitEffects(nodes, channels, "mod", "rest", opts.recoil, 1, "recoil", {
      radius: opts.recoilRadius ?? 3.0,
      shape: SHAPE.SPHERE,
      upkeepRate: 0,
      falloff: 1,
      dirMode: DIR_MODE.RADIAL,
    });
  }

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface DelayOptions extends DelayParamInput, GraphDocMeta {
  entryMeasure?: SandboxMeasureName;
  delayMeasure?: SandboxMeasureName;
  carrier?: BoltOptions;
  /** Optional telegraph / warning emission running concurrently with the delay. */
  warningEffects?: readonly EmitEffect[];
  warningWeight?: number;
  warningRadius?: number;
  effects?: readonly EmitEffect[];
  burstRadius?: number;
  burstShape?: number;
  burstDirMode?: number;
  burstUpkeepRate?: number;
  /** Optional downstream subgraph triggered on `delay` completion (`REST`) as a 2-instance graph. */
  payloadSubgraph?: V1SubgraphDoc;
}

/** Builds a timed Delay / Phased Charge / Death Cross graph. */
export function makeDelayGraph(opts: DelayOptions = {}): V1GraphDoc {
  const entryMeasure = opts.entryMeasure ?? "mana";
  const delayMeasure = opts.delayMeasure ?? entryMeasure;
  const nodes: V1NodeDoc[] = [makeEntryNode(entryMeasure, { name: "in" })];
  const channels: V1ChannelDoc[] = [];

  let sourceRef: V1LocalRef = "in";
  let sourceExit: V1ExitKind = "none";

  if (opts.carrier) {
    nodes.push(
      makeConceptNode(
        "proj",
        opts.carrier.carrierMeasure ?? entryMeasure,
        "projectile",
        projectileParams({
          speed: opts.carrier.speed ?? 10,
          duration: opts.carrier.duration ?? 0.6,
          gravity: opts.carrier.gravity ?? 0.3,
          radius: opts.carrier.radius ?? 0.16,
          ...opts.carrier,
        }),
      ),
    );
    channels.push({ from: "in", to: "proj", weight: 1 });
    sourceRef = "proj";
    sourceExit = "rest";
  }

  const hasWarning = Boolean(opts.warningEffects && opts.warningEffects.length > 0);
  const [warnW, delayW] = hasWarning ? dyadicBudgetPair(opts.warningWeight ?? 0.12, 1) : [0, 1];

  if (hasWarning) {
    appendEmitEffects(
      nodes,
      channels,
      sourceRef,
      sourceExit,
      opts.warningEffects!,
      warnW,
      "warn",
      {
        radius: opts.warningRadius ?? opts.radius ?? 1.2,
        upkeepRate: 12,
        falloff: 1,
      },
    );
  }

  nodes.push(
    makeConceptNode(
      "delay",
      delayMeasure,
      "delay",
      delayParams({
        duration: opts.duration ?? 1.2,
        radius: opts.radius ?? 1.0,
      }),
    ),
  );
  const delayCh: V1ChannelDoc = { from: sourceRef, to: "delay", weight: delayW };
  if (sourceExit !== "none") delayCh.exit = sourceExit;
  channels.push(delayCh);

  if (opts.payloadSubgraph) {
    const timerSub = makeSubgraph(nodes, channels, { id: "delay_stage" });
    return multiInstanceGraph({
      subgraphs: { delay_stage: timerSub, payload: opts.payloadSubgraph },
      instances: [
        { graph: "delay_stage", name: "timer" },
        { graph: "payload", name: "payload" },
      ],
      channels: [
        {
          from: instEnd("timer", "delay"),
          to: instEnd("payload", defaultEntryRef(opts.payloadSubgraph)),
          exit: "rest",
          weight: 1,
        },
      ],
      id: opts.id,
      doc: opts.doc,
      lexicon: opts.lexicon,
    });
  }

  const effects = opts.effects ?? [
    { measure: "heat", weight: 0.5 },
    { measure: "kinetic", weight: 0.5 },
  ];
  appendEmitEffects(nodes, channels, "delay", "rest", effects, 1, "burst", {
    radius: opts.burstRadius ?? 3.2,
    shape: opts.burstShape ?? SHAPE.SPHERE,
    upkeepRate: opts.burstUpkeepRate ?? 0,
    falloff: 1.2,
    dirMode: opts.burstDirMode ?? DIR_MODE.RADIAL,
  });

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface CoincidenceSourceSpec {
  name?: string;
  measure: SandboxMeasureName;
  /** Optional travel carrier leg (`projectile` or `thread`) before arriving at the leaky LIF gate. */
  carrier?:
    | ({ kind: "projectile" } & ProjectileParamInput)
    | ({ kind: "thread" } & ThreadParamInput);
}

export interface CoincidenceOptions extends GraphDocMeta {
  sources?: readonly CoincidenceSourceSpec[];
  gateMeasure?: SandboxMeasureName;
  threshold?: number;
  leak?: number;
  effects?: readonly EmitEffect[];
  burstRadius?: number;
  burstShape?: number;
}

/**
 * Builds a multi-source coincidence convergence graph feeding a shared leaky LIF
 * accumulator (`threshold > 0`, `leak > 0`) that fires a crisp `FlowKind.PULSE`
 * only when converging streams coincide within the leak window.
 */
export function makeCoincidenceGraph(opts: CoincidenceOptions = {}): V1GraphDoc {
  const sources: readonly CoincidenceSourceSpec[] =
    opts.sources && opts.sources.length >= 2
      ? opts.sources
      : [
          { name: "source_heat", measure: "heat" },
          { name: "source_frost", measure: "frost" },
        ];

  const gateMeasure = opts.gateMeasure ?? "mana";
  const threshold = Math.max(0.01, opts.threshold ?? 45);
  const leak = Math.max(0.01, opts.leak ?? 0.5);

  const subgraphs: Record<string, V1SubgraphDoc> = {};
  const instances: V1InstanceDoc[] = [];
  const channels: V1ChannelDoc[] = [];

  // Shared leaky LIF gate subgraph
  const gateNodes: V1NodeDoc[] = [
    makeEntryNode(gateMeasure, { name: "gate", threshold, leak }),
  ];
  const gateChannels: V1ChannelDoc[] = [];
  const effects = opts.effects ?? [
    { measure: "kinetic", weight: 0.6 },
    { measure: "cohesion", weight: 0.4, sign: -1 },
  ];
  appendEmitEffects(gateNodes, gateChannels, "gate", "none", effects, 1, "surge", {
    radius: opts.burstRadius ?? 4.5,
    shape: opts.burstShape ?? SHAPE.SPHERE,
    upkeepRate: 0,
    falloff: 1.1,
    dirMode: DIR_MODE.RADIAL,
  });
  subgraphs.gate = makeSubgraph(gateNodes, gateChannels, { id: "gate" });

  for (let i = 0; i < sources.length; i++) {
    const src = sources[i]!;
    const key = src.name ?? `src_${i}`;
    if (src.carrier?.kind === "projectile") {
      const { kind: _k, ...pParams } = src.carrier;
      subgraphs[key] = makeSubgraph(
        [
          makeEntryNode(src.measure, { name: "in" }),
          makeConceptNode("leg", src.measure, "projectile", projectileParams(pParams)),
        ],
        [{ from: "in", to: "leg", weight: 1 }],
        { id: key },
      );
      instances.push({ graph: key, name: key });
      channels.push({
        from: instEnd(key, "leg"),
        to: instEnd("gate", "gate"),
        exit: "rest",
        weight: 1,
      });
    } else if (src.carrier?.kind === "thread") {
      const { kind: _k, ...tParams } = src.carrier;
      subgraphs[key] = makeSubgraph(
        [
          makeEntryNode(src.measure, { name: "in" }),
          makeConceptNode("leg", src.measure, "thread", threadParams(tParams)),
        ],
        [{ from: "in", to: "leg", weight: 1 }],
        { id: key },
      );
      instances.push({ graph: key, name: key });
      channels.push({
        from: instEnd(key, "leg"),
        to: instEnd("gate", "gate"),
        exit: "rest",
        weight: 1,
      });
    } else {
      subgraphs[key] = makeSubgraph([makeEntryNode(src.measure, { name: "in" })], undefined, {
        id: key,
      });
      instances.push({ graph: key, name: key });
      channels.push({
        from: instEnd(key, "in"),
        to: instEnd("gate", "gate"),
        weight: 1,
      });
    }
  }

  instances.push({ graph: "gate", name: "gate" });

  return multiInstanceGraph({
    subgraphs,
    instances,
    channels,
    id: opts.id,
    doc: opts.doc,
    lexicon: opts.lexicon,
  });
}

export interface SocialOptions extends ThreadParamInput, GraphDocMeta {
  mode?: "thread" | "sensor" | "modulate";
  entryMeasure?: SandboxMeasureName;
  carrierMeasure?: SandboxMeasureName;
  /** Delivered at each visited actor (`MATCH`) during thread propagation. */
  contactEffects?: readonly EmitEffect[];
  /** Delivered at terminal thread closure (`REST`) or sensor trigger. */
  endEffects?: readonly EmitEffect[];
  /** Modulator configuration for `'modulate'` or `'sensor'` crackdown modes. */
  modKind?: number;
  modStrength?: number;
  modUpkeepRate?: number;
  modWeight?: number;
  /** Sensor parameters for `'sensor'` mode (`SENSOR_KIND.RUMOR`). */
  sensorThreshold?: number;
  sensorRadius?: number;
  sensorHoldMode?: number;
}

/** Builds a native 0D Social Network graph (`rumor`, `attention`, `trust`, `reputation`, `influence`, `fear`). */
export function makeSocialGraph(opts: SocialOptions = {}): V1GraphDoc {
  const mode = opts.mode ?? "thread";
  const entryMeasure = opts.entryMeasure ?? "attention";

  if (mode === "modulate") {
    return makeModulateGraph({
      id: opts.id,
      doc: opts.doc,
      entryMeasure,
      measure: opts.carrierMeasure ?? "influence",
      kind: opts.modKind ?? MOD_KIND.AMPLIFY,
      radius: opts.sensorRadius ?? 4.0,
      strength: opts.modStrength ?? 0.75,
      upkeepRate: opts.modUpkeepRate ?? 18,
      companionEffects: opts.endEffects,
      companionWeight: opts.modWeight !== undefined ? 1 - opts.modWeight : 0.6,
    });
  }

  if (mode === "sensor") {
    const nodes: V1NodeDoc[] = [
      makeEntryNode(entryMeasure, { name: "in" }),
      makeConceptNode(
        "sensor",
        "rumor",
        "sensor",
        sensorParams({
          kind: SENSOR_KIND.RUMOR,
          radius: opts.sensorRadius ?? 2.0,
          threshold: opts.sensorThreshold ?? 12,
          holdMode: opts.sensorHoldMode ?? 1,
          gain: 1,
        }),
      ),
    ];
    const channels: V1ChannelDoc[] = [{ from: "in", to: "sensor", weight: 1 }];
    const [modW, emitW] = dyadicBudgetPair(opts.modWeight ?? 0.55, 1);

    nodes.push(
      makeConceptNode(
        "crackdown",
        "influence",
        "modulate",
        modulateParams({
          kind: opts.modKind ?? MOD_KIND.SILENCE,
          radius: opts.sensorRadius ?? 2.0,
          strength: opts.modStrength ?? 0.85,
          upkeepRate: opts.modUpkeepRate ?? 18,
        }),
      ),
    );
    channels.push({ from: "sensor", to: "crackdown", exit: "match", weight: modW });

    const endEffects = opts.endEffects ?? [
      { measure: "influence", weight: 0.55 },
      { measure: "fear", weight: 0.45, sign: -1 },
    ];
    appendEmitEffects(nodes, channels, "sensor", "match", endEffects, emitW, "order", {
      radius: opts.sensorRadius ?? 2.0,
      shape: SHAPE.POINT,
      upkeepRate: 0,
    });
    return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
  }

  // Default: `'thread'` 0D rumor / stealth-leak propagation across social trust edges.
  const nodes: V1NodeDoc[] = [
    makeEntryNode(entryMeasure, { name: "in" }),
    makeConceptNode(
      "thread",
      opts.carrierMeasure ?? "rumor",
      "thread",
      threadParams({
        hops: opts.hops ?? 4,
        hopDelay: opts.hopDelay ?? 0.45,
        minWeight: opts.minWeight ?? 0.25,
        stealth: opts.stealth ?? 0,
        bias: opts.bias ?? 0,
        echo: opts.echo ?? 0.35,
        scopeMode: opts.scopeMode ?? THREAD_SCOPE.HOPS,
      }),
    ),
  ];
  const channels: V1ChannelDoc[] = [{ from: "in", to: "thread", weight: 1 }];

  const contactEffects = opts.contactEffects ?? [
    { measure: "rumor", weight: 0.6 },
    { measure: "attention", weight: 0.4 },
  ];
  const endEffects = opts.endEffects ?? [
    { measure: "fear", weight: 0.55 },
    { measure: "trust", weight: 0.45, sign: -1 },
  ];

  appendEmitEffects(nodes, channels, "thread", "match", contactEffects, 1, "hop_emit", {
    radius: 1.0,
    shape: SHAPE.POINT,
    upkeepRate: 0,
  });
  appendEmitEffects(nodes, channels, "thread", "rest", endEffects, 1, "end_emit", {
    radius: 2.0,
    shape: SHAPE.SPHERE,
    upkeepRate: 0,
  });

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}

export interface OccultOptions extends ThreadParamInput, GraphDocMeta {
  mode?: "thread" | "sensor" | "modulate";
  entryMeasure?: SandboxMeasureName;
  carrierMeasure?: SandboxMeasureName;
  /** Delivered at each visited sanctum node (`MATCH`) during ritual thread traversal. */
  contactEffects?: readonly EmitEffect[];
  /** Delivered on terminal thread closure (`REST`) or divination trigger. */
  endEffects?: readonly EmitEffect[];
  /** Optional terminal modulation (e.g. `MOD_KIND.CONCEAL`) applied on `REST`. */
  modKind?: number;
  modStrength?: number;
  modUpkeepRate?: number;
  modWeight?: number;
  /** Sensor parameters for `'sensor'` mode (`SENSOR_KIND.OMEN`). */
  sensorThreshold?: number;
  sensorRadius?: number;
  sensorHoldMode?: number;
}

/** Builds a native 0D Occult Sympathetic-Causality graph (`spirit`, `corruption`, `resonance`, `omen`, `vitality`). */
export function makeOccultGraph(opts: OccultOptions = {}): V1GraphDoc {
  const mode = opts.mode ?? "thread";
  const entryMeasure = opts.entryMeasure ?? "spirit";

  if (mode === "modulate") {
    return makeModulateGraph({
      id: opts.id,
      doc: opts.doc,
      entryMeasure,
      measure: opts.carrierMeasure ?? "spirit",
      kind: opts.modKind ?? MOD_KIND.WARD_SEAL,
      radius: opts.sensorRadius ?? 4.0,
      strength: opts.modStrength ?? 0.85,
      upkeepRate: opts.modUpkeepRate ?? 16,
      companionEffects: opts.endEffects ?? [
        { measure: "corruption", weight: 0.6, sign: -1 },
        { measure: "vitality", weight: 0.4 },
      ],
      companionWeight: opts.modWeight !== undefined ? 1 - opts.modWeight : 0.5,
    });
  }

  if (mode === "sensor") {
    const nodes: V1NodeDoc[] = [
      makeEntryNode(entryMeasure, { name: "in" }),
      makeConceptNode(
        "sensor",
        "omen",
        "sensor",
        sensorParams({
          kind: SENSOR_KIND.OMEN,
          radius: opts.sensorRadius ?? 2.0,
          threshold: opts.sensorThreshold ?? 6,
          holdMode: opts.sensorHoldMode ?? 1,
          gain: 1,
        }),
      ),
    ];
    const channels: V1ChannelDoc[] = [{ from: "in", to: "sensor", weight: 1 }];
    const endEffects = opts.endEffects ?? [
      { measure: "spirit", weight: 0.55 },
      { measure: "resonance", weight: 0.45 },
    ];
    appendEmitEffects(nodes, channels, "sensor", "match", endEffects, 1, "divine", {
      radius: opts.sensorRadius ?? 2.0,
      shape: SHAPE.POINT,
      upkeepRate: 0,
    });
    return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
  }

  // Default: `'thread'` 0D sympathetic bloodline / covenant ritual thread.
  const nodes: V1NodeDoc[] = [
    makeEntryNode(entryMeasure, { name: "in" }),
    makeConceptNode(
      "thread",
      opts.carrierMeasure ?? "omen",
      "thread",
      threadParams({
        hops: opts.hops ?? 4,
        hopDelay: opts.hopDelay ?? 0.4,
        minWeight: opts.minWeight ?? 0.2,
        stealth: opts.stealth ?? 0.55,
        bias: opts.bias ?? 0,
        echo: opts.echo ?? 0.5,
        scopeMode: opts.scopeMode ?? THREAD_SCOPE.BLOODLINE,
      }),
    ),
  ];
  const channels: V1ChannelDoc[] = [{ from: "in", to: "thread", weight: 1 }];

  const contactEffects = opts.contactEffects ?? [
    { measure: "omen", weight: 0.5 },
    { measure: "corruption", weight: 0.5 },
  ];
  appendEmitEffects(nodes, channels, "thread", "match", contactEffects, 1, "rite_hop", {
    radius: 1.0,
    shape: SHAPE.POINT,
    upkeepRate: 0,
  });

  if (opts.modKind !== undefined) {
    nodes.push(
      makeConceptNode(
        "rite_mod",
        opts.carrierMeasure ?? "spirit",
        "modulate",
        modulateParams({
          kind: opts.modKind,
          radius: 2.0,
          strength: opts.modStrength ?? 0.65,
          upkeepRate: opts.modUpkeepRate ?? 15,
        }),
      ),
    );
    channels.push({ from: "thread", to: "rite_mod", exit: "rest", weight: 1 });
  } else {
    const endEffects = opts.endEffects ?? [
      { measure: "corruption", weight: 0.55 },
      { measure: "vitality", weight: 0.45, sign: -1 },
    ];
    appendEmitEffects(nodes, channels, "thread", "rest", endEffects, 1, "rite_end", {
      radius: 2.0,
      shape: SHAPE.SPHERE,
      upkeepRate: 0,
    });
  }

  return directGraph(nodes, channels, { id: opts.id, doc: opts.doc, lexicon: opts.lexicon });
}
