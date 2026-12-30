/**
 * Concise, schema-valid OGMR v1.0.0 `ogmr-graph/1.0.0` graph builders targeting
 * all 5 layered domain-native lexicons (`core`, `physical`, `alchemy`, `social`,
 * `occult`).
 *
 * Every builder emits strict Draft 2020-12 JSON backed by exact binary64 dyadic
 * sub-Markov weights (`2^-50` grid) and genuine OGMR exit topology (`FLOW`,
 * `MATCH`, `REST`, `NONE`) with zero artificial `contact` wrapper nodes.
 */
import {
  ALCHEMY_EXTRA_CONCEPTS,
  ALCHEMY_EXTRA_MEASURES,
  ALCHEMY_LEXICON_ID,
  CONCEPT_DEFAULTS,
  OCCULT_LEXICON_ID,
  PHYSICAL_LEXICON_ID,
  SOCIAL_LEXICON_ID,
  conceptParams,
  type OccultConceptName,
  type OccultMeasureName,
  type ProjectileParamInput,
  type ScatterParamInput,
  type SocialConceptName,
  type SocialMeasureName,
} from "./lexicon.ts";
import type {
  LexiconId,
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
/* 1. Exact Binary64 Dyadic Sub-Markov Weight Arithmetic (`2^-50` Grid)      */
/* ========================================================================= */

const DYADIC_SCALE = 1125899906842624; // 2^50 (exact integer < 2^53)
const DYADIC_SCALE_BIG = 1125899906842624n;

/**
 * Computes an exact IEEE-754 dyadic rational `floor((num / den) * 2^50) / 2^50`
 * clamped to `[0, 1]`, guaranteeing `den * dyadicShare(num, den) <= num` in
 * exact rational arithmetic for all positive integers `num <= den`.
 */
export function dyadicShare(num: number, den = 1): number {
  if (!Number.isFinite(num) || !Number.isFinite(den) || num <= 0 || den <= 0) {
    return 0;
  }
  if (num >= den) return 1;
  if (Number.isInteger(num) && Number.isInteger(den)) {
    const units = (BigInt(num) * DYADIC_SCALE_BIG) / BigInt(den);
    return Number(units) / DYADIC_SCALE;
  }
  let units = Math.min(DYADIC_SCALE, Math.floor((num / den) * DYADIC_SCALE));
  if (units > 0 && (units / DYADIC_SCALE) * den > num) {
    units--;
  }
  return units / DYADIC_SCALE;
}

/**
 * Normalizes an array of non-negative weights onto the exact `2^-50` dyadic
 * grid so the exact rational sum is guaranteed `<= budget <= 1.0`.
 */
export function dyadicWeights(weights: readonly number[], budget = 1): number[] {
  if (weights.length === 0) return [];
  const clampedBudget = Number.isFinite(budget) ? Math.max(0, Math.min(1, budget)) : 0;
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
 * Splits `totalBudget` into an exact dyadic pair `[first, remainder]`
 * satisfying `first + remainder <= totalBudget <= 1.0` in exact rationals.
 */
export function dyadicBudgetPair(firstShare: number, totalBudget = 1): [number, number] {
  const clampedTotal = Number.isFinite(totalBudget)
    ? Math.max(0, Math.min(1, totalBudget))
    : 1;
  const totalUnits = Math.floor(clampedTotal * DYADIC_SCALE);
  const clampedFirst = Number.isFinite(firstShare)
    ? Math.max(0, Math.min(clampedTotal, firstShare))
    : 0;
  const firstUnits = Math.min(totalUnits, Math.floor(clampedFirst * DYADIC_SCALE));
  const remUnits = totalUnits - firstUnits;
  return [firstUnits / DYADIC_SCALE, remUnits / DYADIC_SCALE];
}

/* ========================================================================= */
/* 2. Primitive Node, Channel, Subgraph & Graph Constructors                 */
/* ========================================================================= */

/** Creates a conceptless entry or router node (no `params` field). */
export function makeEntryNode(name: string, measure: string): V1NodeDoc {
  return { name, measure };
}

/** Creates a conceptless leaky integrate-and-fire (LIF) accumulator node. */
export function makeLifNode(
  name: string,
  measure: string,
  threshold: number,
  leak = 0,
): V1NodeDoc {
  const node: V1NodeDoc = { name, measure };
  if (Number.isFinite(threshold) && threshold > 0) node.threshold = threshold;
  if (Number.isFinite(leak) && leak > 0) node.leak = leak;
  return node;
}

/**
 * Creates a concept node with optional range-clamped named parameters (or
 * raw positional `number[]`), optional `measure`, and optional LIF gating.
 *
 * When `params` is omitted or partial for a registered concept, missing fields
 * are filled from `CONCEPT_DEFAULTS` and clamped to the lexicon's valid bounds.
 */
export function makeConceptNode(
  name: string,
  concept: string,
  params?: Record<string, number> | number[],
  measure?: string | null,
  opts?: { threshold?: number; leak?: number },
): V1NodeDoc {
  const node: V1NodeDoc = { name, concept };
  if (measure !== undefined) node.measure = measure;
  if (opts?.threshold !== undefined && opts.threshold > 0) node.threshold = opts.threshold;
  if (opts?.leak !== undefined && opts.leak > 0) node.leak = opts.leak;

  if (Array.isArray(params)) {
    if (params.length > 0) node.params = [...params];
  } else if (params !== undefined) {
    const resolved = conceptParams(concept, params);
    if (Object.keys(resolved).length > 0) node.params = resolved;
  } else {
    const defaults = CONCEPT_DEFAULTS[concept];
    if (defaults && Object.keys(defaults).length > 0) {
      node.params = { ...defaults };
    }
  }
  return node;
}

/** Creates an instance-qualified endpoint `{ instance, node }`. */
export function instEnd(instance: V1LocalRef, node: V1LocalRef): V1EndpointDoc {
  return { instance, node };
}

/** Creates a directed channel document with optional `exit`, `weight`, and `bandwidth`. */
export function makeChannel(
  from: V1EndpointDoc,
  to: V1EndpointDoc,
  opts?: { exit?: V1ExitKind; weight?: number; bandwidth?: number | null },
): V1ChannelDoc {
  const ch: V1ChannelDoc = { from, to };
  if (opts?.exit && opts.exit !== "none") ch.exit = opts.exit;
  if (opts?.weight !== undefined) ch.weight = opts.weight;
  if (opts?.bandwidth !== undefined) ch.bandwidth = opts.bandwidth;
  return ch;
}

/** Creates a reusable inline `V1SubgraphDoc` omitting redundant inner `format`/`lexicon`. */
export function makeSubgraph(
  nodes: V1NodeDoc[],
  channels?: V1ChannelDoc[],
  meta?: {
    id?: string;
    doc?: string;
    subgraphs?: Record<string, V1SubgraphDoc>;
    instances?: V1InstanceDoc[];
  },
): V1SubgraphDoc {
  const sub: V1SubgraphDoc = {};
  if (meta?.id) sub.id = meta.id;
  if (meta?.doc) sub.doc = meta.doc;
  if (meta?.subgraphs && Object.keys(meta.subgraphs).length > 0) sub.subgraphs = meta.subgraphs;
  if (nodes.length > 0) sub.nodes = nodes;
  if (meta?.instances && meta.instances.length > 0) sub.instances = meta.instances;
  if (channels && channels.length > 0) sub.channels = channels;
  return sub;
}

/** Builds a clean direct root `ogmr-graph/1.0.0` document targeting `lexicon`. */
export function directGraph(
  lexicon: LexiconId | string,
  nodes: V1NodeDoc[],
  channels?: V1ChannelDoc[],
  id?: string,
  doc?: string,
): V1GraphDoc {
  const graph: V1GraphDoc = {
    format: "ogmr-graph/1.0.0",
    lexicon,
    nodes,
  };
  if (id) graph.id = id;
  if (doc) graph.doc = doc;
  if (channels && channels.length > 0) graph.channels = channels;
  return graph;
}

/**
 * Builds a modular composed `ogmr-graph/1.0.0` document combining reusable
 * inline `subgraphs`, optional local glue `nodes`, child `instances`, and
 * symmetric `channels`.
 */
export function composedGraph(
  lexicon: LexiconId | string,
  subgraphs: Record<string, V1SubgraphDoc>,
  nodes: V1NodeDoc[] | undefined,
  instances: V1InstanceDoc[],
  channels: V1ChannelDoc[],
  id?: string,
  doc?: string,
): V1GraphDoc {
  const graph: V1GraphDoc = {
    format: "ogmr-graph/1.0.0",
    lexicon,
  };
  if (id) graph.id = id;
  if (doc) graph.doc = doc;
  if (Object.keys(subgraphs).length > 0) graph.subgraphs = subgraphs;
  if (nodes && nodes.length > 0) graph.nodes = nodes;
  if (instances.length > 0) graph.instances = instances;
  if (channels.length > 0) graph.channels = channels;
  return graph;
}

/* ========================================================================= */
/* 3. Spatial Lexicon Auto-Selection & Shared Payload Helpers                */
/* ========================================================================= */

const ALCHEMY_EXTRA_MEASURE_SET: ReadonlySet<string> = new Set<string>(ALCHEMY_EXTRA_MEASURES);
const ALCHEMY_EXTRA_CONCEPT_SET: ReadonlySet<string> = new Set<string>(ALCHEMY_EXTRA_CONCEPTS);

function pickSpatialLexicon(
  explicit: LexiconId | undefined,
  nodes: readonly V1NodeDoc[],
): LexiconId {
  if (explicit) return explicit;
  for (const n of nodes) {
    if (typeof n.measure === "string" && ALCHEMY_EXTRA_MEASURE_SET.has(n.measure)) {
      return ALCHEMY_LEXICON_ID;
    }
    if (typeof n.concept === "string" && ALCHEMY_EXTRA_CONCEPT_SET.has(n.concept)) {
      return ALCHEMY_LEXICON_ID;
    }
  }
  return PHYSICAL_LEXICON_ID;
}

export interface EffectSpec {
  concept?: string;
  measure: string;
  params?: Record<string, number>;
  weight?: number;
}

export type AreaShaperConcept =
  | "area_polygon"
  | "area_cone"
  | "area_wall"
  | "area_ring";

function appendEffects(
  nodes: V1NodeDoc[],
  channels: V1ChannelDoc[],
  from: V1LocalRef,
  exit: V1ExitKind,
  effects: readonly EffectSpec[],
  defaultConcept: string,
  prefix: string,
  budget = 1,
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
    nodes.push(makeConceptNode(nodeName, e.concept ?? defaultConcept, e.params, e.measure));
    channels.push(makeChannel(from, nodeName, { exit, weight: w }));
  }
}

/* ========================================================================= */
/* 4. Spatial Builders: Bolt, Beam & Area Graphs                             */
/* ========================================================================= */

export interface BoltGraphOptions {
  lexicon?: LexiconId;
  id?: string;
  doc?: string;
  entryMeasure?: string;
  carrierMeasure?: string;
  /**
   * LIF pulse shaper inserted as `in -> lif -> projectile`.
   * Defaults to a fast-draining pulse gate (`{ threshold: 22, leak: 6.0 }` in
   * `makeBoltSubgraph`, `{ threshold: 50, leak: 6.0 }` in `makeBoltGraph`)
   * unless `lif: false` or `continuous: true` is specified.
   */
  lif?: { threshold: number; leak?: number } | false;
  /** When `true`, omits the default LIF gate so `projectile` runs continuously. */
  continuous?: boolean;
  /** Optional upstream `scatter` fan emitting `MATCH` loci into `projectile`. */
  scatter?: ScatterParamInput;
  projectile?: ProjectileParamInput;
  /** Optional impact area shaper inserted as `proj --MATCH--> area --FLOW--> payload`. */
  impactArea?: {
    concept: AreaShaperConcept;
    params?: Record<string, number>;
    measure?: string;
  };
  /** Single-payload shorthand (defaults to `manifest` of `"damage"`). */
  payloadConcept?: string;
  payloadMeasure?: string;
  payloadParams?: Record<string, number>;
  /** Multi-payload impact split via exact dyadic weights. */
  payloads?: readonly EffectSpec[];
  /** Optional continuous flight trail wired via `proj --FLOW--> trail`. */
  trail?: EffectSpec;
  /** Optional expiry residual effect wired via `proj --REST--> expire`. */
  onExpire?: EffectSpec;
}

const DEFAULT_SUBGRAPH_LIF = { threshold: 22, leak: 6.0 } as const;
const DEFAULT_BOLT_LIF = { threshold: 50, leak: 6.0 } as const;

function resolveTrailWeight(trail: EffectSpec, hasMatchOrRest: boolean): number {
  const requested =
    trail.weight !== undefined && Number.isFinite(trail.weight) && trail.weight > 0
      ? trail.weight
      : hasMatchOrRest
        ? 0.2
        : 1;
  const capped = hasMatchOrRest ? Math.min(0.25, requested) : Math.min(1, requested);
  return dyadicShare(capped, 1);
}

/**
 * Builds a reusable spatial bolt subgraph:
 *   `in -> lif -> (scatter? --MATCH-->) -> proj --MATCH--> (impactArea? --FLOW-->) hit`
 * with optional `FLOW` trail (capped when `MATCH`/`REST` exits exist) and `REST`
 * expiry burst, and ZERO fake `contact` node.
 */
export function makeBoltSubgraph(opts: BoltGraphOptions = {}): V1SubgraphDoc {
  const entryMeasure = opts.entryMeasure ?? "mana";
  const carrierMeasure = opts.carrierMeasure ?? entryMeasure;

  const nodes: V1NodeDoc[] = [makeEntryNode("in", entryMeasure)];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorIsConcept = false;

  const useLif = opts.continuous !== true && opts.lif !== false;
  if (useLif) {
    const lifSpec =
      opts.lif && typeof opts.lif === "object" ? opts.lif : DEFAULT_SUBGRAPH_LIF;
    const threshold =
      Number.isFinite(lifSpec.threshold) && lifSpec.threshold > 0
        ? lifSpec.threshold
        : DEFAULT_SUBGRAPH_LIF.threshold;
    const leak =
      lifSpec.leak !== undefined && Number.isFinite(lifSpec.leak) && lifSpec.leak >= 0
        ? lifSpec.leak
        : DEFAULT_SUBGRAPH_LIF.leak;
    nodes.push(makeLifNode("lif", entryMeasure, threshold, leak));
    channels.push(makeChannel(cursor, "lif", { weight: 1 }));
    cursor = "lif";
  }

  if (opts.scatter) {
    nodes.push(makeConceptNode("scatter", "scatter", opts.scatter as Record<string, number>, carrierMeasure));
    channels.push(makeChannel(cursor, "scatter", { exit: cursorIsConcept ? "match" : undefined, weight: 1 }));
    cursor = "scatter";
    cursorIsConcept = true;
  }

  nodes.push(
    makeConceptNode(
      "proj",
      "projectile",
      opts.projectile as Record<string, number> | undefined,
      carrierMeasure,
    ),
  );
  channels.push(
    makeChannel(cursor, "proj", {
      exit: cursorIsConcept ? "match" : undefined,
      weight: 1,
    }),
  );

  // MATCH impact payload(s), optionally shaped through an impact area operator
  const payloads: readonly EffectSpec[] =
    opts.payloads && opts.payloads.length > 0
      ? opts.payloads
      : [
          {
            concept: opts.payloadConcept ?? "manifest",
            measure: opts.payloadMeasure ?? "damage",
            params: opts.payloadParams,
            weight: 1,
          },
        ];

  const hasMatchOrRest = payloads.length > 0 || opts.onExpire !== undefined;

  // Optional FLOW trail along projectile flight (never starves MATCH/REST exits)
  if (opts.trail) {
    const trailW = resolveTrailWeight(opts.trail, hasMatchOrRest);
    nodes.push(
      makeConceptNode("trail", opts.trail.concept ?? "manifest", opts.trail.params, opts.trail.measure),
    );
    channels.push(makeChannel("proj", "trail", { exit: "flow", weight: trailW }));
  }

  if (opts.impactArea) {
    const areaMeasure = opts.impactArea.measure ?? carrierMeasure;
    nodes.push(
      makeConceptNode("area", opts.impactArea.concept, opts.impactArea.params, areaMeasure),
    );
    channels.push(makeChannel("proj", "area", { exit: "match", weight: 1 }));
    appendEffects(nodes, channels, "area", "flow", payloads, "manifest", "hit", 1);
  } else {
    appendEffects(nodes, channels, "proj", "match", payloads, "manifest", "hit", 1);
  }

  // Optional REST expiry burst
  if (opts.onExpire) {
    const expW = dyadicShare(opts.onExpire.weight ?? 1, 1);
    nodes.push(
      makeConceptNode(
        "expire",
        opts.onExpire.concept ?? "manifest",
        opts.onExpire.params,
        opts.onExpire.measure,
      ),
    );
    channels.push(makeChannel("proj", "expire", { exit: "rest", weight: expW }));
  }

  return makeSubgraph(nodes, channels, { id: opts.id, doc: opts.doc });
}

/**
 * Builds a canonical direct `ogmr-graph/1.0.0` bolt graph:
 *   `in -> lif -> projectile --MATCH--> manifest` (zero fake `contact` node).
 */
export function makeBoltGraph(opts: BoltGraphOptions = {}): V1GraphDoc {
  const effectiveLif =
    opts.continuous === true || opts.lif === false
      ? false
      : opts.lif !== undefined
        ? opts.lif
        : DEFAULT_BOLT_LIF;
  const sub = makeBoltSubgraph({ ...opts, lif: effectiveLif, id: undefined, doc: undefined });
  const nodes = sub.nodes ?? [];
  const lexicon = pickSpatialLexicon(opts.lexicon, nodes);
  return directGraph(lexicon, nodes, sub.channels, opts.id, opts.doc);
}

export interface BeamGraphOptions {
  lexicon?: LexiconId;
  id?: string;
  doc?: string;
  /** `"projectile"` (default) uses continuous `projectile` stream; `"raycast"` uses hitscan `raycast`. */
  mode?: "projectile" | "raycast";
  entryMeasure?: string;
  carrierMeasure?: string;
  projectile?: ProjectileParamInput;
  maxRange?: number;
  impactArea?: {
    concept: AreaShaperConcept;
    params?: Record<string, number>;
    measure?: string;
  };
  payloadConcept?: string;
  payloadMeasure?: string;
  payloadParams?: Record<string, number>;
  payloads?: readonly EffectSpec[];
  trail?: EffectSpec;
}

/**
 * Builds a pure `FlowKind.CONTINUOUS` beam or stream graph with ZERO LIF node:
 *   `in -> projectile(CONTINUOUS) --MATCH--> manifest` (or `in -> raycast --MATCH--> manifest`).
 */
export function makeBeamGraph(opts: BeamGraphOptions = {}): V1GraphDoc {
  const mode = opts.mode ?? "projectile";
  const entryMeasure = opts.entryMeasure ?? "mana";
  const carrierMeasure = opts.carrierMeasure ?? entryMeasure;

  const nodes: V1NodeDoc[] = [makeEntryNode("in", entryMeasure)];
  const channels: V1ChannelDoc[] = [];

  const carrierName = mode === "raycast" ? "ray" : "beam";
  if (mode === "raycast") {
    nodes.push(
      makeConceptNode("ray", "raycast", { maxRange: opts.maxRange ?? 24 }, carrierMeasure),
    );
  } else {
    nodes.push(
      makeConceptNode(
        "beam",
        "projectile",
        {
          speed: opts.projectile?.speed ?? 32,
          gravity: opts.projectile?.gravity ?? 0,
          bounce: opts.projectile?.bounce ?? 0,
          pierce: opts.projectile?.pierce ?? 0,
          homing: opts.projectile?.homing ?? 0,
          radius: opts.projectile?.radius ?? 0.25,
        },
        carrierMeasure,
      ),
    );
  }
  channels.push(makeChannel("in", carrierName, { weight: 1 }));

  const payloads: readonly EffectSpec[] =
    opts.payloads && opts.payloads.length > 0
      ? opts.payloads
      : [
          {
            concept: opts.payloadConcept ?? "manifest",
            measure: opts.payloadMeasure ?? "heat",
            params: opts.payloadParams,
            weight: 1,
          },
        ];

  const hasMatchOrRest = payloads.length > 0;

  if (opts.trail) {
    const trailW = resolveTrailWeight(opts.trail, hasMatchOrRest);
    nodes.push(
      makeConceptNode("trail", opts.trail.concept ?? "manifest", opts.trail.params, opts.trail.measure),
    );
    channels.push(makeChannel(carrierName, "trail", { exit: "flow", weight: trailW }));
  }

  if (opts.impactArea) {
    const areaMeasure = opts.impactArea.measure ?? carrierMeasure;
    nodes.push(
      makeConceptNode("area", opts.impactArea.concept, opts.impactArea.params, areaMeasure),
    );
    channels.push(makeChannel(carrierName, "area", { exit: "match", weight: 1 }));
    appendEffects(nodes, channels, "area", "flow", payloads, "manifest", "hit", 1);
  } else {
    appendEffects(nodes, channels, carrierName, "match", payloads, "manifest", "hit", 1);
  }

  const lexicon = pickSpatialLexicon(opts.lexicon, nodes);
  return directGraph(lexicon, nodes, channels, opts.id, opts.doc);
}

export interface AreaGraphOptions {
  lexicon?: LexiconId;
  id?: string;
  doc?: string;
  entryMeasure?: string;
  shaperMeasure?: string;
  /** Optional LIF accumulator before the spatial shaper. */
  lif?: { threshold: number; leak?: number };
  /** Optional locus aiming/binding operator before the area shaper. */
  aim?: {
    concept: "raycast" | "bind_caster" | "bind_surface" | "scatter";
    params?: Record<string, number>;
    measure?: string;
  };
  shaper?: AreaShaperConcept;
  shaperParams?: Record<string, number>;
  effectConcept?: string;
  effectMeasure?: string;
  effectParams?: Record<string, number>;
  effects?: readonly EffectSpec[];
}

/**
 * Builds a shaped spatial area graph:
 *   `in -> (lif?) -> (aim?) -> area_polygon|area_cone|area_wall|area_ring --FLOW--> manifest|barrier|...`
 */
export function makeAreaGraph(opts: AreaGraphOptions = {}): V1GraphDoc {
  const entryMeasure = opts.entryMeasure ?? "mana";
  const shaperConcept: AreaShaperConcept = opts.shaper ?? "area_polygon";
  const shaperMeasure = opts.shaperMeasure ?? entryMeasure;

  const nodes: V1NodeDoc[] = [makeEntryNode("in", entryMeasure)];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorExit: V1ExitKind | undefined;

  if (opts.lif) {
    nodes.push(makeLifNode("lif", entryMeasure, opts.lif.threshold, opts.lif.leak ?? 6.0));
    channels.push(makeChannel(cursor, "lif", { weight: 1 }));
    cursor = "lif";
  }

  if (opts.aim) {
    nodes.push(
      makeConceptNode("aim", opts.aim.concept, opts.aim.params, opts.aim.measure ?? entryMeasure),
    );
    channels.push(makeChannel(cursor, "aim", { weight: 1 }));
    cursor = "aim";
    cursorExit =
      opts.aim.concept === "raycast" || opts.aim.concept === "scatter" ? "match" : "flow";
  }

  nodes.push(makeConceptNode("area", shaperConcept, opts.shaperParams, shaperMeasure));
  channels.push(makeChannel(cursor, "area", { exit: cursorExit, weight: 1 }));
  if (opts.aim?.concept === "raycast") {
    channels.push(makeChannel(cursor, "area", { exit: "rest", weight: 1 }));
  }

  const effects: readonly EffectSpec[] =
    opts.effects && opts.effects.length > 0
      ? opts.effects
      : [
          {
            concept: opts.effectConcept ?? "manifest",
            measure: opts.effectMeasure ?? "heat",
            params: opts.effectParams,
            weight: 1,
          },
        ];

  appendEffects(nodes, channels, "area", "flow", effects, "manifest", "effect", 1);

  const lexicon = pickSpatialLexicon(opts.lexicon, nodes);
  return directGraph(lexicon, nodes, channels, opts.id, opts.doc);
}

/* ========================================================================= */
/* 5. Native 0D Social & Occult Graph Builders                               */
/* ========================================================================= */

export type SocialScopeConcept =
  | "scope_neighbors"
  | "scope_faction"
  | "scope_rivals"
  | "scope_city"
  | "scope_bridge"
  | "bind_speaker";

export type SocialCarrierConcept =
  | "propagate"
  | "hold"
  | "pulse_repeat"
  | "split_echo";

export type SocialSensorConcept =
  | "sense_measure"
  | "sense_leader"
  | "sense_swing";

export interface SocialActionSpec {
  concept?: SocialConceptName;
  measure: SocialMeasureName;
  params?: Record<string, number>;
  weight?: number;
}

export interface SocialGraphOptions {
  id?: string;
  doc?: string;
  entryMeasure?: SocialMeasureName;
  lif?: { threshold: number; leak?: number };
  scope?: {
    concept: SocialScopeConcept;
    params?: Record<string, number>;
    measure?: SocialMeasureName;
  };
  carrier?: {
    concept: SocialCarrierConcept;
    params?: Record<string, number>;
    measure?: SocialMeasureName;
    exit?: V1ExitKind;
  };
  sensor?: {
    concept: SocialSensorConcept;
    params?: Record<string, number>;
    measure?: SocialMeasureName;
  };
  action?: SocialActionSpec;
  actions?: readonly SocialActionSpec[];
  fallback?: SocialActionSpec;
}

/**
 * Builds a native 0D civic/social graph targeting `ogmr.social.v1`:
 *   `in -> (lif?) -> (scope? --FLOW-->) -> (carrier? --MATCH/REST-->) -> (sensor? --MATCH-->) -> action(s)`
 */
export function makeSocialGraph(opts: SocialGraphOptions = {}): V1GraphDoc {
  const entryMeasure: SocialMeasureName = opts.entryMeasure ?? "attention";
  const nodes: V1NodeDoc[] = [makeEntryNode("in", entryMeasure)];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorExit: V1ExitKind | undefined;
  let fallbackSource: string | undefined;

  if (opts.lif) {
    nodes.push(makeLifNode("lif", entryMeasure, opts.lif.threshold, opts.lif.leak ?? 0));
    channels.push(makeChannel(cursor, "lif", { weight: 1 }));
    cursor = "lif";
  }

  if (opts.scope) {
    nodes.push(
      makeConceptNode("scope", opts.scope.concept, opts.scope.params, opts.scope.measure ?? entryMeasure),
    );
    channels.push(makeChannel(cursor, "scope", { exit: cursorExit, weight: 1 }));
    cursor = "scope";
    cursorExit = "flow";
  }

  if (opts.carrier) {
    nodes.push(
      makeConceptNode(
        "carrier",
        opts.carrier.concept,
        opts.carrier.params,
        opts.carrier.measure ?? entryMeasure,
      ),
    );
    channels.push(makeChannel(cursor, "carrier", { exit: cursorExit, weight: 1 }));
    cursor = "carrier";
    cursorExit = opts.carrier.exit ?? (opts.carrier.concept === "hold" ? "rest" : "match");
    if (cursorExit !== "rest") fallbackSource = "carrier";
  }

  if (opts.sensor) {
    nodes.push(
      makeConceptNode(
        "sensor",
        opts.sensor.concept,
        opts.sensor.params,
        opts.sensor.measure ?? entryMeasure,
      ),
    );
    channels.push(makeChannel(cursor, "sensor", { exit: cursorExit, weight: 1 }));
    cursor = "sensor";
    cursorExit = "match";
    fallbackSource = "sensor";
  }

  const actions: readonly SocialActionSpec[] =
    opts.actions && opts.actions.length > 0
      ? opts.actions
      : [opts.action ?? { concept: "express", measure: entryMeasure, weight: 1 }];

  const actionExit: V1ExitKind = cursorExit ?? "none";
  appendEffects(nodes, channels, cursor, actionExit, actions, "express", "action", 1);

  if (opts.fallback && fallbackSource) {
    nodes.push(
      makeConceptNode(
        "fallback",
        opts.fallback.concept ?? "express",
        opts.fallback.params,
        opts.fallback.measure,
      ),
    );
    channels.push(
      makeChannel(fallbackSource, "fallback", {
        exit: "rest",
        weight: dyadicShare(opts.fallback.weight ?? 1, 1),
      }),
    );
  }

  return directGraph(SOCIAL_LEXICON_ID, nodes, channels, opts.id, opts.doc);
}

export type OccultScopeConcept =
  | "scope_sanctum"
  | "scope_bloodline"
  | "scope_covenant"
  | "scope_relic"
  | "bind_ritualist";

export type OccultWalkConcept =
  | "walk_bloodline"
  | "walk_covenant"
  | "walk_resonance"
  | "walk_curse"
  | "hold"
  | "pulse_repeat"
  | "split_echo";

export type OccultDivinationConcept =
  | "divine_entity"
  | "divine_measure"
  | "divine_tie";

export interface OccultRiteSpec {
  concept?: OccultConceptName;
  measure: OccultMeasureName;
  params?: Record<string, number>;
  weight?: number;
}

export interface OccultGraphOptions {
  id?: string;
  doc?: string;
  entryMeasure?: OccultMeasureName;
  lif?: { threshold: number; leak?: number };
  scope?: {
    concept: OccultScopeConcept;
    params?: Record<string, number>;
    measure?: OccultMeasureName;
  };
  walk?: {
    concept: OccultWalkConcept;
    params?: Record<string, number>;
    measure?: OccultMeasureName;
    exit?: V1ExitKind;
  };
  divination?: {
    concept: OccultDivinationConcept;
    params?: Record<string, number>;
    measure?: OccultMeasureName;
  };
  rite?: OccultRiteSpec;
  rites?: readonly OccultRiteSpec[];
  fallback?: OccultRiteSpec;
}

/**
 * Builds a native 0D ritual/sympathetic graph targeting `ogmr.occult.v1`:
 *   `in -> (lif?) -> (scope? --FLOW-->) -> (walk? --MATCH/REST-->) -> (divination? --MATCH-->) -> rite(s)`
 */
export function makeOccultGraph(opts: OccultGraphOptions = {}): V1GraphDoc {
  const entryMeasure: OccultMeasureName = opts.entryMeasure ?? "spirit";
  const nodes: V1NodeDoc[] = [makeEntryNode("in", entryMeasure)];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorExit: V1ExitKind | undefined;
  let fallbackSource: string | undefined;

  if (opts.lif) {
    nodes.push(makeLifNode("lif", entryMeasure, opts.lif.threshold, opts.lif.leak ?? 0));
    channels.push(makeChannel(cursor, "lif", { weight: 1 }));
    cursor = "lif";
  }

  if (opts.scope) {
    nodes.push(
      makeConceptNode("scope", opts.scope.concept, opts.scope.params, opts.scope.measure ?? entryMeasure),
    );
    channels.push(makeChannel(cursor, "scope", { exit: cursorExit, weight: 1 }));
    cursor = "scope";
    cursorExit = "flow";
  }

  if (opts.walk) {
    nodes.push(
      makeConceptNode("walk", opts.walk.concept, opts.walk.params, opts.walk.measure ?? entryMeasure),
    );
    channels.push(makeChannel(cursor, "walk", { exit: cursorExit, weight: 1 }));
    cursor = "walk";
    cursorExit = opts.walk.exit ?? (opts.walk.concept === "hold" ? "rest" : "match");
    if (cursorExit !== "rest") fallbackSource = "walk";
  }

  if (opts.divination) {
    nodes.push(
      makeConceptNode(
        "divine",
        opts.divination.concept,
        opts.divination.params,
        opts.divination.measure ?? entryMeasure,
      ),
    );
    channels.push(makeChannel(cursor, "divine", { exit: cursorExit, weight: 1 }));
    cursor = "divine";
    cursorExit = "match";
    fallbackSource = "divine";
  }

  const rites: readonly OccultRiteSpec[] =
    opts.rites && opts.rites.length > 0
      ? opts.rites
      : [opts.rite ?? { concept: "channel", measure: entryMeasure, weight: 1 }];

  const riteExit: V1ExitKind = cursorExit ?? "none";
  appendEffects(nodes, channels, cursor, riteExit, rites, "channel", "rite", 1);

  if (opts.fallback && fallbackSource) {
    nodes.push(
      makeConceptNode(
        "fallback",
        opts.fallback.concept ?? "channel",
        opts.fallback.params,
        opts.fallback.measure,
      ),
    );
    channels.push(
      makeChannel(fallbackSource, "fallback", {
        exit: "rest",
        weight: dyadicShare(opts.fallback.weight ?? 1, 1),
      }),
    );
  }

  return directGraph(OCCULT_LEXICON_ID, nodes, channels, opts.id, opts.doc);
}
