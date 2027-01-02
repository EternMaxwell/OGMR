/**
 * OGMR v1.0.0 Complete Noita Spell Catalog (`examples/ts/presets/noita-catalog.ts`).
 *
 * Exports `EXTRA_NOITA_PRESETS`: 186 genuinely distinct, mechanically varied
 * Noita spells spanning all 8 Noita wiki groups (`projectile`, `static`,
 * `modifier`, `material`, `multicast`, `utility`, `passive`, `other`).
 *
 * Zero legacy concepts (`emit`, `modulate`, `sensor`, `periodic`, `delay`,
 * `contact`, `thread`), zero enum mode-dispatch parameters, zero CJK characters,
 * and zero copy-paste bolt clones. Every preset uses genuine OGMR v1.0.0
 * concepts over `ogmr.physical.v1` or `ogmr.alchemy.v1`.
 */
import {
  composedGraph,
  directGraph,
  dyadicBudgetPair,
  dyadicShare,
  dyadicWeights,
  instEnd,
  makeAreaGraph,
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
import {
  ALCHEMY_EXTRA_CONCEPTS,
  ALCHEMY_EXTRA_MEASURES,
  ALCHEMY_LEXICON_ID,
  PHYSICAL_LEXICON_ID,
  type ProjectileParamInput,
} from "./lexicon.ts";
import type {
  LexiconId,
  NoitaGroup,
  NoitaType,
  PresetEntry,
  V1ChannelDoc,
  V1GraphDoc,
  V1NodeDoc,
  V1SubgraphDoc,
} from "./types.ts";

/* ========================================================================= */
/* 1. Lexicon Detection & Compositional Helpers                              */
/* ========================================================================= */

const ALCHEMY_M = new Set<string>(ALCHEMY_EXTRA_MEASURES);
const ALCHEMY_C = new Set<string>(ALCHEMY_EXTRA_CONCEPTS);

function detectLexiconFromNodes(nodes: readonly V1NodeDoc[]): LexiconId {
  for (const n of nodes) {
    if (typeof n.measure === "string" && ALCHEMY_M.has(n.measure)) return ALCHEMY_LEXICON_ID;
    if (typeof n.concept === "string" && ALCHEMY_C.has(n.concept)) return ALCHEMY_LEXICON_ID;
  }
  return PHYSICAL_LEXICON_ID;
}

function detectLexiconFromGraph(doc: V1GraphDoc): LexiconId {
  let found: LexiconId = PHYSICAL_LEXICON_ID;
  const walk = (sub: V1SubgraphDoc): void => {
    if (found === ALCHEMY_LEXICON_ID) return;
    if (sub.nodes && detectLexiconFromNodes(sub.nodes) === ALCHEMY_LEXICON_ID) {
      found = ALCHEMY_LEXICON_ID;
      return;
    }
    if (sub.subgraphs) {
      for (const child of Object.values(sub.subgraphs)) walk(child);
    }
  };
  walk(doc);
  return found;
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

const GROUP_TO_TYPE: Readonly<Record<Exclude<NoitaGroup, "god-wand">, NoitaType>> = {
  projectile: "Projectile",
  static: "Static Projectile",
  modifier: "Projectile Modifier",
  material: "Material",
  multicast: "Multicast",
  utility: "Utility",
  passive: "Passive",
  other: "Other",
};

function spell(
  slug: string,
  group: Exclude<NoitaGroup, "god-wand">,
  title: string,
  lexicon: LexiconId,
  technique: string,
  what: string,
  build: (id: string) => V1GraphDoc,
  extra?: Pick<PresetEntry, "budget" | "preset">,
): PresetEntry {
  const id = `noita:${slug}`;
  return {
    id,
    kind: `noita:${group}`,
    title,
    what,
    domain: "spatial",
    group,
    lexicon,
    noitaType: GROUP_TO_TYPE[group],
    technique,
    noita: [title],
    ...(extra?.budget !== undefined ? { budget: extra.budget } : {}),
    ...(extra?.preset !== undefined ? { preset: extra.preset } : {}),
    graph: () => build(id),
  };
}

/* ========================================================================= */
/* 2. Distinct Topological Graph Archetype Builders                          */
/* ========================================================================= */

/** Single-shot ballistic bolt gated by hold(0.02s) so one click emits one clean volley at any budget. */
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

  return directGraph(opts.lexicon ?? detectLexiconFromNodes(nodes), nodes, channels, opts.id, opts.doc);
}

/** Downrange aimed area spell: raycast(maxRange) --MATCH/REST--> (bind_surface?) -> area_* -> effects. */
function makeAimedAreaGraph(opts: {
  id: string;
  doc: string;
  maxRange: number;
  bindSurface?: number;
  shaper?: AreaShaperConcept;
  shaperParams?: Record<string, number>;
  effects: readonly EffectSpec[];
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("aim", "raycast", { maxRange: opts.maxRange }, "mana"),
  ];
  const channels: V1ChannelDoc[] = [makeChannel("in", "aim", { weight: 1 })];

  if (opts.bindSurface !== undefined && opts.bindSurface > 0) {
    nodes.push(makeConceptNode("ground", "bind_surface", { maxDrop: opts.bindSurface }, "mana"));
    channels.push(makeChannel("aim", "ground", { exit: "match", weight: 1 }));
    channels.push(makeChannel("aim", "ground", { exit: "rest", weight: 1 }));
    nodes.push(
      makeConceptNode(
        "area",
        opts.shaper ?? "area_polygon",
        opts.shaperParams ?? { sides: 0, radius: 4.0 },
        "mana",
      ),
    );
    channels.push(makeChannel("ground", "area", { exit: "flow", weight: 1 }));
  } else {
    nodes.push(
      makeConceptNode(
        "area",
        opts.shaper ?? "area_polygon",
        opts.shaperParams ?? { sides: 0, radius: 4.0 },
        "mana",
      ),
    );
    channels.push(makeChannel("aim", "area", { exit: "match", weight: 1 }));
    channels.push(makeChannel("aim", "area", { exit: "rest", weight: 1 }));
  }

  wireEffects(nodes, channels, "area", "flow", opts.effects, "effect");
  return directGraph(detectLexiconFromNodes(nodes), nodes, channels, opts.id, opts.doc);
}

/** Multi-subgraph trigger/timer/expiry relay: LIF-gated carrier instance -> payload instance. */
function makeRelaySpellGraph(opts: {
  id: string;
  doc: string;
  carrierProj: ProjectileParamInput;
  carrierMeasure?: string;
  carrierLif?: { threshold: number; leak?: number };
  triggerExit: "match" | "rest" | "both";
  timerSec?: number;
  carrierSelfHit?: EffectSpec;
  payloadSub: V1SubgraphDoc;
}): V1GraphDoc {
  const cMeasure = opts.carrierMeasure ?? "mana";
  const cNodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
    makeConceptNode("proj", "projectile", opts.carrierProj as Record<string, number>, cMeasure),
  ];
  const cChans: V1ChannelDoc[] = [
    makeChannel("in", "gate", { weight: 1 }),
    makeChannel("gate", "proj", { exit: "rest", weight: 1 }),
  ];

  let matchWeight = 1;
  if (opts.carrierSelfHit && (opts.triggerExit === "match" || opts.triggerExit === "both")) {
    const [wSelf, wRelay] = dyadicBudgetPair(0.3, 1);
    matchWeight = wRelay;
    cNodes.push(
      makeConceptNode(
        "self_hit",
        opts.carrierSelfHit.concept ?? "manifest",
        opts.carrierSelfHit.params,
        opts.carrierSelfHit.measure,
      ),
    );
    cChans.push(makeChannel("proj", "self_hit", { exit: "match", weight: wSelf }));
  }

  const carrierSub = makeSubgraph(cNodes, cChans, { id: "relay_carrier" });
  const payloadKey = opts.payloadSub.id ?? "relay_payload";

  const rootNodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
  const rootChans: V1ChannelDoc[] = [makeChannel("in", instEnd("carrier", "in"), { weight: 1 })];

  if (opts.triggerExit === "both") {
    if (opts.timerSec !== undefined && opts.timerSec > 0) {
      rootNodes.push(makeConceptNode("timer", "hold", { duration: opts.timerSec }, "mana"));
      rootChans.push(
        makeChannel(instEnd("carrier", "proj"), "timer", {
          exit: "match",
          weight: matchWeight,
        }),
      );
      rootChans.push(makeChannel("timer", instEnd("payload", "in"), { exit: "rest", weight: 1 }));
      rootChans.push(
        makeChannel(instEnd("carrier", "proj"), instEnd("payload", "in"), {
          exit: "rest",
          weight: 1,
        }),
      );
    } else {
      rootChans.push(
        makeChannel(instEnd("carrier", "proj"), instEnd("payload", "in"), {
          exit: "match",
          weight: matchWeight,
        }),
      );
      rootChans.push(
        makeChannel(instEnd("carrier", "proj"), instEnd("payload", "in"), {
          exit: "rest",
          weight: 1,
        }),
      );
    }
  } else if (opts.timerSec !== undefined && opts.timerSec > 0) {
    rootNodes.push(makeConceptNode("timer", "hold", { duration: opts.timerSec }, "mana"));
    rootChans.push(
      makeChannel(instEnd("carrier", "proj"), "timer", {
        exit: opts.triggerExit,
        weight: opts.triggerExit === "match" ? matchWeight : 1,
      }),
    );
    rootChans.push(makeChannel("timer", instEnd("payload", "in"), { exit: "rest", weight: 1 }));
  } else {
    rootChans.push(
      makeChannel(instEnd("carrier", "proj"), instEnd("payload", "in"), {
        exit: opts.triggerExit,
        weight: opts.triggerExit === "match" ? matchWeight : 1,
      }),
    );
  }

  const preliminary = composedGraph(
    PHYSICAL_LEXICON_ID,
    { relay_carrier: carrierSub, [payloadKey]: opts.payloadSub },
    rootNodes,
    [
      { graph: "relay_carrier", name: "carrier" },
      { graph: payloadKey, name: "payload" },
    ],
    rootChans,
    opts.id,
    opts.doc,
  );
  preliminary.lexicon = detectLexiconFromGraph(preliminary);
  return preliminary;
}

/** Lobbed or downrange timed bomb: LIF+projectile (or raycast) -> hold(duration) -> REST shaped blast. */
function makeTimedDetonationGraph(opts: {
  id: string;
  doc: string;
  projectile?: ProjectileParamInput;
  lifThreshold?: number;
  aimRange?: number;
  duration: number;
  shaper?: AreaShaperConcept;
  shaperParams?: Record<string, number>;
  effects: readonly EffectSpec[];
  fuseWarning?: boolean;
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let wireMatchAndRest = false;

  if (opts.projectile) {
    nodes.push(makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"));
    channels.push(makeChannel("in", "gate", { weight: 1 }));
    nodes.push(makeConceptNode("shell", "projectile", opts.projectile as Record<string, number>, "mana"));
    channels.push(makeChannel("gate", "shell", { exit: "rest", weight: 1 }));
    cursor = "shell";
    wireMatchAndRest = true;
  } else if (opts.aimRange !== undefined && opts.aimRange > 0) {
    nodes.push(makeConceptNode("aim", "raycast", { maxRange: opts.aimRange }, "mana"));
    channels.push(makeChannel("in", "aim", { weight: 1 }));
    cursor = "aim";
    wireMatchAndRest = true;
  }

  if (opts.fuseWarning) {
    const [wWarn, wHold] = dyadicBudgetPair(0.1, 1);
    nodes.push(makeConceptNode("warn", "manifest", { rate: 0 }, "radiance"));
    nodes.push(makeConceptNode("fuse", "hold", { duration: opts.duration }, "mana"));
    if (wireMatchAndRest) {
      channels.push(makeChannel(cursor, "warn", { exit: "match", weight: wWarn }));
      channels.push(makeChannel(cursor, "fuse", { exit: "match", weight: wHold }));
      channels.push(makeChannel(cursor, "warn", { exit: "rest", weight: wWarn }));
      channels.push(makeChannel(cursor, "fuse", { exit: "rest", weight: wHold }));
    } else {
      channels.push(makeChannel(cursor, "warn", { weight: wWarn }));
      channels.push(makeChannel(cursor, "fuse", { weight: wHold }));
    }
  } else {
    nodes.push(makeConceptNode("fuse", "hold", { duration: opts.duration }, "mana"));
    if (wireMatchAndRest) {
      channels.push(makeChannel(cursor, "fuse", { exit: "match", weight: 1 }));
      channels.push(makeChannel(cursor, "fuse", { exit: "rest", weight: 1 }));
    } else {
      channels.push(makeChannel(cursor, "fuse", { weight: 1 }));
    }
  }

  const shaper = opts.shaper ?? "area_polygon";
  const shaperParams = opts.shaperParams ?? { sides: 0, radius: 4.0 };
  nodes.push(makeConceptNode("blast_zone", shaper, shaperParams, "mana"));
  channels.push(makeChannel("fuse", "blast_zone", { exit: "rest", weight: 1 }));

  wireEffects(nodes, channels, "blast_zone", "flow", opts.effects, "blast");

  return directGraph(detectLexiconFromNodes(nodes), nodes, channels, opts.id, opts.doc);
}

/** Sensor-gated conditional spell (aim/area or LIF+projectile -> sense_* -> MATCH vs REST). */
function makeSensorGateGraph(opts: {
  id: string;
  doc: string;
  viaProjectile?: ProjectileParamInput;
  lifThreshold?: number;
  armOnRest?: boolean;
  aimRange?: number;
  forwardDist?: number;
  bindCaster?: boolean;
  areaRadius?: number;
  sensor:
    | "sense_entity"
    | "sense_hostile"
    | "sense_ally"
    | "sense_substance"
    | "sense_vitality"
    | "sense_motion";
  sensorParams: Record<string, number>;
  sensorMeasure: string;
  onMatch: readonly EffectSpec[];
  onRest?: readonly EffectSpec[];
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorExit: "none" | "flow" | "match" = "none";
  let wireRestToo = false;

  if (opts.bindCaster) {
    nodes.push(makeConceptNode("self", "bind_caster", undefined, "mana"));
    channels.push(makeChannel(cursor, "self", { weight: 1 }));
    cursor = "self";
    cursorExit = "flow";
  }

  if (opts.viaProjectile) {
    nodes.push(makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"));
    channels.push(
      makeChannel(cursor, "gate", {
        exit: cursorExit === "none" ? undefined : cursorExit,
        weight: 1,
      }),
    );
    nodes.push(makeConceptNode("proj", "projectile", opts.viaProjectile as Record<string, number>, "mana"));
    channels.push(makeChannel("gate", "proj", { exit: "rest", weight: 1 }));
    cursor = "proj";
    cursorExit = "match";
    wireRestToo = Boolean(opts.armOnRest);
  } else if (opts.aimRange !== undefined && opts.aimRange > 0) {
    nodes.push(makeConceptNode("aim", "raycast", { maxRange: opts.aimRange }, "mana"));
    channels.push(
      makeChannel(cursor, "aim", {
        exit: cursorExit === "none" ? undefined : cursorExit,
        weight: 1,
      }),
    );
    cursor = "aim";
    cursorExit = "match";
    wireRestToo = true;
  } else if (opts.forwardDist !== undefined && opts.forwardDist > 0) {
    nodes.push(
      makeConceptNode(
        "proj",
        "scatter",
        { count: 1, spreadAngle: 0, forwardDist: opts.forwardDist },
        "mana",
      ),
    );
    channels.push(
      makeChannel(cursor, "proj", {
        exit: cursorExit === "none" ? undefined : cursorExit,
        weight: 1,
      }),
    );
    cursor = "proj";
    cursorExit = "match";
    wireRestToo = false;
  }

  if (opts.areaRadius !== undefined) {
    nodes.push(makeConceptNode("zone", "area_polygon", { sides: 0, radius: opts.areaRadius }, "mana"));
    channels.push(
      makeChannel(cursor, "zone", {
        exit: cursorExit === "none" ? undefined : cursorExit,
        weight: 1,
      }),
    );
    if (wireRestToo) {
      channels.push(makeChannel(cursor, "zone", { exit: "rest", weight: 1 }));
    }
    cursor = "zone";
    cursorExit = "flow";
    wireRestToo = false;
  }

  nodes.push(makeConceptNode("probe", opts.sensor, opts.sensorParams, opts.sensorMeasure));
  channels.push(
    makeChannel(cursor, "probe", {
      exit: cursorExit === "none" ? undefined : cursorExit,
      weight: 1,
    }),
  );
  if (wireRestToo) {
    channels.push(makeChannel(cursor, "probe", { exit: "rest", weight: 1 }));
  }

  wireEffects(nodes, channels, "probe", "match", opts.onMatch, "crit");
  if (opts.onRest && opts.onRest.length > 0) {
    wireEffects(nodes, channels, "probe", "rest", opts.onRest, "miss");
  }

  return directGraph(detectLexiconFromNodes(nodes), nodes, channels, opts.id, opts.doc);
}

/** Periodic area emitter: optional aim -> shaped zone -> pulse_repeat -> MATCH effects. */
function makePeriodicZoneGraph(opts: {
  id: string;
  doc: string;
  aimRange?: number;
  shaper?: AreaShaperConcept;
  shaperParams?: Record<string, number>;
  count: number;
  interval: number;
  effects: readonly EffectSpec[];
  bindCaster?: boolean;
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorExit: "none" | "flow" | "match" = "none";
  let wireRestToo = false;

  if (opts.bindCaster) {
    nodes.push(makeConceptNode("self", "bind_caster", undefined, "mana"));
    channels.push(makeChannel("in", "self", { weight: 1 }));
    cursor = "self";
    cursorExit = "flow";
  } else if (opts.aimRange !== undefined && opts.aimRange > 0) {
    nodes.push(makeConceptNode("aim", "raycast", { maxRange: opts.aimRange }, "mana"));
    channels.push(makeChannel("in", "aim", { weight: 1 }));
    cursor = "aim";
    cursorExit = "match";
    wireRestToo = true;
  }

  nodes.push(
    makeConceptNode(
      "zone",
      opts.shaper ?? "area_polygon",
      opts.shaperParams ?? { sides: 0, radius: 4.5 },
      "mana",
    ),
  );
  channels.push(
    makeChannel(cursor, "zone", {
      exit: cursorExit === "none" ? undefined : cursorExit,
      weight: 1,
    }),
  );
  if (wireRestToo) {
    channels.push(makeChannel(cursor, "zone", { exit: "rest", weight: 1 }));
  }

  nodes.push(
    makeConceptNode("pulse", "pulse_repeat", { count: opts.count, interval: opts.interval }, "mana"),
  );
  channels.push(makeChannel("zone", "pulse", { exit: "flow", weight: 1 }));

  wireEffects(nodes, channels, "pulse", "match", opts.effects, "tick");

  return directGraph(detectLexiconFromNodes(nodes), nodes, channels, opts.id, opts.doc);
}

/** Touch-of transmutation ray: raycast --MATCH/REST--> area_polygon -> transmute(target) + companion op. */
function makeTouchTransmuteGraph(
  id: string,
  targetMeasure: string,
  companion: EffectSpec,
  doc: string,
): V1GraphDoc {
  const [wT, wC] = dyadicBudgetPair(0.72, 1);
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("ray", "raycast", { maxRange: 14 }, "mana"),
    makeConceptNode("sphere", "area_polygon", { sides: 0, radius: 2.6 }, "mana"),
    makeConceptNode("trans", "transmute", { rate: 0 }, targetMeasure),
    makeConceptNode("comp", companion.concept ?? "manifest", companion.params, companion.measure),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "ray", { weight: 1 }),
    makeChannel("ray", "sphere", { exit: "match", weight: 1 }),
    makeChannel("ray", "sphere", { exit: "rest", weight: 1 }),
    makeChannel("sphere", "trans", { exit: "flow", weight: wT }),
    makeChannel("sphere", "comp", { exit: "flow", weight: wC }),
  ];
  return directGraph(detectLexiconFromNodes(nodes), nodes, channels, id, doc);
}

/** Shaped barrier with honest REST shatter discharge. */
function makeBarrierSpellGraph(opts: {
  id: string;
  doc: string;
  bindCaster?: boolean;
  shaper: AreaShaperConcept;
  shaperParams: Record<string, number>;
  measure: string;
  strength: number;
  upkeep: number;
  shatter: readonly EffectSpec[];
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorExit: "none" | "flow" = "none";
  if (opts.bindCaster) {
    nodes.push(makeConceptNode("self", "bind_caster", undefined, "mana"));
    channels.push(makeChannel("in", "self", { weight: 1 }));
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
    makeConceptNode("wall", "barrier", { strength: opts.strength, upkeep: opts.upkeep }, opts.measure),
  );
  channels.push(makeChannel("shape", "wall", { exit: "flow", weight: 1 }));

  wireEffects(nodes, channels, "wall", "rest", opts.shatter, "shatter");

  return directGraph(detectLexiconFromNodes(nodes), nodes, channels, opts.id, opts.doc);
}

/** Expanding radial shockfront graph: optional aim/bind_surface or LIF+projectile -> wave -> MATCH effects. */
function makeWaveSpellGraph(opts: {
  id: string;
  doc: string;
  aimRange?: number;
  bindSurface?: boolean;
  viaProjectile?: ProjectileParamInput;
  lifThreshold?: number;
  waveMeasure: string;
  expandSpeed: number;
  maxRadius: number;
  effects: readonly EffectSpec[];
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorExit: "none" | "flow" | "match" = "none";
  let wireRestToo = false;

  if (opts.viaProjectile) {
    nodes.push(makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"));
    channels.push(makeChannel("in", "gate", { weight: 1 }));
    nodes.push(makeConceptNode("carrier", "projectile", opts.viaProjectile as Record<string, number>, "mana"));
    channels.push(makeChannel("gate", "carrier", { exit: "rest", weight: 1 }));
    cursor = "carrier";
    cursorExit = "match";
    wireRestToo = true;
  } else if (opts.aimRange !== undefined && opts.aimRange > 0) {
    nodes.push(makeConceptNode("aim", "raycast", { maxRange: opts.aimRange }, "mana"));
    channels.push(makeChannel("in", "aim", { weight: 1 }));
    if (opts.bindSurface) {
      nodes.push(makeConceptNode("ground", "bind_surface", { maxDrop: 12 }, "mana"));
      channels.push(makeChannel("aim", "ground", { exit: "match", weight: 1 }));
      channels.push(makeChannel("aim", "ground", { exit: "rest", weight: 1 }));
      cursor = "ground";
      cursorExit = "flow";
    } else {
      cursor = "aim";
      cursorExit = "match";
      wireRestToo = true;
    }
  } else if (opts.bindSurface) {
    nodes.push(makeConceptNode("ground", "bind_surface", { maxDrop: 12 }, "mana"));
    channels.push(makeChannel("in", "ground", { weight: 1 }));
    cursor = "ground";
    cursorExit = "flow";
  }

  nodes.push(
    makeConceptNode(
      "shock",
      "wave",
      { expandSpeed: opts.expandSpeed, maxRadius: opts.maxRadius },
      opts.waveMeasure,
    ),
  );
  channels.push(
    makeChannel(cursor, "shock", {
      exit: cursorExit === "none" ? undefined : cursorExit,
      weight: 1,
    }),
  );
  if (wireRestToo) {
    channels.push(makeChannel(cursor, "shock", { exit: "rest", weight: 1 }));
  }

  wireEffects(nodes, channels, "shock", "match", opts.effects, "front");

  return directGraph(detectLexiconFromNodes(nodes), nodes, channels, opts.id, opts.doc);
}

/** LIF-gated boomerang trajectory graph with capped FLOW trail and optional REST catch recovery. */
function makeBoomerangSpellGraph(opts: {
  id: string;
  doc: string;
  lifThreshold?: number;
  speed: number;
  returnDist: number;
  radius: number;
  flowEffect?: EffectSpec;
  hitEffects: readonly EffectSpec[];
  catchEffect?: EffectSpec;
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [
    makeEntryNode("in", "mana"),
    makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
    makeConceptNode(
      "ring",
      "boomerang",
      { speed: opts.speed, returnDist: opts.returnDist, radius: opts.radius },
      "mana",
    ),
  ];
  const channels: V1ChannelDoc[] = [
    makeChannel("in", "gate", { weight: 1 }),
    makeChannel("gate", "ring", { exit: "rest", weight: 1 }),
  ];

  if (opts.flowEffect) {
    const flowW = dyadicShare(opts.flowEffect.weight ?? 0.25, 1);
    nodes.push(
      makeConceptNode(
        "trail",
        opts.flowEffect.concept ?? "manifest",
        opts.flowEffect.params,
        opts.flowEffect.measure,
      ),
    );
    channels.push(makeChannel("ring", "trail", { exit: "flow", weight: flowW }));
  }

  wireEffects(nodes, channels, "ring", "match", opts.hitEffects, "cut");

  if (opts.catchEffect) {
    nodes.push(
      makeConceptNode(
        "catch",
        opts.catchEffect.concept ?? "manifest",
        opts.catchEffect.params,
        opts.catchEffect.measure,
      ),
    );
    channels.push(makeChannel("ring", "catch", { exit: "rest", weight: 1 }));
  }

  return directGraph(detectLexiconFromNodes(nodes), nodes, channels, opts.id, opts.doc);
}

/** Orbiting satellite spell (standalone, downrange aimed, or caster-bound) with capped FLOW aura. */
function makeOrbitSpellGraph(opts: {
  id: string;
  doc: string;
  bindCaster?: boolean;
  aimRange?: number;
  scatterCount?: number;
  radius: number;
  angularSpeed: number;
  duration: number;
  flowEffect?: EffectSpec;
  hitEffects: readonly EffectSpec[];
}): V1GraphDoc {
  const nodes: V1NodeDoc[] = [makeEntryNode("in", "mana")];
  const channels: V1ChannelDoc[] = [];

  let cursor = "in";
  let cursorExit: "none" | "flow" | "match" = "none";
  let wireRestToo = false;

  if (opts.bindCaster) {
    nodes.push(makeConceptNode("self", "bind_caster", undefined, "mana"));
    channels.push(makeChannel("in", "self", { weight: 1 }));
    cursor = "self";
    cursorExit = "flow";
  } else if (opts.aimRange !== undefined && opts.aimRange > 0) {
    nodes.push(makeConceptNode("aim", "raycast", { maxRange: opts.aimRange }, "mana"));
    channels.push(makeChannel("in", "aim", { weight: 1 }));
    cursor = "aim";
    cursorExit = "match";
    wireRestToo = true;
  }

  if (opts.scatterCount && opts.scatterCount > 1) {
    nodes.push(
      makeConceptNode(
        "fan",
        "scatter",
        { count: opts.scatterCount, spreadAngle: 6.2832, forwardDist: 0.2 },
        "mana",
      ),
    );
    channels.push(
      makeChannel(cursor, "fan", {
        exit: cursorExit === "none" ? undefined : cursorExit,
        weight: 1,
      }),
    );
    if (wireRestToo) {
      channels.push(makeChannel(cursor, "fan", { exit: "rest", weight: 1 }));
    }
    cursor = "fan";
    cursorExit = "match";
    wireRestToo = false;
  }

  nodes.push(
    makeConceptNode(
      "sat",
      "orbit",
      {
        radius: opts.radius,
        angularSpeed: opts.angularSpeed,
        phaseOffset: 0,
        duration: opts.duration,
      },
      "mana",
    ),
  );
  channels.push(
    makeChannel(cursor, "sat", {
      exit: cursorExit === "none" ? undefined : cursorExit,
      weight: 1,
    }),
  );
  if (wireRestToo) {
    channels.push(makeChannel(cursor, "sat", { exit: "rest", weight: 1 }));
  }

  if (opts.flowEffect) {
    const flowW = dyadicShare(opts.flowEffect.weight ?? 0.2, 1);
    nodes.push(
      makeConceptNode(
        "aura",
        opts.flowEffect.concept ?? "manifest",
        opts.flowEffect.params,
        opts.flowEffect.measure,
      ),
    );
    channels.push(makeChannel("sat", "aura", { exit: "flow", weight: flowW }));
  }

  wireEffects(nodes, channels, "sat", "match", opts.hitEffects, "strike");

  return directGraph(detectLexiconFromNodes(nodes), nodes, channels, opts.id, opts.doc);
}

/* ========================================================================= */
/* 3. 186 Mechanically Distinct Catalog Noita Spells (All 8 Groups)          */
/* ========================================================================= */

export const EXTRA_NOITA_PRESETS: readonly PresetEntry[] = [
  /* ======================================================================= */
  /* A. PROJECTILE (53 Spells)                                               */
  /* ======================================================================= */
  spell(
    "spark-bolt-with-trigger",
    "projectile",
    "Spark Bolt With Trigger",
    PHYSICAL_LEXICON_ID,
    "composed relay: fast bolt --MATCH--> nested kinetic blast subgraph",
    "Fires a crisp Spark Bolt that relays a nested impact payload subgraph on contact.",
    (id) =>
      makeRelaySpellGraph({
        id,
        doc: "Spark Bolt carrying an on-contact trigger payload subgraph.",
        carrierProj: { speed: 44, gravity: 1.5, radius: 0.12 },
        triggerExit: "match",
        carrierSelfHit: { concept: "manifest", measure: "damage" },
        payloadSub: makeSubgraph(
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("burst", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
            makeConceptNode("hit", "manifest", { rate: 0 }, "damage"),
            makeConceptNode("kick", "launch", { impulseScale: 12 }, "kinetic"),
          ],
          [
            makeChannel("in", "burst", { weight: 1 }),
            makeChannel("burst", "hit", { exit: "flow", weight: 0.6 }),
            makeChannel("burst", "kick", { exit: "flow", weight: 0.4 }),
          ],
          { id: "trigger_pop" },
        ),
      }),
  ),
  spell(
    "spark-bolt-with-double-trigger",
    "projectile",
    "Spark Bolt With Double Trigger",
    PHYSICAL_LEXICON_ID,
    "composed relay: LIF bolt --MATCH--> scatter(2) dual impact sub-volley",
    "Fast starter trigger bolt deploying a bifurcated twin sub-volley on contact.",
    (id) => {
      const [wDmg, wRad] = dyadicBudgetPair(0.6, 1);
      return makeRelaySpellGraph({
        id,
        doc: "Spark Bolt firing a two-way scattered payload on MATCH.",
        carrierProj: { speed: 42, gravity: 1.5, radius: 0.12 },
        triggerExit: "match",
        payloadSub: makeSubgraph(
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("fan", "scatter", { count: 2, spreadAngle: 0.65 }, "mana"),
            makeConceptNode("proj", "projectile", { speed: 30, gravity: 1, radius: 0.1 }, "mana"),
            makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
            makeConceptNode("hit_rad", "manifest", { rate: 0 }, "radiance"),
          ],
          [
            makeChannel("in", "fan", { weight: 1 }),
            makeChannel("fan", "proj", { exit: "match", weight: 1 }),
            makeChannel("proj", "hit_dmg", { exit: "match", weight: wDmg }),
            makeChannel("proj", "hit_rad", { exit: "match", weight: wRad }),
          ],
          { id: "double_payload" },
        ),
      });
    },
  ),
  spell(
    "spark-bolt-with-timer",
    "projectile",
    "Spark Bolt With Timer",
    PHYSICAL_LEXICON_ID,
    "composed relay: LIF bolt --MATCH--> hold(0.35s) --REST--> burst, and --REST--> burst",
    "Spark Bolt firing a timed hold-sealed secondary payload on contact or open-air expiry.",
    (id) =>
      makeRelaySpellGraph({
        id,
        doc: "Spark Bolt with 0.35s hold timer on impact and instant burst on expiry.",
        carrierProj: { speed: 40, gravity: 1.5, radius: 0.12 },
        triggerExit: "both",
        timerSec: 0.35,
        payloadSub: makeSubgraph(
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("ring", "area_ring", { innerRadius: 0.5, outerRadius: 2.6 }, "mana"),
            makeConceptNode("flash", "manifest", { rate: 0 }, "electric"),
          ],
          [
            makeChannel("in", "ring", { weight: 1 }),
            makeChannel("ring", "flash", { exit: "flow", weight: 1 }),
          ],
          { id: "timer_flash" },
        ),
      }),
  ),
  spell(
    "bubble-spark",
    "projectile",
    "Bubble Spark",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> buoyant projectile(gravity=-2, bounce=4, lifetime=0.75s) --FLOW(0.20)--> damp + MATCH pop",
    "Drifting upward-buoyant short-range energy bubble that bounces gently off ceilings before popping.",
    (id) =>
      makeSingleShotBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Single-shot buoyant short-range Bubble Spark (lifetime=0.75s) with viscous air drag.",
        projectile: { speed: 16, gravity: -2, bounce: 4, radius: 0.22, lifetime: 0.75 },
        trail: { concept: "damp", measure: "mana", params: { factor: 0.55, upkeep: 16 }, weight: 0.2 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "manifest", measure: "radiance", weight: 0.45 },
        ],
        onExpire: { concept: "manifest", measure: "kinetic" },
      }),
  ),
  spell(
    "energy-orb",
    "projectile",
    "Energy Orb",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> slow piercing orb --MATCH--> excavate(hardness=6) + kinetic launch",
    "Heavy slow-moving arcane sphere that chips through soft stone and pushes enemies back.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Slow excavating Energy Orb with kinetic knockback.",
        lif: { threshold: 70, leak: 6.0 },
        projectile: { speed: 15, gravity: 0, pierce: 1, radius: 0.34 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 2.4 } },
        payloads: [
          { concept: "excavate", measure: "kinetic", params: { hardness: 6 }, weight: 0.5 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 16 }, weight: 0.3 },
          { concept: "manifest", measure: "damage", weight: 0.2 },
        ],
      }),
  ),
  spell(
    "energy-orb-with-trigger",
    "projectile",
    "Energy Orb With Trigger",
    PHYSICAL_LEXICON_ID,
    "composed relay: excavating orb --MATCH--> expanding kinetic shockwave",
    "Slow drilling Energy Orb that detonates a radial shockfront upon striking bedrock or foes.",
    (id) =>
      makeRelaySpellGraph({
        id,
        doc: "Energy Orb relaying an expanding kinetic wave on impact.",
        carrierProj: { speed: 16, gravity: 0, radius: 0.32 },
        triggerExit: "match",
        carrierSelfHit: { concept: "excavate", measure: "mana", params: { hardness: 5 } },
        payloadSub: makeSubgraph(
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("front", "wave", { expandSpeed: 14, maxRadius: 5.5 }, "kinetic"),
            makeConceptNode("push", "launch", { impulseScale: 18 }, "kinetic"),
          ],
          [
            makeChannel("in", "front", { weight: 1 }),
            makeChannel("front", "push", { exit: "match", weight: 1 }),
          ],
          { id: "orb_wave" },
        ),
      }),
  ),
  spell(
    "magic-arrow",
    "projectile",
    "Magic Arrow",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> fast kinetic piercing sniper arrow(speed=68, pierce=2) -> damage + launch(kinetic)",
    "Flat-trajectory high-speed kinetic sniper arrow piercing two targets with crisp knockback.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "High-speed flat kinetic piercing Magic Arrow.",
        lif: { threshold: 65, leak: 6.0 },
        carrierMeasure: "kinetic",
        projectile: { speed: 68, gravity: 0, pierce: 2, radius: 0.1 },
        trail: { concept: "manifest", measure: "kinetic", weight: 0.15 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.65 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 16 }, weight: 0.35 },
        ],
      }),
  ),
  spell(
    "magic-arrow-with-trigger",
    "projectile",
    "Magic Arrow With Trigger",
    PHYSICAL_LEXICON_ID,
    "composed relay: LIF piercing sniper arrow(self-hit) --MATCH--> 4-hop electric chain",
    "Precision piercing sniper arrow dealing impact damage while sparking a 4-hop voltaic chain.",
    (id) => {
      const [wElec, wDmg] = dyadicBudgetPair(0.65, 1);
      return makeRelaySpellGraph({
        id,
        doc: "Piercing Magic Arrow with direct damage self-hit relaying a 4-hop electric chain.",
        carrierProj: { speed: 64, gravity: 0, pierce: 1, radius: 0.1 },
        triggerExit: "match",
        carrierSelfHit: { concept: "manifest", measure: "damage" },
        payloadSub: makeSubgraph(
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("arc", "chain", { maxHops: 4, jumpRange: 6.5 }, "electric"),
            makeConceptNode("zap", "manifest", { rate: 0 }, "electric"),
            makeConceptNode("burn", "manifest", { rate: 0 }, "damage"),
          ],
          [
            makeChannel("in", "arc", { weight: 1 }),
            makeChannel("arc", "zap", { exit: "match", weight: wElec }),
            makeChannel("arc", "burn", { exit: "match", weight: wDmg }),
          ],
          { id: "arrow_chain" },
        ),
      });
    },
  ),
  spell(
    "spitter-bolt",
    "projectile",
    "Spitter Bolt",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> pulse_repeat(3x0.05s) -> short-range rapid ballistic burst(lifetime=0.38s)",
    "Rapid-stuttering short-lived arcane bolts fired in quick three-round bursts.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("burst", "pulse_repeat", { count: 3, interval: 0.05 }, "mana"),
        makeConceptNode("spit", "projectile", { speed: 36, gravity: 2.5, radius: 0.11, lifetime: 0.38 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "burst", { exit: "rest", weight: 1 }),
        makeChannel("burst", "spit", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "spit",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.65 },
          { concept: "manifest", measure: "kinetic", weight: 0.35 },
        ],
        "hit",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Rapid short-range three-round Spitter Bolt pulse volley (lifetime=0.38s).",
      );
    },
  ),
  spell(
    "arrow",
    "projectile",
    "Arrow",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> heavy gravity ballistic arrow(gravity=14) -> damage + imbue(blood) + launch",
    "Physical steel-tipped arrow arcing steeply under gravity and inflicting bleeding knockback wounds.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Gravity-arcing physical Arrow inflicting blood stain and knockback.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 34, gravity: 14, pierce: 1, radius: 0.08 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "imbue", measure: "blood", params: { duration: 8 }, weight: 0.3 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 10 }, weight: 0.15 },
        ],
      }),
  ),
  spell(
    "firebolt",
    "projectile",
    "Firebolt",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> gravity fire arc --FLOW(0.20)--> heat --MATCH--> area_polygon(3.0m) blast",
    "Arcing incendiary bolt exploding in a bright thermal concussion crater.",
    (id) =>
      makeSingleShotBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Single-shot ballistic incendiary Firebolt with crater blast.",
        projectile: { speed: 26, gravity: 9, radius: 0.18 },
        trail: { concept: "manifest", measure: "heat", weight: 0.2 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 3.0 } },
        payloads: [
          { concept: "manifest", measure: "heat", weight: 0.5 },
          { concept: "launch", measure: "heat", params: { impulseScale: 16 }, weight: 0.3 },
          { concept: "excavate", measure: "heat", params: { hardness: 5 }, weight: 0.2 },
        ],
      }),
  ),
  spell(
    "fireball",
    "projectile",
    "Fireball",
    ALCHEMY_LEXICON_ID,
    "hold(0.02s) single pulse -> flame sphere --FLOW(0.20)--> imbue(lava) --MATCH--> area_polygon(4.2m) catalyze + heat + excavate",
    "Rolling sphere of wildfire shedding molten droplets before detonating a wide incendiary blast.",
    (id) =>
      makeSingleShotBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Single-shot explosive Fireball with molten trail and catalyzed detonation.",
        projectile: { speed: 22, gravity: 5, radius: 0.3 },
        trail: { concept: "imbue", measure: "lava", params: { duration: 4 }, weight: 0.2 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 4.2 } },
        payloads: [
          { concept: "manifest", measure: "heat", weight: 0.4 },
          { concept: "catalyze", measure: "heat", params: { boost: 5.5 }, weight: 0.3 },
          { concept: "excavate", measure: "heat", params: { hardness: 8 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "flamethrower",
    "projectile",
    "Flamethrower",
    ALCHEMY_LEXICON_ID,
    "FlowKind.CONTINUOUS area_cone(0.65 rad, 8.5m) -> manifest(heat, rate=80) + imbue(oil) + catalyze(heat)",
    "Zero-LIF continuous forward stream of burning fuel roasting an 8.5-meter cone.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Continuous forward cone Flamethrower streaming thermal flux at rate=80 with zero LIF gating.",
        shaper: "area_cone",
        shaperParams: { angle: 0.65, range: 8.5 },
        effects: [
          { concept: "manifest", measure: "heat", params: { rate: 80 }, weight: 0.5 },
          { concept: "imbue", measure: "oil", params: { duration: 4 }, weight: 0.25 },
          { concept: "catalyze", measure: "heat", params: { boost: 3.5 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "magic-missile",
    "projectile",
    "Magic Missile",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> homing rocket(homing=9) --FLOW(0.20)--> accelerate --MATCH/REST--> wave(kinetic) + heat + excavate",
    "Self-steering propelled warhead accelerating mid-flight into a concussive shockfront.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode(
          "rocket",
          "projectile",
          { speed: 20, gravity: 0, homing: 9, radius: 0.22 },
          "mana",
        ),
        makeConceptNode("thrust", "accelerate", { factor: 2.2, upkeep: 18 }, "kinetic"),
        makeConceptNode("shock", "wave", { expandSpeed: 16, maxRadius: 5.2 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "rocket", { exit: "rest", weight: 1 }),
        makeChannel("rocket", "thrust", { exit: "flow", weight: 0.2 }),
        makeChannel("rocket", "shock", { exit: "match", weight: 1 }),
        makeChannel("rocket", "shock", { exit: "rest", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "shock",
        "match",
        [
          { concept: "manifest", measure: "heat", weight: 0.4 },
          { concept: "excavate", measure: "kinetic", params: { hardness: 9 }, weight: 0.35 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 20 }, weight: 0.25 },
        ],
        "boom",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot homing accelerated Magic Missile terminating in an expanding blast wave.",
      );
    },
  ),
  spell(
    "bomb",
    "projectile",
    "Bomb",
    ALCHEMY_LEXICON_ID,
    "rolling projectile(gravity=18, bounce=2) -> hold(1.6s) --REST--> area_polygon(5.8m) excavate + gunpowder",
    "Classic black-powder iron bomb rolling along tunnels for 1.6s before blasting open a cavern.",
    (id) =>
      makeTimedDetonationGraph({
        id,
        doc: "Classic rolling timed Bomb blasting stone with gunpowder catalysis.",
        projectile: { speed: 12, gravity: 18, bounce: 2, radius: 0.32 },
        duration: 1.6,
        fuseWarning: true,
        shaperParams: { sides: 0, radius: 5.8 },
        effects: [
          { concept: "excavate", measure: "mana", params: { hardness: 14 }, weight: 0.4 },
          { concept: "manifest", measure: "gunpowder", weight: 0.25 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 24 }, weight: 0.35 },
        ],
      }),
  ),
  spell(
    "dynamite",
    "projectile",
    "Dynamite",
    ALCHEMY_LEXICON_ID,
    "hold(0.02s) single pulse -> brisk lobbed stick(speed=28, gravity=5.5) -> hold(0.75s) --REST--> area_polygon(3.2m) catalyze(gunpowder) + excavate",
    "Quick-fuse demolition charge thrown well downrange to fracture rock walls safely clear of the caster.",
    (id) =>
      makeTimedDetonationGraph({
        id,
        doc: "Single-shot fast-thrown Dynamite stick clearing caster standoff before catalyzing gunpowder excavation.",
        projectile: { speed: 28, gravity: 5.5, bounce: 0, radius: 0.16 },
        duration: 0.75,
        fuseWarning: true,
        shaperParams: { sides: 0, radius: 3.2 },
        effects: [
          { concept: "excavate", measure: "mana", params: { hardness: 11 }, weight: 0.45 },
          { concept: "catalyze", measure: "gunpowder", params: { boost: 6 }, weight: 0.3 },
          { concept: "manifest", measure: "heat", weight: 0.25 },
        ],
      }),
  ),
  spell(
    "glitter-bomb",
    "projectile",
    "Glitter Bomb",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> lobbed shell --MATCH--> hold(0.35s) --REST--> scatter(8) and --REST--> scatter(8)",
    "Explodes on timed contact or apex expiry into eight ricocheting luminous sparklers.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("shell", "projectile", { speed: 16, gravity: 14, bounce: 1, radius: 0.22 }, "mana"),
        makeConceptNode("fuse", "hold", { duration: 0.35 }, "mana"),
        makeConceptNode("burst", "scatter", { count: 8, spreadAngle: 3.14159 }, "mana"),
        makeConceptNode("sparkler", "projectile", { speed: 18, gravity: 10, bounce: 4, radius: 0.1 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "shell", { exit: "rest", weight: 1 }),
        makeChannel("shell", "fuse", { exit: "match", weight: 1 }),
        makeChannel("fuse", "burst", { exit: "rest", weight: 1 }),
        makeChannel("shell", "burst", { exit: "rest", weight: 1 }),
        makeChannel("burst", "sparkler", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "sparkler",
        "match",
        [
          { concept: "manifest", measure: "radiance", weight: 0.5 },
          { concept: "manifest", measure: "damage", weight: 0.5 },
        ],
        "pop",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot cluster Glitter Bomb scattering 8 bouncing sparklers on contact fuse or expiry.",
      );
    },
  ),
  spell(
    "fireworks",
    "projectile",
    "Fireworks!",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> skyward rocket(gravity=-4) --MATCH/REST--> scatter(12, 2*pi) starburst of radiance + heat",
    "Soaring celebratory skyrocket bursting on impact or apex into a twelve-ray incandescent starburst.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("rocket", "projectile", { speed: 24, gravity: -4, radius: 0.18 }, "mana"),
        makeConceptNode("star", "scatter", { count: 12, spreadAngle: 6.2832 }, "mana"),
        makeConceptNode("ray", "projectile", { speed: 20, gravity: 6, radius: 0.1 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "rocket", { exit: "rest", weight: 1 }),
        makeChannel("rocket", "star", { exit: "match", weight: 1 }),
        makeChannel("rocket", "star", { exit: "rest", weight: 1 }),
        makeChannel("star", "ray", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "ray",
        "match",
        [
          { concept: "manifest", measure: "radiance", weight: 0.55 },
          { concept: "manifest", measure: "heat", weight: 0.45 },
        ],
        "burst",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot rising Firework skyrocket detonating in a 12-way radial bloom.",
      );
    },
  ),
  spell(
    "holy-bomb",
    "projectile",
    "Holy Bomb",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> heavy relic(gravity=16) -> hold(1.8s) --REST--> 8.5m excavate + radiance + dispel + wave",
    "Sanctified demolition orb purging all active enchantments and blasting an enormous crater.",
    (id) => {
      const [wExc, wRad, wDisp, wWave] = dyadicWeights([0.3, 0.25, 0.2, 0.25], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("orb", "projectile", { speed: 14, gravity: 16, bounce: 1, radius: 0.34 }, "mana"),
        makeConceptNode("fuse", "hold", { duration: 1.8 }, "mana"),
        makeConceptNode("sanctum", "area_polygon", { sides: 0, radius: 8.5 }, "mana"),
        makeConceptNode("carve", "excavate", { hardness: 18 }, "radiance"),
        makeConceptNode("blaze", "manifest", { rate: 0 }, "radiance"),
        makeConceptNode("purge", "dispel", { strength: 90 }, "radiance"),
        makeConceptNode("shock", "wave", { expandSpeed: 20, maxRadius: 11 }, "kinetic"),
        makeConceptNode("push", "launch", { impulseScale: 32 }, "kinetic"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "orb", { exit: "rest", weight: 1 }),
        makeChannel("orb", "fuse", { exit: "match", weight: 1 }),
        makeChannel("orb", "fuse", { exit: "rest", weight: 1 }),
        makeChannel("fuse", "sanctum", { exit: "rest", weight: 1 }),
        makeChannel("sanctum", "carve", { exit: "flow", weight: wExc! }),
        makeChannel("sanctum", "blaze", { exit: "flow", weight: wRad! }),
        makeChannel("sanctum", "purge", { exit: "flow", weight: wDisp! }),
        makeChannel("sanctum", "shock", { exit: "flow", weight: wWave! }),
        makeChannel("shock", "push", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot delayed Holy Bomb combining massive radiant dispel, crater excavation, and shockwave.",
      );
    },
  ),
  spell(
    "giga-nuke",
    "projectile",
    "Giga Nuke",
    ALCHEMY_LEXICON_ID,
    "hold(0.02s) single pulse -> warhead -> area_polygon(6.0m) -> excavate(20) + lava + catalyze(gunpowder, 10) + wave(heat, 6.0m)",
    "World-shattering megaton warhead turning entire biomes into slag and shockwaves.",
    (id) => {
      const [wExc, wLava, wCat, wWave] = dyadicWeights([0.3, 0.25, 0.25, 0.2], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("bomb", "projectile", { speed: 16, gravity: 15, radius: 0.45 }, "mana"),
        makeConceptNode("epicenter", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
        makeConceptNode("vaporize", "excavate", { hardness: 20 }, "mana"),
        makeConceptNode("slag", "manifest", { rate: 0 }, "lava"),
        makeConceptNode("detonate", "catalyze", { boost: 10 }, "gunpowder"),
        makeConceptNode("firefront", "wave", { expandSpeed: 24, maxRadius: 6.0 }, "heat"),
        makeConceptNode("incinerate", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "bomb", { exit: "rest", weight: 1 }),
        makeChannel("bomb", "epicenter", { exit: "match", weight: 1 }),
        makeChannel("bomb", "epicenter", { exit: "rest", weight: 1 }),
        makeChannel("epicenter", "vaporize", { exit: "flow", weight: wExc! }),
        makeChannel("epicenter", "slag", { exit: "flow", weight: wLava! }),
        makeChannel("epicenter", "detonate", { exit: "flow", weight: wCat! }),
        makeChannel("epicenter", "firefront", { exit: "flow", weight: wWave! }),
        makeChannel("firefront", "incinerate", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot colossal Giga Nuke vaporizing bedrock and unleashing a superheated thermal wave.",
      );
    },
  ),
  spell(
    "earthquake",
    "projectile",
    "Earthquake",
    PHYSICAL_LEXICON_ID,
    "raycast(10m) -> bind_surface -> wave(mana, 11m) -> excavate(16) + launch(kinetic) + manifest(kinetic + damage)",
    "Shatters ceilings and walls downrange beneath a seismic radial tremor that collapses rock into rubble.",
    (id) =>
      makeWaveSpellGraph({
        id,
        doc: "Downrange surface-bound seismic Earthquake wave shattering walls and launching debris.",
        aimRange: 10,
        bindSurface: true,
        waveMeasure: "mana",
        expandSpeed: 14,
        maxRadius: 11,
        effects: [
          { concept: "excavate", measure: "kinetic", params: { hardness: 16 }, weight: 0.45 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 22 }, weight: 0.2 },
          { concept: "manifest", measure: "kinetic", weight: 0.15 },
          { concept: "manifest", measure: "damage", weight: 0.2 },
        ],
      }),
  ),
  spell(
    "unstable-crystal",
    "projectile",
    "Unstable Crystal",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> lobbed crystal -> area_polygon(3.2m) -> sense_hostile(timeout=6s) -> MATCH blast / REST fizzle",
    "Proximity-armed crystalline landmine sealing flux until a hostile enters its 3.2m perimeter.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Proximity-armed Unstable Crystal mine waiting up to 6s for a hostile.",
        viaProjectile: { speed: 15, gravity: 10, bounce: 1, radius: 0.2 },
        armOnRest: true,
        areaRadius: 3.2,
        sensor: "sense_hostile",
        sensorParams: { minCount: 1, timeout: 6 },
        sensorMeasure: "mana",
        onMatch: [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 20 }, weight: 0.45 },
        ],
        onRest: [{ concept: "manifest", measure: "radiance" }],
      }),
  ),
  spell(
    "dormant-crystal",
    "projectile",
    "Dormant Crystal",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> lobbed crystal -> hold(4.0s) --REST--> 4.5m radiance + excavate detonation",
    "Long-fuse inert resonance crystal waiting 4 seconds before fracturing in a violent burst.",
    (id) =>
      makeTimedDetonationGraph({
        id,
        doc: "Dormant Crystal resting for 4s before radiant excavation blast.",
        projectile: { speed: 15, gravity: 10, bounce: 1, radius: 0.22 },
        duration: 4.0,
        shaperParams: { sides: 0, radius: 4.5 },
        effects: [
          { concept: "manifest", measure: "radiance", weight: 0.45 },
          { concept: "excavate", measure: "mana", params: { hardness: 10 }, weight: 0.35 },
          { concept: "manifest", measure: "damage", weight: 0.2 },
        ],
      }),
  ),
  spell(
    "burst-of-air",
    "projectile",
    "Burst Of Air",
    PHYSICAL_LEXICON_ID,
    "area_cone(0.8 rad, 9m) -> launch(kinetic, 28) + repel(kinetic, 65)",
    "Violent forward pneumatic blast flinging loose props, projectiles, and enemies downrange.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Directional pneumatic cone launching and repelling bodies.",
        shaper: "area_cone",
        shaperParams: { angle: 0.8, range: 9.0 },
        effects: [
          { concept: "launch", measure: "kinetic", params: { impulseScale: 28 }, weight: 0.55 },
          { concept: "repel", measure: "kinetic", params: { strength: 65, upkeep: 20 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "digging-bolt",
    "projectile",
    "Digging Bolt",
    PHYSICAL_LEXICON_ID,
    "hitscan raycast(4.5m) -> excavate(hardness=6) + kinetic chip + damage fallback",
    "Short-range mechanical jackhammer ray chipping cleanly through dirt and stone walls.",
    (id) =>
      makeBeamGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Short-range continuous excavating ray (4.5m) chipping through masonry walls.",
        mode: "raycast",
        maxRange: 4.5,
        payloads: [
          { concept: "excavate", measure: "kinetic", params: { hardness: 6 }, weight: 0.55 },
          { concept: "manifest", measure: "kinetic", weight: 0.25 },
          { concept: "manifest", measure: "damage", weight: 0.2 },
        ],
      }),
  ),
  spell(
    "digging-blast",
    "projectile",
    "Digging Blast",
    PHYSICAL_LEXICON_ID,
    "raycast(12m) -> area_polygon(3.2m) -> excavate(hardness=9) + repel(kinetic) + damage",
    "Downrange radial mining pulse clearing soil, brickwork, and foes around the impact locus.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange radial mining sphere clearing rubble and stone.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 3.2 },
        effects: [
          { concept: "excavate", measure: "kinetic", params: { hardness: 9 }, weight: 0.55 },
          { concept: "repel", measure: "kinetic", params: { strength: 35, upkeep: 18 }, weight: 0.25 },
          { concept: "manifest", measure: "damage", weight: 0.2 },
        ],
      }),
  ),
  spell(
    "concentrated-light",
    "projectile",
    "Concentrated Light",
    PHYSICAL_LEXICON_ID,
    "FlowKind.CONTINUOUS projectile beam(28.8m) -> FLOW(0.20) radiance + MATCH radiance + heat",
    "Focused continuous beam of coherent photons scorching distant targets instantaneously.",
    (id) =>
      makeBeamGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Long-range continuous coherent laser beam streaming without LIF.",
        mode: "projectile",
        projectile: { speed: 32, gravity: 0, radius: 0.2 },
        trail: { concept: "manifest", measure: "radiance", weight: 0.2 },
        payloads: [
          { concept: "manifest", measure: "radiance", weight: 0.55 },
          { concept: "manifest", measure: "heat", weight: 0.45 },
        ],
      }),
  ),
  spell(
    "pinpoint-of-light",
    "projectile",
    "Pinpoint Of Light",
    PHYSICAL_LEXICON_ID,
    "raycast(34m) --MATCH/REST--> hold(0.35s) --REST--> focused 2.2m radiant pop",
    "Marks a distant target with a hitscan laser dot that detonates cleanly 0.35s later.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("sight", "raycast", { maxRange: 34 }, "mana"),
        makeConceptNode("wait", "hold", { duration: 0.35 }, "mana"),
        makeConceptNode("dot", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "sight", { weight: 1 }),
        makeChannel("sight", "wait", { exit: "match", weight: 1 }),
        makeChannel("sight", "wait", { exit: "rest", weight: 1 }),
        makeChannel("wait", "dot", { exit: "rest", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "dot",
        "flow",
        [
          { concept: "manifest", measure: "radiance", weight: 0.5 },
          { concept: "manifest", measure: "damage", weight: 0.5 },
        ],
        "pop",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Delayed-detonation Pinpoint Of Light laser sight.",
      );
    },
  ),
  spell(
    "plasma-beam",
    "projectile",
    "Plasma Beam",
    PHYSICAL_LEXICON_ID,
    "FlowKind.CONTINUOUS projectile beam(22.5m) --FLOW(0.20)--> heat --MATCH--> radiance + excavate(14)",
    "Sustained high-energy plasma lance chewing straight through solid walls and armor.",
    (id) =>
      makeBeamGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Sustained 22.5m continuous Plasma Beam carving walls with radiant heat.",
        mode: "projectile",
        projectile: { speed: 25, gravity: 0, radius: 0.24 },
        trail: { concept: "manifest", measure: "heat", weight: 0.2 },
        payloads: [
          { concept: "manifest", measure: "radiance", weight: 0.4 },
          { concept: "excavate", measure: "heat", params: { hardness: 14 }, weight: 0.35 },
          { concept: "manifest", measure: "damage", weight: 0.25 },
        ],
      }),
  ),
  spell(
    "plasma-beam-cross",
    "projectile",
    "Plasma Beam Cross",
    PHYSICAL_LEXICON_ID,
    "raycast(10m) -> pulse_repeat(5) -> area_wall(7.5m) + area_cone -> radiance + heat + excavate(12)",
    "Projects intersecting stationary plasma blades downrange slicing across four directions simultaneously.",
    (id) => {
      const [wBar, wCone] = dyadicBudgetPair(0.55, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
        makeConceptNode("ticks", "pulse_repeat", { count: 5, interval: 0.12 }, "mana"),
        makeConceptNode("bar", "area_wall", { width: 7.5, thickness: 0.6 }, "mana"),
        makeConceptNode("spur", "area_cone", { angle: 0.35, range: 5.5 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "ticks", { exit: "match", weight: 1 }),
        makeChannel("aim", "ticks", { exit: "rest", weight: 1 }),
        makeChannel("ticks", "bar", { exit: "match", weight: wBar }),
        makeChannel("ticks", "spur", { exit: "match", weight: wCone }),
      ];
      wireEffects(
        nodes,
        channels,
        "bar",
        "flow",
        [
          { concept: "manifest", measure: "radiance", weight: 0.4 },
          { concept: "manifest", measure: "heat", weight: 0.35 },
          { concept: "excavate", measure: "heat", params: { hardness: 12 }, weight: 0.25 },
        ],
        "bar_cut",
      );
      wireEffects(
        nodes,
        channels,
        "spur",
        "flow",
        [
          { concept: "manifest", measure: "radiance", weight: 0.5 },
          { concept: "manifest", measure: "damage", weight: 0.5 },
        ],
        "spur_cut",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Downrange four-way pulsing Plasma Beam Cross carving intersecting trenches.",
      );
    },
  ),
  spell(
    "death-cross",
    "projectile",
    "Death Cross",
    PHYSICAL_LEXICON_ID,
    "raycast(12m) -> hold(0.65s) --REST--> area_wall(5.5m) cross flash of damage + radiance",
    "Downrange floating crimson X that holds for 0.65s before erupting in a sharp cruciform slash.",
    (id) =>
      makeTimedDetonationGraph({
        id,
        doc: "Downrange delayed Death Cross wall flash.",
        aimRange: 12,
        duration: 0.65,
        fuseWarning: true,
        shaper: "area_wall",
        shaperParams: { width: 5.5, thickness: 0.65 },
        effects: [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "radiance", weight: 0.4 },
        ],
      }),
  ),
  spell(
    "glowing-lance",
    "projectile",
    "Glowing Lance",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> wall-piercing radiance spear(speed=58, pierce=5) --FLOW(0.25)--> excavate --MATCH--> radiance + excavate + damage",
    "Blinding radiant javelin boring straight through masonry walls and five consecutive targets.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Wall-piercing radiant Glowing Lance with continuous excavation wake.",
        lif: { threshold: 75, leak: 6.0 },
        carrierMeasure: "radiance",
        projectile: { speed: 58, gravity: 0.2, pierce: 5, radius: 0.16 },
        trail: { concept: "excavate", measure: "radiance", params: { hardness: 10 }, weight: 0.25 },
        payloads: [
          { concept: "manifest", measure: "radiance", weight: 0.45 },
          { concept: "excavate", measure: "radiance", params: { hardness: 12 }, weight: 0.35 },
          { concept: "manifest", measure: "damage", weight: 0.2 },
        ],
      }),
  ),
  spell(
    "thunder-charge",
    "projectile",
    "Thunder Charge",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> lobbed storm grenade -> MATCH/REST area_polygon(5m) -> chain(electric, 4 hops) + launch",
    "Heavy arcing electrical canister detonating into four jumping lightning bolts.",
    (id) => {
      const [wChain, wLaunch, wZap] = dyadicWeights([0.45, 0.3, 0.25], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 75, 6.0),
        makeConceptNode("canister", "projectile", { speed: 20, gravity: 12, radius: 0.24 }, "electric"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 5.0 }, "electric"),
        makeConceptNode("arcs", "chain", { maxHops: 4, jumpRange: 7.0 }, "electric"),
        makeConceptNode("arc_hit", "manifest", { rate: 0 }, "electric"),
        makeConceptNode("kick", "launch", { impulseScale: 20 }, "electric"),
        makeConceptNode("flash", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "canister", { weight: 1 }),
        makeChannel("canister", "zone", { exit: "match", weight: 1 }),
        makeChannel("canister", "zone", { exit: "rest", weight: 1 }),
        makeChannel("zone", "arcs", { exit: "flow", weight: wChain! }),
        makeChannel("arcs", "arc_hit", { exit: "match", weight: 1 }),
        makeChannel("zone", "kick", { exit: "flow", weight: wLaunch! }),
        makeChannel("zone", "flash", { exit: "flow", weight: wZap! }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Lobbed Thunder Charge bursting into multi-hop lightning arcs.",
      );
    },
  ),
  spell(
    "ball-lightning",
    "projectile",
    "Ball Lightning",
    PHYSICAL_LEXICON_ID,
    "raycast(9m) -> scatter(3) -> orbiting voltaic spheres -> FLOW(0.20) electric + MATCH shock",
    "Three drifting spheres of crackling plasma orbiting downrange and shocking nearby conductors.",
    (id) =>
      makeOrbitSpellGraph({
        id,
        doc: "Downrange triple orbiting Ball Lightning cluster discharging voltaic arcs.",
        aimRange: 9,
        scatterCount: 3,
        radius: 1.8,
        angularSpeed: 5.0,
        duration: 3.5,
        flowEffect: { concept: "manifest", measure: "electric", weight: 0.2 },
        hitEffects: [
          { concept: "manifest", measure: "electric", weight: 0.55 },
          { concept: "manifest", measure: "damage", weight: 0.45 },
        ],
      }),
  ),
  spell(
    "freezing-gaze",
    "projectile",
    "Freezing Gaze",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> scatter(8, 0.45 rad) -> frost projectiles -> MATCH frost + imbue(ice) + damp(frost)",
    "Sprays eight tightly clustered cryogenic darts freezing and stiffening anything in front of you.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Eight-dart cryogenic cone chilling and glazing targets in ice.",
        lif: { threshold: 70, leak: 6.0 },
        scatter: { count: 8, spreadAngle: 0.45, forwardDist: 0.2 },
        projectile: { speed: 28, gravity: 0.5, radius: 0.12 },
        payloads: [
          { concept: "manifest", measure: "frost", weight: 0.45 },
          { concept: "imbue", measure: "ice", params: { duration: 7 }, weight: 0.3 },
          { concept: "damp", measure: "frost", params: { factor: 0.2, upkeep: 16 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "iceball",
    "projectile",
    "Iceball",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> arcing ice sphere -> MATCH area_polygon(3.5m) -> ice + frost + imbue(ice)",
    "Solidifies a freezing mass of glacial ice and rime coating wherever the projectile shatters.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Glacial Iceball freezing and coating an impact zone in ice and frost.",
        lif: { threshold: 70, leak: 6.0 },
        projectile: { speed: 22, gravity: 8, radius: 0.26 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 3.5 } },
        payloads: [
          { concept: "manifest", measure: "ice", weight: 0.35 },
          { concept: "manifest", measure: "frost", weight: 0.35 },
          { concept: "imbue", measure: "ice", params: { duration: 8 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "acid-ball",
    "projectile",
    "Acid Ball",
    ALCHEMY_LEXICON_ID,
    "hold(0.02s) single pulse -> acid glob --FLOW(0.25)--> imbue(acid) --MATCH--> area_polygon(2.8m) acid + excavate(11)",
    "Dripping orb of pressurized acid melting deep pits through brick and steel on contact.",
    (id) =>
      makeSingleShotBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Single-shot corrosive Acid Ball dripping reagent and dissolving impact craters.",
        projectile: { speed: 22, gravity: 9, radius: 0.24 },
        trail: { concept: "imbue", measure: "acid", params: { duration: 5 }, weight: 0.25 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 2.8 } },
        payloads: [
          { concept: "manifest", measure: "acid", weight: 0.55 },
          { concept: "excavate", measure: "acid", params: { hardness: 11 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "slimeball",
    "projectile",
    "Slimeball",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> bouncing glob(bounce=2) -> area_polygon(2.6m) -> slime + imbue(slime) + damp(0.2)",
    "Elastic wad of viscous slime coating enemies and heavily dragging down their speed.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Sticky Slimeball coating and slowing everything in its splash zone.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 20, gravity: 10, bounce: 2, radius: 0.24 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 2.6 } },
        payloads: [
          { concept: "manifest", measure: "slime", weight: 0.35 },
          { concept: "imbue", measure: "slime", params: { duration: 8 }, weight: 0.35 },
          { concept: "damp", measure: "slime", params: { factor: 0.2, upkeep: 16 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "healing-bolt",
    "projectile",
    "Healing Bolt",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> area_polygon(6m) -> sense_ally -> sense_vitality(0.95) -> manifest(cohesion) / REST cohesion bolt",
    "Gentle emerald bolt sensing wounded allies within 6m to restore vital cohesion, or flying forward on miss.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
        makeConceptNode("find_ally", "sense_ally", { minCount: 1, timeout: 0 }, "mana"),
        makeConceptNode("scan_hp", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
        makeConceptNode("wounded", "sense_vitality", { hpRatio: 0.95, timeout: 0 }, "mana"),
        makeConceptNode("mend", "manifest", { rate: 0 }, "cohesion"),
        makeConceptNode("bolt", "projectile", { speed: 30, gravity: 1, bounce: 1, radius: 0.2 }, "cohesion"),
        makeConceptNode("bolt_mend", "manifest", { rate: 0 }, "cohesion"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "zone", { exit: "rest", weight: 1 }),
        makeChannel("zone", "find_ally", { exit: "flow", weight: 1 }),
        makeChannel("find_ally", "scan_hp", { exit: "match", weight: 1 }),
        makeChannel("scan_hp", "wounded", { exit: "flow", weight: 1 }),
        makeChannel("wounded", "mend", { exit: "match", weight: 1 }),
        makeChannel("find_ally", "bolt", { exit: "rest", weight: 1 }),
        makeChannel("wounded", "bolt", { exit: "rest", weight: 1 }),
        makeChannel("bolt", "bolt_mend", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot ally-sensing Healing Bolt restoring cohesion to wounded allies with a fallback cohesion projectile.",
      );
    },
  ),
  spell(
    "deadly-heal",
    "projectile",
    "Deadly Heal",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> ally/caster target -> low sting(0.08 damage) + hold(0.35s) --REST--> restorative cohesion(0.92)",
    "Single-shot surgical syringe targeting wounded allies and the caster with a brief non-lethal sting followed by strong cohesion recovery.",
    (id) => {
      const [wHurt, wHold] = dyadicBudgetPair(0.08, 1);
      const [wAlly, wSelf] = dyadicBudgetPair(0.55, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("ally_zone", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
        makeConceptNode("find_ally", "sense_ally", { minCount: 1, timeout: 0 }, "mana"),
        makeConceptNode("hp_zone", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
        makeConceptNode("wounded", "sense_vitality", { hpRatio: 0.98, timeout: 0 }, "mana"),
        makeConceptNode("ally_sting", "manifest", { rate: 0 }, "damage"),
        makeConceptNode("ally_pause", "hold", { duration: 0.35 }, "mana"),
        makeConceptNode("ally_mend", "manifest", { rate: 0 }, "cohesion"),
        makeConceptNode("fb_self", "bind_caster", undefined, "mana"),
        makeConceptNode("fb_zone", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
        makeConceptNode("fb_sting", "manifest", { rate: 0 }, "damage"),
        makeConceptNode("fb_pause", "hold", { duration: 0.35 }, "mana"),
        makeConceptNode("fb_mend", "manifest", { rate: 0 }, "cohesion"),
        makeConceptNode("self_bind", "bind_caster", undefined, "mana"),
        makeConceptNode("self_zone", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
        makeConceptNode("self_sting", "manifest", { rate: 0 }, "damage"),
        makeConceptNode("self_pause", "hold", { duration: 0.35 }, "mana"),
        makeConceptNode("self_mend", "manifest", { rate: 0 }, "cohesion"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "ally_zone", { exit: "rest", weight: wAlly }),
        makeChannel("ally_zone", "find_ally", { exit: "flow", weight: 1 }),
        makeChannel("find_ally", "hp_zone", { exit: "match", weight: 1 }),
        makeChannel("hp_zone", "wounded", { exit: "flow", weight: 1 }),
        makeChannel("wounded", "ally_sting", { exit: "match", weight: wHurt }),
        makeChannel("wounded", "ally_pause", { exit: "match", weight: wHold }),
        makeChannel("ally_pause", "ally_mend", { exit: "rest", weight: 1 }),
        makeChannel("wounded", "fb_self", { exit: "rest", weight: 1 }),
        makeChannel("find_ally", "fb_self", { exit: "rest", weight: 1 }),
        makeChannel("fb_self", "fb_zone", { exit: "flow", weight: 1 }),
        makeChannel("fb_zone", "fb_sting", { exit: "flow", weight: wHurt }),
        makeChannel("fb_zone", "fb_pause", { exit: "flow", weight: wHold }),
        makeChannel("fb_pause", "fb_mend", { exit: "rest", weight: 1 }),
        makeChannel("gate", "self_bind", { exit: "rest", weight: wSelf }),
        makeChannel("self_bind", "self_zone", { exit: "flow", weight: 1 }),
        makeChannel("self_zone", "self_sting", { exit: "flow", weight: wHurt }),
        makeChannel("self_zone", "self_pause", { exit: "flow", weight: wHold }),
        makeChannel("self_pause", "self_mend", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot ally-and-caster Deadly Heal delivering a light initial sting (wHurt=0.08) before strong restorative cohesion.",
      );
    },
  ),
  spell(
    "disc-projectile",
    "projectile",
    "Disc Projectile",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> boomerang(returnDist=13.5) -> MATCH damage + kinetic slice",
    "Spinning buzzsaw disc zipping out 13.5 meters and whipping cleanly back along a curved arc.",
    (id) =>
      makeBoomerangSpellGraph({
        id,
        doc: "Spinning Disc Projectile on a 13.5m boomerang return path.",
        lifThreshold: 65,
        speed: 28,
        returnDist: 13.5,
        radius: 0.4,
        hitEffects: [
          { concept: "manifest", measure: "damage", weight: 0.7 },
          { concept: "manifest", measure: "kinetic", weight: 0.3 },
        ],
      }),
  ),
  spell(
    "summon-omega-sawblade",
    "projectile",
    "Summon Omega Sawblade",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> boomerang(returnDist=14, r=0.6) --FLOW(0.25)--> excavate(16) --MATCH--> damage + imbue(blood)",
    "Monstrous terrain-carving sawblade relentlessly curving back through solid walls toward its caster.",
    (id) =>
      makeBoomerangSpellGraph({
        id,
        doc: "Terrain-boring Omega Sawblade on a wide returning boomerang loop.",
        lifThreshold: 75,
        speed: 28,
        returnDist: 14,
        radius: 0.6,
        flowEffect: { concept: "excavate", measure: "metal", params: { hardness: 16 }, weight: 0.25 },
        hitEffects: [
          { concept: "manifest", measure: "damage", weight: 0.7 },
          { concept: "imbue", measure: "blood", params: { duration: 8 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "white-hole",
    "projectile",
    "White Hole",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> slow piercing orb --FLOW--> area_polygon(3.4m) -> repel(radiance, 75) + excavate(16)",
    "Luminous anti-gravity singularity blasting debris outward while tunneling straight through rock.",
    (id) => {
      const [wPush, wDig] = dyadicBudgetPair(0.55, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("orb", "projectile", { speed: 8.5, gravity: 0, pierce: 16, radius: 0.85 }, "mana"),
        makeConceptNode("shell", "area_polygon", { sides: 0, radius: 3.4 }, "mana"),
        makeConceptNode("push", "repel", { strength: 75, upkeep: 18 }, "radiance"),
        makeConceptNode("bore", "excavate", { hardness: 16 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "orb", { exit: "rest", weight: 1 }),
        makeChannel("orb", "shell", { exit: "flow", weight: 0.25 }),
        makeChannel("orb", "shell", { exit: "match", weight: 1 }),
        makeChannel("orb", "shell", { exit: "rest", weight: 1 }),
        makeChannel("shell", "push", { exit: "flow", weight: wPush }),
        makeChannel("shell", "bore", { exit: "flow", weight: wDig }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot anti-gravity White Hole repelling bodies while excavating a clean tunnel.",
      );
    },
  ),
  spell(
    "meteor",
    "projectile",
    "Meteor",
    ALCHEMY_LEXICON_ID,
    "hold(0.02s) single pulse -> lava-trailing projectile --FLOW(0.20)--> lava --MATCH/REST--> 6.8m excavate + lava + catalyze + wave",
    "Blazing falling asteroid trailing molten magma and smashing a fiery shockwave crater.",
    (id) => {
      const [wExc, wLava, wCat, wWave] = dyadicWeights([0.3, 0.25, 0.25, 0.2], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("rock", "projectile", { speed: 26, gravity: 16, radius: 0.42 }, "mana"),
        makeConceptNode("tail", "manifest", { rate: 0 }, "lava"),
        makeConceptNode("crater", "area_polygon", { sides: 0, radius: 6.8 }, "mana"),
        makeConceptNode("dig", "excavate", { hardness: 18 }, "heat"),
        makeConceptNode("magma", "manifest", { rate: 0 }, "lava"),
        makeConceptNode("flare", "catalyze", { boost: 7 }, "heat"),
        makeConceptNode("shock", "wave", { expandSpeed: 18, maxRadius: 9.5 }, "kinetic"),
        makeConceptNode("knock", "launch", { impulseScale: 28 }, "kinetic"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "rock", { exit: "rest", weight: 1 }),
        makeChannel("rock", "tail", { exit: "flow", weight: 0.2 }),
        makeChannel("rock", "crater", { exit: "match", weight: 1 }),
        makeChannel("rock", "crater", { exit: "rest", weight: 1 }),
        makeChannel("crater", "dig", { exit: "flow", weight: wExc! }),
        makeChannel("crater", "magma", { exit: "flow", weight: wLava! }),
        makeChannel("crater", "flare", { exit: "flow", weight: wCat! }),
        makeChannel("crater", "shock", { exit: "flow", weight: wWave! }),
        makeChannel("shock", "knock", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot incandescent Meteor leaving lava wake and detonating a kinetic-thermal crater.",
      );
    },
  ),
  spell(
    "propane-tank",
    "projectile",
    "Propane Tank",
    ALCHEMY_LEXICON_ID,
    "hold(0.02s) single pulse -> erratic homing canister --FLOW(0.20)--> frost leak --MATCH--> 5.2m frost + gunpowder + launch",
    "Hissing pressurized cryo-fuel cylinder veering wildly before rupturing in freezing shrapnel.",
    (id) =>
      makeSingleShotBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Single-shot pressurized Propane Tank leaking frost before explosive rupture.",
        projectile: { speed: 18, gravity: -1, homing: 3.5, bounce: 1, radius: 0.34 },
        trail: { concept: "manifest", measure: "frost", weight: 0.2 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 5.2 } },
        payloads: [
          { concept: "manifest", measure: "frost", weight: 0.4 },
          { concept: "manifest", measure: "gunpowder", weight: 0.3 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 26 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "hookbolt",
    "projectile",
    "Hookbolt",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> fast bolt --MATCH--> tether(stiffness=90, 14m) + attract(kinetic, 55)",
    "Fires a barbed grappling bolt that latches an elastic spring tether pulling targets violently inward.",
    (id) =>
      makeSingleShotBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Single-shot grappling Hookbolt anchoring a spring tether and inward pull.",
        projectile: { speed: 42, gravity: 1, radius: 0.16 },
        payloads: [
          {
            concept: "tether",
            measure: "kinetic",
            params: { stiffness: 90, maxLength: 14, upkeep: 22 },
            weight: 0.55,
          },
          { concept: "attract", measure: "kinetic", params: { strength: 55, upkeep: 20 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "magic-guard",
    "projectile",
    "Magic Guard",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> orbit(r=1.8, w=5.5, 3.8s) -> FLOW(0.20) radiance + MATCH damage + kinetic deflection",
    "Conjures a radiant protective satellite orbiting steadily around the caster.",
    (id) =>
      makeOrbitSpellGraph({
        id,
        doc: "Caster-bound orbiting Magic Guard satellite.",
        bindCaster: true,
        radius: 1.8,
        angularSpeed: 5.5,
        duration: 3.8,
        flowEffect: { concept: "manifest", measure: "radiance", weight: 0.2 },
        hitEffects: [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 12 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "expanding-sphere",
    "projectile",
    "Expanding Sphere",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> projectile -> MATCH/REST wave(mana, 8m) -> damage + damp + radiance",
    "Slow glowing orb blossoming into an ever-widening arcane wavefront upon contact.",
    (id) =>
      makeWaveSpellGraph({
        id,
        doc: "Expanding Sphere blossoming into an 8m dampening shockfront.",
        viaProjectile: { speed: 16, gravity: 0, radius: 0.28 },
        waveMeasure: "mana",
        expandSpeed: 9,
        maxRadius: 8.0,
        effects: [
          { concept: "manifest", measure: "damage", weight: 0.45 },
          { concept: "damp", measure: "mana", params: { factor: 0.35, upkeep: 16 }, weight: 0.3 },
          { concept: "manifest", measure: "radiance", weight: 0.25 },
        ],
      }),
  ),
  spell(
    "blood-mist",
    "projectile",
    "Blood Mist",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> slow drifting bolt --FLOW(0.25)--> imbue(blood) --MATCH--> area_polygon(3.4m) blood",
    "Slow vaporous crimson cloud staining every enemy in its path with fresh blood.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Drifting Blood Mist cloud saturating entities in blood.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 6, gravity: 0, pierce: 12, radius: 0.6 },
        trail: { concept: "imbue", measure: "blood", params: { duration: 10 }, weight: 0.25 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 3.4 } },
        payloads: [
          { concept: "manifest", measure: "blood", weight: 0.5 },
          { concept: "imbue", measure: "blood", params: { duration: 10 }, weight: 0.5 },
        ],
      }),
  ),
  spell(
    "toxic-mist",
    "projectile",
    "Toxic Mist",
    ALCHEMY_LEXICON_ID,
    "hold(0.02s) single pulse -> drifting cloud(lifetime=1.0s) --FLOW(0.25)--> imbue(poison) --MATCH/REST--> area_polygon(3.6m) poison + imbue + weaken",
    "Billowing venomous haze clinging to foes and blooming into a poison mist cloud on contact or expiry.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("cloud", "projectile", { speed: 6, gravity: 0, pierce: 12, radius: 0.65, lifetime: 1.0 }, "mana"),
        makeConceptNode("trail", "imbue", { duration: 8 }, "poison"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.6 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "cloud", { exit: "rest", weight: 1 }),
        makeChannel("cloud", "trail", { exit: "flow", weight: 0.25 }),
        makeChannel("cloud", "zone", { exit: "match", weight: 1 }),
        makeChannel("cloud", "zone", { exit: "rest", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "zone",
        "flow",
        [
          { concept: "manifest", measure: "poison", weight: 0.5 },
          { concept: "imbue", measure: "poison", params: { duration: 8 }, weight: 0.25 },
          { concept: "weaken", measure: "poison", params: { factor: 1.8, upkeep: 18 }, weight: 0.25 },
        ],
        "haze",
      );
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot venomous Toxic Mist blooming into a 3.6m poison cloud on MATCH and REST expiry.",
      );
    },
  ),
  spell(
    "cursed-sphere",
    "projectile",
    "Cursed Sphere",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> homing dark orb --MATCH--> weaken(poison, 2.2x) + chain(poison, 3 hops)",
    "Homing sphere of dark malice chaining a weakening poison hex across adjacent targets.",
    (id) => {
      const [wWeak, wChain] = dyadicBudgetPair(0.45, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 70, 6.0),
        makeConceptNode("orb", "projectile", { speed: 18, gravity: 0, homing: 8, radius: 0.26 }, "mana"),
        makeConceptNode("curse", "weaken", { factor: 2.2, upkeep: 18 }, "poison"),
        makeConceptNode("spread", "chain", { maxHops: 3, jumpRange: 5.5 }, "poison"),
        makeConceptNode("rot", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "orb", { weight: 1 }),
        makeChannel("orb", "curse", { exit: "match", weight: wWeak }),
        makeChannel("orb", "spread", { exit: "match", weight: wChain }),
        makeChannel("spread", "rot", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Homing Cursed Sphere chaining vulnerability and necrotic poison.",
      );
    },
  ),
  spell(
    "path-of-dark-flame",
    "projectile",
    "Path Of Dark Flame",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> piercing bolt --FLOW/MATCH/REST--> area_wall(heat+poison) curtain",
    "Leaves behind a rising curtain of dark venomous flame along its trajectory.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 70, 6.0),
        makeConceptNode("runner", "projectile", { speed: 20, gravity: 0, pierce: 8, radius: 0.2 }, "mana"),
        makeConceptNode("sparks", "pulse_repeat", { count: 5, interval: 0.16 }, "mana"),
        makeConceptNode("curtain", "area_wall", { width: 3.5, thickness: 0.8 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "runner", { weight: 1 }),
        makeChannel("runner", "curtain", { exit: "flow", weight: 0.45 }),
        makeChannel("runner", "sparks", { exit: "match", weight: 1 }),
        makeChannel("runner", "sparks", { exit: "rest", weight: 1 }),
        makeChannel("sparks", "curtain", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "curtain",
        "flow",
        [
          { concept: "manifest", measure: "heat", weight: 0.55 },
          { concept: "imbue", measure: "poison", params: { duration: 6 }, weight: 0.45 },
        ],
        "flame",
      );
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Piercing carrier raising a wall of venomous dark flame along FLOW and MATCH/REST.",
      );
    },
  ),
  spell(
    "prickly-spore-pod",
    "projectile",
    "Prickly Spore Pod",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> lobbed pod --MATCH/REST--> hold(0.9s) --REST--> scatter(10, 2*pi) needle burst",
    "Rooting seed pod that swells for 0.9s before spraying ten piercing wooden thorns in all directions.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 70, 6.0),
        makeConceptNode("pod", "projectile", { speed: 18, gravity: 12, radius: 0.22 }, "mana"),
        makeConceptNode("swell", "hold", { duration: 0.9 }, "mana"),
        makeConceptNode("bloom", "scatter", { count: 10, spreadAngle: 6.2832 }, "mana"),
        makeConceptNode("thorn", "projectile", { speed: 32, gravity: 4, pierce: 1, radius: 0.08 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "pod", { weight: 1 }),
        makeChannel("pod", "swell", { exit: "match", weight: 1 }),
        makeChannel("pod", "swell", { exit: "rest", weight: 1 }),
        makeChannel("swell", "bloom", { exit: "rest", weight: 1 }),
        makeChannel("bloom", "thorn", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "thorn",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.65 },
          { concept: "manifest", measure: "wood", weight: 0.35 },
        ],
        "spike",
      );
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Delayed Prickly Spore Pod exploding into ten piercing wooden thorns.",
      );
    },
  ),

  /* ======================================================================= */
  /* B. STATIC PROJECTILE (27 Spells)                                        */
  /* ======================================================================= */
  spell(
    "horizontal-barrier",
    "static",
    "Horizontal Barrier",
    PHYSICAL_LEXICON_ID,
    "area_wall(7.5x0.7m) -> barrier(110) --REST--> shatter radiance",
    "Raises a wide transverse energy screen intercepting incoming fire and flashing on breach.",
    (id) =>
      makeBarrierSpellGraph({
        id,
        doc: "Transverse horizontal energy barrier wall with REST shatter.",
        shaper: "area_wall",
        shaperParams: { width: 7.5, thickness: 0.7 },
        measure: "mana",
        strength: 110,
        upkeep: 20,
        shatter: [
          { concept: "manifest", measure: "radiance", weight: 0.55 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 14 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "vertical-barrier",
    "static",
    "Vertical Barrier",
    PHYSICAL_LEXICON_ID,
    "area_wall(2.2x5.5m) -> barrier(115) --REST--> shatter kinetic repel",
    "Projects a deep lengthwise corridor barrier blocking flanking projectiles.",
    (id) =>
      makeBarrierSpellGraph({
        id,
        doc: "Deep lengthwise barrier slab with kinetic shatter repel.",
        shaper: "area_wall",
        shaperParams: { width: 2.2, thickness: 5.5 },
        measure: "mana",
        strength: 115,
        upkeep: 20,
        shatter: [
          { concept: "repel", measure: "kinetic", params: { strength: 55, upkeep: 16 }, weight: 0.6 },
          { concept: "manifest", measure: "radiance", weight: 0.4 },
        ],
      }),
  ),
  spell(
    "circle-of-displacement",
    "static",
    "Circle of Displacement",
    PHYSICAL_LEXICON_ID,
    "raycast(10m) -> area_polygon(3.8m) -> 3 staggered sense_hostile(timeout=5s) --MATCH--> teleport(16m)",
    "Enchanted downrange sigil with 3 staggered displacement charges warping multiple distinct hostiles out of its radius.",
    (id) => {
      const [w1, w2, w3] = dyadicWeights([1, 1, 1], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.8 }, "mana"),
        makeConceptNode("watch_1", "sense_hostile", { minCount: 1, timeout: 5 }, "mana"),
        makeConceptNode("delay_2", "hold", { duration: 0.14 }, "mana"),
        makeConceptNode("watch_2", "sense_hostile", { minCount: 1, timeout: 5 }, "mana"),
        makeConceptNode("delay_3", "hold", { duration: 0.28 }, "mana"),
        makeConceptNode("watch_3", "sense_hostile", { minCount: 1, timeout: 5 }, "mana"),
        makeConceptNode("warp_1", "teleport", { maxRange: 16 }, "mana"),
        makeConceptNode("warp_2", "teleport", { maxRange: 16 }, "mana"),
        makeConceptNode("warp_3", "teleport", { maxRange: 16 }, "mana"),
        makeConceptNode("shimmer", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "zone", { exit: "match", weight: 1 }),
        makeChannel("aim", "zone", { exit: "rest", weight: 1 }),
        makeChannel("zone", "watch_1", { exit: "flow", weight: w1! }),
        makeChannel("zone", "delay_2", { exit: "flow", weight: w2! }),
        makeChannel("delay_2", "watch_2", { exit: "rest", weight: 1 }),
        makeChannel("zone", "delay_3", { exit: "flow", weight: w3! }),
        makeChannel("delay_3", "watch_3", { exit: "rest", weight: 1 }),
        makeChannel("watch_1", "warp_1", { exit: "match", weight: 1 }),
        makeChannel("watch_2", "warp_2", { exit: "match", weight: 1 }),
        makeChannel("watch_3", "warp_3", { exit: "match", weight: 1 }),
        makeChannel("watch_1", "shimmer", { exit: "rest", weight: 1 }),
        makeChannel("watch_2", "shimmer", { exit: "rest", weight: 1 }),
        makeChannel("watch_3", "shimmer", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Downrange 3-charge staggered hostile-sensing displacement circle teleporting multiple distinct intruders out of the ward.",
      );
    },
  ),
  spell(
    "circle-of-fervour",
    "static",
    "Circle of Fervour",
    ALCHEMY_LEXICON_ID,
    "raycast(12m) -> area_polygon(4.5m) -> manifest(heat) + catalyze(heat, 5) + accelerate(kinetic, 1.4x)",
    "Downrange frenzied battle ring igniting thermal flux, catalyzing heat reactions, and boosting speed.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange frenzied thermal ignition, catalysis, and haste zone.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.5 },
        effects: [
          { concept: "manifest", measure: "heat", weight: 0.5 },
          { concept: "catalyze", measure: "heat", params: { boost: 5 }, weight: 0.35 },
          { concept: "accelerate", measure: "kinetic", params: { factor: 1.4, upkeep: 18 }, weight: 0.15 },
        ],
      }),
  ),
  spell(
    "circle-of-stillness",
    "static",
    "Circle of Stillness",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_polygon(5.0m) -> anchor(frost, 95) + manifest(frost) + imbue(ice)",
    "Downrange absolute-zero freeze field locking bodies immobile and glazing the ground in solid rime.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange immobilizing cryo-anchor zone glazing everything in ice.",
        maxRange: 10,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 5.0 },
        effects: [
          { concept: "anchor", measure: "frost", params: { strength: 95, upkeep: 18 }, weight: 0.4 },
          { concept: "manifest", measure: "frost", weight: 0.35 },
          { concept: "imbue", measure: "ice", params: { duration: 10 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "circle-of-buoyancy",
    "static",
    "Circle of Buoyancy",
    PHYSICAL_LEXICON_ID,
    "raycast(12m) -> area_polygon(4.6m) -> levitate(mana, lift=32) + damp(mana, 0.7)",
    "Downrange antigravity suspension bubble lifting targets, crates, and debris smoothly into the air.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Raycast-aimed buoyant levitation bubble suspending downrange bodies against gravity.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.6 },
        effects: [
          { concept: "levitate", measure: "mana", params: { lift: 32, upkeep: 18 }, weight: 0.7 },
          { concept: "damp", measure: "mana", params: { factor: 0.7, upkeep: 16 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "circle-of-acid",
    "static",
    "Circle of Acid",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_polygon(4.4m) -> pulse_repeat(4) -> manifest(acid) + excavate(10)",
    "Spawns a downrange bubbling circle repeatedly flooding the space beneath it in rock-melting acid.",
    (id) =>
      makePeriodicZoneGraph({
        id,
        doc: "Downrange periodic Circle of Acid flooding and etching rock.",
        aimRange: 10,
        shaperParams: { sides: 0, radius: 4.4 },
        count: 4,
        interval: 0.35,
        effects: [
          { concept: "manifest", measure: "acid", weight: 0.55 },
          { concept: "excavate", measure: "acid", params: { hardness: 10 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "circle-of-thunder",
    "static",
    "Circle of Thunder",
    PHYSICAL_LEXICON_ID,
    "raycast(10m) -> area_polygon(4.8m) -> pulse_repeat(4) -> chain(electric, 4 hops) + electric",
    "Downrange crackling storm circle discharging periodic multi-hop arcs across enemies inside.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 4.8 }, "mana"),
        makeConceptNode("beats", "pulse_repeat", { count: 4, interval: 0.35 }, "mana"),
        makeConceptNode("bolts", "chain", { maxHops: 4, jumpRange: 6.5 }, "electric"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "zone", { exit: "match", weight: 1 }),
        makeChannel("aim", "zone", { exit: "rest", weight: 1 }),
        makeChannel("zone", "beats", { exit: "flow", weight: 1 }),
        makeChannel("beats", "bolts", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "bolts",
        "match",
        [
          { concept: "manifest", measure: "electric", weight: 0.6 },
          { concept: "launch", measure: "electric", params: { impulseScale: 14 }, weight: 0.4 },
        ],
        "shock",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Downrange periodic Circle of Thunder discharging chaining bolts.",
      );
    },
  ),
  spell(
    "circle-of-transmogrification",
    "static",
    "Circle of Transmogrification",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_polygon(4.0m) -> transmute(slime) + damp(slime, 0.25) + weaken(slime)",
    "Downrange polymorphic field transmuting nearby matter into sluggish slime and crippling victims.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange transmutative slime field softening matter and slowing entities.",
        maxRange: 10,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.0 },
        effects: [
          { concept: "transmute", measure: "slime", weight: 0.45 },
          { concept: "damp", measure: "slime", params: { factor: 0.25, upkeep: 16 }, weight: 0.3 },
          { concept: "weaken", measure: "slime", params: { factor: 1.9, upkeep: 16 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "circle-of-unstable-metamorphosis",
    "static",
    "Circle of Unstable Metamorphosis",
    ALCHEMY_LEXICON_ID,
    "raycast(12m) -> area_polygon(4.2m) -> transmute(oil) + manifest(oil) + catalyze(mana, 3.5)",
    "Downrange volatile alchemical ring destabilizing local surfaces into catalyzed reactive oil.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange volatile transmutation ring shifting matter into catalyzed oil.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.2 },
        effects: [
          { concept: "transmute", measure: "oil", weight: 0.45 },
          { concept: "manifest", measure: "oil", weight: 0.25 },
          { concept: "catalyze", measure: "mana", params: { boost: 3.5 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "oil-cloud",
    "static",
    "Oil Cloud",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_polygon(4.8m) -> pulse_repeat(5) -> manifest(oil) + imbue(oil)",
    "Greasy black storm cloud downrange raining slick flammable oil over the cavern below.",
    (id) =>
      makePeriodicZoneGraph({
        id,
        doc: "Downrange periodic Oil Cloud pouring and staining targets in oil.",
        aimRange: 10,
        shaperParams: { sides: 0, radius: 4.8 },
        count: 5,
        interval: 0.35,
        effects: [
          { concept: "manifest", measure: "oil", weight: 0.55 },
          { concept: "imbue", measure: "oil", params: { duration: 10 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "blood-cloud",
    "static",
    "Blood Cloud",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_polygon(4.8m) -> pulse_repeat(5) -> manifest(blood) + imbue(blood)",
    "Crimson vapor cloud downrange showering a wide area in blood droplets.",
    (id) =>
      makePeriodicZoneGraph({
        id,
        doc: "Downrange periodic Blood Cloud showering blood over the zone.",
        aimRange: 10,
        shaperParams: { sides: 0, radius: 4.8 },
        count: 5,
        interval: 0.35,
        effects: [
          { concept: "manifest", measure: "blood", weight: 0.55 },
          { concept: "imbue", measure: "blood", params: { duration: 10 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "acid-cloud",
    "static",
    "Acid Cloud",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_polygon(4.2m) -> pulse_repeat(5) -> manifest(acid) + imbue(acid)",
    "Noxious green thunderhead downrange raining corrosive acid across floors and foes.",
    (id) =>
      makePeriodicZoneGraph({
        id,
        doc: "Downrange periodic Acid Cloud raining corrosive droplets.",
        aimRange: 10,
        shaperParams: { sides: 0, radius: 4.2 },
        count: 5,
        interval: 0.35,
        effects: [
          { concept: "manifest", measure: "acid", weight: 0.55 },
          { concept: "imbue", measure: "acid", params: { duration: 8 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "destruction",
    "static",
    "Destruction",
    PHYSICAL_LEXICON_ID,
    "area_polygon(12m) -> sense_hostile --MATCH--> chain(4, 5m) -> damage + dispel(radiance)",
    "Obliterates hostiles detected in a 12-meter sweep via selective hostile chaining with zero friendly fire.",
    (id) => {
      const [wChain, wDisp] = dyadicBudgetPair(0.75, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 12 }, "mana"),
        makeConceptNode("probe", "sense_hostile", { minCount: 1, timeout: 0 }, "mana"),
        makeConceptNode("arcs", "chain", { maxHops: 4, jumpRange: 5 }, "mana"),
        makeConceptNode("smite", "manifest", { rate: 0 }, "damage"),
        makeConceptNode("purge", "dispel", { strength: 85 }, "radiance"),
        makeConceptNode("miss", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "zone", { weight: 1 }),
        makeChannel("zone", "probe", { exit: "flow", weight: 1 }),
        makeChannel("probe", "arcs", { exit: "match", weight: wChain }),
        makeChannel("arcs", "smite", { exit: "match", weight: 1 }),
        makeChannel("probe", "purge", { exit: "match", weight: wDisp }),
        makeChannel("probe", "miss", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Selective hostile-chaining Destruction dealing severe damage with zero friendly fire.",
      );
    },
  ),
  spell(
    "explosive-detonator",
    "static",
    "Explosive Detonator",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_polygon(8.5m) -> sense_substance(gunpowder) --MATCH--> catalyze(gunpowder, 9) + heat + launch",
    "Senses nearby gunpowder or explosives downrange and ignites them all simultaneously.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Downrange gunpowder-sensing remote detonator catalyzing stored explosives.",
        aimRange: 10,
        areaRadius: 8.5,
        sensor: "sense_substance",
        sensorParams: { threshold: 0.3, timeout: 0 },
        sensorMeasure: "gunpowder",
        onMatch: [
          { concept: "catalyze", measure: "gunpowder", params: { boost: 9 }, weight: 0.4 },
          { concept: "manifest", measure: "heat", weight: 0.35 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 24 }, weight: 0.25 },
        ],
        onRest: [{ concept: "imbue", measure: "gunpowder", params: { duration: 6 } }],
      }),
  ),
  spell(
    "glittering-field",
    "static",
    "Glittering Field",
    PHYSICAL_LEXICON_ID,
    "raycast(10m) -> area_polygon(5.2m) -> pulse_repeat(6) -> scatter(3) -> radiance + launch(kinetic)",
    "Downrange enchanted sparkling zone repeatedly popping dazzling shrapnel flares across the room.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
        makeConceptNode("field", "area_polygon", { sides: 0, radius: 5.2 }, "mana"),
        makeConceptNode("ticks", "pulse_repeat", { count: 6, interval: 0.25 }, "mana"),
        makeConceptNode("pops", "scatter", { count: 3, spreadAngle: 6.2832 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "field", { exit: "match", weight: 1 }),
        makeChannel("aim", "field", { exit: "rest", weight: 1 }),
        makeChannel("field", "ticks", { exit: "flow", weight: 1 }),
        makeChannel("ticks", "pops", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "pops",
        "match",
        [
          { concept: "manifest", measure: "radiance", weight: 0.55 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 16 }, weight: 0.45 },
        ],
        "flare",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Downrange periodic Glittering Field popping scattered radiant bursts.",
      );
    },
  ),
  spell(
    "meteorisade",
    "static",
    "Meteorisade",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_polygon(8m) -> pulse_repeat(5) -> scatter(3) -> heavy lava meteors",
    "Summons a downrange apocalyptic barrage of raining lava meteors hammering an 8-meter kill zone.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
        makeConceptNode("sky", "area_polygon", { sides: 0, radius: 8.0 }, "mana"),
        makeConceptNode("waves", "pulse_repeat", { count: 5, interval: 0.3 }, "mana"),
        makeConceptNode("fan", "scatter", { count: 3, spreadAngle: 1.4 }, "mana"),
        makeConceptNode("meteor", "projectile", { speed: 24, gravity: 18, radius: 0.3 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "aim", { weight: 1 }),
        makeChannel("aim", "sky", { exit: "match", weight: 1 }),
        makeChannel("aim", "sky", { exit: "rest", weight: 1 }),
        makeChannel("sky", "waves", { exit: "flow", weight: 1 }),
        makeChannel("waves", "fan", { exit: "match", weight: 1 }),
        makeChannel("fan", "meteor", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "meteor",
        "match",
        [
          { concept: "manifest", measure: "lava", weight: 0.45 },
          { concept: "excavate", measure: "heat", params: { hardness: 12 }, weight: 0.35 },
          { concept: "manifest", measure: "heat", weight: 0.2 },
        ],
        "impact",
      );
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Downrange periodic sky-barrage of falling magma meteors.",
      );
    },
  ),
  spell(
    "delayed-spellcast",
    "static",
    "Delayed Spellcast",
    PHYSICAL_LEXICON_ID,
    "hold(1.5s) --REST--> scatter(3) -> tri-directional projectile burst",
    "Suspends a glowing sigil in midair for 1.5s before loosing three fanned bolts.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("wait", "hold", { duration: 1.5 }, "mana"),
        makeConceptNode("fan", "scatter", { count: 3, spreadAngle: 0.45 }, "mana"),
        makeConceptNode("bolt", "projectile", { speed: 34, gravity: 1, radius: 0.14 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "wait", { weight: 1 }),
        makeChannel("wait", "fan", { exit: "rest", weight: 1 }),
        makeChannel("fan", "bolt", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "bolt",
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
        id,
        "1.5-second held sigil unleashing a three-way projectile scatter.",
      );
    },
  ),
  spell(
    "projectile-gravity-field",
    "static",
    "Projectile Gravity Field",
    PHYSICAL_LEXICON_ID,
    "area_polygon(5.5m) -> sense_motion(3.6, timeout=5s) --MATCH--> attract(85) + anchor(65)",
    "Captures fast-moving projectiles flying through its 5.5m halo and pins them in a gravity trap.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Motion-triggered gravity well arming for 5s to capture fast incoming projectiles.",
        areaRadius: 5.5,
        sensor: "sense_motion",
        sensorParams: { minSpeed: 3.6, timeout: 5 },
        sensorMeasure: "mana",
        onMatch: [
          { concept: "attract", measure: "mana", params: { strength: 85, upkeep: 18 }, weight: 0.55 },
          { concept: "anchor", measure: "mana", params: { strength: 65, upkeep: 16 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "projectile-thunder-field",
    "static",
    "Projectile Thunder Field",
    PHYSICAL_LEXICON_ID,
    "area_polygon(5.5m) -> sense_motion(3.6, timeout=5s) --MATCH--> chain(electric, 3 hops) + electric",
    "Electrifies incoming fast moving hazards by zapping them with a 3-hop voltaic discharge.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 5.5 }, "mana"),
        makeConceptNode("watch", "sense_motion", { minSpeed: 3.6, timeout: 5 }, "mana"),
        makeConceptNode("arc", "chain", { maxHops: 3, jumpRange: 6.5 }, "electric"),
        makeConceptNode("zap", "manifest", { rate: 0 }, "electric"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "zone", { weight: 1 }),
        makeChannel("zone", "watch", { exit: "flow", weight: 1 }),
        makeChannel("watch", "arc", { exit: "match", weight: 1 }),
        makeChannel("arc", "zap", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Motion-triggered electric field arming for 5s to chain lightning off fast incoming shots.",
      );
    },
  ),
  spell(
    "projectile-transmutation-field",
    "static",
    "Projectile Transmutation Field",
    PHYSICAL_LEXICON_ID,
    "area_polygon(5.5m) -> sense_motion(3.6, timeout=5s) --MATCH--> transmute(water) + dispel(water)",
    "Converts hostile fast projectiles crossing its perimeter harmlessly into droplets of water.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Motion-triggered transmutation field arming for 5s to turn fast projectiles into water.",
        areaRadius: 5.5,
        sensor: "sense_motion",
        sensorParams: { minSpeed: 3.6, timeout: 5 },
        sensorMeasure: "mana",
        onMatch: [
          { concept: "transmute", measure: "water", weight: 0.55 },
          { concept: "dispel", measure: "water", params: { strength: 45 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "giga-white-hole",
    "static",
    "Giga White Hole",
    PHYSICAL_LEXICON_ID,
    "raycast(12m) -> area_polygon(6.5m) -> repel(radiance, 125) + vortex(65) + excavate(18)",
    "Massive downrange radiant repulsion fountain flinging enemies violently away while carving rock.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange stationary Giga White Hole repelling and swirling everything outward.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 6.5 },
        effects: [
          { concept: "repel", measure: "radiance", params: { strength: 125, upkeep: 22 }, weight: 0.45 },
          { concept: "vortex", measure: "radiance", params: { strength: 65, upkeep: 18 }, weight: 0.3 },
          { concept: "excavate", measure: "radiance", params: { hardness: 18 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "explosion",
    "static",
    "Explosion",
    PHYSICAL_LEXICON_ID,
    "raycast(12m) -> area_polygon(3.5m) -> heat + launch(kinetic, 24) + excavate(hardness=8)",
    "Downrange concussive blast excavating stone and hurling enemies outward.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange radial Explosion cratering and launching.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 3.5 },
        effects: [
          { concept: "manifest", measure: "heat", weight: 0.35 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 24 }, weight: 0.35 },
          { concept: "excavate", measure: "kinetic", params: { hardness: 8 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "explosion-of-brimstone",
    "static",
    "Explosion of Brimstone",
    ALCHEMY_LEXICON_ID,
    "raycast(12m) -> area_polygon(4.2m) -> manifest(lava) + heat + imbue(lava)",
    "Downrange sulfurous volcanic eruption coating surroundings in molten lava and searing heat.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange volcanic brimstone burst coating surfaces in lava.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.2 },
        effects: [
          { concept: "manifest", measure: "lava", weight: 0.4 },
          { concept: "manifest", measure: "heat", weight: 0.35 },
          { concept: "imbue", measure: "lava", params: { duration: 8 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "explosion-of-poison",
    "static",
    "Explosion of Poison",
    ALCHEMY_LEXICON_ID,
    "raycast(12m) -> area_polygon(4.2m) -> manifest(poison) + imbue(poison) + weaken(poison)",
    "Downrange blighted gas detonation saturating the zone in lethal toxin and eroding defenses.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange toxic blast blanketing a 4.2m circle in weakening poison.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.2 },
        effects: [
          { concept: "manifest", measure: "poison", weight: 0.4 },
          { concept: "imbue", measure: "poison", params: { duration: 9 }, weight: 0.35 },
          { concept: "weaken", measure: "poison", params: { factor: 2.0, upkeep: 16 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "vacuum-field",
    "static",
    "Vacuum Field",
    ALCHEMY_LEXICON_ID,
    "raycast(12m) -> area_polygon(4.8m) -> attract(kinetic, 95) + distill(water, purity=3.5)",
    "Downrange intense suction field drawing loose liquids, powders, and bodies straight into its center.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange Vacuum Field pulling bodies and distilling ambient fluids inward.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.8 },
        effects: [
          { concept: "attract", measure: "kinetic", params: { strength: 95, upkeep: 18 }, weight: 0.65 },
          { concept: "distill", measure: "water", params: { purity: 3.5 }, weight: 0.35 },
        ],
      }),
  ),
  spell(
    "summon-friendly-fly",
    "static",
    "Summon Friendly Fly",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> orbit(2.2m, 4.0s) --FLOW/MATCH/REST--> area_polygon(4.5m) -> sense_ally --MATCH--> cohesion + barrier / REST radiance",
    "Conjures a buzzing allied sentinel orbiting the caster and scanning 4.5m to mend or shield nearby allies.",
    (id) => {
      const [wMend, wGuard] = dyadicBudgetPair(0.55, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("self", "bind_caster", undefined, "mana"),
        makeConceptNode(
          "companion",
          "orbit",
          { radius: 2.2, angularSpeed: 4.8, phaseOffset: 0, duration: 4.0 },
          "mana",
        ),
        makeConceptNode("scan", "area_polygon", { sides: 0, radius: 4.5 }, "mana"),
        makeConceptNode("check_ally", "sense_ally", { minCount: 1, timeout: 0 }, "mana"),
        makeConceptNode("mend", "manifest", { rate: 0 }, "cohesion"),
        makeConceptNode("guard", "barrier", { strength: 55, upkeep: 16 }, "cohesion"),
        makeConceptNode("signal", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "self", { weight: 1 }),
        makeChannel("self", "companion", { exit: "flow", weight: 1 }),
        makeChannel("companion", "scan", { exit: "flow", weight: 1 }),
        makeChannel("companion", "scan", { exit: "match", weight: 1 }),
        makeChannel("companion", "scan", { exit: "rest", weight: 1 }),
        makeChannel("scan", "check_ally", { exit: "flow", weight: 1 }),
        makeChannel("check_ally", "mend", { exit: "match", weight: wMend }),
        makeChannel("check_ally", "guard", { exit: "match", weight: wGuard }),
        makeChannel("check_ally", "signal", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Orbiting friendly sentinel scanning 4.5m around its orbit to mend cohesion and raise barriers for allies.",
      );
    },
  ),

  /* ======================================================================= */
  /* C. PROJECTILE MODIFIER (42 Spells)                                      */
  /* ======================================================================= */
  spell(
    "damage-plus",
    "modifier",
    "Damage Plus",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> projectile --MATCH--> weaken(mana, 1.8x) + amplified damage strike",
    "Imbues a bolt with vulnerability-piercing force that magnifies delivered trauma.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Damage Plus modifier weakening defenses before striking.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 38, gravity: 1, radius: 0.14 },
        payloads: [
          { concept: "weaken", measure: "mana", params: { factor: 1.8, upkeep: 16 }, weight: 0.3 },
          { concept: "manifest", measure: "damage", weight: 0.7 },
        ],
      }),
  ),
  spell(
    "heavy-shot",
    "modifier",
    "Heavy Shot",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> slow heavy projectile(speed=14, gravity=8) -> launch(kinetic, 28) + heavy damage",
    "Trades muzzle speed for crushing mass, delivering massive kinetic knockback and damage.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Slow high-mass Heavy Shot packing huge kinetic launch impulse.",
        lif: { threshold: 75, leak: 6.0 },
        projectile: { speed: 14, gravity: 8, radius: 0.24 },
        payloads: [
          { concept: "launch", measure: "kinetic", params: { impulseScale: 28 }, weight: 0.45 },
          { concept: "manifest", measure: "damage", weight: 0.55 },
        ],
      }),
  ),
  spell(
    "light-shot",
    "modifier",
    "Light Shot",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> ultra-fast zero-g projectile(speed=74) --FLOW(0.20)--> accelerate(1.9x) -> kinetic hit",
    "Strips mass for blazing flat velocity and long-range accuracy.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Weightless high-velocity Light Shot with haste wake.",
        lif: { threshold: 55, leak: 6.0 },
        projectile: { speed: 74, gravity: 0, radius: 0.08 },
        trail: { concept: "accelerate", measure: "kinetic", params: { factor: 1.9, upkeep: 18 }, weight: 0.2 },
        payloads: [
          { concept: "manifest", measure: "kinetic", weight: 0.6 },
          { concept: "manifest", measure: "damage", weight: 0.4 },
        ],
      }),
  ),
  spell(
    "speed-up",
    "modifier",
    "Speed Up",
    PHYSICAL_LEXICON_ID,
    "area_cone(0.5 rad, 8m) -> accelerate(kinetic, factor=2.6)",
    "Projects a forward velocity-boosting wind tunnel accelerating everything moving downrange.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Directional haste cone amplifying projectile and entity speeds.",
        shaper: "area_cone",
        shaperParams: { angle: 0.5, range: 8.0 },
        effectConcept: "accelerate",
        effectMeasure: "kinetic",
        effectParams: { factor: 2.6, upkeep: 24 },
      }),
  ),
  spell(
    "decelerating-shot",
    "modifier",
    "Decelerating Shot",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> fast bolt --FLOW(0.20)--> damp(0.25) braking wake --MATCH--> area_polygon(3.2m) damage",
    "Launches fast then brakes hard mid-flight via an active damping field before bursting.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Decelerating Shot carrying an active viscous damping wake.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 40, gravity: 0, radius: 0.16 },
        trail: { concept: "damp", measure: "mana", params: { factor: 0.25, upkeep: 18 }, weight: 0.2 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 3.2 } },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.65 },
          { concept: "manifest", measure: "kinetic", weight: 0.35 },
        ],
      }),
  ),
  spell(
    "explosive-projectile",
    "modifier",
    "Explosive Projectile",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> projectile --MATCH--> area_polygon(3.8m) -> catalyze(gunpowder) + launch + excavate",
    "Upgrades any projectile impact into a catalyzed high-explosive crater blast.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Explosive Projectile modifier adding a catalyzed blast radius.",
        lif: { threshold: 70, leak: 6.0 },
        projectile: { speed: 30, gravity: 3, radius: 0.18 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 3.8 } },
        payloads: [
          { concept: "catalyze", measure: "gunpowder", params: { boost: 5 }, weight: 0.35 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 22 }, weight: 0.35 },
          { concept: "excavate", measure: "heat", params: { hardness: 9 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "concentrated-explosion",
    "modifier",
    "Concentrated Explosion",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> projectile --MATCH--> tight hexagon(sides=6, r=1.8) -> high-hardness excavate + damage",
    "Compresses blast energy into a dense 1.8m hexagonal focus with deep armor-piercing excavation.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Tightly focused hexagonal blast maximizing local excavation and damage.",
        lif: { threshold: 70, leak: 6.0 },
        projectile: { speed: 32, gravity: 2, radius: 0.16 },
        impactArea: { concept: "area_polygon", params: { sides: 6, radius: 1.8 } },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "excavate", measure: "kinetic", params: { hardness: 13 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "earthquake-shot",
    "modifier",
    "Earthquake Shot",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> projectile --MATCH/REST--> seismic wave(mana, 7m) -> excavate(14) + kinetic + damage + launch",
    "Turns impact points into epicenters of localized cavern-crumbling earthquakes that shatter walls.",
    (id) =>
      makeWaveSpellGraph({
        id,
        doc: "Single-shot projectile-delivered seismic wave shattering rock walls around impact.",
        viaProjectile: { speed: 28, gravity: 4, radius: 0.18 },
        waveMeasure: "mana",
        expandSpeed: 13,
        maxRadius: 7.0,
        effects: [
          { concept: "excavate", measure: "kinetic", params: { hardness: 14 }, weight: 0.45 },
          { concept: "manifest", measure: "kinetic", weight: 0.2 },
          { concept: "manifest", measure: "damage", weight: 0.2 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 18 }, weight: 0.15 },
        ],
      }),
  ),
  spell(
    "drilling-shot",
    "modifier",
    "Drilling Shot",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> piercing projectile(pierce=6) --FLOW(0.25)--> excavate(14) --MATCH--> damage + kinetic",
    "Allows a bolt to chew effortlessly straight through stone walls while piercing enemies.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Terrain-drilling projectile excavating along FLOW and striking targets on MATCH.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 34, gravity: 0, pierce: 6, radius: 0.16 },
        trail: { concept: "excavate", measure: "kinetic", params: { hardness: 14 }, weight: 0.25 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.7 },
          { concept: "manifest", measure: "kinetic", weight: 0.3 },
        ],
      }),
  ),
  spell(
    "piercing-shot",
    "modifier",
    "Piercing Shot",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> flat high-speed rail skewer(speed=58, pierce=12) --MATCH--> damage + weaken",
    "Enchants a flat supersonic rail bolt to skewer up to 12 targets while applying vulnerability.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Flat high-speed 12-pierce rail skewer triggering damage and weaken on each target.",
        lif: { threshold: 70, leak: 6.0 },
        projectile: { speed: 58, gravity: 0, pierce: 12, radius: 0.12 },
        trail: { concept: "manifest", measure: "radiance", weight: 0.15 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "weaken", measure: "mana", params: { factor: 2.0, upkeep: 18 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "freeze-charge",
    "modifier",
    "Freeze Charge",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> cryo bolt --MATCH--> imbue(ice) + anchor(frost, 75) + manifest(frost)",
    "Adds a cryogenic payload that locks hit targets frozen in solid ice.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Freeze Charge projectile coating targets in ice and anchoring movement.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 36, gravity: 0.5, radius: 0.15 },
        payloads: [
          { concept: "imbue", measure: "ice", params: { duration: 8 }, weight: 0.35 },
          { concept: "anchor", measure: "frost", params: { strength: 75, upkeep: 18 }, weight: 0.35 },
          { concept: "manifest", measure: "frost", weight: 0.3 },
        ],
      }),
  ),
  spell(
    "electric-charge",
    "modifier",
    "Electric Charge",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> electric bolt --MATCH--> area_polygon(3.4m) electric burst + anchor stun + launch",
    "Charges a projectile with a concussive voltaic burst that jolts and stuns everyone in its impact radius.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Electric Charge projectile detonating in a radial electric stun burst on impact.",
        lif: { threshold: 65, leak: 6.0 },
        carrierMeasure: "electric",
        projectile: { speed: 38, gravity: 0.8, radius: 0.18 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 3.4 }, measure: "electric" },
        payloads: [
          { concept: "manifest", measure: "electric", weight: 0.45 },
          { concept: "anchor", measure: "electric", params: { strength: 65, upkeep: 20 }, weight: 0.35 },
          { concept: "launch", measure: "electric", params: { impulseScale: 14 }, weight: 0.2 },
        ],
      }),
  ),
  spell(
    "damage-field",
    "modifier",
    "Damage Field",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> slow piercing bolt --FLOW/MATCH/REST--> area_polygon(2.8m) -> damage aura",
    "Wraps a slow drifting projectile in a lethal 2.8m aura damaging everything it drifts past.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 65, 6.0),
        makeConceptNode("carrier", "projectile", { speed: 12, gravity: 0, pierce: 8, radius: 0.2 }, "mana"),
        makeConceptNode("aura", "area_polygon", { sides: 0, radius: 2.8 }, "mana"),
        makeConceptNode("burn", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "carrier", { weight: 1 }),
        makeChannel("carrier", "aura", { exit: "flow", weight: 0.4 }),
        makeChannel("carrier", "aura", { exit: "match", weight: 1 }),
        makeChannel("carrier", "aura", { exit: "rest", weight: 1 }),
        makeChannel("aura", "burn", { exit: "flow", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Moving Damage Field aura radiating lethal 2.8m damage along FLOW and pierced contacts.",
      );
    },
  ),
  spell(
    "projectile-energy-shield",
    "modifier",
    "Projectile Energy Shield",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> bolt --FLOW(0.30)--> area_ring(0.6..1.8m) -> moving barrier(85) + MATCH damage",
    "Surrounds a flying projectile with a genuine moving protective barrier ring.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 65, 6.0),
        makeConceptNode("carrier", "projectile", { speed: 20, gravity: 0, radius: 0.2 }, "mana"),
        makeConceptNode("ring", "area_ring", { innerRadius: 0.6, outerRadius: 1.8 }, "mana"),
        makeConceptNode("shield", "barrier", { strength: 85, upkeep: 16 }, "mana"),
        makeConceptNode("hit", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "carrier", { weight: 1 }),
        makeChannel("carrier", "ring", { exit: "flow", weight: 0.3 }),
        makeChannel("ring", "shield", { exit: "flow", weight: 1 }),
        makeChannel("carrier", "hit", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Projectile carrying a live moving annular barrier shield.",
      );
    },
  ),
  spell(
    "matter-eater",
    "modifier",
    "Matter Eater",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> piercing carrier --FLOW/MATCH/REST--> area_polygon(2.2m) -> excavate(hardness=20)",
    "Dissolves all solid terrain along a projectile's corridor with maximum hardness-20 excavation.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 70, 6.0),
        makeConceptNode("eater", "projectile", { speed: 28, gravity: 0, pierce: 10, radius: 0.3 }, "mana"),
        makeConceptNode("maw", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
        makeConceptNode("devour", "excavate", { hardness: 20 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "eater", { weight: 1 }),
        makeChannel("eater", "maw", { exit: "flow", weight: 0.35 }),
        makeChannel("eater", "maw", { exit: "match", weight: 1 }),
        makeChannel("eater", "maw", { exit: "rest", weight: 1 }),
        makeChannel("maw", "devour", { exit: "flow", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Matter Eater boring a 2.2m-radius tunnel through hardness-20 bedrock along FLOW and impact.",
      );
    },
  ),
  spell(
    "critical-on-burning",
    "modifier",
    "Critical On Burning",
    ALCHEMY_LEXICON_ID,
    "projectile --MATCH--> sense_substance(heat) -> MATCH catalyze(heat) + damage / REST ignite",
    "Senses active heat on impact to trigger a catalyzed critical burn, or ignites cold targets.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Heat-sensing critical modifier catalyzing burning targets.",
        viaProjectile: { speed: 38, gravity: 1, radius: 0.14 },
        sensor: "sense_substance",
        sensorParams: { threshold: 0.4, timeout: 0 },
        sensorMeasure: "heat",
        onMatch: [
          { concept: "catalyze", measure: "heat", params: { boost: 5.5 }, weight: 0.45 },
          { concept: "manifest", measure: "damage", weight: 0.55 },
        ],
        onRest: [{ concept: "manifest", measure: "heat" }],
      }),
  ),
  spell(
    "critical-on-wet-enemies",
    "modifier",
    "Critical On Wet Enemies",
    PHYSICAL_LEXICON_ID,
    "projectile --MATCH--> sense_substance(water) -> MATCH frost + damage / REST splash water",
    "Senses water coating on struck foes to snap-freeze them for heavy damage.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Water-sensing critical modifier converting wet hits into cryo-damage.",
        viaProjectile: { speed: 38, gravity: 1, radius: 0.14 },
        sensor: "sense_substance",
        sensorParams: { threshold: 0.4, timeout: 0 },
        sensorMeasure: "water",
        onMatch: [
          { concept: "manifest", measure: "frost", weight: 0.4 },
          { concept: "manifest", measure: "damage", weight: 0.6 },
        ],
        onRest: [{ concept: "manifest", measure: "water" }],
      }),
  ),
  spell(
    "critical-on-oiled-enemies",
    "modifier",
    "Critical On Oiled Enemies",
    ALCHEMY_LEXICON_ID,
    "projectile --MATCH--> sense_substance(oil) -> MATCH oil->heat catalyze + burn / REST imbue(oil)",
    "Senses oil on impact to ignite a violent oil-to-heat critical flash, or coats dry targets.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Oil-sensing critical modifier converting oil directly into catalyzed heat.",
        viaProjectile: { speed: 38, gravity: 1, radius: 0.14 },
        sensor: "sense_substance",
        sensorParams: { threshold: 0.4, timeout: 0 },
        sensorMeasure: "oil",
        onMatch: [
          { concept: "catalyze", measure: "heat", params: { boost: 6 }, weight: 0.45 },
          { concept: "manifest", measure: "heat", weight: 0.55 },
        ],
        onRest: [{ concept: "imbue", measure: "oil", params: { duration: 8 } }],
      }),
  ),
  spell(
    "critical-on-bloody-enemies",
    "modifier",
    "Critical On Bloody Enemies",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> projectile --MATCH--> sense_substance(blood) (MATCH weaken 4x / REST imbue blood) + hold(0.08s) arterial damage",
    "Detects blood-stained foes to inflict 4x arterial vulnerability before driving a punishing critical finisher.",
    (id) => {
      const [wProbe, wStrike] = dyadicBudgetPair(0.4, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 65, 6.0),
        makeConceptNode("bolt", "projectile", { speed: 40, gravity: 1, radius: 0.14 }, "mana"),
        makeConceptNode("probe", "sense_substance", { threshold: 0.3, timeout: 0 }, "blood"),
        makeConceptNode("bleed_vuln", "weaken", { factor: 4.0, upkeep: 10 }, "blood"),
        makeConceptNode("gash", "imbue", { duration: 8 }, "blood"),
        makeConceptNode("wait", "hold", { duration: 0.08 }, "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
        makeConceptNode("arterial", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "bolt", { weight: 1 }),
        makeChannel("bolt", "probe", { exit: "match", weight: wProbe }),
        makeChannel("probe", "bleed_vuln", { exit: "match", weight: 1 }),
        makeChannel("probe", "gash", { exit: "rest", weight: 1 }),
        makeChannel("bolt", "wait", { exit: "match", weight: wStrike }),
        makeChannel("wait", "zone", { exit: "rest", weight: 1 }),
        makeChannel("zone", "arterial", { exit: "flow", weight: 1 }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Blood-sensing critical modifier applying 4x blood vulnerability before an amplified arterial damage finisher.",
      );
    },
  ),
  spell(
    "explosion-on-slimy-enemies",
    "modifier",
    "Explosion On Slimy Enemies",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> projectile --MATCH--> sense_substance(slime) (MATCH 4.2m weaken 4x + excavate + damp / REST imbue slime) + hold(0.08s) blast damage & launch",
    "Detects slime-coated targets to prime a 4x volatile blast zone before detonating explosive damage and kinetic shock.",
    (id) => {
      const [wProbe, wBlast] = dyadicBudgetPair(0.42, 1);
      const [wWeak, wDig, wSlow] = dyadicWeights([0.45, 0.35, 0.2], 1);
      const [wDmg, wKick] = dyadicBudgetPair(0.65, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 65, 6.0),
        makeConceptNode("bolt", "projectile", { speed: 34, gravity: 2, radius: 0.16 }, "mana"),
        makeConceptNode("probe", "sense_substance", { threshold: 0.3, timeout: 0 }, "slime"),
        makeConceptNode("slime_zone", "area_polygon", { sides: 0, radius: 4.2 }, "slime"),
        makeConceptNode("fragile", "weaken", { factor: 4.0, upkeep: 8 }, "slime"),
        makeConceptNode("crater", "excavate", { hardness: 14 }, "slime"),
        makeConceptNode("mire", "damp", { factor: 0.2, upkeep: 10 }, "slime"),
        makeConceptNode("coat", "imbue", { duration: 8 }, "slime"),
        makeConceptNode("fuse", "hold", { duration: 0.08 }, "mana"),
        makeConceptNode("blast_zone", "area_polygon", { sides: 0, radius: 4.2 }, "mana"),
        makeConceptNode("blast_dmg", "manifest", { rate: 0 }, "damage"),
        makeConceptNode("blast_kick", "launch", { impulseScale: 24 }, "kinetic"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "bolt", { weight: 1 }),
        makeChannel("bolt", "probe", { exit: "match", weight: wProbe }),
        makeChannel("probe", "slime_zone", { exit: "match", weight: 1 }),
        makeChannel("slime_zone", "fragile", { exit: "flow", weight: wWeak! }),
        makeChannel("slime_zone", "crater", { exit: "flow", weight: wDig! }),
        makeChannel("slime_zone", "mire", { exit: "flow", weight: wSlow! }),
        makeChannel("probe", "coat", { exit: "rest", weight: 1 }),
        makeChannel("bolt", "fuse", { exit: "match", weight: wBlast }),
        makeChannel("fuse", "blast_zone", { exit: "rest", weight: 1 }),
        makeChannel("blast_zone", "blast_dmg", { exit: "flow", weight: wDmg }),
        makeChannel("blast_zone", "blast_kick", { exit: "flow", weight: wKick }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Slime-sensing explosive modifier priming 4x vulnerability and terrain excavation before detonating a radial blast.",
      );
    },
  ),
  spell(
    "oil-trail",
    "modifier",
    "Oil Trail",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> projectile --FLOW(0.25)--> oil + imbue(oil) --MATCH--> heat ignition",
    "Drips a continuous slick of oil along the flight path before sparking it at impact.",
    (id) => {
      const [wPour, wCoat] = dyadicWeights([0.6, 0.4], 0.25);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 65, 6.0),
        makeConceptNode("bolt", "projectile", { speed: 24, gravity: 3, radius: 0.16 }, "mana"),
        makeConceptNode("pour", "manifest", { rate: 0 }, "oil"),
        makeConceptNode("coat", "imbue", { duration: 8 }, "oil"),
        makeConceptNode("spark", "manifest", { rate: 0 }, "heat"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "bolt", { weight: 1 }),
        makeChannel("bolt", "pour", { exit: "flow", weight: wPour! }),
        makeChannel("bolt", "coat", { exit: "flow", weight: wCoat! }),
        makeChannel("bolt", "spark", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Oil Trail streaming flammable oil along FLOW and sparking on MATCH.",
      );
    },
  ),
  spell(
    "gunpowder-trail",
    "modifier",
    "Gunpowder Trail",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> projectile --FLOW(0.25)--> gunpowder --MATCH--> catalyze(gunpowder, 5) fuse line",
    "Lays down a granular line of black powder in flight and detonates the trail on impact.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Gunpowder Trail laying black powder along FLOW and catalyzing it on MATCH.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 24, gravity: 3, radius: 0.16 },
        trail: { concept: "manifest", measure: "gunpowder", weight: 0.25 },
        payloads: [
          { concept: "catalyze", measure: "gunpowder", params: { boost: 5 }, weight: 0.55 },
          { concept: "manifest", measure: "heat", weight: 0.45 },
        ],
      }),
  ),
  spell(
    "poison-trail",
    "modifier",
    "Poison Trail",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> projectile --FLOW(0.25)--> imbue(poison) --MATCH--> poison + weaken(poison)",
    "Sheds an airborne trail of toxic droplets poisoning everything beneath the trajectory.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Poison Trail spraying venom along flight and weakening targets on contact.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 24, gravity: 2.5, radius: 0.16 },
        trail: { concept: "imbue", measure: "poison", params: { duration: 7 }, weight: 0.25 },
        payloads: [
          { concept: "manifest", measure: "poison", weight: 0.55 },
          { concept: "weaken", measure: "poison", params: { factor: 1.9, upkeep: 18 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "water-trail",
    "modifier",
    "Water Trail",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> projectile --FLOW(0.25)--> water + dispel(water) --MATCH--> imbue(water)",
    "Streams cool quenching water behind a flying bolt, extinguishing flames along its wake.",
    (id) => {
      const [wWater, wDouse] = dyadicWeights([0.65, 0.35], 0.25);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 65, 6.0),
        makeConceptNode("bolt", "projectile", { speed: 24, gravity: 2, radius: 0.16 }, "mana"),
        makeConceptNode("spray", "manifest", { rate: 0 }, "water"),
        makeConceptNode("douse", "dispel", { strength: 20 }, "water"),
        makeConceptNode("soak", "imbue", { duration: 8 }, "water"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "bolt", { weight: 1 }),
        makeChannel("bolt", "spray", { exit: "flow", weight: wWater! }),
        makeChannel("bolt", "douse", { exit: "flow", weight: wDouse! }),
        makeChannel("bolt", "soak", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        ALCHEMY_LEXICON_ID,
        nodes,
        channels,
        id,
        "Water Trail pouring water and dousing fire along flight.",
      );
    },
  ),
  spell(
    "homing",
    "modifier",
    "Homing",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> projectile(homing=14, speed=24) -> relentless target-seeking strike",
    "Curves projectile flight smoothly onto the nearest hostile target at 14 rad/s steering.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Target-tracking Homing projectile steering steadily toward foes.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 24, gravity: 0, homing: 14, radius: 0.16 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.65 },
          { concept: "manifest", measure: "kinetic", weight: 0.35 },
        ],
      }),
  ),
  spell(
    "accelerative-homing",
    "modifier",
    "Accelerative Homing",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> off-target homing seeker(homing=16) --FLOW(0.20)--> accelerate(2.6x) -> kinetic strike",
    "Launches off-axis while locking on hard at 16 rad/s and accelerating into a curving kinetic strike.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Off-target curving Accelerative Homing combining steep steering with live haste boost.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 12, gravity: 0, homing: 16, radius: 0.18 },
        trail: { concept: "accelerate", measure: "kinetic", params: { factor: 2.6, upkeep: 18 }, weight: 0.2 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "kinetic", weight: 0.4 },
        ],
      }),
    { preset: "off-target" },
  ),
  spell(
    "anti-homing",
    "modifier",
    "Anti-Homing",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> projectile --FLOW(0.25)--> repel(mana, 45) evasive steering arc",
    "Pushes bodies away from the flight axis so shots weave around obstacles and scatter crowds.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Repulsive Anti-Homing wake deflecting surrounding bodies.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 26, gravity: 0, bounce: 3, radius: 0.16 },
        trail: { concept: "repel", measure: "mana", params: { strength: 45, upkeep: 18 }, weight: 0.25 },
        payloads: [
          { concept: "manifest", measure: "kinetic", weight: 0.55 },
          { concept: "manifest", measure: "radiance", weight: 0.45 },
        ],
      }),
  ),
  spell(
    "spiral-arc",
    "modifier",
    "Spiral Arc",
    PHYSICAL_LEXICON_ID,
    "orbit(r=1.6, w=11, 3.4s) --FLOW(0.20)--> radiance + MATCH heat + damage",
    "Twists a projectile into tight corkscrew spirals slicing through dense enemy packs.",
    (id) =>
      makeOrbitSpellGraph({
        id,
        doc: "Downrange tight rapid corkscrew Spiral Arc trajectory.",
        aimRange: 9,
        radius: 1.8,
        angularSpeed: 11,
        duration: 3.4,
        flowEffect: { concept: "manifest", measure: "radiance", weight: 0.2 },
        hitEffects: [
          { concept: "manifest", measure: "heat", weight: 0.45 },
          { concept: "manifest", measure: "damage", weight: 0.55 },
        ],
      }),
  ),
  spell(
    "true-orbit",
    "modifier",
    "True Orbit",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> orbit(r=3.2, w=5.5, 3.8s) -> FLOW(0.20) radiance + continuous orbiting sentry",
    "Locks a spell into an exact circular ring orbiting around the caster's live position.",
    (id) =>
      makeOrbitSpellGraph({
        id,
        doc: "Caster-locked circular True Orbit satellite.",
        bindCaster: true,
        radius: 3.2,
        angularSpeed: 5.5,
        duration: 3.8,
        flowEffect: { concept: "manifest", measure: "radiance", weight: 0.2 },
        hitEffects: [
          { concept: "manifest", measure: "damage", weight: 0.65 },
          { concept: "manifest", measure: "kinetic", weight: 0.35 },
        ],
      }),
  ),
  spell(
    "floating-arc",
    "modifier",
    "Floating Arc",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> zero-g projectile --FLOW(0.20)--> levitate(mana, lift=20) gliding wake",
    "Suspends a bolt at constant altitude while floating nearby debris smoothly upward.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Buoyant Floating Arc gliding level with an active levitation wake.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 18, gravity: 0, radius: 0.16 },
        trail: { concept: "levitate", measure: "mana", params: { lift: 20, upkeep: 18 }, weight: 0.2 },
        payloads: [
          { concept: "manifest", measure: "radiance", weight: 0.5 },
          { concept: "manifest", measure: "damage", weight: 0.5 },
        ],
      }),
  ),
  spell(
    "orbit-larpa",
    "modifier",
    "Orbit Larpa",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> projectile --FLOW(0.30)--> orbit(r=1.5, w=8) satellite copies -> MATCH heat + damage",
    "Spawns orbiting copies that whirl around a flying host projectile as it crosses the room.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 65, 6.0),
        makeConceptNode("host", "projectile", { speed: 16, gravity: 0.5, radius: 0.2 }, "mana"),
        makeConceptNode(
          "sat",
          "orbit",
          { radius: 1.5, angularSpeed: 8, phaseOffset: 0, duration: 2.6 },
          "mana",
        ),
        makeConceptNode("sat_hit", "manifest", { rate: 0 }, "heat"),
        makeConceptNode("host_hit", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "host", { weight: 1 }),
        makeChannel("host", "sat", { exit: "flow", weight: 0.3 }),
        makeChannel("sat", "sat_hit", { exit: "match", weight: 1 }),
        makeChannel("host", "host_hit", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Orbit Larpa driving orbiting satellite bursts along a flying carrier.",
      );
    },
  ),
  spell(
    "chaos-larpa",
    "modifier",
    "Chaos Larpa",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) -> piercing host --FLOW--> LIF(1.8) mid-flight 360-deg scatter(4) + staggered hold cascade copies",
    "Continuously sprays erratic 360-degree projectile copies in every direction during flight and staggered collapse bursts.",
    (id) => {
      const [wB0, wB1, wB2] = dyadicWeights([0.36, 0.34, 0.3], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("host", "projectile", { speed: 16, gravity: 0.5, pierce: 6, radius: 0.45 }, "mana"),
        makeLifNode("flight_lif", "mana", 1.8, 2.0),
        makeConceptNode("delay_1", "hold", { duration: 0.16 }, "mana"),
        makeConceptNode("delay_2", "hold", { duration: 0.32 }, "mana"),
        makeConceptNode("spray", "scatter", { count: 4, spreadAngle: 2 * Math.PI }, "mana"),
        makeConceptNode("copy", "projectile", { speed: 22, gravity: 4, radius: 0.14 }, "mana"),
        makeConceptNode("hit", "manifest", { rate: 0 }, "heat"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "host", { exit: "rest", weight: 1 }),
        makeChannel("host", "flight_lif", { exit: "flow", weight: 1 }),
        makeChannel("flight_lif", "spray", { weight: 1 }),
        makeChannel("host", "spray", { exit: "match", weight: wB0! }),
        makeChannel("host", "delay_1", { exit: "match", weight: wB1! }),
        makeChannel("host", "delay_2", { exit: "match", weight: wB2! }),
        makeChannel("host", "spray", { exit: "rest", weight: wB0! }),
        makeChannel("host", "delay_1", { exit: "rest", weight: wB1! }),
        makeChannel("host", "delay_2", { exit: "rest", weight: wB2! }),
        makeChannel("delay_1", "spray", { exit: "rest", weight: 1 }),
        makeChannel("delay_2", "spray", { exit: "rest", weight: 1 }),
        makeChannel("spray", "copy", { exit: "match", weight: 1 }),
        makeChannel("copy", "hit", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Chaos Larpa firing time-staggered 360-degree 4-way sub-projectiles via FLOW LIF and staggered hold bursts.",
      );
    },
  ),
  spell(
    "downwards-bolt-bundle",
    "modifier",
    "Downwards Bolt Bundle",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> carrier --MATCH/REST--> scatter(5) -> steep gravity rain of sub-bolts",
    "Splits on contact or expiry into a five-bolt cluster plunging downward onto entrenched enemies.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 65, 6.0),
        makeConceptNode("carrier", "projectile", { speed: 22, gravity: 1, radius: 0.18 }, "mana"),
        makeConceptNode("bundle", "scatter", { count: 5, spreadAngle: 1.1 }, "mana"),
        makeConceptNode("rain", "projectile", { speed: 18, gravity: 18, radius: 0.12 }, "mana"),
        makeConceptNode("hit", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "carrier", { weight: 1 }),
        makeChannel("carrier", "bundle", { exit: "match", weight: 1 }),
        makeChannel("carrier", "bundle", { exit: "rest", weight: 1 }),
        makeChannel("bundle", "rain", { exit: "match", weight: 1 }),
        makeChannel("rain", "hit", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Downwards Bolt Bundle showering five steep projectiles on impact or expiry.",
      );
    },
  ),
  spell(
    "fireball-thrower",
    "modifier",
    "Fireball Thrower",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) -> piercing host --FLOW--> LIF(1.8) mid-flight lateral scatter(2) + staggered hold fireball volleys",
    "Turns a host projectile into a flying turret flinging staggered twin fireballs sideways as it travels.",
    (id) => {
      const [wB0, wB1, wB2] = dyadicWeights([0.36, 0.34, 0.3], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("host", "projectile", { speed: 16, gravity: 0.4, pierce: 6, radius: 0.45 }, "mana"),
        makeLifNode("volley_lif", "mana", 1.8, 2.0),
        makeConceptNode("delay_1", "hold", { duration: 0.18 }, "mana"),
        makeConceptNode("delay_2", "hold", { duration: 0.36 }, "mana"),
        makeConceptNode("sides", "scatter", { count: 2, spreadAngle: 1.8 }, "mana"),
        makeConceptNode("fb", "projectile", { speed: 18, gravity: 6, radius: 0.2 }, "heat"),
        makeConceptNode("burn", "manifest", { rate: 0 }, "heat"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "host", { exit: "rest", weight: 1 }),
        makeChannel("host", "volley_lif", { exit: "flow", weight: 1 }),
        makeChannel("volley_lif", "sides", { weight: 1 }),
        makeChannel("host", "sides", { exit: "match", weight: wB0! }),
        makeChannel("host", "delay_1", { exit: "match", weight: wB1! }),
        makeChannel("host", "delay_2", { exit: "match", weight: wB2! }),
        makeChannel("host", "sides", { exit: "rest", weight: wB0! }),
        makeChannel("host", "delay_1", { exit: "rest", weight: wB1! }),
        makeChannel("host", "delay_2", { exit: "rest", weight: wB2! }),
        makeChannel("delay_1", "sides", { exit: "rest", weight: 1 }),
        makeChannel("delay_2", "sides", { exit: "rest", weight: 1 }),
        makeChannel("sides", "fb", { exit: "match", weight: 1 }),
        makeChannel("fb", "burn", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Moving Fireball Thrower flinging staggered twin lateral fireballs via FLOW LIF and hold cascades.",
      );
    },
  ),
  spell(
    "lightning-thrower",
    "modifier",
    "Lightning Thrower",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) -> piercing host --FLOW--> LIF(1.8) mid-flight 3-hop electric chains + staggered hold discharges",
    "Host projectile discharging staggered chaining lightning arcs in every direction during flight.",
    (id) => {
      const [wB0, wB1, wB2] = dyadicWeights([0.36, 0.34, 0.3], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("host", "projectile", { speed: 16, gravity: 0, pierce: 6, radius: 0.45 }, "mana"),
        makeLifNode("arc_lif", "mana", 1.8, 2.0),
        makeConceptNode("delay_1", "hold", { duration: 0.18 }, "mana"),
        makeConceptNode("delay_2", "hold", { duration: 0.36 }, "mana"),
        makeConceptNode("arcs", "chain", { maxHops: 3, jumpRange: 6.5 }, "electric"),
        makeConceptNode("zap", "manifest", { rate: 0 }, "electric"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "host", { exit: "rest", weight: 1 }),
        makeChannel("host", "arc_lif", { exit: "flow", weight: 1 }),
        makeChannel("arc_lif", "arcs", { weight: 1 }),
        makeChannel("host", "arcs", { exit: "match", weight: wB0! }),
        makeChannel("host", "delay_1", { exit: "match", weight: wB1! }),
        makeChannel("host", "delay_2", { exit: "match", weight: wB2! }),
        makeChannel("host", "arcs", { exit: "rest", weight: wB0! }),
        makeChannel("host", "delay_1", { exit: "rest", weight: wB1! }),
        makeChannel("host", "delay_2", { exit: "rest", weight: wB2! }),
        makeChannel("delay_1", "arcs", { exit: "rest", weight: 1 }),
        makeChannel("delay_2", "arcs", { exit: "rest", weight: 1 }),
        makeChannel("arcs", "zap", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Flying Lightning Thrower discharging staggered 3-hop electric chains along FLOW LIF and hold cascades.",
      );
    },
  ),
  spell(
    "personal-gravity-field",
    "modifier",
    "Personal Gravity Field",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> projectile --MATCH--> area_polygon(4.5m) -> attract(90) + anchor(70) gravity lock",
    "Afflicts a struck enemy with a personal gravity well dragging nearby hazards straight into them.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Personal Gravity Field attaching a strong attract + anchor zone on hit.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 32, gravity: 1, radius: 0.16 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 4.5 } },
        payloads: [
          { concept: "attract", measure: "mana", params: { strength: 90, upkeep: 20 }, weight: 0.6 },
          { concept: "anchor", measure: "mana", params: { strength: 70, upkeep: 18 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "quantum-split",
    "modifier",
    "Quantum Split",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> projectile --MATCH--> split_echo(3, decay=0.75) -> parallel phantom echoes",
    "Splits a projectile into three attenuated quantum echoes striking in synchronized succession.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeLifNode("lif", "mana", 65, 6.0),
        makeConceptNode("bolt", "projectile", { speed: 30, gravity: 0, radius: 0.15 }, "mana"),
        makeConceptNode("echo", "split_echo", { count: 3, decay: 0.75 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "lif", { weight: 1 }),
        makeChannel("lif", "bolt", { weight: 1 }),
        makeChannel("bolt", "echo", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "echo",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "radiance", weight: 0.4 },
        ],
        "ghost",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Quantum Split echoing projectile impacts across 3 decaying copies.",
      );
    },
  ),
  spell(
    "blood-to-acid",
    "modifier",
    "Blood To Acid",
    ALCHEMY_LEXICON_ID,
    "raycast(12m) -> area_polygon(4.5m) -> transmute(acid) + catalyze(acid) + imbue(acid)",
    "Alchemically turns splashed organic fluids downrange into bubbling corrosive acid.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange alchemical transmutation converting local liquids into catalyzed acid.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.5 },
        effects: [
          { concept: "transmute", measure: "acid", weight: 0.45 },
          { concept: "catalyze", measure: "acid", params: { boost: 4 }, weight: 0.3 },
          { concept: "imbue", measure: "acid", params: { duration: 7 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "lava-to-blood",
    "modifier",
    "Lava To Blood",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_polygon(4.5m) -> sense_substance(lava) --MATCH--> transmute(blood) + imbue(blood) / REST blood",
    "Senses molten lava pockets downrange and converts them directly into harmless crimson blood.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Downrange transmutation sensing lava pockets and converting them directly into crimson blood.",
        aimRange: 10,
        areaRadius: 4.5,
        sensor: "sense_substance",
        sensorParams: { threshold: 0.4, timeout: 0 },
        sensorMeasure: "lava",
        onMatch: [
          { concept: "transmute", measure: "blood", weight: 0.65 },
          { concept: "imbue", measure: "blood", params: { duration: 8 }, weight: 0.35 },
        ],
        onRest: [{ concept: "manifest", measure: "blood" }],
      }),
  ),
  spell(
    "ground-to-sand",
    "modifier",
    "Ground To Sand",
    PHYSICAL_LEXICON_ID,
    "raycast(12m) -> area_polygon(4.2m) -> transmute(kinetic -> sand) + repel(kinetic)",
    "Pulverizes hard masonry and bedrock downrange into loose falling sand safely clear of the caster.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange pulverizing Ground To Sand transmuting dense stone walls into loose sand without self-damage.",
        maxRange: 12,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.2 },
        effects: [
          { concept: "transmute", measure: "kinetic", weight: 0.75 },
          { concept: "repel", measure: "kinetic", params: { strength: 35, upkeep: 14 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "weakening-curse-electricity",
    "modifier",
    "Weakening Curse - Electricity",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> electric bolt --MATCH--> weaken(electric, 2.5x) + manifest(electric)",
    "Strips lightning immunity by branding struck targets with an active electric vulnerability field.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Electric Weakening Curse applying 2.5x vulnerability on impact.",
        lif: { threshold: 65, leak: 6.0 },
        carrierMeasure: "electric",
        projectile: { speed: 40, gravity: 0, radius: 0.15 },
        payloads: [
          { concept: "weaken", measure: "electric", params: { factor: 2.5, upkeep: 20 }, weight: 0.6 },
          { concept: "manifest", measure: "electric", weight: 0.4 },
        ],
      }),
  ),
  spell(
    "weakening-curse-explosives",
    "modifier",
    "Weakening Curse - Explosives",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> bolt --MATCH--> weaken(heat, 2.5x) + imbue(gunpowder)",
    "Primes struck foes with clinging gunpowder and severe blast-vulnerability fragility.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Explosive Weakening Curse combining vulnerability hex with gunpowder coating.",
        lif: { threshold: 65, leak: 6.0 },
        projectile: { speed: 36, gravity: 1, radius: 0.15 },
        payloads: [
          { concept: "weaken", measure: "heat", params: { factor: 2.5, upkeep: 20 }, weight: 0.55 },
          { concept: "imbue", measure: "gunpowder", params: { duration: 9 }, weight: 0.45 },
        ],
      }),
  ),

  /* ======================================================================= */
  /* D. MATERIAL (18 Spells)                                                 */
  /* ======================================================================= */
  spell(
    "water",
    "material",
    "Water",
    PHYSICAL_LEXICON_ID,
    "area_cone(0.5 rad, 6m) -> manifest(water) + dispel(water)",
    "Pours a clean jet of water dousing fire and washing toxic stains away.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Forward cone pouring clean water and extinguishing thermal fields.",
        shaper: "area_cone",
        shaperParams: { angle: 0.5, range: 6.0 },
        effects: [
          { concept: "manifest", measure: "water", weight: 0.7 },
          { concept: "dispel", measure: "water", params: { strength: 20 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "oil",
    "material",
    "Oil",
    ALCHEMY_LEXICON_ID,
    "area_cone(0.5 rad, 6m) -> manifest(oil) + imbue(oil)",
    "Sprays slick combustible hydrocarbon fluid over floors and enemies ahead.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Forward cone spraying and staining targets in oil.",
        shaper: "area_cone",
        shaperParams: { angle: 0.5, range: 6.0 },
        effects: [
          { concept: "manifest", measure: "oil", weight: 0.6 },
          { concept: "imbue", measure: "oil", params: { duration: 10 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "acid",
    "material",
    "Acid",
    ALCHEMY_LEXICON_ID,
    "area_cone(0.45 rad, 5.5m) -> manifest(acid) + excavate(hardness=8)",
    "Sprays a tight fuming jet of acid etching through metal grates and rock.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Forward acid jet melting stone and saturating surfaces.",
        shaper: "area_cone",
        shaperParams: { angle: 0.45, range: 5.5 },
        effects: [
          { concept: "manifest", measure: "acid", weight: 0.6 },
          { concept: "excavate", measure: "acid", params: { hardness: 8 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "blood",
    "material",
    "Blood",
    ALCHEMY_LEXICON_ID,
    "area_cone(0.55 rad, 5.5m) -> manifest(blood) + imbue(blood)",
    "Sprays a generous fountain of fresh blood coating surfaces and creatures.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Forward cone spraying blood and applying blood stain.",
        shaper: "area_cone",
        shaperParams: { angle: 0.55, range: 5.5 },
        effects: [
          { concept: "manifest", measure: "blood", weight: 0.6 },
          { concept: "imbue", measure: "blood", params: { duration: 10 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "cement",
    "material",
    "Cement",
    ALCHEMY_LEXICON_ID,
    "close-range area_wall(4.0x1.6m) -> manifest(stone) + alloy(stone, temper=6)",
    "Extrudes close-range fast-setting mortar that hardens cleanly into dense stone fortification.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Close-range fast-curing stone masonry fortification hardened with stone alloying.",
        shaper: "area_wall",
        shaperParams: { width: 4.0, thickness: 1.6 },
        effects: [
          { concept: "manifest", measure: "stone", weight: 0.6 },
          { concept: "alloy", measure: "stone", params: { temper: 6 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "chunk-of-soil",
    "material",
    "Chunk of Soil",
    ALCHEMY_LEXICON_ID,
    "bind_surface -> area_polygon(3.0m) -> manifest(stone) + manifest(wood)",
    "Drops a dense earthen mound of packed dirt and organic loam onto the surface below.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Surface-projected mound of stone and organic matter.",
        aim: { concept: "bind_surface", params: { maxDrop: 10 } },
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 3.0 },
        effects: [
          { concept: "manifest", measure: "stone", weight: 0.65 },
          { concept: "manifest", measure: "wood", weight: 0.35 },
        ],
      }),
  ),
  spell(
    "summon-wall",
    "material",
    "Summon Wall",
    ALCHEMY_LEXICON_ID,
    "area_wall(6.0x1.4m) -> manifest(stone) + alloy(stone, 7) + barrier(stone, 120)",
    "Conjures a tempered solid masonry bulkhead blocking corridors and absorbing heavy fire.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Tempered fortified Summon Wall combining stone deposition, alloying, and barrier.",
        shaper: "area_wall",
        shaperParams: { width: 6.0, thickness: 1.4 },
        effects: [
          { concept: "manifest", measure: "stone", weight: 0.4 },
          { concept: "alloy", measure: "stone", params: { temper: 7 }, weight: 0.25 },
          { concept: "barrier", measure: "stone", params: { strength: 120, upkeep: 18 }, weight: 0.35 },
        ],
      }),
  ),
  spell(
    "circle-of-water",
    "material",
    "Circle of Water",
    ALCHEMY_LEXICON_ID,
    "raycast(9m) -> area_polygon(4.8m) -> manifest(water) + imbue(water)",
    "Floods a wide circular pocket downrange with clean water and soaks every occupant.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange circular deluge depositing water and wetting entities.",
        maxRange: 9,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.8 },
        effects: [
          { concept: "manifest", measure: "water", weight: 0.65 },
          { concept: "imbue", measure: "water", params: { duration: 9 }, weight: 0.35 },
        ],
      }),
  ),
  spell(
    "circle-of-fire",
    "material",
    "Circle of Fire",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> area_ring(1.2..5.6m) -> manifest(heat, 0.70) + catalyze(heat, 5)",
    "Ignites a wide roaring ring of catalyzed flames downrange around the target locus.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange wide annular ring of catalyzed wildfire.",
        maxRange: 10,
        shaper: "area_ring",
        shaperParams: { innerRadius: 1.2, outerRadius: 5.6 },
        effects: [
          { concept: "manifest", measure: "heat", weight: 0.7 },
          { concept: "catalyze", measure: "heat", params: { boost: 5 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "circle-of-oil",
    "material",
    "Circle of Oil",
    ALCHEMY_LEXICON_ID,
    "raycast(9m) -> area_polygon(4.6m) -> manifest(oil) + imbue(oil)",
    "Submerges a circular area downrange in slippery flammable oil ready for ignition.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange circular oil pool soaking everything inside.",
        maxRange: 9,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.6 },
        effects: [
          { concept: "manifest", measure: "oil", weight: 0.6 },
          { concept: "imbue", measure: "oil", params: { duration: 10 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "sea-of-water",
    "material",
    "Sea of Water",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> bind_surface -> area_polygon(7.5m) -> water + distill(water, 2.5)",
    "Unleashes a subterranean tidal reservoir flooding entire caverns in distilled water.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Massive downrange surface-projected Sea of Water with purifying distillation.",
        maxRange: 10,
        bindSurface: 14,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 7.5 },
        effects: [
          { concept: "manifest", measure: "water", weight: 0.7 },
          { concept: "distill", measure: "water", params: { purity: 2.5 }, weight: 0.3 },
        ],
      }),
    { budget: 300 },
  ),
  spell(
    "sea-of-oil",
    "material",
    "Sea of Oil",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> bind_surface -> area_polygon(7.2m) -> manifest(oil) + imbue(oil)",
    "Fills a cavernous downrange basin with a vast combustible lake of crude oil.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange surface-projected Sea of Oil flooding an expansive basin.",
        maxRange: 10,
        bindSurface: 14,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 7.2 },
        effects: [
          { concept: "manifest", measure: "oil", weight: 0.65 },
          { concept: "imbue", measure: "oil", params: { duration: 12 }, weight: 0.35 },
        ],
      }),
    { budget: 300 },
  ),
  spell(
    "sea-of-slime",
    "material",
    "Sea of Slime",
    ALCHEMY_LEXICON_ID,
    "raycast(10m) -> bind_surface -> area_polygon(6.8m) -> manifest(slime) + damp(slime, 0.15)",
    "Deluges the cavern floor downrange in deep gelatinous mire that brings movement to a crawl.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange surface-projected Sea of Slime immobilizing movement.",
        maxRange: 10,
        bindSurface: 14,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 6.8 },
        effects: [
          { concept: "manifest", measure: "slime", weight: 0.65 },
          { concept: "damp", measure: "slime", params: { factor: 0.15, upkeep: 24 }, weight: 0.35 },
        ],
      }),
    { budget: 300 },
  ),
  spell(
    "touch-of-water",
    "material",
    "Touch of Water",
    PHYSICAL_LEXICON_ID,
    "raycast -> area_polygon -> transmute(water) + dispel(water) (zero enum!)",
    "Instantly transmutes all matter inside the aimed sphere into clear quenching water.",
    (id) =>
      makeTouchTransmuteGraph(
        id,
        "water",
        { concept: "dispel", measure: "water", params: { strength: 30 } },
        "Genuine Touch of Water using incoming water Measure on transmute.",
      ),
  ),
  spell(
    "touch-of-lava",
    "material",
    "Touch of Lava",
    ALCHEMY_LEXICON_ID,
    "raycast -> area_polygon -> transmute(lava) + manifest(heat)",
    "Turns solids and foes inside the aimed sphere directly into incandescent magma.",
    (id) =>
      makeTouchTransmuteGraph(
        id,
        "lava",
        { concept: "manifest", measure: "heat" },
        "Genuine Touch of Lava using incoming lava Measure on transmute.",
      ),
  ),
  spell(
    "touch-of-blood",
    "material",
    "Touch of Blood",
    ALCHEMY_LEXICON_ID,
    "raycast -> area_polygon -> transmute(blood) + imbue(blood)",
    "Transmutes matter inside the aimed volume instantaneously into fresh blood.",
    (id) =>
      makeTouchTransmuteGraph(
        id,
        "blood",
        { concept: "imbue", measure: "blood", params: { duration: 10 } },
        "Genuine Touch of Blood using incoming blood Measure on transmute.",
      ),
  ),
  spell(
    "touch-of-ice",
    "material",
    "Touch of Ice",
    ALCHEMY_LEXICON_ID,
    "raycast -> area_polygon -> transmute(ice) + alloy(ice, temper=4)",
    "Crystallizes everything in the aimed sphere straight into tempered glacial ice.",
    (id) =>
      makeTouchTransmuteGraph(
        id,
        "ice",
        { concept: "alloy", measure: "ice", params: { temper: 4 } },
        "Genuine Touch of Ice using incoming ice Measure on transmute.",
      ),
  ),
  spell(
    "touch-of-wood",
    "material",
    "Touch of Wood",
    ALCHEMY_LEXICON_ID,
    "raycast -> area_polygon -> transmute(wood) + alloy(wood, temper=3)",
    "Petrifies liquids and loose rock inside the aimed sphere into seasoned timber.",
    (id) =>
      makeTouchTransmuteGraph(
        id,
        "wood",
        { concept: "alloy", measure: "wood", params: { temper: 3 } },
        "Genuine Touch of Wood using incoming wood Measure on transmute.",
      ),
  ),

  /* ======================================================================= */
  /* E. MULTICAST (11 Spells)                                                */
  /* ======================================================================= */
  spell(
    "double-spell",
    "multicast",
    "Double Spell",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> scatter(2, 0.12 rad) -> tight piercing twin electric bolts",
    "Simultaneously casts two tightly paired piercing voltaic bolts down a twin bore.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Tight two-bolt Double Spell piercing electric multicast.",
        lif: { threshold: 60, leak: 6.0 },
        scatter: { count: 2, spreadAngle: 0.12, forwardDist: 0.1 },
        projectile: { speed: 44, gravity: 0.5, pierce: 1, radius: 0.13 },
        payloads: [
          { concept: "manifest", measure: "electric", weight: 0.55 },
          { concept: "manifest", measure: "damage", weight: 0.45 },
        ],
      }),
  ),
  spell(
    "triple-spell",
    "multicast",
    "Triple Spell",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> scatter(3, 0.42 rad) -> 3-bolt incendiary radiant fan",
    "Fires three simultaneous incendiary radiant bolts sweeping a medium forward fan.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Three-bolt Triple Spell incendiary multicast fan.",
        lif: { threshold: 70, leak: 6.0 },
        scatter: { count: 3, spreadAngle: 0.42, forwardDist: 0.2 },
        projectile: { speed: 36, gravity: 2.0, radius: 0.15 },
        payloads: [
          { concept: "manifest", measure: "heat", weight: 0.5 },
          { concept: "manifest", measure: "damage", weight: 0.3 },
          { concept: "manifest", measure: "radiance", weight: 0.2 },
        ],
      }),
  ),
  spell(
    "quadruple-spell",
    "multicast",
    "Quadruple Spell",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> scatter(4, 0.32 rad) -> 4-bolt fan barrage",
    "Releases four simultaneous arcane bolts sweeping a clean forward fan.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Four-bolt Quadruple Spell scatter multicast.",
        lif: { threshold: 70, leak: 6.0 },
        scatter: { count: 4, spreadAngle: 0.32 },
        projectile: { speed: 36, gravity: 1, radius: 0.12 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "radiance", weight: 0.4 },
        ],
      }),
  ),
  spell(
    "octuple-spell",
    "multicast",
    "Octuple Spell",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> scatter(8, 0.58 rad) -> 8-bolt shotgun wall",
    "Unleashes eight synchronized bolts forming a dense sweeping wall of fire.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Eight-bolt Octuple Spell shotgun volley.",
        lif: { threshold: 75, leak: 6.0 },
        scatter: { count: 8, spreadAngle: 0.58 },
        projectile: { speed: 34, gravity: 1.5, radius: 0.11 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "kinetic", weight: 0.4 },
        ],
      }),
  ),
  spell(
    "myriad-spell",
    "multicast",
    "Myriad Spell",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> scatter(16, 1.25 rad) -> 16-bolt full-chamber deluge",
    "Discharges sixteen simultaneous fanned bolts saturating an entire chamber.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Sixteen-bolt Myriad Spell deluge.",
        lif: { threshold: 78, leak: 6.0 },
        scatter: { count: 16, spreadAngle: 1.25 },
        projectile: { speed: 34, gravity: 1.2, bounce: 1, radius: 0.1 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "manifest", measure: "radiance", weight: 0.45 },
        ],
      }),
  ),
  spell(
    "double-scatter-spell",
    "multicast",
    "Double Scatter Spell",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> scatter(2, 0.78 rad) -> wide bouncing twin spread",
    "Wide-aperture two-bolt multicast rebounding off corridor walls.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Wide Double Scatter Spell with wall ricochets.",
        lif: { threshold: 60, leak: 6.0 },
        scatter: { count: 2, spreadAngle: 0.78 },
        projectile: { speed: 32, gravity: 2, bounce: 2, radius: 0.12 },
        payloads: [
          { concept: "manifest", measure: "kinetic", weight: 0.5 },
          { concept: "manifest", measure: "damage", weight: 0.5 },
        ],
      }),
  ),
  spell(
    "triple-scatter-spell",
    "multicast",
    "Triple Scatter Spell",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> scatter(3, 1.08 rad) -> broad ricochet fan",
    "Broad-angle three-bolt scatter bouncing across rocky alcoves.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Broad Triple Scatter Spell with ricocheting bolts.",
        lif: { threshold: 65, leak: 6.0 },
        scatter: { count: 3, spreadAngle: 1.08 },
        projectile: { speed: 30, gravity: 2.5, bounce: 2, radius: 0.12 },
        payloads: [
          { concept: "manifest", measure: "kinetic", weight: 0.5 },
          { concept: "manifest", measure: "damage", weight: 0.5 },
        ],
      }),
  ),
  spell(
    "quadruple-scatter-spell",
    "multicast",
    "Quadruple Scatter Spell",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> scatter(4, 1.38 rad) -> wide 4-bolt room clearer",
    "Wide 80-degree four-bolt scatter sweeping rooms and bouncing round corners.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Wide Quadruple Scatter Spell sweeping entire chambers.",
        lif: { threshold: 70, leak: 6.0 },
        scatter: { count: 4, spreadAngle: 1.38 },
        projectile: { speed: 30, gravity: 2, bounce: 3, radius: 0.12 },
        payloads: [
          { concept: "manifest", measure: "kinetic", weight: 0.45 },
          { concept: "manifest", measure: "damage", weight: 0.55 },
        ],
      }),
  ),
  spell(
    "formation-behind-your-back",
    "multicast",
    "Formation - Behind Your Back",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> scatter(2, 2*pi rad) -> opposing 0-deg forward and 180-deg rear discharge",
    "Fires one bolt straight ahead and an identical counter-bolt directly behind your back.",
    (id) =>
      makeSingleShotBoltGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Single-shot opposing 0-degree forward and 180-degree rear Formation scatter.",
        scatter: { count: 2, spreadAngle: 6.2832 },
        projectile: { speed: 36, gravity: 0, radius: 0.14 },
        payloads: [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 14 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "formation-above-and-below",
    "multicast",
    "Formation - Above And Below",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> area_wall(5.2x0.8m) -> scatter(3, 3.1416 rad) -> perpendicular -90deg / 0deg / +90deg spread",
    "Splits casts perpendicularly above, forward, and below (-90deg, 0deg, +90deg) across an orthogonal slab.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("slab", "area_wall", { width: 5.2, thickness: 0.8 }, "mana"),
        makeConceptNode("fan", "scatter", { count: 3, spreadAngle: 3.1416 }, "mana"),
        makeConceptNode("bolt", "projectile", { speed: 32, gravity: 0, radius: 0.14 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "slab", { exit: "rest", weight: 1 }),
        makeChannel("slab", "fan", { exit: "flow", weight: 1 }),
        makeChannel("fan", "bolt", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "bolt",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.55 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 14 }, weight: 0.45 },
        ],
        "hit",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot orthogonal -90deg/0deg/+90deg Formation - Above And Below.",
      );
    },
  ),
  spell(
    "formation-trifurcated",
    "multicast",
    "Formation - Trifurcated",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> area_polygon(sides=3, r=2.6) -> scatter(3, 0.95 rad) -> triangular 3-prong lance",
    "Projects three evenly separated thermal bolts from an exact triangular locus.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("tri", "area_polygon", { sides: 3, radius: 2.6 }, "mana"),
        makeConceptNode("fan", "scatter", { count: 3, spreadAngle: 0.95 }, "mana"),
        makeConceptNode("bolt", "projectile", { speed: 34, gravity: 0.5, radius: 0.14 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "tri", { exit: "rest", weight: 1 }),
        makeChannel("tri", "fan", { exit: "flow", weight: 1 }),
        makeChannel("fan", "bolt", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "bolt",
        "match",
        [
          { concept: "manifest", measure: "heat", weight: 0.5 },
          { concept: "manifest", measure: "damage", weight: 0.5 },
        ],
        "hit",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot exact 3-gon Formation - Trifurcated three-prong cast.",
      );
    },
  ),

  /* ======================================================================= */
  /* F. UTILITY (14 Spells)                                                  */
  /* ======================================================================= */
  spell(
    "small-teleport-bolt",
    "utility",
    "Small Teleport Bolt",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> fast short-lived blink dart(speed=56, lifetime=0.15s) --MATCH/REST--> teleport(maxRange=14)",
    "Rapid snappy short-range blink dart expiring around 8.4m and warping the caster directly to the bolt's exact endpoint.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("zip", "projectile", { speed: 56, gravity: 0, radius: 0.1, lifetime: 0.15 }, "mana"),
        makeConceptNode("blink_hit", "teleport", { maxRange: 14 }, "mana"),
        makeConceptNode("blink_end", "teleport", { maxRange: 14 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "zip", { exit: "rest", weight: 1 }),
        makeChannel("zip", "blink_hit", { exit: "match", weight: 1 }),
        makeChannel("zip", "blink_end", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "High-speed short-lived ~8.4m single-pulse instant blink dart Small Teleport Bolt.",
      );
    },
  ),
  spell(
    "homebringer-teleport-bolt",
    "utility",
    "Homebringer Teleport Bolt",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> electric bolt --MATCH--> sense_entity --MATCH--> tether(electric) + teleport(electric, 32m)",
    "Hooks a struck enemy or physics body and warps them directly toward the caster without relocating the caster on wall misses.",
    (id) => {
      const [wTether, wPull] = dyadicBudgetPair(0.35, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("bolt", "projectile", { speed: 42, gravity: 0, radius: 0.16, lifetime: 0.65 }, "electric"),
        makeConceptNode("lock", "sense_entity", { minCount: 1, timeout: 0 }, "electric"),
        makeConceptNode("hook", "tether", { stiffness: 70, maxLength: 16, upkeep: 16 }, "electric"),
        makeConceptNode("pull", "teleport", { maxRange: 32 }, "electric"),
        makeConceptNode("miss_spark", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "bolt", { exit: "rest", weight: 1 }),
        makeChannel("bolt", "lock", { exit: "match", weight: 1 }),
        makeChannel("bolt", "miss_spark", { exit: "rest", weight: 1 }),
        makeChannel("lock", "hook", { exit: "match", weight: wTether }),
        makeChannel("lock", "pull", { exit: "match", weight: wPull }),
        makeChannel("lock", "miss_spark", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot Homebringer bolt locking struck entities via sense_entity and pulling only them toward the caster.",
      );
    },
  ),
  spell(
    "teleporting-cast",
    "utility",
    "Teleporting Cast",
    PHYSICAL_LEXICON_ID,
    "area_polygon(16m) -> sense_hostile(timeout=0) --MATCH--> area_polygon(2.5m) -> damage + radiance",
    "Scans a 16m radius for the nearest hostile and teleports the strike's manifest locus directly onto them regardless of aim angle.",
    (id) => {
      const [wDmg, wFlash] = dyadicBudgetPair(0.85, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("scan", "area_polygon", { sides: 0, radius: 16 }, "mana"),
        makeConceptNode("lock", "sense_hostile", { minCount: 1, timeout: 0 }, "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 2.5 }, "mana"),
        makeConceptNode("strike", "manifest", { rate: 0 }, "damage"),
        makeConceptNode("flash", "manifest", { rate: 0 }, "radiance"),
        makeConceptNode("ping", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "scan", { weight: 1 }),
        makeChannel("scan", "lock", { exit: "flow", weight: 1 }),
        makeChannel("lock", "zone", { exit: "match", weight: 1 }),
        makeChannel("zone", "strike", { exit: "flow", weight: wDmg }),
        makeChannel("zone", "flash", { exit: "flow", weight: wFlash }),
        makeChannel("lock", "ping", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Wide-radius hostile-seeking Teleporting Cast locking the nearest foe within 16m and manifesting the strike directly on top of them.",
      );
    },
  ),
  spell(
    "warp-cast",
    "utility",
    "Warp Cast",
    PHYSICAL_LEXICON_ID,
    "non-colliding scatter(1, 0, forwardDist=14m) --MATCH--> wave(mana, 8m) -> damage + launch + radiance",
    "Warps a spell's origin 14 meters forward straight through intervening walls before unleashing a radial burst.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("warp", "scatter", { count: 1, spreadAngle: 0, forwardDist: 14.0 }, "mana"),
        makeConceptNode("burst", "wave", { expandSpeed: 18, maxRadius: 8.0 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "warp", { weight: 1 }),
        makeChannel("warp", "burst", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "burst",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.45 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 20 }, weight: 0.3 },
          { concept: "manifest", measure: "radiance", weight: 0.25 },
        ],
        "out",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Non-colliding wall-bypassing 14m Warp Cast unleashing a radial wave beyond masonry barriers.",
      );
    },
  ),
  spell(
    "inner-spell",
    "utility",
    "Inner Spell",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> area_polygon(1.8m) -> manifest(cohesion) + cloak(0.3)",
    "Turns a spell's locus inward onto the caster's own body for self-healing and concealment.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Self-targeted Inner Spell binding cohesion and cloak directly to the caster.",
        aim: { concept: "bind_caster" },
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 1.8 },
        effects: [
          { concept: "manifest", measure: "cohesion", weight: 0.6 },
          { concept: "cloak", measure: "mana", params: { opacity: 0.3, upkeep: 18 }, weight: 0.4 },
        ],
      }),
  ),
  spell(
    "summon-platform",
    "utility",
    "Summon Platform",
    ALCHEMY_LEXICON_ID,
    "raycast(8m) -> area_wall(5.5x0.8m) -> manifest(stone) + levitate lift + alloy(stone, 5)",
    "Materializes a suspended horizontal stone bridge 8m downrange buoyed by an upward levitation field.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Remote 8m horizontal stone bridge buoyed with upward levitation lift.",
        maxRange: 8,
        shaper: "area_wall",
        shaperParams: { width: 5.5, thickness: 0.8 },
        effects: [
          { concept: "manifest", measure: "stone", weight: 0.45 },
          { concept: "levitate", measure: "mana", params: { lift: 24, upkeep: 18 }, weight: 0.35 },
          { concept: "alloy", measure: "stone", params: { temper: 5 }, weight: 0.2 },
        ],
      }),
  ),
  spell(
    "summon-rock",
    "utility",
    "Summon Rock",
    ALCHEMY_LEXICON_ID,
    "LIF pulse -> heavy rolling boulder(gravity=6, bounce=1) -> area_polygon(2.4m) manifest(stone) + launch + alloy(stone)",
    "Conjures a massive rolling stone boulder that crushes enemies down slopes and tempers stone on impact.",
    (id) =>
      makeBoltGraph({
        id,
        lexicon: ALCHEMY_LEXICON_ID,
        doc: "Heavy rolling stone boulder crushing targets and tempering constructed stone.",
        lif: { threshold: 75, leak: 6.0 },
        projectile: { speed: 18, gravity: 6, bounce: 1, radius: 0.48 },
        impactArea: { concept: "area_polygon", params: { sides: 0, radius: 2.4 } },
        payloads: [
          { concept: "manifest", measure: "stone", weight: 0.5 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 24 }, weight: 0.25 },
          { concept: "alloy", measure: "stone", params: { temper: 5 }, weight: 0.25 },
        ],
      }),
  ),
  spell(
    "spells-to-acid",
    "utility",
    "Spells To Acid",
    ALCHEMY_LEXICON_ID,
    "area_polygon(6m) -> sense_motion(3.8, 5s) --MATCH--> transmute(acid) + manifest(acid) + catalyze(acid)",
    "Arms a 5s ward detecting fast projectiles in a 6m radius and turning them into catalyzed acid.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Motion-triggered Spells To Acid arming for 5s to turn fast projectiles into catalyzed acid.",
        areaRadius: 6.0,
        sensor: "sense_motion",
        sensorParams: { minSpeed: 3.8, timeout: 5.0 },
        sensorMeasure: "mana",
        onMatch: [
          { concept: "transmute", measure: "acid", weight: 0.35 },
          { concept: "manifest", measure: "acid", weight: 0.35 },
          { concept: "catalyze", measure: "acid", params: { boost: 4 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "spells-to-black-holes",
    "utility",
    "Spells To Black Holes",
    PHYSICAL_LEXICON_ID,
    "area_polygon(6m) -> sense_motion(3.8, 5s) --MATCH--> attract(80) + excavate(18)",
    "Arms a 5s ward collapsing fast incoming projectiles into miniature terrain-eating gravitational voids.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Motion-triggered Spells To Black Holes arming for 5s to turn fast shots into voids.",
        areaRadius: 6.0,
        sensor: "sense_motion",
        sensorParams: { minSpeed: 3.8, timeout: 5.0 },
        sensorMeasure: "mana",
        onMatch: [
          { concept: "attract", measure: "mana", params: { strength: 80, upkeep: 18 }, weight: 0.5 },
          { concept: "excavate", measure: "mana", params: { hardness: 18 }, weight: 0.5 },
        ],
      }),
  ),
  spell(
    "spells-to-death-crosses",
    "utility",
    "Spells To Death Crosses",
    PHYSICAL_LEXICON_ID,
    "area_polygon(6m) -> sense_motion(3.8, 5s) --MATCH--> area_wall(5m) damage + radiance",
    "Arms a 5s ward turning fast active projectiles in flight into glowing Death Cross slashes.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("scan_zone", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
        makeConceptNode("motion", "sense_motion", { minSpeed: 3.8, timeout: 5.0 }, "mana"),
        makeConceptNode("cross", "area_wall", { width: 5.0, thickness: 0.6 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "scan_zone", { weight: 1 }),
        makeChannel("scan_zone", "motion", { exit: "flow", weight: 1 }),
        makeChannel("motion", "cross", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "cross",
        "flow",
        [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "manifest", measure: "radiance", weight: 0.4 },
        ],
        "slash",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Motion-sensed 5s ward converting fast projectiles into cruciform Death Cross slashes.",
      );
    },
  ),
  spell(
    "spells-to-magic-missiles",
    "utility",
    "Spells To Magic Missiles",
    PHYSICAL_LEXICON_ID,
    "area_polygon(6m) -> sense_motion(3.8, 5s) --MATCH--> homing rocket + heat + launch",
    "Arms a 5s ward replacing fast incoming spells with self-guiding explosive homing rockets.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
        makeConceptNode("motion", "sense_motion", { minSpeed: 3.8, timeout: 5.0 }, "mana"),
        makeConceptNode("rocket", "projectile", { speed: 24, gravity: 0, homing: 12, radius: 0.2 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "zone", { weight: 1 }),
        makeChannel("zone", "motion", { exit: "flow", weight: 1 }),
        makeChannel("motion", "rocket", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "rocket",
        "match",
        [
          { concept: "manifest", measure: "heat", weight: 0.5 },
          { concept: "launch", measure: "kinetic", params: { impulseScale: 20 }, weight: 0.5 },
        ],
        "boom",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Motion-sensed 5s ward converting fast spells into homing Magic Missiles.",
      );
    },
  ),
  spell(
    "spells-to-nukes",
    "utility",
    "Spells To Nukes",
    ALCHEMY_LEXICON_ID,
    "scatter(1, 0, 11.5m) -> area_polygon(4m) -> sense_motion(4.0, 5s) --MATCH--> gunpowder + catalyze(heat, 7) + excavate(18)",
    "Projects a 5s downrange ward transforming fast projectiles into thermobaric detonations at safe standoff.",
    (id) =>
      makeSensorGateGraph({
        id,
        doc: "Motion-sensed 5s Spells To Nukes projected downrange to catalyze catastrophic blasts on fast projectiles safely away from caster.",
        forwardDist: 11.5,
        areaRadius: 4.0,
        sensor: "sense_motion",
        sensorParams: { minSpeed: 4.0, timeout: 5.0 },
        sensorMeasure: "mana",
        onMatch: [
          { concept: "manifest", measure: "gunpowder", weight: 0.3 },
          { concept: "catalyze", measure: "heat", params: { boost: 7 }, weight: 0.35 },
          { concept: "excavate", measure: "heat", params: { hardness: 18 }, weight: 0.35 },
        ],
      }),
  ),
  spell(
    "spells-to-giga-sawblades",
    "utility",
    "Spells To Giga Sawblades",
    PHYSICAL_LEXICON_ID,
    "area_polygon(6m) -> sense_motion(3.8, 5s) --MATCH--> boomerang(returnDist=9) -> damage + excavate",
    "Arms a 5s ward replacing fast airborne projectiles with spinning returning giant sawblades.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("zone", "area_polygon", { sides: 0, radius: 6.0 }, "mana"),
        makeConceptNode("motion", "sense_motion", { minSpeed: 3.8, timeout: 5.0 }, "mana"),
        makeConceptNode("saw", "boomerang", { speed: 24, returnDist: 9, radius: 0.42 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "zone", { weight: 1 }),
        makeChannel("zone", "motion", { exit: "flow", weight: 1 }),
        makeChannel("motion", "saw", { exit: "match", weight: 1 }),
      ];
      wireEffects(
        nodes,
        channels,
        "saw",
        "match",
        [
          { concept: "manifest", measure: "damage", weight: 0.6 },
          { concept: "excavate", measure: "kinetic", params: { hardness: 10 }, weight: 0.4 },
        ],
        "rip",
      );
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Motion-sensed 5s ward converting fast projectiles into returning Giga Sawblades.",
      );
    },
  ),
  spell(
    "phantom-cloak",
    "utility",
    "Phantom Cloak",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> area_polygon(2.6m) -> cloak(opacity=0.12) + damp(0.6)",
    "Wraps the caster in a shimmering optical veil masking them from hostile world sensors.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Caster-bound optical concealment cloak.",
        aim: { concept: "bind_caster" },
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 2.6 },
        effects: [
          { concept: "cloak", measure: "mana", params: { opacity: 0.12, upkeep: 20 }, weight: 0.7 },
          { concept: "damp", measure: "mana", params: { factor: 0.6, upkeep: 16 }, weight: 0.3 },
        ],
      }),
  ),

  /* ======================================================================= */
  /* G. PASSIVE (7 Spells)                                                   */
  /* ======================================================================= */
  spell(
    "electric-torch",
    "passive",
    "Electric Torch",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> radiance lantern + pulse_repeat(3, 0.4s) -> sense_hostile -> electric spark + wet sensor",
    "Illuminates dark caverns while selectively shocking nearby hostiles without harming allies.",
    (id) => {
      const [wLight, wShock, wWet] = dyadicWeights([0.4, 0.45, 0.15], 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("self", "bind_caster", undefined, "mana"),
        makeConceptNode("lantern", "area_polygon", { sides: 0, radius: 5.5 }, "mana"),
        makeConceptNode("glow", "manifest", { rate: 0 }, "radiance"),
        makeConceptNode("shock_zone", "area_polygon", { sides: 0, radius: 4.5 }, "mana"),
        makeConceptNode("ticks", "pulse_repeat", { count: 3, interval: 0.4 }, "mana"),
        makeConceptNode("hostile_check", "sense_hostile", { minCount: 1, timeout: 0 }, "mana"),
        makeConceptNode("spark", "manifest", { rate: 0 }, "electric"),
        makeConceptNode("wet_zone", "area_polygon", { sides: 0, radius: 3.5 }, "mana"),
        makeConceptNode("wet_sense", "sense_substance", { threshold: 0.3, timeout: 0 }, "water"),
        makeConceptNode("chill", "manifest", { rate: 0 }, "frost"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "self", { weight: 1 }),
        makeChannel("self", "lantern", { exit: "flow", weight: wLight! }),
        makeChannel("lantern", "glow", { exit: "flow", weight: 1 }),
        makeChannel("self", "shock_zone", { exit: "flow", weight: wShock! }),
        makeChannel("shock_zone", "ticks", { exit: "flow", weight: 1 }),
        makeChannel("ticks", "hostile_check", { exit: "match", weight: 1 }),
        makeChannel("hostile_check", "spark", { exit: "match", weight: 1 }),
        makeChannel("self", "wet_zone", { exit: "flow", weight: wWet! }),
        makeChannel("wet_zone", "wet_sense", { exit: "flow", weight: 1 }),
        makeChannel("wet_sense", "chill", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Passive caster-bound Electric Torch illuminating surroundings and selectively shocking nearby hostiles.",
      );
    },
  ),
  spell(
    "summon-tiny-ghost",
    "passive",
    "Summon Tiny Ghost",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> orbit(1.8m, 4.0s) --FLOW/MATCH/REST--> area_polygon(4.5m) -> sense_hostile -> homing dart",
    "Conjures a loyal spectral familiar orbiting your shoulder and firing darts at hostiles within 4.5m.",
    (id) => {
      const [wDmg, wRad] = dyadicBudgetPair(0.6, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("self", "bind_caster", undefined, "mana"),
        makeConceptNode(
          "familiar",
          "orbit",
          { radius: 1.8, angularSpeed: 4.2, phaseOffset: 0, duration: 4.0 },
          "mana",
        ),
        makeConceptNode("scan", "area_polygon", { sides: 0, radius: 4.5 }, "mana"),
        makeConceptNode("watch", "sense_hostile", { minCount: 1, timeout: 0 }, "mana"),
        makeConceptNode("dart", "projectile", { speed: 32, gravity: 0, homing: 10, radius: 0.1 }, "mana"),
        makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
        makeConceptNode("hit_rad", "manifest", { rate: 0 }, "radiance"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "self", { weight: 1 }),
        makeChannel("self", "familiar", { exit: "flow", weight: 1 }),
        makeChannel("familiar", "scan", { exit: "flow", weight: 1 }),
        makeChannel("familiar", "scan", { exit: "match", weight: 1 }),
        makeChannel("familiar", "scan", { exit: "rest", weight: 1 }),
        makeChannel("scan", "watch", { exit: "flow", weight: 1 }),
        makeChannel("watch", "dart", { exit: "match", weight: 1 }),
        makeChannel("dart", "hit_dmg", { exit: "match", weight: wDmg }),
        makeChannel("dart", "hit_rad", { exit: "match", weight: wRad }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Orbiting passive Tiny Ghost familiar scanning 4.5m around its orbit for hostiles.",
      );
    },
  ),
  spell(
    "personal-plasma-halo",
    "passive",
    "Personal Plasma Halo",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> orbit(2.4m, w=5.2, 4.0s) -> FLOW(0.20) heat + MATCH radiance + damage",
    "Maintains a blazing superheated plasma ember orbiting steadily around the caster.",
    (id) =>
      makeOrbitSpellGraph({
        id,
        doc: "Passive caster-bound orbiting plasma halo.",
        bindCaster: true,
        radius: 2.4,
        angularSpeed: 5.2,
        duration: 4.0,
        flowEffect: { concept: "manifest", measure: "heat", weight: 0.2 },
        hitEffects: [
          { concept: "manifest", measure: "radiance", weight: 0.45 },
          { concept: "manifest", measure: "damage", weight: 0.55 },
        ],
      }),
  ),
  spell(
    "aegis-levitation-mantle",
    "passive",
    "Aegis Levitation Mantle",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> area_polygon(disk, 2.5m) -> levitate(22) + barrier(80)",
    "Passive buoyant cloak counteracting gravity while buffering light glancing projectiles.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Caster-bound levitation and micro-barrier mantle.",
        aim: { concept: "bind_caster" },
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 2.5 },
        effects: [
          { concept: "levitate", measure: "mana", params: { lift: 22, upkeep: 12 }, weight: 0.5 },
          { concept: "barrier", measure: "mana", params: { strength: 80, upkeep: 12 }, weight: 0.5 },
        ],
      }),
  ),
  spell(
    "stasis-anchor-aura",
    "passive",
    "Stasis Anchor Aura",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> area_ring(1.6..4.2m) -> damp(frost, 0.25) + anchor(frost, 50)",
    "Projects a chilling perimeter ring that slows and pins pursuing monsters just out of reach.",
    (id) =>
      makeAreaGraph({
        id,
        lexicon: PHYSICAL_LEXICON_ID,
        doc: "Passive outer cryo-stasis ring slowing and anchoring close pursuers.",
        aim: { concept: "bind_caster" },
        shaper: "area_ring",
        shaperParams: { innerRadius: 1.6, outerRadius: 4.2 },
        effects: [
          { concept: "damp", measure: "frost", params: { factor: 0.25, upkeep: 12 }, weight: 0.55 },
          { concept: "anchor", measure: "frost", params: { strength: 50, upkeep: 12 }, weight: 0.45 },
        ],
      }),
  ),
  spell(
    "alchemist-distillation-aura",
    "passive",
    "Alchemist's Distillation Aura",
    ALCHEMY_LEXICON_ID,
    "raycast(7m) -> area_polygon(4.0m) -> distill(water, 3.5) + manifest(water) + dispel(water, 25)",
    "Projects a purifying alchemical zone downrange that distills water puddles and neutralizes hostile fields.",
    (id) =>
      makeAimedAreaGraph({
        id,
        doc: "Downrange purifying distillation, water deposition, and dispel aura.",
        maxRange: 7,
        shaper: "area_polygon",
        shaperParams: { sides: 0, radius: 4.0 },
        effects: [
          { concept: "distill", measure: "water", params: { purity: 3.5 }, weight: 0.4 },
          { concept: "manifest", measure: "water", weight: 0.3 },
          { concept: "dispel", measure: "water", params: { strength: 25 }, weight: 0.3 },
        ],
      }),
  ),
  spell(
    "repulsion-ward",
    "passive",
    "Repulsion Ward",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> area_ring(1.0..3.4m) -> sense_motion(4.0, 5s) --MATCH--> repel(kinetic, 95)",
    "Passive 5s projectile-deflection ward firing an outward kinetic push whenever fast shots approach.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("self", "bind_caster", undefined, "mana"),
        makeConceptNode("ring", "area_ring", { innerRadius: 1.0, outerRadius: 3.4 }, "mana"),
        makeConceptNode("watch", "sense_motion", { minSpeed: 4.0, timeout: 5.0 }, "mana"),
        makeConceptNode("shove", "repel", { strength: 95, upkeep: 16 }, "kinetic"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "self", { weight: 1 }),
        makeChannel("self", "ring", { exit: "flow", weight: 1 }),
        makeChannel("ring", "watch", { exit: "flow", weight: 1 }),
        makeChannel("watch", "shove", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Motion-triggered passive 5s Repulsion Ward deflecting fast incoming hazards.",
      );
    },
  ),

  /* ======================================================================= */
  /* H. OTHER (14 Spells)                                                    */
  /* ======================================================================= */
  spell(
    "gamma",
    "other",
    "Gamma",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> split_echo(2, decay=0.84) -> nested tail-spell electric bolt subgraph",
    "Greek-letter closer echoing the wand's final spell subgraph with high energy retention.",
    (id) => {
      const [wElec, wDmg] = dyadicBudgetPair(0.55, 1);
      const tailSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("proj", "projectile", { speed: 46, gravity: 0, radius: 0.16 }, "electric"),
          makeConceptNode("hit_elec", "manifest", { rate: 0 }, "electric"),
          makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
        ],
        [
          makeChannel("in", "proj", { weight: 1 }),
          makeChannel("proj", "hit_elec", { exit: "match", weight: wElec }),
          makeChannel("proj", "hit_dmg", { exit: "match", weight: wDmg }),
        ],
        { id: "gamma_tail" },
      );
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { gamma_tail: tailSub },
        [
          makeEntryNode("in", "mana"),
          makeLifNode("lif", "mana", 65, 6.0),
          makeConceptNode("echo", "split_echo", { count: 2, decay: 0.84 }, "mana"),
        ],
        [{ graph: "gamma_tail", name: "last_spell" }],
        [
          makeChannel("in", "lif", { weight: 1 }),
          makeChannel("lif", "echo", { weight: 1 }),
          makeChannel("echo", instEnd("last_spell", "in"), { exit: "match", weight: 1 }),
        ],
        id,
        "Greek-letter Gamma replicating the wand's tail subgraph via LIF-gated split_echo.",
      );
    },
  ),
  spell(
    "mu",
    "other",
    "Mu",
    PHYSICAL_LEXICON_ID,
    "pulse_repeat(3) -> nested modifier-amplified subgraph (FLOW 0.20 accelerate + weaken + damage)",
    "Greek-letter modifier amplifier repeating a bundled stack of haste and weaken modifiers.",
    (id) => {
      const modStack = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("bolt", "projectile", { speed: 24, gravity: 0, radius: 0.15 }, "mana"),
          makeConceptNode("haste", "accelerate", { factor: 2.2, upkeep: 18 }, "kinetic"),
          makeConceptNode("hex", "weaken", { factor: 1.9, upkeep: 16 }, "mana"),
          makeConceptNode("hit", "manifest", { rate: 0 }, "damage"),
        ],
        [
          makeChannel("in", "bolt", { weight: 1 }),
          makeChannel("bolt", "haste", { exit: "flow", weight: 0.2 }),
          makeChannel("bolt", "hex", { exit: "match", weight: 0.35 }),
          makeChannel("bolt", "hit", { exit: "match", weight: 0.65 }),
        ],
        { id: "mu_mod_stack" },
      );
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { mu_mod_stack: modStack },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("rep", "pulse_repeat", { count: 3, interval: 0.1 }, "mana"),
        ],
        [{ graph: "mu_mod_stack", name: "stack" }],
        [
          makeChannel("in", "rep", { weight: 1 }),
          makeChannel("rep", instEnd("stack", "in"), { exit: "match", weight: 1 }),
        ],
        id,
        "Greek-letter Mu applying bundled haste and weaken modifiers across repeated casts.",
      );
    },
  ),
  spell(
    "phi",
    "other",
    "Phi",
    PHYSICAL_LEXICON_ID,
    "LIF pulse -> scatter(4, 0.65 rad) -> shared nested projectile subgraph",
    "Greek-letter projectile duplicator fanning four clean copies of a projectile subgraph.",
    (id) => {
      const [wDmg, wRad] = dyadicBudgetPair(0.6, 1);
      const pSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("proj", "projectile", { speed: 36, gravity: 0.8, bounce: 1, radius: 0.13 }, "mana"),
          makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("hit_rad", "manifest", { rate: 0 }, "radiance"),
        ],
        [
          makeChannel("in", "proj", { weight: 1 }),
          makeChannel("proj", "hit_dmg", { exit: "match", weight: wDmg }),
          makeChannel("proj", "hit_rad", { exit: "match", weight: wRad }),
        ],
        { id: "phi_proj" },
      );
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { phi_proj: pSub },
        [
          makeEntryNode("in", "mana"),
          makeLifNode("lif", "mana", 65, 6.0),
          makeConceptNode("fan", "scatter", { count: 4, spreadAngle: 0.65 }, "mana"),
        ],
        [{ graph: "phi_proj", name: "arm" }],
        [
          makeChannel("in", "lif", { weight: 1 }),
          makeChannel("lif", "fan", { weight: 1 }),
          makeChannel("fan", instEnd("arm", "in"), { exit: "match", weight: 1 }),
        ],
        id,
        "Greek-letter Phi duplicating a projectile subgraph cleanly across a 4-way fan.",
      );
    },
  ),
  spell(
    "sigma",
    "other",
    "Sigma",
    PHYSICAL_LEXICON_ID,
    "pulse_repeat(3) -> nested static sanctuary subgraph (area_polygon -> barrier + cohesion)",
    "Greek-letter static duplicator projecting repeated protective and healing field circles.",
    (id) => {
      const [wBar, wHeal] = dyadicBudgetPair(0.55, 1);
      const staticSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("ring", "area_polygon", { sides: 0, radius: 3.4 }, "mana"),
          makeConceptNode("aegis", "barrier", { strength: 90, upkeep: 16 }, "mana"),
          makeConceptNode("mend", "manifest", { rate: 0 }, "cohesion"),
        ],
        [
          makeChannel("in", "ring", { weight: 1 }),
          makeChannel("ring", "aegis", { exit: "flow", weight: wBar }),
          makeChannel("ring", "mend", { exit: "flow", weight: wHeal }),
        ],
        { id: "sigma_static" },
      );
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { sigma_static: staticSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("rep", "pulse_repeat", { count: 3, interval: 0.2 }, "mana"),
        ],
        [{ graph: "sigma_static", name: "sanctuary" }],
        [
          makeChannel("in", "rep", { weight: 1 }),
          makeChannel("rep", instEnd("sanctuary", "in"), { exit: "match", weight: 1 }),
        ],
        id,
        "Greek-letter Sigma duplicating a static barrier + cohesion subgraph.",
      );
    },
  ),
  spell(
    "zeta",
    "other",
    "Zeta",
    PHYSICAL_LEXICON_ID,
    "hold(0.25s) --REST--> split_echo(2, 0.88) -> remote nested chain-lightning subgraph",
    "Greek-letter siphon drawing a delayed echoed copy of an off-hand wand's storm arc.",
    (id) => {
      const offhandSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("arc", "chain", { maxHops: 4, jumpRange: 7.0 }, "electric"),
          makeConceptNode("zap", "manifest", { rate: 0 }, "electric"),
        ],
        [
          makeChannel("in", "arc", { weight: 1 }),
          makeChannel("arc", "zap", { exit: "match", weight: 1 }),
        ],
        { id: "zeta_remote" },
      );
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { zeta_remote: offhandSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("sync", "hold", { duration: 0.25 }, "mana"),
          makeConceptNode("echo", "split_echo", { count: 2, decay: 0.88 }, "mana"),
        ],
        [{ graph: "zeta_remote", name: "remote" }],
        [
          makeChannel("in", "sync", { weight: 1 }),
          makeChannel("sync", "echo", { exit: "rest", weight: 1 }),
          makeChannel("echo", instEnd("remote", "in"), { exit: "match", weight: 1 }),
        ],
        id,
        "Greek-letter Zeta syncing and echoing a remote chain subgraph.",
      );
    },
  ),
  spell(
    "divide-by-2",
    "other",
    "Divide By 2",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> scatter(2, 0.35 rad) -> split_echo(2, 0.82) -> 2x attenuated twin projectiles",
    "Splits incoming spell flux evenly into two echoed projectile instances.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("div2", "scatter", { count: 2, spreadAngle: 0.35 }, "mana"),
        makeConceptNode("echo", "split_echo", { count: 2, decay: 0.82 }, "mana"),
        makeConceptNode("bolt", "projectile", { speed: 36, gravity: 1, radius: 0.13 }, "mana"),
        makeConceptNode("hit", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "div2", { exit: "rest", weight: 1 }),
        makeChannel("div2", "echo", { exit: "match", weight: 1 }),
        makeChannel("echo", "bolt", { exit: "match", weight: 1 }),
        makeChannel("bolt", "hit", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot two-way scatter + split_echo spell divider.",
      );
    },
  ),
  spell(
    "divide-by-3",
    "other",
    "Divide By 3",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> scatter(3, 0.55 rad) -> split_echo(2, 0.78) -> 3x attenuated fanned bolts",
    "Fractions incoming spell energy across three echoed projectile copies.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("div3", "scatter", { count: 3, spreadAngle: 0.55 }, "mana"),
        makeConceptNode("echo", "split_echo", { count: 2, decay: 0.78 }, "mana"),
        makeConceptNode("bolt", "projectile", { speed: 36, gravity: 1, radius: 0.12 }, "mana"),
        makeConceptNode("hit", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "div3", { exit: "rest", weight: 1 }),
        makeChannel("div3", "echo", { exit: "match", weight: 1 }),
        makeChannel("echo", "bolt", { exit: "match", weight: 1 }),
        makeChannel("bolt", "hit", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot three-way scatter + split_echo spell divider.",
      );
    },
  ),
  spell(
    "divide-by-4",
    "other",
    "Divide By 4",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) single pulse -> scatter(4, 0.75 rad) -> split_echo(2, 0.74) -> 4x attenuated fanned bolts",
    "Divides spell energy across four simultaneous echoed projectile bursts.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
        makeConceptNode("div4", "scatter", { count: 4, spreadAngle: 0.75 }, "mana"),
        makeConceptNode("echo", "split_echo", { count: 2, decay: 0.74 }, "mana"),
        makeConceptNode("bolt", "projectile", { speed: 35, gravity: 1, radius: 0.12 }, "mana"),
        makeConceptNode("hit", "manifest", { rate: 0 }, "damage"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "gate", { weight: 1 }),
        makeChannel("gate", "div4", { exit: "rest", weight: 1 }),
        makeChannel("div4", "echo", { exit: "match", weight: 1 }),
        makeChannel("echo", "bolt", { exit: "match", weight: 1 }),
        makeChannel("bolt", "hit", { exit: "match", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Single-shot four-way scatter + split_echo spell divider.",
      );
    },
  ),
  spell(
    "add-trigger",
    "other",
    "Add Trigger",
    PHYSICAL_LEXICON_ID,
    "composed relay: LIF carrier projectile --MATCH--> impact heat + launch blast",
    "Attaches an on-contact MATCH trigger relay to any carrier projectile.",
    (id) =>
      makeRelaySpellGraph({
        id,
        doc: "Generic Add Trigger wiring LIF-gated carrier MATCH into a nested payload subgraph.",
        carrierProj: { speed: 38, gravity: 1, radius: 0.14 },
        triggerExit: "match",
        payloadSub: makeSubgraph(
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("zone", "area_polygon", { sides: 0, radius: 3.0 }, "mana"),
            makeConceptNode("burn", "manifest", { rate: 0 }, "heat"),
            makeConceptNode("kick", "launch", { impulseScale: 18 }, "kinetic"),
          ],
          [
            makeChannel("in", "zone", { weight: 1 }),
            makeChannel("zone", "burn", { exit: "flow", weight: 0.55 }),
            makeChannel("zone", "kick", { exit: "flow", weight: 0.45 }),
          ],
          { id: "add_trigger_payload" },
        ),
      }),
  ),
  spell(
    "add-timer",
    "other",
    "Add Timer",
    PHYSICAL_LEXICON_ID,
    "composed relay: LIF carrier --MATCH--> hold(0.45s) --REST--> electric wavefront, and --REST--> wave",
    "Attaches a timed hold seal that triggers the downstream payload subgraph after 0.45s or on expiry.",
    (id) =>
      makeRelaySpellGraph({
        id,
        doc: "Generic Add Timer wiring LIF-gated carrier through a 0.45s hold into an electric wave.",
        carrierProj: { speed: 34, gravity: 1, radius: 0.14 },
        triggerExit: "both",
        timerSec: 0.45,
        payloadSub: makeSubgraph(
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("front", "wave", { expandSpeed: 15, maxRadius: 5.5 }, "electric"),
            makeConceptNode("zap", "manifest", { rate: 0 }, "electric"),
          ],
          [
            makeChannel("in", "front", { weight: 1 }),
            makeChannel("front", "zap", { exit: "match", weight: 1 }),
          ],
          { id: "add_timer_payload" },
        ),
      }),
  ),
  spell(
    "add-expiration-trigger",
    "other",
    "Add Expiration Trigger",
    PHYSICAL_LEXICON_ID,
    "composed relay: LIF carrier --MATCH--> hold(0.25s) --REST--> 6-way radiant burst, and --REST--> burst",
    "Wires a projectile's expiration and post-contact fuse into a six-way radiant nova.",
    (id) => {
      const [wRad, wDmg] = dyadicBudgetPair(0.5, 1);
      return makeRelaySpellGraph({
        id,
        doc: "Add Expiration Trigger firing a 6-way scatter on carrier expiry or post-hit fuse.",
        carrierProj: { speed: 30, gravity: 1, radius: 0.14 },
        triggerExit: "both",
        timerSec: 0.25,
        payloadSub: makeSubgraph(
          [
            makeEntryNode("in", "mana"),
            makeConceptNode("fan", "scatter", { count: 6, spreadAngle: 6.2832 }, "mana"),
            makeConceptNode("proj", "projectile", { speed: 22, gravity: 2, radius: 0.1 }, "mana"),
            makeConceptNode("hit_rad", "manifest", { rate: 0 }, "radiance"),
            makeConceptNode("hit_dmg", "manifest", { rate: 0 }, "damage"),
          ],
          [
            makeChannel("in", "fan", { weight: 1 }),
            makeChannel("fan", "proj", { exit: "match", weight: 1 }),
            makeChannel("proj", "hit_rad", { exit: "match", weight: wRad }),
            makeChannel("proj", "hit_dmg", { exit: "match", weight: wDmg }),
          ],
          { id: "expiry_star" },
        ),
      });
    },
  ),
  spell(
    "requirement-enemies",
    "other",
    "Requirement - Enemies",
    PHYSICAL_LEXICON_ID,
    "area_polygon(7.5m) -> sense_hostile(minCount=2) --MATCH--> chain(electric, 4) / REST cohesion",
    "Conditional cast firing chaining lightning only when at least 2 hostiles stand nearby.",
    (id) => {
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("scan", "area_polygon", { sides: 0, radius: 7.5 }, "mana"),
        makeConceptNode("req", "sense_hostile", { minCount: 2, timeout: 0 }, "mana"),
        makeConceptNode("arc", "chain", { maxHops: 4, jumpRange: 7.5 }, "electric"),
        makeConceptNode("zap", "manifest", { rate: 0 }, "electric"),
        makeConceptNode("pause", "hold", { duration: 0.4 }, "mana"),
        makeConceptNode("recover", "manifest", { rate: 0 }, "cohesion"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "scan", { weight: 1 }),
        makeChannel("scan", "req", { exit: "flow", weight: 1 }),
        makeChannel("req", "arc", { exit: "match", weight: 1 }),
        makeChannel("arc", "zap", { exit: "match", weight: 1 }),
        makeChannel("req", "pause", { exit: "rest", weight: 1 }),
        makeChannel("pause", "recover", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Conditional Requirement - Enemies gating chain lightning on minCount=2 hostiles.",
      );
    },
  ),
  spell(
    "requirement-low-health",
    "other",
    "Requirement - Low Health",
    PHYSICAL_LEXICON_ID,
    "bind_caster -> sense_vitality(0.35) --MATCH--> emergency barrier(200) + cohesion / REST accelerate",
    "Emergency failsafe raising a thick protective dome and healing when caster vitality falls below 35%.",
    (id) => {
      const [wBar, wHeal] = dyadicBudgetPair(0.55, 1);
      const nodes: V1NodeDoc[] = [
        makeEntryNode("in", "mana"),
        makeConceptNode("self", "bind_caster", undefined, "mana"),
        makeConceptNode("vital", "sense_vitality", { hpRatio: 0.35, timeout: 0 }, "mana"),
        makeConceptNode("dome", "area_polygon", { sides: 0, radius: 3.2 }, "mana"),
        makeConceptNode("aegis", "barrier", { strength: 200, upkeep: 18 }, "cohesion"),
        makeConceptNode("mend", "manifest", { rate: 0 }, "cohesion"),
        makeConceptNode("haste", "accelerate", { factor: 1.7, upkeep: 24 }, "mana"),
      ];
      const channels: V1ChannelDoc[] = [
        makeChannel("in", "self", { weight: 1 }),
        makeChannel("self", "vital", { exit: "flow", weight: 1 }),
        makeChannel("vital", "dome", { exit: "match", weight: 1 }),
        makeChannel("dome", "aegis", { exit: "flow", weight: wBar }),
        makeChannel("dome", "mend", { exit: "flow", weight: wHeal }),
        makeChannel("vital", "haste", { exit: "rest", weight: 1 }),
      ];
      return directGraph(
        PHYSICAL_LEXICON_ID,
        nodes,
        channels,
        id,
        "Conditional low-health failsafe deploying emergency barrier + cohesion or passive haste.",
      );
    },
  ),
  spell(
    "spell-duplication",
    "other",
    "Spell Duplication",
    PHYSICAL_LEXICON_ID,
    "hold(0.02s) -> split_echo(4, 0.82) -> paired nested bolt echoes (immediate + hold 0.14s)",
    "Duplicates an entire nested spell subgraph across four decaying geometric echoes and paired staggered volleys.",
    (id) => {
      const [wFirst, wSecond] = dyadicBudgetPair(0.55, 1);
      const dupSub = makeSubgraph(
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("bolt", "projectile", { speed: 40, gravity: 0.5, radius: 0.13 }, "mana"),
          makeConceptNode("dmg", "manifest", { rate: 0 }, "damage"),
          makeConceptNode("glow", "manifest", { rate: 0 }, "radiance"),
        ],
        [
          makeChannel("in", "bolt", { weight: 1 }),
          makeChannel("bolt", "dmg", { exit: "match", weight: 0.65 }),
          makeChannel("bolt", "glow", { exit: "match", weight: 0.35 }),
        ],
        { id: "dup_bolt" },
      );
      return composedGraph(
        PHYSICAL_LEXICON_ID,
        { dup_bolt: dupSub },
        [
          makeEntryNode("in", "mana"),
          makeConceptNode("gate", "hold", { duration: 0.02 }, "mana"),
          makeConceptNode("echo", "split_echo", { count: 4, decay: 0.82 }, "mana"),
          makeConceptNode("pair_delay", "hold", { duration: 0.14 }, "mana"),
        ],
        [
          { graph: "dup_bolt", name: "copy_a" },
          { graph: "dup_bolt", name: "copy_b" },
        ],
        [
          makeChannel("in", "gate", { weight: 1 }),
          makeChannel("gate", "echo", { exit: "rest", weight: 1 }),
          makeChannel("echo", instEnd("copy_a", "in"), { exit: "match", weight: wFirst }),
          makeChannel("echo", "pair_delay", { exit: "match", weight: wSecond }),
          makeChannel("pair_delay", instEnd("copy_b", "in"), { exit: "rest", weight: 1 }),
        ],
        id,
        "Recursive Spell Duplication chaining split_echo(4, 0.82) into paired staggered nested bolt instances preserving geometric decay.",
      );
    },
  ),
];
