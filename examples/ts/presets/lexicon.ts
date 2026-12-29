/**
 * Unified OGMR v1.0.0 Sandbox Lexicon (`ogmr.sandbox.v1`) grounded across all
 * 8 simulation worlds (6 spatial 2D/3D worlds + 2 native 0D graph worlds).
 *
 * Architecture:
 * - 34 open measures (core `mana`, 23 physical/wand/material measures, 5 social
 *   measures, 5 occult measures).
 * - Strictly contractive conversion graph verified arbitrage-free by `ogmr.dll`
 *   exact-rational Bellman-Ford and compiled into canonical APSP routes.
 * - 8 polymorphic concepts (`allowedMeasures: []`) with bounded named parameters
 *   covering projectiles, shaped emissions, field modulators, sensors, periodic
 *   emitters/orbits, timers/delays, 0D causal graph threads, and standalone
 *   contact trigger gates.
 */
import {
  Context,
  Graph,
  GraphBuilder,
  Lexicon,
  LexiconBuilder,
  type ConceptId,
  type MeasureId,
  type ParamDesc,
} from "../../../bindings/node/src/index.ts";
import type { V1GraphDoc, V1LexiconDoc } from "./types.ts";

/* ========================================================================= */
/* 1. Lexicon Identity & Measure Vocabulary (34 Measures)                    */
/* ========================================================================= */

export const SANDBOX_LEXICON_NAME = "ogmr.sandbox.v1";

export const CORE_MEASURES = ["mana"] as const;

export const PHYSICAL_CORE_MEASURES = [
  "kinetic",
  "heat",
  "frost",
  "cohesion",
  "electricity",
  "radiance",
  "healing",
  "solid",
  "liquid",
  "granular",
  "shield",
  "creature",
  "fear",
] as const;

export const PHYSICAL_EXOTIC_MEASURES = [
  "acid",
  "poison",
  "lava",
  "oil",
  "blood",
  "alcohol",
  "slime",
  "curse",
  "teleport",
  "transmute",
] as const;

export const SOCIAL_MEASURES = [
  "attention",
  "trust",
  "rumor",
  "reputation",
  "influence",
] as const;

export const OCCULT_MEASURES = [
  "spirit",
  "corruption",
  "resonance",
  "omen",
  "vitality",
] as const;

export const SANDBOX_MEASURES = [
  ...CORE_MEASURES,
  "kinetic",
  "heat",
  "frost",
  "cohesion",
  "electricity",
  "radiance",
  "healing",
  "solid",
  "liquid",
  "granular",
  "acid",
  "poison",
  "lava",
  "oil",
  "blood",
  "alcohol",
  "slime",
  "curse",
  "teleport",
  "shield",
  "creature",
  "transmute",
  "fear",
  ...SOCIAL_MEASURES,
  ...OCCULT_MEASURES,
] as const;

export type SandboxMeasureName = (typeof SANDBOX_MEASURES)[number];

export const SANDBOX_MEASURE_GROUPS = {
  core: CORE_MEASURES,
  physical: [...PHYSICAL_CORE_MEASURES, ...PHYSICAL_EXOTIC_MEASURES] as readonly SandboxMeasureName[],
  social: SOCIAL_MEASURES,
  occult: OCCULT_MEASURES,
} as const;

/* ========================================================================= */
/* 2. Strictly Contractive Conversions (Arbitrage-Free Exact-Rational APSP)  */
/* ========================================================================= */

export interface SandboxConversionSpec {
  readonly from: SandboxMeasureName;
  readonly to: SandboxMeasureName;
  readonly rate: number;
  readonly loss: number;
}

const EXOTIC_SET = new Set<string>(PHYSICAL_EXOTIC_MEASURES);

const EXPLICIT_RETURN_TO_MANA = new Set<SandboxMeasureName>([
  "heat",
  "frost",
  "kinetic",
  "spirit",
  "attention",
  "rumor",
]);

function buildConversionSpecs(): readonly SandboxConversionSpec[] {
  const specs: SandboxConversionSpec[] = [];

  // Every conversion uses exact binary64 dyadics satisfying `rate + loss === 1.0`
  // (`rate / (1 - loss) === 1` exact -> zero silent exchange contraction, 100% explicit
  // `OUT(NONE)` waste accounting, strictly contractive `rate < 1` on every cycle).

  // 1. Hub outflow: `mana` converts into every domain measure.
  for (const m of SANDBOX_MEASURES) {
    if (m === "mana") continue;
    if (EXOTIC_SET.has(m)) {
      specs.push({ from: "mana", to: m, rate: 0.8125, loss: 0.1875 });
    } else {
      specs.push({ from: "mana", to: m, rate: 0.875, loss: 0.125 });
    }
  }

  // 2. High-affinity explicit return-to-mana edges (exact 3/4 + 1/4 = 1).
  for (const m of EXPLICIT_RETURN_TO_MANA) {
    specs.push({ from: m, to: "mana", rate: 0.75, loss: 0.25 });
  }

  // 3. Key domain cross-measure links (exact dyadic `rate + loss === 1.0`).
  //    Each direct link strictly beats the 2-hop fallback through `mana` (0.625 * 0.875 = 0.546875).
  const directCrossLinks: readonly SandboxConversionSpec[] = [
    { from: "electricity", to: "kinetic", rate: 0.75, loss: 0.25 },
    { from: "electricity", to: "heat", rate: 0.75, loss: 0.25 },
    { from: "lava", to: "heat", rate: 0.8125, loss: 0.1875 },
    { from: "lava", to: "liquid", rate: 0.75, loss: 0.25 },
    { from: "acid", to: "cohesion", rate: 0.8125, loss: 0.1875 },
    { from: "healing", to: "cohesion", rate: 0.8125, loss: 0.1875 },
    { from: "healing", to: "vitality", rate: 0.8125, loss: 0.1875 },
    { from: "vitality", to: "healing", rate: 0.75, loss: 0.25 },
    { from: "corruption", to: "fear", rate: 0.8125, loss: 0.1875 },
    { from: "omen", to: "rumor", rate: 0.8125, loss: 0.1875 },
  ];
  specs.push(...directCrossLinks);

  // 4. Universal return-to-mana fallback (exact 5/8 + 3/8 = 1) so every measure pair
  //    has a valid canonical APSP route while preserving all 1-hop direct shortcuts.
  for (const m of SANDBOX_MEASURES) {
    if (m === "mana" || EXPLICIT_RETURN_TO_MANA.has(m)) continue;
    specs.push({ from: m, to: "mana", rate: 0.625, loss: 0.375 });
  }

  return specs;
}

export const SANDBOX_CONVERSIONS: readonly SandboxConversionSpec[] = buildConversionSpecs();

/* ========================================================================= */
/* 3. Concept Enumerations & Constant Tables (Erasable Syntax Only)          */
/* ========================================================================= */

/** Spatial / 0D emission geometry shape (`emit.shape` in `[0, 5]`). */
export const SHAPE = {
  SPHERE: 0,
  CONE: 1,
  LINE: 2,
  WALL: 3,
  SHELL: 4,
  POINT: 5,
} as const;
export type ShapeKind = (typeof SHAPE)[keyof typeof SHAPE];

/** World field modulation kind (`modulate.kind` in `[0, 8]`). */
export const MOD_KIND = {
  GRAVITY: 0,
  HASTE: 1,
  FRICTION: 2,
  SHIELD: 3,
  SILENCE: 4,
  AMPLIFY: 5,
  WARD_SEAL: 6,
  CONCEAL: 7,
  SYMPATHY: 8,
} as const;
export type ModKind = (typeof MOD_KIND)[keyof typeof MOD_KIND];

/** Target-state & threshold sensor kind (`sensor.kind` in `[0, 10]`). */
export const SENSOR_KIND = {
  PROXIMITY: 0,
  WET: 1,
  BURNING: 2,
  FROZEN: 3,
  BLOODY: 4,
  OILED: 5,
  POISONED: 6,
  SLIMED: 7,
  LOW_HP: 8,
  RUMOR: 9,
  OMEN: 10,
} as const;
export type SensorKind = (typeof SENSOR_KIND)[keyof typeof SENSOR_KIND];

/** Projectile trajectory path modifier (`projectile.pathMode` in `[0, 6]`). */
export const PATH_MODE = {
  BALLISTIC: 0,
  BOOMERANG: 1,
  SPIRAL: 2,
  ORBIT: 3,
  PING_PONG: 4,
  CHAOTIC: 5,
  FLOATING: 6,
} as const;
export type PathMode = (typeof PATH_MODE)[keyof typeof PATH_MODE];

/** Emission impulse / directional orientation (`emit.dirMode` in `[0, 2]`). */
export const DIR_MODE = {
  RADIAL: 0,
  FORWARD: 1,
  UPWARD: 2,
} as const;
export type DirMode = (typeof DIR_MODE)[keyof typeof DIR_MODE];

/** 0D social & occult graph traversal / delivery scope (`thread.scopeMode` in `[0, 4]`). */
export const THREAD_SCOPE = {
  DIRECT: 0,
  HOPS: 1,
  FACTION: 2,
  BLOODLINE: 3,
  BROADCAST: 4,
} as const;
export type ThreadScope = (typeof THREAD_SCOPE)[keyof typeof THREAD_SCOPE];

/** Standalone contact trigger mode (`contact.mode` in `[0, 3]`). */
export const CONTACT_MODE = {
  IMPACT: 0,
  PIERCE: 1,
  BOUNCE: 2,
  EXPIRE: 3,
} as const;
export type ContactMode = (typeof CONTACT_MODE)[keyof typeof CONTACT_MODE];

/* ========================================================================= */
/* 4. 8 Polymorphic Concepts & Bounded Parameter Metadata                    */
/* ========================================================================= */

export const SANDBOX_CONCEPT_NAMES = [
  "projectile",
  "emit",
  "modulate",
  "sensor",
  "periodic",
  "delay",
  "thread",
  "contact",
] as const;

export type SandboxConceptName = (typeof SANDBOX_CONCEPT_NAMES)[number];

export interface SandboxParamSpec {
  readonly name: string;
  readonly min: number;
  readonly max: number;
  readonly defaultValue: number;
}

export interface SandboxConceptDef {
  readonly name: SandboxConceptName;
  readonly allowedMeasures: readonly SandboxMeasureName[];
  readonly params: readonly SandboxParamSpec[];
}

export const SANDBOX_CONCEPT_DEFS: Record<SandboxConceptName, SandboxConceptDef> = {
  projectile: {
    name: "projectile",
    allowedMeasures: [],
    params: [
      { name: "speed", min: 0, max: 120, defaultValue: 28 },
      { name: "upkeepRate", min: 0, max: 500, defaultValue: 6 },
      { name: "duration", min: 0.05, max: 30, defaultValue: 1.2 },
      { name: "gravity", min: -2, max: 4, defaultValue: 0.1 },
      { name: "radius", min: 0.02, max: 4, defaultValue: 0.08 },
      { name: "pierce", min: 0, max: 16, defaultValue: 0 },
      { name: "bounce", min: 0, max: 16, defaultValue: 0 },
      { name: "homing", min: 0, max: 20, defaultValue: 0 },
      { name: "yaw", min: -3.1416, max: 3.1416, defaultValue: 0 },
      { name: "pitch", min: -1.5708, max: 1.5708, defaultValue: 0 },
      { name: "pathMode", min: 0, max: 6, defaultValue: PATH_MODE.BALLISTIC },
      { name: "count", min: 1, max: 16, defaultValue: 1 },
      { name: "spread", min: 0, max: 6.2832, defaultValue: 0 },
    ],
  },
  emit: {
    name: "emit",
    allowedMeasures: [],
    params: [
      { name: "radius", min: 0.1, max: 20, defaultValue: 1.5 },
      { name: "shape", min: 0, max: 5, defaultValue: SHAPE.SPHERE },
      { name: "upkeepRate", min: 0, max: 500, defaultValue: 0 },
      { name: "falloff", min: 0, max: 4, defaultValue: 1 },
      { name: "sign", min: -1, max: 1, defaultValue: 1 },
      { name: "length", min: 0, max: 30, defaultValue: 0 },
      { name: "growth", min: 0, max: 10, defaultValue: 0 },
      { name: "dirMode", min: 0, max: 2, defaultValue: DIR_MODE.RADIAL },
    ],
  },
  modulate: {
    name: "modulate",
    allowedMeasures: [],
    params: [
      { name: "kind", min: 0, max: 8, defaultValue: MOD_KIND.GRAVITY },
      { name: "radius", min: 0.2, max: 20, defaultValue: 3.5 },
      { name: "strength", min: -5, max: 5, defaultValue: 1 },
      { name: "upkeepRate", min: 0.1, max: 500, defaultValue: 20 },
      { name: "shatterRatio", min: 0, max: 1, defaultValue: 0 },
    ],
  },
  sensor: {
    name: "sensor",
    allowedMeasures: [],
    params: [
      { name: "kind", min: 0, max: 10, defaultValue: SENSOR_KIND.PROXIMITY },
      { name: "radius", min: 0.2, max: 20, defaultValue: 3.0 },
      { name: "threshold", min: 0, max: 500, defaultValue: 1 },
      { name: "holdMode", min: 0, max: 1, defaultValue: 0 },
      { name: "gain", min: 0, max: 1, defaultValue: 1 },
    ],
  },
  periodic: {
    name: "periodic",
    allowedMeasures: [],
    params: [
      { name: "rate", min: 0.5, max: 500, defaultValue: 30 },
      { name: "cooldown", min: 0.04, max: 5, defaultValue: 0.35 },
      { name: "radius", min: 0, max: 15, defaultValue: 2.5 },
      { name: "sweepRate", min: -10, max: 10, defaultValue: 0 },
      { name: "orbitMode", min: 0, max: 1, defaultValue: 0 },
    ],
  },
  delay: {
    name: "delay",
    allowedMeasures: [],
    params: [
      { name: "duration", min: 0.02, max: 20, defaultValue: 1.0 },
      { name: "radius", min: 0, max: 10, defaultValue: 1.0 },
    ],
  },
  thread: {
    name: "thread",
    allowedMeasures: [],
    params: [
      { name: "hops", min: 1, max: 12, defaultValue: 4 },
      { name: "hopDelay", min: 0.05, max: 5, defaultValue: 0.4 },
      { name: "minWeight", min: 0, max: 1, defaultValue: 0.2 },
      { name: "stealth", min: 0, max: 1, defaultValue: 0 },
      { name: "bias", min: -1, max: 1, defaultValue: 0 },
      { name: "echo", min: 0, max: 4, defaultValue: 0 },
      { name: "scopeMode", min: 0, max: 4, defaultValue: THREAD_SCOPE.HOPS },
    ],
  },
  contact: {
    name: "contact",
    allowedMeasures: [],
    params: [
      { name: "mode", min: 0, max: 3, defaultValue: CONTACT_MODE.IMPACT },
      { name: "gain", min: 0, max: 1, defaultValue: 1 },
    ],
  },
};

/* ========================================================================= */
/* 5. Positional Parameter Indices & Clamped Parameter Record Builders       */
/* ========================================================================= */

export const PROJECTILE_PARAM = {
  speed: 0,
  upkeepRate: 1,
  duration: 2,
  gravity: 3,
  radius: 4,
  pierce: 5,
  bounce: 6,
  homing: 7,
  yaw: 8,
  pitch: 9,
  pathMode: 10,
  count: 11,
  spread: 12,
} as const;

export const EMIT_PARAM = {
  radius: 0,
  shape: 1,
  upkeepRate: 2,
  falloff: 3,
  sign: 4,
  length: 5,
  growth: 6,
  dirMode: 7,
} as const;

export const MODULATE_PARAM = {
  kind: 0,
  radius: 1,
  strength: 2,
  upkeepRate: 3,
  shatterRatio: 4,
} as const;

export const SENSOR_PARAM = {
  kind: 0,
  radius: 1,
  threshold: 2,
  holdMode: 3,
  gain: 4,
} as const;

export const PERIODIC_PARAM = {
  rate: 0,
  cooldown: 1,
  radius: 2,
  sweepRate: 3,
  orbitMode: 4,
} as const;

export const DELAY_PARAM = {
  duration: 0,
  radius: 1,
} as const;

export const THREAD_PARAM = {
  hops: 0,
  hopDelay: 1,
  minWeight: 2,
  stealth: 3,
  bias: 4,
  echo: 5,
  scopeMode: 6,
} as const;

export const CONTACT_PARAM = {
  mode: 0,
  gain: 1,
} as const;

export interface ProjectileParamInput {
  speed?: number;
  upkeepRate?: number;
  duration?: number;
  gravity?: number;
  radius?: number;
  pierce?: number;
  bounce?: number;
  homing?: number;
  yaw?: number;
  pitch?: number;
  pathMode?: number;
  count?: number;
  spread?: number;
}

export interface EmitParamInput {
  radius?: number;
  shape?: number;
  upkeepRate?: number;
  falloff?: number;
  sign?: number;
  length?: number;
  growth?: number;
  dirMode?: number;
}

export interface ModulateParamInput {
  kind?: number;
  radius?: number;
  strength?: number;
  upkeepRate?: number;
  shatterRatio?: number;
}

export interface SensorParamInput {
  kind?: number;
  radius?: number;
  threshold?: number;
  holdMode?: number;
  gain?: number;
}

export interface PeriodicParamInput {
  rate?: number;
  cooldown?: number;
  radius?: number;
  sweepRate?: number;
  orbitMode?: number;
}

export interface DelayParamInput {
  duration?: number;
  radius?: number;
}

export interface ThreadParamInput {
  hops?: number;
  hopDelay?: number;
  minWeight?: number;
  stealth?: number;
  bias?: number;
  echo?: number;
  scopeMode?: number;
}

export interface ContactParamInput {
  mode?: number;
  gain?: number;
}

function clampParam(value: number | undefined, spec: SandboxParamSpec): number {
  const raw = value !== undefined && Number.isFinite(value) ? value : spec.defaultValue;
  if (raw < spec.min) return spec.min;
  if (raw > spec.max) return spec.max;
  return Object.is(raw, -0) ? 0 : raw;
}

function buildNamedParams(
  concept: SandboxConceptName,
  overrides?: Readonly<Record<string, number | undefined>>,
): Record<string, number> {
  const def = SANDBOX_CONCEPT_DEFS[concept];
  const out: Record<string, number> = {};
  for (const spec of def.params) {
    out[spec.name] = clampParam(overrides?.[spec.name], spec);
  }
  return out;
}

export function projectileParams(input?: ProjectileParamInput): Record<string, number> {
  return buildNamedParams("projectile", input as Readonly<Record<string, number | undefined>>);
}

export function emitParams(input?: EmitParamInput): Record<string, number> {
  return buildNamedParams("emit", input as Readonly<Record<string, number | undefined>>);
}

export function modulateParams(input?: ModulateParamInput): Record<string, number> {
  return buildNamedParams("modulate", input as Readonly<Record<string, number | undefined>>);
}

export function sensorParams(input?: SensorParamInput): Record<string, number> {
  return buildNamedParams("sensor", input as Readonly<Record<string, number | undefined>>);
}

export function periodicParams(input?: PeriodicParamInput): Record<string, number> {
  return buildNamedParams("periodic", input as Readonly<Record<string, number | undefined>>);
}

export function delayParams(input?: DelayParamInput): Record<string, number> {
  return buildNamedParams("delay", input as Readonly<Record<string, number | undefined>>);
}

export function threadParams(input?: ThreadParamInput): Record<string, number> {
  return buildNamedParams("thread", input as Readonly<Record<string, number | undefined>>);
}

export function contactParams(input?: ContactParamInput): Record<string, number> {
  return buildNamedParams("contact", input as Readonly<Record<string, number | undefined>>);
}

/* ========================================================================= */
/* 6. Sandbox Lexicon Builder & Graph Document Compiler                      */
/* ========================================================================= */

export interface SandboxLexicon {
  readonly lexicon: Lexicon;
  readonly measureIds: Readonly<Record<SandboxMeasureName, MeasureId>>;
  readonly conceptIds: Readonly<Record<SandboxConceptName, ConceptId>>;
  readonly measureNames: ReadonlyMap<MeasureId, SandboxMeasureName>;
  readonly conceptNames: ReadonlyMap<ConceptId, SandboxConceptName>;
  readonly conceptDefs: Readonly<Record<SandboxConceptName, SandboxConceptDef>>;
  readonly json: string;
}

/**
 * Builds the unified OGMR v1.0.0 Sandbox Lexicon (`ogmr.sandbox.v1`) via
 * `LexiconBuilder`, compiling exact-rational APSP conversion routes inside
 * `ogmr.dll` and exporting its canonical `ogmr-lexicon/1.0.0` JSON string.
 */
export function buildSandboxLexicon(ctx: Context): SandboxLexicon {
  const lb = new LexiconBuilder(ctx);
  try {
    const measureIds = {} as Record<SandboxMeasureName, MeasureId>;
    const measureNames = new Map<MeasureId, SandboxMeasureName>();

    for (const name of SANDBOX_MEASURES) {
      const id = lb.addMeasure(name);
      measureIds[name] = id;
      measureNames.set(id, name);
    }

    for (const conv of SANDBOX_CONVERSIONS) {
      lb.addConversion(
        measureIds[conv.from],
        measureIds[conv.to],
        conv.rate,
        conv.loss,
      );
    }

    const conceptIds = {} as Record<SandboxConceptName, ConceptId>;
    const conceptNames = new Map<ConceptId, SandboxConceptName>();

    for (const cname of SANDBOX_CONCEPT_NAMES) {
      const def = SANDBOX_CONCEPT_DEFS[cname];
      const params: ParamDesc[] = def.params.map((p) => ({
        name: p.name,
        min: p.min,
        max: p.max,
      }));
      const id = lb.addConcept({
        name: def.name,
        allowedMeasures: [],
        params,
      });
      conceptIds[cname] = id;
      conceptNames.set(id, cname);
    }

    const lexicon = lb.build();

    // Canonical JSON exported directly by Core, stamped with the sandbox lexicon ID.
    const dumped = JSON.parse(lexicon.dumpJson()) as V1LexiconDoc;
    dumped.id = SANDBOX_LEXICON_NAME;
    const json = JSON.stringify(dumped);

    return {
      lexicon,
      measureIds,
      conceptIds,
      measureNames,
      conceptNames,
      conceptDefs: SANDBOX_CONCEPT_DEFS,
      json,
    };
  } finally {
    lb.release();
  }
}

/**
 * Compiles a canonical `ogmr-graph/1.0.0` JSON document into an immutable
 * native `Graph` handle using `GraphBuilder.loadJson()`. On validation failure,
 * Core throws `OgmrError` populated with structured `validationError` / `jsonError`.
 */
export function compileGraphDoc(lexicon: Lexicon, doc: V1GraphDoc): Graph {
  const gb = new GraphBuilder(lexicon);
  try {
    gb.loadJson(JSON.stringify(doc));
    return gb.build();
  } finally {
    gb.release();
  }
}
