/**
 * Layered Domain-Native OGMR v1.0.0 Lexicons composed via `LexiconBuilder.import()`.
 *
 * Hierarchy:
 *   ogmr.core.v1         (0 measures, 3 concepts)   - universal timing & echo primitives
 *   |-- ogmr.physical.v1 (10 measures, 40 concepts) - kinematics, fields, shapers, sensors
 *   |   \-- ogmr.alchemy.v1 (20 measures, 44 concepts) - reagents, phase changes, crafting
 *   |-- ogmr.social.v1   (12 measures, 22 concepts) - 0D civic & influence graph
 *   \-- ogmr.occult.v1   (12 measures, 25 concepts) - 0D ritual, vows & sympathetic ties
 *
 * Every conversion graph is strictly contractive (`rate / (1 - loss) < 1` on all edges)
 * with deliberate domain-faithful `UNREACHABLE_CONVERSION` boundaries.
 * Zero arbitrary enum mode-dispatch parameters: every parameter is either a continuous
 * scalar or a natural `Math.floor()` count (`sides`, `count`, `bounce`, `pierce`,
 * `maxHops`, `depth`, `minCount`).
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
} from "@ogmr/node";
import type {
  LexiconId,
  V1ConceptDoc,
  V1ConversionDoc,
  V1GraphDoc,
  V1LexiconDoc,
  V1MeasureDoc,
  V1ParamRangeDoc,
  V1SubgraphDoc,
} from "./types.ts";

/* ========================================================================= */
/* 1. Lexicon Identifiers & Vocabulary Constants                             */
/* ========================================================================= */

export const CORE_LEXICON_ID: LexiconId = "ogmr.core.v1";
export const PHYSICAL_LEXICON_ID: LexiconId = "ogmr.physical.v1";
export const ALCHEMY_LEXICON_ID: LexiconId = "ogmr.alchemy.v1";
export const SOCIAL_LEXICON_ID: LexiconId = "ogmr.social.v1";
export const OCCULT_LEXICON_ID: LexiconId = "ogmr.occult.v1";
export const DEFAULT_SPATIAL_LEXICON_ID: LexiconId = ALCHEMY_LEXICON_ID;

export const LEXICON_IDS = [
  "ogmr.core.v1",
  "ogmr.physical.v1",
  "ogmr.alchemy.v1",
  "ogmr.social.v1",
  "ogmr.occult.v1",
] as const;

const LEXICON_ID_SET: ReadonlySet<string> = new Set<string>(LEXICON_IDS);

export function isLexiconId(value: unknown): value is LexiconId {
  return typeof value === "string" && LEXICON_ID_SET.has(value);
}

export const PHYSICAL_MEASURES = [
  "mana",
  "kinetic",
  "damage",
  "cohesion",
  "heat",
  "frost",
  "electric",
  "radiance",
  "stone",
  "water",
] as const;
export type PhysicalMeasureName = (typeof PHYSICAL_MEASURES)[number];

export const ALCHEMY_EXTRA_MEASURES = [
  "ice",
  "wood",
  "metal",
  "oil",
  "lava",
  "acid",
  "poison",
  "gunpowder",
  "blood",
  "slime",
] as const;
export type AlchemyExtraMeasureName = (typeof ALCHEMY_EXTRA_MEASURES)[number];

export const ALCHEMY_MEASURES = [
  ...PHYSICAL_MEASURES,
  ...ALCHEMY_EXTRA_MEASURES,
] as const;
export type AlchemyMeasureName = (typeof ALCHEMY_MEASURES)[number];

export const SOCIAL_MEASURES = [
  "attention",
  "trust",
  "distrust",
  "rumor",
  "reputation",
  "scandal",
  "influence",
  "fear",
  "morale",
  "legitimacy",
  "solidarity",
  "grievance",
] as const;
export type SocialMeasureName = (typeof SOCIAL_MEASURES)[number];

export const OCCULT_MEASURES = [
  "spirit",
  "vitality",
  "blood",
  "resonance",
  "omen",
  "corruption",
  "faith",
  "aether",
  "hex",
  "dread",
  "memory",
  "vow",
] as const;
export type OccultMeasureName = (typeof OCCULT_MEASURES)[number];

export type AnyMeasureName =
  | AlchemyMeasureName
  | SocialMeasureName
  | OccultMeasureName;

export const CORE_CONCEPTS = ["hold", "pulse_repeat", "split_echo"] as const;
export type CoreConceptName = (typeof CORE_CONCEPTS)[number];

export const PHYSICAL_EXTRA_CONCEPTS = [
  // Direct Action & Matter (4)
  "manifest",
  "transmute",
  "excavate",
  "dispel",
  // Spatial Kinematics & Entity Ops (4)
  "teleport",
  "swap",
  "tether",
  "launch",
  // Delivery & Trajectory Carriers (5)
  "projectile",
  "boomerang",
  "orbit",
  "chain",
  "wave",
  // Reversible Persistent Fields & Modifiers (10)
  "barrier",
  "attract",
  "repel",
  "vortex",
  "levitate",
  "accelerate",
  "damp",
  "weaken",
  "anchor",
  "cloak",
  // Spatial Locus Shapers & Aiming Operators (8)
  "area_polygon",
  "area_cone",
  "area_wall",
  "area_ring",
  "scatter",
  "raycast",
  "bind_caster",
  "bind_surface",
  // Spatial World Sensors (6)
  "sense_entity",
  "sense_hostile",
  "sense_ally",
  "sense_substance",
  "sense_vitality",
  "sense_motion",
] as const;
export type PhysicalExtraConceptName = (typeof PHYSICAL_EXTRA_CONCEPTS)[number];

export const PHYSICAL_CONCEPTS = [
  ...CORE_CONCEPTS,
  ...PHYSICAL_EXTRA_CONCEPTS,
] as const;
export type PhysicalConceptName = (typeof PHYSICAL_CONCEPTS)[number];

export const ALCHEMY_EXTRA_CONCEPTS = [
  "imbue",
  "catalyze",
  "distill",
  "alloy",
] as const;
export type AlchemyExtraConceptName = (typeof ALCHEMY_EXTRA_CONCEPTS)[number];

export const ALCHEMY_CONCEPTS = [
  ...PHYSICAL_CONCEPTS,
  ...ALCHEMY_EXTRA_CONCEPTS,
] as const;
export type AlchemyConceptName = (typeof ALCHEMY_CONCEPTS)[number];

export const SOCIAL_EXTRA_CONCEPTS = [
  "express",
  "propagate",
  "debate",
  "leak",
  "mobilize",
  "censor",
  "amplify",
  "forge_pact",
  "ostracize",
  "polarize",
  "scope_neighbors",
  "scope_faction",
  "scope_rivals",
  "scope_city",
  "scope_bridge",
  "bind_speaker",
  "sense_measure",
  "sense_leader",
  "sense_swing",
] as const;
export type SocialExtraConceptName = (typeof SOCIAL_EXTRA_CONCEPTS)[number];

export const SOCIAL_CONCEPTS = [
  ...CORE_CONCEPTS,
  ...SOCIAL_EXTRA_CONCEPTS,
] as const;
export type SocialConceptName = (typeof SOCIAL_CONCEPTS)[number];

export const OCCULT_EXTRA_CONCEPTS = [
  "channel",
  "purge",
  "mark_true_name",
  "transfuse",
  "sever_tie",
  "walk_bloodline",
  "walk_covenant",
  "walk_resonance",
  "walk_curse",
  "ward",
  "veil",
  "summon",
  "bind_vow",
  "consecrate",
  "scope_sanctum",
  "scope_bloodline",
  "scope_covenant",
  "scope_relic",
  "bind_ritualist",
  "divine_entity",
  "divine_measure",
  "divine_tie",
] as const;
export type OccultExtraConceptName = (typeof OCCULT_EXTRA_CONCEPTS)[number];

export const OCCULT_CONCEPTS = [
  ...CORE_CONCEPTS,
  ...OCCULT_EXTRA_CONCEPTS,
] as const;
export type OccultConceptName = (typeof OCCULT_CONCEPTS)[number];

export type AnyConceptName =
  | AlchemyConceptName
  | SocialConceptName
  | OccultConceptName;

/* ========================================================================= */
/* 2. Internal Schema Helpers & Concept Definition Tables                    */
/* ========================================================================= */

interface ParamMeta {
  readonly name: string;
  readonly min: number;
  readonly max: number;
  readonly defaultValue: number;
  readonly doc?: string;
}

interface ConceptSpec {
  readonly name: AnyConceptName;
  readonly allowedMeasures: readonly string[];
  readonly params: readonly ParamMeta[];
  readonly doc: string;
}

function measure(name: string, doc: string): V1MeasureDoc {
  return { name, doc };
}

function conv(from: string, to: string, rate: number, loss: number): V1ConversionDoc {
  return { from, to, rate, loss };
}

function toConceptDoc(spec: ConceptSpec): V1ConceptDoc {
  const params: V1ParamRangeDoc[] = spec.params.map((p) => {
    const entry: V1ParamRangeDoc = { name: p.name, min: p.min, max: p.max };
    if (p.doc) entry.doc = p.doc;
    return entry;
  });
  return {
    name: spec.name,
    allowedMeasures: [...spec.allowedMeasures],
    params,
    doc: spec.doc,
  };
}

/* --- Lexicon 1: ogmr.core.v1 (0 Measures, 3 Concepts) --- */

const CORE_CONCEPT_SPECS: readonly ConceptSpec[] = [
  {
    name: "hold",
    allowedMeasures: [],
    params: [{ name: "duration", min: 0.02, max: 60, defaultValue: 1.0, doc: "Sealed hold duration in seconds." }],
    doc: "Pure B_eff = 0 timed seal that unseals to REST on expiry and refunds cleanly on Cancel.",
  },
  {
    name: "pulse_repeat",
    allowedMeasures: [],
    params: [
      { name: "count", min: 1, max: 16, defaultValue: 3, doc: "Number of timed MATCH bursts (floor(count))." },
      { name: "interval", min: 0.02, max: 10, defaultValue: 0.25, doc: "Delay between consecutive bursts in seconds." },
    ],
    doc: "Fires floor(count) timed MATCH bursts separated by interval seconds, routing residual to REST.",
  },
  {
    name: "split_echo",
    allowedMeasures: [],
    params: [
      { name: "count", min: 1, max: 8, defaultValue: 3, doc: "Number of attenuated MATCH echoes (floor(count))." },
      { name: "decay", min: 0.1, max: 0.95, defaultValue: 0.65, doc: "Attenuation factor per successive echo." },
    ],
    doc: "Emits floor(count) attenuated MATCH echoes scaled by decay per step, routing residual to REST.",
  },
];

/* --- Lexicon 2: ogmr.physical.v1 (10 Measures, +37 Concepts) --- */

const PHYSICAL_MEASURE_DOCS: readonly V1MeasureDoc[] = [
  measure("mana", "Primary arcane potential convertible into physical energy and matter."),
  measure("kinetic", "Directed mechanical momentum and impulse."),
  measure("damage", "Irreversible structural and vital trauma (terminal sink)."),
  measure("cohesion", "Structural integrity, repair, and organic vitality."),
  measure("heat", "Thermal energy driving combustion, melting, and radiant flux."),
  measure("frost", "Cryogenic extraction chilling surfaces and brittle matter."),
  measure("electric", "High-voltage charge coupling to motion, heat, and light."),
  measure("radiance", "Coherent luminous flux warming targets and knitting cohesion."),
  measure("stone", "Dense mineral matter for walls, barriers, and stonework."),
  measure("water", "Aqueous fluid extinguishing heat and conducting charge."),
];

const PHYSICAL_CONVERSION_DOCS: readonly V1ConversionDoc[] = [
  // From mana (9)
  conv("mana", "kinetic", 0.90, 0.08),
  conv("mana", "heat", 0.92, 0.06),
  conv("mana", "frost", 0.88, 0.10),
  conv("mana", "electric", 0.85, 0.12),
  conv("mana", "radiance", 0.85, 0.10),
  conv("mana", "cohesion", 0.75, 0.18),
  conv("mana", "damage", 0.85, 0.10),
  conv("mana", "water", 0.70, 0.22),
  conv("mana", "stone", 0.65, 0.25),
  // Physical couplings (12)
  conv("kinetic", "heat", 0.80, 0.15),
  conv("kinetic", "damage", 0.90, 0.08),
  conv("electric", "heat", 0.85, 0.10),
  conv("electric", "kinetic", 0.75, 0.18),
  conv("electric", "radiance", 0.70, 0.20),
  conv("heat", "radiance", 0.60, 0.30),
  conv("heat", "damage", 0.85, 0.12),
  conv("frost", "damage", 0.70, 0.20),
  conv("radiance", "heat", 0.75, 0.18),
  conv("radiance", "cohesion", 0.65, 0.25),
  conv("water", "frost", 0.55, 0.30),
  conv("stone", "cohesion", 0.65, 0.25),
];

const PHYSICAL_CONCEPT_SPECS: readonly ConceptSpec[] = [
  // Direct Action & Matter (4)
  {
    name: "manifest",
    allowedMeasures: [],
    params: [
      { name: "rate", min: 0, max: 500, defaultValue: 0, doc: "Discharge rate (0 = immediate full discharge)." },
    ],
    doc: "Applies or deposits the incoming Measure directly into the current typed spatial locus.",
  },
  {
    name: "transmute",
    allowedMeasures: [],
    params: [
      { name: "rate", min: 0, max: 500, defaultValue: 0, doc: "Transmutation rate (0 = immediate full conversion)." },
    ],
    doc: "Converts existing matter inside inLocus into the node's incoming Measure.",
  },
  {
    name: "excavate",
    allowedMeasures: [],
    params: [
      { name: "hardness", min: 0.1, max: 20, defaultValue: 2.0, doc: "Maximum material hardness excavated." },
    ],
    doc: "Carves terrain, stone, or solid voxels within inLocus up to the hardness rating.",
  },
  {
    name: "dispel",
    allowedMeasures: ["mana", "radiance", "water", "frost"],
    params: [
      { name: "strength", min: 0.1, max: 100, defaultValue: 10, doc: "Counter-field suppression strength." },
    ],
    doc: "Neutralizes active persistent fields, barriers, and hostile enchantments in inLocus.",
  },

  // Spatial Kinematics & Entity Ops (4)
  {
    name: "teleport",
    allowedMeasures: ["mana", "kinetic", "electric", "radiance"],
    params: [
      { name: "maxRange", min: 0.5, max: 60, defaultValue: 12, doc: "Maximum displacement range." },
    ],
    doc: "Relocates the bound entity to the target locus within maxRange.",
  },
  {
    name: "swap",
    allowedMeasures: ["mana", "electric", "kinetic"],
    params: [
      { name: "maxRange", min: 0.5, max: 60, defaultValue: 12, doc: "Maximum exchange distance." },
    ],
    doc: "Exchanges spatial positions between caster and targeted entity within maxRange.",
  },
  {
    name: "tether",
    allowedMeasures: [],
    params: [
      { name: "stiffness", min: 0.5, max: 200, defaultValue: 18, doc: "Restoring spring stiffness." },
      { name: "maxLength", min: 0.5, max: 40, defaultValue: 8, doc: "Maximum tether span." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Continuous upkeep cost per second." },
    ],
    doc: "Maintains a reversible elastic constraint linking two bodies while upkeep is supplied.",
  },
  {
    name: "launch",
    allowedMeasures: ["kinetic", "heat", "electric", "mana", "radiance"],
    params: [
      { name: "impulseScale", min: 0.1, max: 50, defaultValue: 6, doc: "Linear impulse multiplier." },
    ],
    doc: "Imparts an instantaneous directional impulse to bodies in inLocus.",
  },

  // Delivery & Trajectory Carriers (5)
  {
    name: "projectile",
    allowedMeasures: [],
    params: [
      { name: "speed", min: 0.5, max: 120, defaultValue: 24, doc: "Initial launch speed." },
      { name: "gravity", min: -20, max: 40, defaultValue: 0, doc: "Gravitational acceleration." },
      { name: "bounce", min: 0, max: 16, defaultValue: 0, doc: "Surface reflections (floor(bounce))." },
      { name: "pierce", min: 0, max: 16, defaultValue: 0, doc: "Entity penetrations (floor(pierce))." },
      { name: "homing", min: 0, max: 25, defaultValue: 0, doc: "Angular steering rate toward target." },
      { name: "radius", min: 0.04, max: 4, defaultValue: 0.16, doc: "Collision swept radius." },
      { name: "lifetime", min: 0.05, max: 10, defaultValue: 2.2, doc: "Maximum flight duration in seconds before REST expiry." },
    ],
    doc: "Ballistic carrier emitting MATCH on hit, FLOW along flight, and REST on expiry.",
  },
  {
    name: "boomerang",
    allowedMeasures: [],
    params: [
      { name: "speed", min: 1, max: 80, defaultValue: 18, doc: "Flight speed along outbound and return legs." },
      { name: "returnDist", min: 1, max: 40, defaultValue: 8, doc: "Apex distance before curving back." },
      { name: "radius", min: 0.05, max: 3, defaultValue: 0.25, doc: "Collision radius." },
    ],
    doc: "Returning curved trajectory carrier emitting MATCH on contact and REST on catch.",
  },
  {
    name: "orbit",
    allowedMeasures: [],
    params: [
      { name: "radius", min: 0.3, max: 20, defaultValue: 2.5, doc: "Orbital radius around anchor locus." },
      { name: "angularSpeed", min: -20, max: 20, defaultValue: 4, doc: "Signed angular velocity in rad/s." },
      { name: "phaseOffset", min: -6.2832, max: 6.2832, defaultValue: 0, doc: "Initial angular phase in radians." },
      { name: "duration", min: 0.1, max: 30, defaultValue: 4, doc: "Orbit lifetime in seconds." },
    ],
    doc: "Revolves a locus around its parent anchor, driving FLOW along the ring and MATCH on contact.",
  },
  {
    name: "chain",
    allowedMeasures: [],
    params: [
      { name: "maxHops", min: 1, max: 16, defaultValue: 4, doc: "Maximum entity hops (floor(maxHops))." },
      { name: "jumpRange", min: 0.5, max: 25, defaultValue: 6, doc: "Maximum distance per hop." },
    ],
    doc: "Arcs across nearby distinct targets up to floor(maxHops), emitting MATCH at each vertex.",
  },
  {
    name: "wave",
    allowedMeasures: [],
    params: [
      { name: "expandSpeed", min: 0.5, max: 60, defaultValue: 10, doc: "Radial wavefront speed." },
      { name: "maxRadius", min: 0.5, max: 30, defaultValue: 8, doc: "Terminal expansion radius." },
    ],
    doc: "Expanding radial shockfront emitting MATCH as entities cross the front and REST at maxRadius.",
  },

  // Reversible Persistent Fields & Modifiers (10)
  {
    name: "barrier",
    allowedMeasures: [],
    params: [
      { name: "strength", min: 1, max: 500, defaultValue: 40, doc: "Incoming flux absorption capacity." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible protective barrier absorbing incoming hazards in inLocus while sustained.",
  },
  {
    name: "attract",
    allowedMeasures: ["mana", "kinetic", "electric", "heat", "radiance"],
    params: [
      { name: "strength", min: 0.5, max: 200, defaultValue: 16, doc: "Inward acceleration magnitude." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible inward pull field drawing bodies toward the locus center.",
  },
  {
    name: "repel",
    allowedMeasures: ["mana", "kinetic", "electric", "heat", "radiance"],
    params: [
      { name: "strength", min: 0.5, max: 200, defaultValue: 16, doc: "Outward acceleration magnitude." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible outward push field driving bodies away from the locus center.",
  },
  {
    name: "vortex",
    allowedMeasures: [],
    params: [
      { name: "strength", min: 0.5, max: 200, defaultValue: 16, doc: "Swirl acceleration magnitude." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible tangential swirl field entraining bodies and particles around the locus.",
  },
  {
    name: "levitate",
    allowedMeasures: ["mana", "kinetic", "electric", "radiance"],
    params: [
      { name: "lift", min: 0.5, max: 100, defaultValue: 12, doc: "Upward counter-gravity lift acceleration." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible buoyant lift field counteracting gravity within inLocus.",
  },
  {
    name: "accelerate",
    allowedMeasures: ["mana", "electric", "kinetic", "radiance"],
    params: [
      { name: "factor", min: 1.05, max: 5, defaultValue: 1.6, doc: "Velocity amplification multiplier." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible haste field boosting entity and projectile speeds within inLocus.",
  },
  {
    name: "damp",
    allowedMeasures: [],
    params: [
      { name: "factor", min: 0.05, max: 0.95, defaultValue: 0.4, doc: "Retained speed fraction per second." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible viscous drag field slowing motion within inLocus.",
  },
  {
    name: "weaken",
    allowedMeasures: [],
    params: [
      { name: "factor", min: 1.05, max: 4, defaultValue: 1.5, doc: "Incoming vulnerability multiplier." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible fragility field amplifying incoming damage within inLocus.",
  },
  {
    name: "anchor",
    allowedMeasures: [],
    params: [
      { name: "strength", min: 0.5, max: 200, defaultValue: 25, doc: "Immobilization restoring force." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible spatial lock pinning entities near their position inside inLocus.",
  },
  {
    name: "cloak",
    allowedMeasures: [],
    params: [
      { name: "opacity", min: 0.1, max: 1, defaultValue: 0.25, doc: "Residual visibility factor." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible concealment field masking entities inside inLocus from hostile sensors.",
  },

  // Spatial Locus Shapers & Aiming Operators (8)
  {
    name: "area_polygon",
    allowedMeasures: [],
    params: [
      {
        name: "sides",
        min: 0,
        max: 32,
        defaultValue: 0,
        doc: "Polygon vertex count (floor(sides) < 3 or >= 16 forms a disk/sphere).",
      },
      { name: "radius", min: 0.2, max: 25, defaultValue: 3.0, doc: "Circumradius of the shaped region." },
    ],
    doc: "Shapes outLocus into a regular polygon (3=triangle, 4=square, 6=hexagon) or disk/sphere.",
  },
  {
    name: "area_cone",
    allowedMeasures: [],
    params: [
      { name: "angle", min: 0.1, max: 3.14159, defaultValue: 0.9, doc: "Cone half-angle in radians." },
      { name: "range", min: 0.5, max: 30, defaultValue: 7.0, doc: "Forward cone reach." },
    ],
    doc: "Shapes outLocus into a forward directional sector cone along the current heading.",
  },
  {
    name: "area_wall",
    allowedMeasures: [],
    params: [
      { name: "width", min: 0.5, max: 25, defaultValue: 5.0, doc: "Lateral wall span perpendicular to aim." },
      { name: "thickness", min: 0.2, max: 8, defaultValue: 1.0, doc: "Wall depth along aim direction." },
    ],
    doc: "Shapes outLocus into a transverse slab perpendicular to the incoming direction.",
  },
  {
    name: "area_ring",
    allowedMeasures: [],
    params: [
      { name: "innerRadius", min: 0.1, max: 20, defaultValue: 1.5, doc: "Inner hollow radius." },
      { name: "outerRadius", min: 0.3, max: 25, defaultValue: 4.0, doc: "Outer perimeter radius." },
    ],
    doc: "Shapes outLocus into an annular ring or hollow spherical shell.",
  },
  {
    name: "scatter",
    allowedMeasures: [],
    params: [
      { name: "count", min: 1, max: 16, defaultValue: 3, doc: "Number of emitted MATCH loci (floor(count))." },
      { name: "spreadAngle", min: -6.2832, max: 6.2832, defaultValue: 0.6, doc: "Total angular fan spread in radians." },
      { name: "forwardDist", min: 0, max: 20, defaultValue: 0, doc: "Forward offset before fanning out." },
    ],
    doc: "Fans out floor(count) directed MATCH loci across spreadAngle at forwardDist.",
  },
  {
    name: "raycast",
    allowedMeasures: [],
    params: [
      { name: "maxRange", min: 0.5, max: 60, defaultValue: 18, doc: "Maximum ray trace distance." },
    ],
    doc: "Casts an instant geometric ray along heading, emitting MATCH at hit or REST at maxRange.",
  },
  {
    name: "bind_caster",
    allowedMeasures: [],
    params: [],
    doc: "Rebinds outLocus directly to the caster's live entity position and orientation.",
  },
  {
    name: "bind_surface",
    allowedMeasures: [],
    params: [
      { name: "maxDrop", min: 0.5, max: 30, defaultValue: 12, doc: "Maximum vertical projection distance." },
    ],
    doc: "Projects outLocus downward onto the nearest supporting surface within maxDrop.",
  },

  // Spatial World Sensors (6)
  {
    name: "sense_entity",
    allowedMeasures: [],
    params: [
      { name: "minCount", min: 1, max: 16, defaultValue: 1, doc: "Minimum entities required (floor(minCount))." },
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Checks or waits up to timeout for at least floor(minCount) entities in inLocus (MATCH vs REST).",
  },
  {
    name: "sense_hostile",
    allowedMeasures: [],
    params: [
      { name: "minCount", min: 1, max: 16, defaultValue: 1, doc: "Minimum hostiles required (floor(minCount))." },
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Checks or seals up to timeout for at least floor(minCount) hostile targets in inLocus.",
  },
  {
    name: "sense_ally",
    allowedMeasures: [],
    params: [
      { name: "minCount", min: 1, max: 16, defaultValue: 1, doc: "Minimum allies required (floor(minCount))." },
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Checks or seals up to timeout for at least floor(minCount) allied entities in inLocus.",
  },
  {
    name: "sense_substance",
    allowedMeasures: [],
    params: [
      { name: "threshold", min: 0.01, max: 500, defaultValue: 1, doc: "Minimum detected quantity of incoming Measure." },
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Detects the node's incoming Measure in inLocus above threshold (MATCH on detection, REST on miss).",
  },
  {
    name: "sense_vitality",
    allowedMeasures: [],
    params: [
      { name: "hpRatio", min: 0.01, max: 1, defaultValue: 0.5, doc: "Normalized health ratio threshold." },
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Triggers MATCH when a target entity in inLocus is at or below hpRatio vitality.",
  },
  {
    name: "sense_motion",
    allowedMeasures: [],
    params: [
      { name: "minSpeed", min: 0.1, max: 100, defaultValue: 1.5, doc: "Minimum speed threshold." },
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Triggers MATCH when an entity or projectile in inLocus exceeds minSpeed.",
  },
];

/* --- Lexicon 3: ogmr.alchemy.v1 (imports physical, +10 Measures, +4 Concepts) --- */

const ALCHEMY_EXTRA_MEASURE_DOCS: readonly V1MeasureDoc[] = [
  measure("ice", "Frozen crystalline water bridging aqueous and cryogenic phases."),
  measure("wood", "Combustible organic timber usable for structures and fuel."),
  measure("metal", "Conductive high-hardness forged alloy."),
  measure("oil", "Viscous flammable hydrocarbon igniting rapidly into heat."),
  measure("lava", "Molten silicate rock radiating intense thermal flux."),
  measure("acid", "Corrosive reagent dissolving stone, metal, and cohesion."),
  measure("poison", "Bio-active toxin inflicting sustained biological damage."),
  measure("gunpowder", "Energetic granular propellant detonating into heat and kinetic blast."),
  measure("blood", "Vital biological fluid carrying organic resonance."),
  measure("slime", "Adhesive gelatinous reagent slowing movement and coating surfaces."),
];

const ALCHEMY_EXTRA_CONVERSION_DOCS: readonly V1ConversionDoc[] = [
  // From mana (10)
  conv("mana", "oil", 0.65, 0.25),
  conv("mana", "acid", 0.65, 0.25),
  conv("mana", "poison", 0.70, 0.22),
  conv("mana", "gunpowder", 0.60, 0.30),
  conv("mana", "wood", 0.65, 0.25),
  conv("mana", "slime", 0.70, 0.22),
  conv("mana", "metal", 0.55, 0.35),
  conv("mana", "lava", 0.60, 0.30),
  conv("mana", "ice", 0.72, 0.20),
  conv("mana", "blood", 0.55, 0.35),
  // Phase & chemical transductions (18)
  conv("water", "ice", 0.85, 0.10),
  conv("ice", "water", 0.85, 0.10),
  conv("ice", "frost", 0.75, 0.18),
  conv("frost", "ice", 0.75, 0.18),
  conv("stone", "lava", 0.70, 0.22),
  conv("lava", "stone", 0.70, 0.22),
  conv("lava", "heat", 0.85, 0.10),
  conv("heat", "lava", 0.60, 0.30),
  conv("stone", "metal", 0.65, 0.25),
  conv("wood", "heat", 0.75, 0.18),
  conv("oil", "heat", 0.82, 0.14),
  conv("gunpowder", "heat", 0.80, 0.15),
  conv("gunpowder", "kinetic", 0.80, 0.15),
  conv("acid", "damage", 0.88, 0.08),
  conv("poison", "damage", 0.82, 0.12),
  conv("water", "slime", 0.70, 0.22),
  conv("cohesion", "wood", 0.70, 0.22),
  conv("cohesion", "blood", 0.60, 0.30),
];

const ALCHEMY_EXTRA_CONCEPT_SPECS: readonly ConceptSpec[] = [
  {
    name: "imbue",
    allowedMeasures: ["oil", "water", "acid", "poison", "slime", "blood", "gunpowder", "lava", "ice"],
    params: [
      { name: "duration", min: 0.5, max: 30, defaultValue: 6, doc: "Stain or coating duration in seconds." },
    ],
    doc: "Coats entities or surfaces in inLocus with the incoming alchemical reagent for duration.",
  },
  {
    name: "catalyze",
    allowedMeasures: ["heat", "electric", "acid", "mana", "radiance", "gunpowder"],
    params: [
      { name: "boost", min: 0.5, max: 10, defaultValue: 2, doc: "Reaction acceleration multiplier." },
    ],
    doc: "Accelerates chemical, thermal, or explosive reactions among reagents present in inLocus.",
  },
  {
    name: "distill",
    allowedMeasures: ["water", "oil", "acid", "poison", "slime", "blood"],
    params: [
      { name: "purity", min: 0.1, max: 5, defaultValue: 1.5, doc: "Refinement concentration factor." },
    ],
    doc: "Extracts and concentrates liquid reagent matching the incoming Measure from inLocus.",
  },
  {
    name: "alloy",
    allowedMeasures: ["stone", "metal", "wood", "ice", "lava"],
    params: [
      { name: "temper", min: 0.5, max: 10, defaultValue: 2, doc: "Structural tempering hardness multiplier." },
    ],
    doc: "Fuses and tempers solid matter in inLocus into hardened composite structures.",
  },
];

/* --- Lexicon 4: ogmr.social.v1 (imports core, 12 Measures, +19 Concepts) --- */

const SOCIAL_MEASURE_DOCS: readonly V1MeasureDoc[] = [
  measure("attention", "Public salience and focus directed toward a speaker or event."),
  measure("trust", "Interpersonal confidence enabling cooperation and pacts."),
  measure("distrust", "Suspicion eroding alliances and blocking legitimacy."),
  measure("rumor", "Unverified narrative spreading rapidly along social links."),
  measure("reputation", "Standing earned through credible speech and action."),
  measure("scandal", "Damaging exposure converting salience into distrust and grievance."),
  measure("influence", "Political leverage over civic decisions and attention."),
  measure("fear", "Collective dread suppressing dissent or triggering panic."),
  measure("morale", "Shared resolve sustaining civic and factional action."),
  measure("legitimacy", "Recognized authority to govern and arbitrate."),
  measure("solidarity", "Horizontal cohesion binding allies together."),
  measure("grievance", "Accumulated resentment fueling mobilization or polarization."),
];

const SOCIAL_CONVERSION_DOCS: readonly V1ConversionDoc[] = [
  conv("attention", "rumor", 0.85, 0.12),
  conv("attention", "influence", 0.70, 0.22),
  conv("attention", "reputation", 0.65, 0.25),
  conv("attention", "fear", 0.65, 0.25),
  conv("rumor", "scandal", 0.80, 0.15),
  conv("rumor", "fear", 0.75, 0.18),
  conv("rumor", "distrust", 0.75, 0.18),
  conv("scandal", "distrust", 0.88, 0.08),
  conv("scandal", "grievance", 0.80, 0.15),
  conv("fear", "distrust", 0.75, 0.18),
  conv("fear", "grievance", 0.70, 0.22),
  conv("reputation", "influence", 0.85, 0.10),
  conv("reputation", "trust", 0.80, 0.15),
  conv("reputation", "legitimacy", 0.78, 0.15),
  conv("trust", "solidarity", 0.85, 0.10),
  conv("trust", "morale", 0.80, 0.15),
  conv("trust", "legitimacy", 0.75, 0.18),
  conv("influence", "legitimacy", 0.75, 0.18),
  conv("influence", "attention", 0.72, 0.22),
  conv("solidarity", "morale", 0.85, 0.10),
  conv("legitimacy", "morale", 0.75, 0.18),
  conv("grievance", "fear", 0.65, 0.25),
];

const SOCIAL_CONCEPT_SPECS: readonly ConceptSpec[] = [
  {
    name: "express",
    allowedMeasures: [],
    params: [
      { name: "rate", min: 0, max: 500, defaultValue: 0, doc: "Delivery rate (0 = immediate full expression)." },
    ],
    doc: "Applies the incoming social Measure directly to actors addressed by inLocus.",
  },
  {
    name: "propagate",
    allowedMeasures: [],
    params: [
      { name: "maxHops", min: 1, max: 12, defaultValue: 4, doc: "Maximum graph hops (floor(maxHops))." },
      { name: "minTrust", min: 0, max: 1, defaultValue: 0.2, doc: "Minimum edge trust required to traverse." },
      { name: "hopDelay", min: 0.05, max: 5, defaultValue: 0.35, doc: "Delay per social hop in seconds." },
    ],
    doc: "Propagates across trusted social edges up to floor(maxHops), emitting MATCH at each reached actor.",
  },
  {
    name: "debate",
    allowedMeasures: ["legitimacy", "reputation", "trust", "influence", "morale"],
    params: [
      { name: "pressure", min: 0.1, max: 100, defaultValue: 12, doc: "Rhetorical persuasion pressure." },
    ],
    doc: "Contests civic standing in inLocus, shifting credibility and alignment under rhetorical pressure.",
  },
  {
    name: "leak",
    allowedMeasures: ["rumor", "scandal", "fear", "grievance", "distrust"],
    params: [
      { name: "virality", min: 0.1, max: 10, defaultValue: 2, doc: "Disclosure amplification factor." },
    ],
    doc: "Releases covert information into inLocus, spiking rumor, scandal, or unrest.",
  },
  {
    name: "mobilize",
    allowedMeasures: ["morale", "solidarity", "fear", "grievance", "legitimacy"],
    params: [
      { name: "threshold", min: 1, max: 200, defaultValue: 20, doc: "Commitment threshold to rally actors." },
    ],
    doc: "Converts accumulated civic energy into collective action when actors pass threshold.",
  },
  {
    name: "censor",
    allowedMeasures: ["influence", "legitimacy", "fear"],
    params: [
      { name: "strength", min: 0.1, max: 100, defaultValue: 15, doc: "Suppression strength against outbound rumors." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible suppression field dampening hostile propagation through inLocus.",
  },
  {
    name: "amplify",
    allowedMeasures: ["attention", "influence", "reputation", "rumor"],
    params: [
      { name: "gain", min: 1.05, max: 5, defaultValue: 1.6, doc: "Signal amplification multiplier." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible megaphone field magnifying social broadcasts through inLocus.",
  },
  {
    name: "forge_pact",
    allowedMeasures: ["trust", "solidarity", "legitimacy", "influence"],
    params: [
      { name: "strength", min: 0.05, max: 1, defaultValue: 0.35, doc: "Trust bond uplift strength." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible alliance bond reinforcing trust edges within inLocus.",
  },
  {
    name: "ostracize",
    allowedMeasures: ["scandal", "distrust", "fear", "influence"],
    params: [
      { name: "strength", min: 0.05, max: 1, defaultValue: 0.35, doc: "Isolation severity." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible exclusion field attenuating incoming and outgoing ties of actors in inLocus.",
  },
  {
    name: "polarize",
    allowedMeasures: ["grievance", "fear", "rumor", "solidarity"],
    params: [
      { name: "strength", min: 0.05, max: 1, defaultValue: 0.35, doc: "Factional cleavage strength." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible schism field strengthening intra-faction ties while eroding cross-faction bridges.",
  },
  {
    name: "scope_neighbors",
    allowedMeasures: [],
    params: [
      { name: "depth", min: 1, max: 4, defaultValue: 1, doc: "Neighborhood radius in graph hops (floor(depth))." },
    ],
    doc: "Shapes outLocus to the k-hop neighborhood around the current social actors.",
  },
  {
    name: "scope_faction",
    allowedMeasures: [],
    params: [],
    doc: "Shapes outLocus to all members sharing the current actor's faction.",
  },
  {
    name: "scope_rivals",
    allowedMeasures: [],
    params: [],
    doc: "Shapes outLocus to rival faction actors opposing the current locus.",
  },
  {
    name: "scope_city",
    allowedMeasures: [],
    params: [],
    doc: "Shapes outLocus to the entire civic assembly.",
  },
  {
    name: "scope_bridge",
    allowedMeasures: [],
    params: [],
    doc: "Shapes outLocus to high-betweenness broker actors bridging distinct factions.",
  },
  {
    name: "bind_speaker",
    allowedMeasures: [],
    params: [],
    doc: "Rebinds outLocus to the originating speaker.",
  },
  {
    name: "sense_measure",
    allowedMeasures: [],
    params: [
      { name: "threshold", min: 0.5, max: 200, defaultValue: 10, doc: "Required level of incoming Measure." },
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Detects whether actors in inLocus carry the incoming social Measure above threshold.",
  },
  {
    name: "sense_leader",
    allowedMeasures: [],
    params: [
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Detects faction leaders or high-authority actors inside inLocus.",
  },
  {
    name: "sense_swing",
    allowedMeasures: [],
    params: [
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Detects undecided or volatile swing actors inside inLocus.",
  },
];

/* --- Lexicon 5: ogmr.occult.v1 (imports core, 12 Measures, +22 Concepts) --- */

const OCCULT_MEASURE_DOCS: readonly V1MeasureDoc[] = [
  measure("spirit", "Animating spectral essence mediating occult rites."),
  measure("vitality", "Living somatic essence powering life and sacrifice."),
  measure("blood", "Lineage-bound sanguine medium linking kin and oaths."),
  measure("resonance", "Sympathetic harmonic coupling across ritual ties."),
  measure("omen", "Divinatory portent foreshadowing fate and dread."),
  measure("corruption", "Entropic taint degrading wards and vitality."),
  measure("faith", "Devotional conviction sanctifying wards and purges."),
  measure("aether", "Subtle astral medium conducting sight and veils."),
  measure("hex", "Targeted malediction propagating along curse ties."),
  measure("dread", "Numinal terror destabilizing spirit and summoning abyssal forces."),
  measure("memory", "Inscribed psychic echo anchoring true names and omens."),
  measure("vow", "Binding metaphysical oath enforcing reciprocal obligations."),
];

const OCCULT_CONVERSION_DOCS: readonly V1ConversionDoc[] = [
  conv("vitality", "blood", 0.90, 0.08),
  conv("blood", "spirit", 0.85, 0.12),
  conv("blood", "resonance", 0.80, 0.15),
  conv("blood", "hex", 0.85, 0.12),
  conv("blood", "corruption", 0.82, 0.14),
  conv("spirit", "aether", 0.85, 0.10),
  conv("spirit", "resonance", 0.85, 0.12),
  conv("spirit", "omen", 0.78, 0.16),
  conv("spirit", "faith", 0.75, 0.18),
  conv("spirit", "memory", 0.75, 0.18),
  conv("aether", "resonance", 0.88, 0.08),
  conv("aether", "omen", 0.82, 0.14),
  conv("faith", "spirit", 0.76, 0.18),
  conv("faith", "vow", 0.85, 0.12),
  conv("faith", "vitality", 0.68, 0.25),
  conv("vow", "resonance", 0.82, 0.12),
  conv("vow", "spirit", 0.78, 0.16),
  conv("memory", "omen", 0.80, 0.15),
  conv("memory", "resonance", 0.78, 0.15),
  conv("omen", "dread", 0.80, 0.15),
  conv("omen", "hex", 0.72, 0.20),
  conv("hex", "corruption", 0.85, 0.12),
  conv("hex", "dread", 0.82, 0.14),
  conv("corruption", "dread", 0.85, 0.12),
  conv("dread", "hex", 0.68, 0.22),
];

const OCCULT_CONCEPT_SPECS: readonly ConceptSpec[] = [
  {
    name: "channel",
    allowedMeasures: [],
    params: [
      { name: "rate", min: 0, max: 500, defaultValue: 0, doc: "Channeling rate (0 = immediate full discharge)." },
    ],
    doc: "Channels the incoming occult Measure directly into entities addressed by inLocus.",
  },
  {
    name: "purge",
    allowedMeasures: ["faith", "spirit", "aether", "vow"],
    params: [
      { name: "strength", min: 0.1, max: 100, defaultValue: 12, doc: "Cleansing potency against corruption and hexes." },
    ],
    doc: "Cleanses corruption, hexes, and active maledictions from inLocus.",
  },
  {
    name: "mark_true_name",
    allowedMeasures: ["spirit", "blood", "memory", "omen", "aether"],
    params: [
      { name: "strength", min: 0.1, max: 100, defaultValue: 12, doc: "Sympathetic inscription strength." },
    ],
    doc: "Inscribes a true-name resonance mark establishing direct sympathetic targeting.",
  },
  {
    name: "transfuse",
    allowedMeasures: ["blood", "vitality", "spirit", "corruption", "memory"],
    params: [
      { name: "ratio", min: 0.1, max: 1, defaultValue: 0.5, doc: "Fraction transferred between bound entities." },
    ],
    doc: "Transfers vital or psychic essence along a sympathetic link at the specified ratio.",
  },
  {
    name: "sever_tie",
    allowedMeasures: ["faith", "spirit", "aether", "hex", "blood"],
    params: [
      { name: "strength", min: 0.1, max: 100, defaultValue: 15, doc: "Severance potency against occult ties." },
    ],
    doc: "Cuts bloodline, covenant, resonance, or curse ties anchored in inLocus.",
  },
  {
    name: "walk_bloodline",
    allowedMeasures: [],
    params: [
      { name: "maxHops", min: 1, max: 10, defaultValue: 4, doc: "Maximum lineage hops (floor(maxHops))." },
      { name: "hopDelay", min: 0.05, max: 5, defaultValue: 0.35, doc: "Delay per hop in seconds." },
    ],
    doc: "Traverses bloodline edges up to floor(maxHops), emitting MATCH at each reached kin.",
  },
  {
    name: "walk_covenant",
    allowedMeasures: [],
    params: [
      { name: "maxHops", min: 1, max: 10, defaultValue: 4, doc: "Maximum covenant hops (floor(maxHops))." },
      { name: "hopDelay", min: 0.05, max: 5, defaultValue: 0.35, doc: "Delay per hop in seconds." },
    ],
    doc: "Traverses sworn covenant ties up to floor(maxHops), emitting MATCH at each signatory.",
  },
  {
    name: "walk_resonance",
    allowedMeasures: [],
    params: [
      { name: "maxHops", min: 1, max: 10, defaultValue: 4, doc: "Maximum resonance hops (floor(maxHops))." },
      { name: "hopDelay", min: 0.05, max: 5, defaultValue: 0.35, doc: "Delay per hop in seconds." },
    ],
    doc: "Traverses sympathetic resonance links up to floor(maxHops), emitting MATCH at each vessel.",
  },
  {
    name: "walk_curse",
    allowedMeasures: [],
    params: [
      { name: "maxHops", min: 1, max: 10, defaultValue: 4, doc: "Maximum curse hops (floor(maxHops))." },
      { name: "hopDelay", min: 0.05, max: 5, defaultValue: 0.35, doc: "Delay per hop in seconds." },
    ],
    doc: "Traverses malediction edges up to floor(maxHops), emitting MATCH at each afflicted target.",
  },
  {
    name: "ward",
    allowedMeasures: ["spirit", "faith", "blood", "aether", "vow", "hex"],
    params: [
      { name: "strength", min: 1, max: 500, defaultValue: 40, doc: "Protective ward absorption capacity." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 10, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible ritual ward intercepting hostile occult flux targeting inLocus.",
  },
  {
    name: "veil",
    allowedMeasures: ["omen", "aether", "memory", "dread", "spirit"],
    params: [
      { name: "strength", min: 1, max: 200, defaultValue: 25, doc: "Divination concealment rating." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversible astral shroud hiding entities in inLocus from divination below strength.",
  },
  {
    name: "summon",
    allowedMeasures: ["spirit", "blood", "vitality", "dread", "faith", "aether"],
    params: [
      { name: "power", min: 1, max: 200, defaultValue: 30, doc: "Manifested entity potency." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 12, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversibly binds a summoned presence into inLocus for as long as upkeep is supplied.",
  },
  {
    name: "bind_vow",
    allowedMeasures: ["vow", "faith", "blood", "spirit", "hex"],
    params: [
      { name: "strength", min: 0.1, max: 1, defaultValue: 0.5, doc: "Oath binding coupling factor." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversibly establishes a sworn metaphysical covenant between actors in inLocus.",
  },
  {
    name: "consecrate",
    allowedMeasures: ["faith", "spirit", "aether", "corruption", "blood"],
    params: [
      { name: "strength", min: 0.1, max: 5, defaultValue: 1.5, doc: "Sanctum resonance amplification multiplier." },
      { name: "upkeep", min: 0.5, max: 200, defaultValue: 8, doc: "Sustained upkeep per second." },
    ],
    doc: "Reversibly attunes a sanctum in inLocus to amplify aligned occult measures.",
  },
  {
    name: "scope_sanctum",
    allowedMeasures: [],
    params: [],
    doc: "Shapes outLocus to all entities and relics within the current sanctum.",
  },
  {
    name: "scope_bloodline",
    allowedMeasures: [],
    params: [],
    doc: "Shapes outLocus to kin connected by bloodline to the current locus.",
  },
  {
    name: "scope_covenant",
    allowedMeasures: [],
    params: [],
    doc: "Shapes outLocus to signatories bound by covenant to the current locus.",
  },
  {
    name: "scope_relic",
    allowedMeasures: [],
    params: [],
    doc: "Shapes outLocus to consecrated relics resonant with the current locus.",
  },
  {
    name: "bind_ritualist",
    allowedMeasures: [],
    params: [],
    doc: "Rebinds outLocus directly to the presiding ritualist.",
  },
  {
    name: "divine_entity",
    allowedMeasures: [],
    params: [
      { name: "pierce", min: 0, max: 200, defaultValue: 20, doc: "Veil-piercing divinatory acuity." },
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Scrys entities in inLocus whose veil strength does not exceed pierce (MATCH vs REST).",
  },
  {
    name: "divine_measure",
    allowedMeasures: [],
    params: [
      { name: "threshold", min: 0.5, max: 200, defaultValue: 10, doc: "Minimum level of incoming Measure." },
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Detects whether targets in inLocus carry the incoming occult Measure above threshold.",
  },
  {
    name: "divine_tie",
    allowedMeasures: [],
    params: [
      { name: "timeout", min: 0, max: 30, defaultValue: 0, doc: "Wait duration in seconds (0 = instant check)." },
    ],
    doc: "Detects active bloodline, covenant, resonance, or curse ties anchored in inLocus.",
  },
];

/* ========================================================================= */
/* 3. Canonical V1LexiconDoc Registry, Defaults & Discrete-Count Metadata    */
/* ========================================================================= */

const ALL_CONCEPT_SPECS: readonly ConceptSpec[] = [
  ...CORE_CONCEPT_SPECS,
  ...PHYSICAL_CONCEPT_SPECS,
  ...ALCHEMY_EXTRA_CONCEPT_SPECS,
  ...SOCIAL_CONCEPT_SPECS,
  ...OCCULT_CONCEPT_SPECS,
];

const CONCEPT_SPEC_BY_NAME: ReadonlyMap<string, ConceptSpec> = new Map(
  ALL_CONCEPT_SPECS.map((spec) => [spec.name, spec]),
);

export const LEXICON_DOCS: Readonly<Record<LexiconId, V1LexiconDoc>> = Object.freeze({
  "ogmr.core.v1": Object.freeze({
    format: "ogmr-lexicon/1.0.0",
    id: CORE_LEXICON_ID,
    doc: "Domain-agnostic OGMR core timing, sealing, and echo concepts shared via LexiconBuilder.import().",
    imports: [],
    measures: [],
    conversions: [],
    concepts: CORE_CONCEPT_SPECS.map(toConceptDoc),
  }),
  "ogmr.physical.v1": Object.freeze({
    format: "ogmr-lexicon/1.0.0",
    id: PHYSICAL_LEXICON_ID,
    doc: "Spatial kinematics, elemental thermodynamics, reversible fields, locus shapers, and world sensors.",
    imports: [CORE_LEXICON_ID],
    measures: [...PHYSICAL_MEASURE_DOCS],
    conversions: [...PHYSICAL_CONVERSION_DOCS],
    concepts: PHYSICAL_CONCEPT_SPECS.map(toConceptDoc),
  }),
  "ogmr.alchemy.v1": Object.freeze({
    format: "ogmr-lexicon/1.0.0",
    id: ALCHEMY_LEXICON_ID,
    doc: "Alchemical reagents, phase transductions, coatings, catalysis, distillation, and alloying.",
    imports: [PHYSICAL_LEXICON_ID],
    measures: [...ALCHEMY_EXTRA_MEASURE_DOCS],
    conversions: [...ALCHEMY_EXTRA_CONVERSION_DOCS],
    concepts: ALCHEMY_EXTRA_CONCEPT_SPECS.map(toConceptDoc),
  }),
  "ogmr.social.v1": Object.freeze({
    format: "ogmr-lexicon/1.0.0",
    id: SOCIAL_LEXICON_ID,
    doc: "0D civic graph lexicon covering attention, trust, rumor, scandal, rhetoric, mobilization, and social scopes.",
    imports: [CORE_LEXICON_ID],
    measures: [...SOCIAL_MEASURE_DOCS],
    conversions: [...SOCIAL_CONVERSION_DOCS],
    concepts: SOCIAL_CONCEPT_SPECS.map(toConceptDoc),
  }),
  "ogmr.occult.v1": Object.freeze({
    format: "ogmr-lexicon/1.0.0",
    id: OCCULT_LEXICON_ID,
    doc: "0D occult ritual lexicon covering spirit, blood, vows, wards, veils, sympathetic walks, and divination.",
    imports: [CORE_LEXICON_ID],
    measures: [...OCCULT_MEASURE_DOCS],
    conversions: [...OCCULT_CONVERSION_DOCS],
    concepts: OCCULT_CONCEPT_SPECS.map(toConceptDoc),
  }),
});

function buildConceptDefaultsMap(): Readonly<Record<string, Readonly<Record<string, number>>>> {
  const out: Record<string, Readonly<Record<string, number>>> = {};
  for (const spec of ALL_CONCEPT_SPECS) {
    const defaults: Record<string, number> = {};
    for (const p of spec.params) {
      defaults[p.name] = p.defaultValue;
    }
    out[spec.name] = Object.freeze(defaults);
  }
  return Object.freeze(out);
}

/** Clean default named parameter maps for every concept across all 5 lexicons. */
export const CONCEPT_DEFAULTS: Readonly<Record<string, Readonly<Record<string, number>>>> =
  buildConceptDefaultsMap();

/**
 * Scalar parameters representing natural `Math.floor(param)` mathematical counts
 * (polygon sides, burst/echo/scatter counts, bounce/pierce counts, graph hops/depth,
 * and minimum entity counts). Zero arbitrary enum mode-dispatch switches exist.
 */
export const DISCRETE_FLOOR_PARAMS: Readonly<Record<string, readonly string[]>> = Object.freeze({
  pulse_repeat: Object.freeze(["count"]),
  split_echo: Object.freeze(["count"]),
  projectile: Object.freeze(["bounce", "pierce"]),
  chain: Object.freeze(["maxHops"]),
  area_polygon: Object.freeze(["sides"]),
  scatter: Object.freeze(["count"]),
  sense_entity: Object.freeze(["minCount"]),
  sense_hostile: Object.freeze(["minCount"]),
  sense_ally: Object.freeze(["minCount"]),
  propagate: Object.freeze(["maxHops"]),
  scope_neighbors: Object.freeze(["depth"]),
  walk_bloodline: Object.freeze(["maxHops"]),
  walk_covenant: Object.freeze(["maxHops"]),
  walk_resonance: Object.freeze(["maxHops"]),
  walk_curse: Object.freeze(["maxHops"]),
});

/* ========================================================================= */
/* 4. Clamped Typed Parameter Builders                                       */
/* ========================================================================= */

function clampParam(value: number | undefined, spec: ParamMeta): number {
  const raw = value !== undefined && Number.isFinite(value) ? value : spec.defaultValue;
  if (raw < spec.min) return spec.min;
  if (raw > spec.max) return spec.max;
  return Object.is(raw, -0) ? 0 : raw;
}

/**
 * Builds a complete, range-clamped named parameter record for any registered concept.
 * Unknown concept names pass through provided finite overrides unchanged so negative
 * validation fixtures remain expressible.
 */
export function conceptParams(
  concept: string,
  overrides?: Readonly<Record<string, number | undefined>>,
): Record<string, number> {
  const spec = CONCEPT_SPEC_BY_NAME.get(concept);
  if (!spec) {
    const passthrough: Record<string, number> = {};
    if (overrides) {
      for (const [k, v] of Object.entries(overrides)) {
        if (v !== undefined && Number.isFinite(v)) passthrough[k] = v;
      }
    }
    return passthrough;
  }
  const out: Record<string, number> = {};
  for (const p of spec.params) {
    out[p.name] = clampParam(overrides?.[p.name], p);
  }
  return out;
}

export function getConceptParamSpecs(concept: string): readonly V1ParamRangeDoc[] {
  const spec = CONCEPT_SPEC_BY_NAME.get(concept);
  if (!spec) return [];
  return spec.params.map((p) => ({ name: p.name, min: p.min, max: p.max }));
}

export function getConceptAllowedMeasures(concept: string): readonly string[] {
  return CONCEPT_SPEC_BY_NAME.get(concept)?.allowedMeasures ?? [];
}

// --- Core Param Builders ---

export interface HoldParamInput {
  duration?: number;
}
export function holdParams(input?: HoldParamInput): Record<string, number> {
  return conceptParams("hold", input as Readonly<Record<string, number | undefined>>);
}

export interface PulseRepeatParamInput {
  count?: number;
  interval?: number;
}
export function pulseRepeatParams(input?: PulseRepeatParamInput): Record<string, number> {
  return conceptParams("pulse_repeat", input as Readonly<Record<string, number | undefined>>);
}

export interface SplitEchoParamInput {
  count?: number;
  decay?: number;
}
export function splitEchoParams(input?: SplitEchoParamInput): Record<string, number> {
  return conceptParams("split_echo", input as Readonly<Record<string, number | undefined>>);
}

// --- Physical Action & Kinematics Param Builders ---

export interface RateParamInput {
  rate?: number;
}
export function manifestParams(input?: RateParamInput): Record<string, number> {
  return conceptParams("manifest", input as Readonly<Record<string, number | undefined>>);
}
export function transmuteParams(input?: RateParamInput): Record<string, number> {
  return conceptParams("transmute", input as Readonly<Record<string, number | undefined>>);
}
export function excavateParams(input?: { hardness?: number }): Record<string, number> {
  return conceptParams("excavate", input);
}
export function dispelParams(input?: { strength?: number }): Record<string, number> {
  return conceptParams("dispel", input);
}
export function teleportParams(input?: { maxRange?: number }): Record<string, number> {
  return conceptParams("teleport", input);
}
export function swapParams(input?: { maxRange?: number }): Record<string, number> {
  return conceptParams("swap", input);
}
export function tetherParams(input?: {
  stiffness?: number;
  maxLength?: number;
  upkeep?: number;
}): Record<string, number> {
  return conceptParams("tether", input);
}
export function launchParams(input?: { impulseScale?: number }): Record<string, number> {
  return conceptParams("launch", input);
}

// --- Delivery & Trajectory Param Builders ---

export interface ProjectileParamInput {
  speed?: number;
  gravity?: number;
  bounce?: number;
  pierce?: number;
  homing?: number;
  radius?: number;
  lifetime?: number;
}
export function projectileParams(input?: ProjectileParamInput): Record<string, number> {
  return conceptParams("projectile", input as Readonly<Record<string, number | undefined>>);
}

export interface BoomerangParamInput {
  speed?: number;
  returnDist?: number;
  radius?: number;
}
export function boomerangParams(input?: BoomerangParamInput): Record<string, number> {
  return conceptParams("boomerang", input as Readonly<Record<string, number | undefined>>);
}

export interface OrbitParamInput {
  radius?: number;
  angularSpeed?: number;
  phaseOffset?: number;
  duration?: number;
}
export function orbitParams(input?: OrbitParamInput): Record<string, number> {
  return conceptParams("orbit", input as Readonly<Record<string, number | undefined>>);
}

export interface ChainParamInput {
  maxHops?: number;
  jumpRange?: number;
}
export function chainParams(input?: ChainParamInput): Record<string, number> {
  return conceptParams("chain", input as Readonly<Record<string, number | undefined>>);
}

export interface WaveParamInput {
  expandSpeed?: number;
  maxRadius?: number;
}
export function waveParams(input?: WaveParamInput): Record<string, number> {
  return conceptParams("wave", input as Readonly<Record<string, number | undefined>>);
}

// --- Persistent Field & Modifier Param Builders ---

export interface BarrierParamInput {
  strength?: number;
  upkeep?: number;
}
export function barrierParams(input?: BarrierParamInput): Record<string, number> {
  return conceptParams("barrier", input as Readonly<Record<string, number | undefined>>);
}

export interface StrengthUpkeepParamInput {
  strength?: number;
  upkeep?: number;
}
export function attractParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("attract", input as Readonly<Record<string, number | undefined>>);
}
export function repelParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("repel", input as Readonly<Record<string, number | undefined>>);
}
export function vortexParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("vortex", input as Readonly<Record<string, number | undefined>>);
}
export function anchorParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("anchor", input as Readonly<Record<string, number | undefined>>);
}
export function levitateParams(input?: { lift?: number; upkeep?: number }): Record<string, number> {
  return conceptParams("levitate", input);
}
export function accelerateParams(input?: { factor?: number; upkeep?: number }): Record<string, number> {
  return conceptParams("accelerate", input);
}
export function dampParams(input?: { factor?: number; upkeep?: number }): Record<string, number> {
  return conceptParams("damp", input);
}
export function weakenParams(input?: { factor?: number; upkeep?: number }): Record<string, number> {
  return conceptParams("weaken", input);
}
export function cloakParams(input?: { opacity?: number; upkeep?: number }): Record<string, number> {
  return conceptParams("cloak", input);
}

// --- Spatial Shaper & Aiming Param Builders ---

export interface AreaPolygonParamInput {
  sides?: number;
  radius?: number;
}
export function areaPolygonParams(input?: AreaPolygonParamInput): Record<string, number> {
  return conceptParams("area_polygon", input as Readonly<Record<string, number | undefined>>);
}

export interface AreaConeParamInput {
  angle?: number;
  range?: number;
}
export function areaConeParams(input?: AreaConeParamInput): Record<string, number> {
  return conceptParams("area_cone", input as Readonly<Record<string, number | undefined>>);
}

export interface AreaWallParamInput {
  width?: number;
  thickness?: number;
}
export function areaWallParams(input?: AreaWallParamInput): Record<string, number> {
  return conceptParams("area_wall", input as Readonly<Record<string, number | undefined>>);
}

export interface AreaRingParamInput {
  innerRadius?: number;
  outerRadius?: number;
}
export function areaRingParams(input?: AreaRingParamInput): Record<string, number> {
  return conceptParams("area_ring", input as Readonly<Record<string, number | undefined>>);
}

export interface ScatterParamInput {
  count?: number;
  spreadAngle?: number;
  forwardDist?: number;
}
export function scatterParams(input?: ScatterParamInput): Record<string, number> {
  return conceptParams("scatter", input as Readonly<Record<string, number | undefined>>);
}

export function raycastParams(input?: { maxRange?: number }): Record<string, number> {
  return conceptParams("raycast", input);
}
export function bindSurfaceParams(input?: { maxDrop?: number }): Record<string, number> {
  return conceptParams("bind_surface", input);
}

// --- Spatial Sensor Param Builders ---

export interface SenseCountParamInput {
  minCount?: number;
  timeout?: number;
}
export function senseEntityParams(input?: SenseCountParamInput): Record<string, number> {
  return conceptParams("sense_entity", input as Readonly<Record<string, number | undefined>>);
}
export function senseHostileParams(input?: SenseCountParamInput): Record<string, number> {
  return conceptParams("sense_hostile", input as Readonly<Record<string, number | undefined>>);
}
export function senseAllyParams(input?: SenseCountParamInput): Record<string, number> {
  return conceptParams("sense_ally", input as Readonly<Record<string, number | undefined>>);
}
export function senseSubstanceParams(input?: {
  threshold?: number;
  timeout?: number;
}): Record<string, number> {
  return conceptParams("sense_substance", input);
}
export function senseVitalityParams(input?: {
  hpRatio?: number;
  timeout?: number;
}): Record<string, number> {
  return conceptParams("sense_vitality", input);
}
export function senseMotionParams(input?: {
  minSpeed?: number;
  timeout?: number;
}): Record<string, number> {
  return conceptParams("sense_motion", input);
}

// --- Alchemy Param Builders ---

export function imbueParams(input?: { duration?: number }): Record<string, number> {
  return conceptParams("imbue", input);
}
export function catalyzeParams(input?: { boost?: number }): Record<string, number> {
  return conceptParams("catalyze", input);
}
export function distillParams(input?: { purity?: number }): Record<string, number> {
  return conceptParams("distill", input);
}
export function alloyParams(input?: { temper?: number }): Record<string, number> {
  return conceptParams("alloy", input);
}

// --- Social Param Builders ---

export function expressParams(input?: RateParamInput): Record<string, number> {
  return conceptParams("express", input as Readonly<Record<string, number | undefined>>);
}

export interface PropagateParamInput {
  maxHops?: number;
  minTrust?: number;
  hopDelay?: number;
}
export function propagateParams(input?: PropagateParamInput): Record<string, number> {
  return conceptParams("propagate", input as Readonly<Record<string, number | undefined>>);
}

export function debateParams(input?: { pressure?: number }): Record<string, number> {
  return conceptParams("debate", input);
}
export function leakParams(input?: { virality?: number }): Record<string, number> {
  return conceptParams("leak", input);
}
export function mobilizeParams(input?: { threshold?: number }): Record<string, number> {
  return conceptParams("mobilize", input);
}
export function censorParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("censor", input as Readonly<Record<string, number | undefined>>);
}
export function amplifyParams(input?: { gain?: number; upkeep?: number }): Record<string, number> {
  return conceptParams("amplify", input);
}
export function forgePactParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("forge_pact", input as Readonly<Record<string, number | undefined>>);
}
export function ostracizeParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("ostracize", input as Readonly<Record<string, number | undefined>>);
}
export function polarizeParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("polarize", input as Readonly<Record<string, number | undefined>>);
}
export function scopeNeighborsParams(input?: { depth?: number }): Record<string, number> {
  return conceptParams("scope_neighbors", input);
}
export function senseMeasureParams(input?: {
  threshold?: number;
  timeout?: number;
}): Record<string, number> {
  return conceptParams("sense_measure", input);
}

// --- Occult Param Builders ---

export function channelParams(input?: RateParamInput): Record<string, number> {
  return conceptParams("channel", input as Readonly<Record<string, number | undefined>>);
}

export interface WalkParamInput {
  maxHops?: number;
  hopDelay?: number;
}
export function walkParams(input?: WalkParamInput): Record<string, number> {
  return conceptParams("walk_bloodline", input as Readonly<Record<string, number | undefined>>);
}
export function purgeParams(input?: { strength?: number }): Record<string, number> {
  return conceptParams("purge", input);
}
export function markTrueNameParams(input?: { strength?: number }): Record<string, number> {
  return conceptParams("mark_true_name", input);
}
export function transfuseParams(input?: { ratio?: number }): Record<string, number> {
  return conceptParams("transfuse", input);
}
export function severTieParams(input?: { strength?: number }): Record<string, number> {
  return conceptParams("sever_tie", input);
}
export function wardParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("ward", input as Readonly<Record<string, number | undefined>>);
}
export function veilParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("veil", input as Readonly<Record<string, number | undefined>>);
}
export function summonParams(input?: { power?: number; upkeep?: number }): Record<string, number> {
  return conceptParams("summon", input);
}
export function bindVowParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("bind_vow", input as Readonly<Record<string, number | undefined>>);
}
export function consecrateParams(input?: StrengthUpkeepParamInput): Record<string, number> {
  return conceptParams("consecrate", input as Readonly<Record<string, number | undefined>>);
}
export function divineEntityParams(input?: {
  pierce?: number;
  timeout?: number;
}): Record<string, number> {
  return conceptParams("divine_entity", input);
}
export function divineMeasureParams(input?: {
  threshold?: number;
  timeout?: number;
}): Record<string, number> {
  return conceptParams("divine_measure", input);
}
export function timeoutParams(input?: { timeout?: number }): Record<string, number> {
  return conceptParams("divine_tie", input);
}

/* ========================================================================= */
/* 5. Native Multi-Lexicon Compilation (`LexiconBuilder.import()`)           */
/* ========================================================================= */

export interface CompiledLexicon {
  readonly id: LexiconId;
  readonly doc: V1LexiconDoc;
  readonly lexicon: Lexicon;
  readonly measures: Record<string, MeasureId>;
  readonly measureNames: Map<MeasureId, string>;
  readonly concepts: Record<string, ConceptId>;
  readonly conceptNames: Map<ConceptId, string>;
  readonly conceptDefaults: Record<string, Record<string, number>>;
  dispose(): void;
  [Symbol.dispose]?(): void;
}

export interface CompiledLexiconRegistry {
  readonly core: CompiledLexicon;
  readonly physical: CompiledLexicon;
  readonly alchemy: CompiledLexicon;
  readonly social: CompiledLexicon;
  readonly occult: CompiledLexicon;
  readonly all: readonly CompiledLexicon[];
  readonly byId: Readonly<Record<LexiconId, CompiledLexicon>>;
  forWorld(world: string): CompiledLexicon;
  forGraph(doc: V1GraphDoc): CompiledLexicon;
  dispose(): void;
  [Symbol.dispose]?(): void;
}

const CORE_CONCEPT_SET: ReadonlySet<string> = new Set<string>(CORE_CONCEPTS);
const ALCHEMY_EXTRA_MEASURE_SET: ReadonlySet<string> = new Set<string>(ALCHEMY_EXTRA_MEASURES);
const ALCHEMY_EXTRA_CONCEPT_SET: ReadonlySet<string> = new Set<string>(ALCHEMY_EXTRA_CONCEPTS);
const SOCIAL_MEASURE_SET: ReadonlySet<string> = new Set<string>(SOCIAL_MEASURES);
const SOCIAL_CONCEPT_SET: ReadonlySet<string> = new Set<string>(SOCIAL_EXTRA_CONCEPTS);
const OCCULT_CONCEPT_SET: ReadonlySet<string> = new Set<string>(OCCULT_EXTRA_CONCEPTS);
const OCCULT_ONLY_MEASURE_SET: ReadonlySet<string> = new Set<string>(
  OCCULT_MEASURES.filter((m) => m !== "blood"),
);

function buildLayerLexicon(
  ctx: Context,
  id: LexiconId,
  parents: readonly CompiledLexicon[],
): CompiledLexicon {
  const doc = LEXICON_DOCS[id];
  const lb = new LexiconBuilder(ctx);
  try {
    const knownMeasures = new Map<string, MeasureId>();

    // Real native composition via LexiconBuilder.import()
    for (const parent of parents) {
      lb.import(parent.lexicon);
      for (const [mName, mId] of Object.entries(parent.measures)) {
        knownMeasures.set(mName, mId);
      }
    }

    for (const m of doc.measures ?? []) {
      const mId = lb.addMeasure(m.name);
      knownMeasures.set(m.name, mId);
    }

    for (const c of doc.conversions ?? []) {
      const fromId = knownMeasures.get(c.from);
      const toId = knownMeasures.get(c.to);
      if (fromId === undefined || toId === undefined) {
        throw new Error(`Unresolved conversion measure in ${id}: ${c.from} -> ${c.to}`);
      }
      lb.addConversion(fromId, toId, c.rate, c.loss ?? 0);
    }

    for (const c of doc.concepts ?? []) {
      const allowedMeasures: MeasureId[] = (c.allowedMeasures ?? []).map((mName) => {
        const mId = knownMeasures.get(mName);
        if (mId === undefined) {
          throw new Error(`Unresolved allowedMeasure "${mName}" on concept "${c.name}" in ${id}`);
        }
        return mId;
      });
      const params: ParamDesc[] = (c.params ?? []).map((p) => ({
        name: p.name,
        min: p.min ?? -Infinity,
        max: p.max ?? Infinity,
      }));
      lb.addConcept({
        name: c.name,
        allowedMeasures,
        params,
      });
    }

    const lexicon = lb.build();

    // Populate lookup maps directly from the compiled native Lexicon handle.
    const measures: Record<string, MeasureId> = {};
    const measureNames = new Map<MeasureId, string>();
    const measureCount = lexicon.getMeasureCount();
    for (let i = 0; i < measureCount; i++) {
      const info = lexicon.getMeasureAt(i);
      measures[info.name] = info.id;
      measureNames.set(info.id, info.name);
    }

    const concepts: Record<string, ConceptId> = {};
    const conceptNames = new Map<ConceptId, string>();
    const conceptDefaults: Record<string, Record<string, number>> = {};
    const conceptCount = lexicon.getConceptCount();
    for (let i = 0; i < conceptCount; i++) {
      const info = lexicon.getConceptAt(i);
      concepts[info.name] = info.id;
      conceptNames.set(info.id, info.name);
      conceptDefaults[info.name] = { ...(CONCEPT_DEFAULTS[info.name] ?? {}) };
    }

    let disposed = false;
    const dispose = (): void => {
      if (disposed) return;
      disposed = true;
      lexicon.release();
    };

    return {
      id,
      doc,
      lexicon,
      measures,
      measureNames,
      concepts,
      conceptNames,
      conceptDefaults,
      dispose,
      [Symbol.dispose]: dispose,
    };
  } finally {
    lb.release();
  }
}

function inferLexiconIdFromGraph(doc: V1GraphDoc): LexiconId {
  if (isLexiconId(doc.lexicon)) return doc.lexicon;

  const measures = new Set<string>();
  const concepts = new Set<string>();
  const visit = (sub: V1SubgraphDoc): void => {
    for (const n of sub.nodes ?? []) {
      if (typeof n.measure === "string") measures.add(n.measure);
      if (typeof n.concept === "string") concepts.add(n.concept);
    }
    if (sub.subgraphs) {
      for (const child of Object.values(sub.subgraphs)) {
        visit(child);
      }
    }
  };
  visit(doc);

  for (const m of measures) {
    if (SOCIAL_MEASURE_SET.has(m)) return SOCIAL_LEXICON_ID;
  }
  for (const c of concepts) {
    if (SOCIAL_CONCEPT_SET.has(c)) return SOCIAL_LEXICON_ID;
  }
  for (const c of concepts) {
    if (OCCULT_CONCEPT_SET.has(c)) return OCCULT_LEXICON_ID;
  }
  for (const m of measures) {
    if (OCCULT_ONLY_MEASURE_SET.has(m)) return OCCULT_LEXICON_ID;
  }
  for (const m of measures) {
    if (ALCHEMY_EXTRA_MEASURE_SET.has(m)) return ALCHEMY_LEXICON_ID;
  }
  for (const c of concepts) {
    if (ALCHEMY_EXTRA_CONCEPT_SET.has(c)) return ALCHEMY_LEXICON_ID;
  }

  if (measures.size === 0 && concepts.size > 0) {
    let allCore = true;
    for (const c of concepts) {
      if (!CORE_CONCEPT_SET.has(c)) {
        allCore = false;
        break;
      }
    }
    if (allCore) return CORE_LEXICON_ID;
  }
  if (measures.size > 0 || concepts.size > 0) {
    return PHYSICAL_LEXICON_ID;
  }
  return DEFAULT_SPATIAL_LEXICON_ID;
}

/**
 * Builds all 5 layered OGMR v1.0.0 lexicons inside the native OGMR runtime using real
 * `LexiconBuilder.import()` composition:
 * - `core` (`ogmr.core.v1`)
 * - `physical` (`ogmr.physical.v1` importing `core`)
 * - `alchemy` (`ogmr.alchemy.v1` importing `physical`)
 * - `social` (`ogmr.social.v1` importing `core`)
 * - `occult` (`ogmr.occult.v1` importing `core`)
 */
export function buildLexiconRegistry(ctx: Context): CompiledLexiconRegistry {
  const built: CompiledLexicon[] = [];
  try {
    const core = buildLayerLexicon(ctx, CORE_LEXICON_ID, []);
    built.push(core);

    const physical = buildLayerLexicon(ctx, PHYSICAL_LEXICON_ID, [core]);
    built.push(physical);

    const alchemy = buildLayerLexicon(ctx, ALCHEMY_LEXICON_ID, [physical]);
    built.push(alchemy);

    const social = buildLayerLexicon(ctx, SOCIAL_LEXICON_ID, [core]);
    built.push(social);

    const occult = buildLayerLexicon(ctx, OCCULT_LEXICON_ID, [core]);
    built.push(occult);

    const all: readonly CompiledLexicon[] = Object.freeze([
      core,
      physical,
      alchemy,
      social,
      occult,
    ]);

    const byId: Readonly<Record<LexiconId, CompiledLexicon>> = Object.freeze({
      "ogmr.core.v1": core,
      "ogmr.physical.v1": physical,
      "ogmr.alchemy.v1": alchemy,
      "ogmr.social.v1": social,
      "ogmr.occult.v1": occult,
    });

    const forWorld = (world: string): CompiledLexicon => {
      const normalized = world.trim().toLowerCase();
      if (normalized === "social" || normalized === SOCIAL_LEXICON_ID) return social;
      if (normalized === "occult" || normalized === OCCULT_LEXICON_ID) return occult;
      if (normalized === "core" || normalized === CORE_LEXICON_ID) return core;
      if (normalized === "physical" || normalized === PHYSICAL_LEXICON_ID) return physical;
      if (normalized === "alchemy" || normalized === ALCHEMY_LEXICON_ID) return alchemy;
      return byId[DEFAULT_SPATIAL_LEXICON_ID];
    };

    const forGraph = (doc: V1GraphDoc): CompiledLexicon => {
      return byId[inferLexiconIdFromGraph(doc)];
    };

    let disposed = false;
    const dispose = (): void => {
      if (disposed) return;
      disposed = true;
      for (let i = built.length - 1; i >= 0; i--) {
        built[i]!.dispose();
      }
    };

    return {
      core,
      physical,
      alchemy,
      social,
      occult,
      all,
      byId,
      forWorld,
      forGraph,
      dispose,
      [Symbol.dispose]: dispose,
    };
  } catch (err) {
    for (let i = built.length - 1; i >= 0; i--) {
      built[i]!.dispose();
    }
    throw err;
  }
}

/* ========================================================================= */
/* 6. Graph Compilation Helpers                                              */
/* ========================================================================= */

/**
 * Compiles a canonical `ogmr-graph/1.0.0` JSON document against an explicit
 * native `Lexicon` handle using `GraphBuilder.loadJson()`.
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

/**
 * Resolves the graph document's target lexicon from `registry` (`doc.lexicon`
 * or measure/concept inference) and compiles it into an immutable native `Graph`.
 */
export function compileGraphWithRegistry(
  doc: V1GraphDoc,
  registry: CompiledLexiconRegistry,
): Graph {
  const compiled = registry.forGraph(doc);
  return compileGraphDoc(compiled.lexicon, doc);
}
