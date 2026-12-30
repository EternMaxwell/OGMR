/**
 * Canonical TypeScript data structures for OGMR v1.0.0 JSON interchange
 * (`ogmr-lexicon/1.0.0`, `ogmr-graph/1.0.0`) and interactive Sandbox preset
 * metadata.
 *
 * Every JSON interface mirrors the strict Draft 2020-12 schemas in
 * `spec/schemas/{lexicon,graph}.schema.json` (`additionalProperties: false`).
 */

/* ========================================================================= */
/* 1. OGMR v1.0.0 Canonical JSON Interchange Types                           */
/* ========================================================================= */

/** Channel exit kind matching `spec/schemas/graph.schema.json`. */
export type V1ExitKind = "none" | "flow" | "match" | "rest";

/** 1-based local index (>= 1) or unique local identifier name. */
export type V1LocalRef = number | string;

/**
 * Symmetric channel endpoint matching `spec/schemas/graph.schema.json`:
 * either a local node reference (`V1LocalRef`) or an instance-qualified node
 * endpoint (`{ instance, node }`).
 */
export type V1EndpointDoc =
  | V1LocalRef
  | {
      instance: V1LocalRef;
      node: V1LocalRef;
    };

/** Parameter range entry in `ogmr-lexicon/1.0.0`. */
export interface V1ParamRangeDoc {
  name?: string;
  min?: number | null;
  max?: number | null;
  doc?: string;
}

/** Measure declaration entry in `ogmr-lexicon/1.0.0`. */
export interface V1MeasureDoc {
  name: string;
  doc?: string;
}

/** Directed conversion edge in `ogmr-lexicon/1.0.0`. */
export interface V1ConversionDoc {
  from: string;
  to: string;
  rate: number;
  loss?: number;
  doc?: string;
}

/** Concept declaration entry in `ogmr-lexicon/1.0.0`. */
export interface V1ConceptDoc {
  name: string;
  allowedMeasures?: string[];
  params?: V1ParamRangeDoc[];
  doc?: string;
}

/** Canonical `ogmr-lexicon/1.0.0` document matching `spec/schemas/lexicon.schema.json`. */
export interface V1LexiconDoc {
  format: "ogmr-lexicon/1.0.0";
  id?: string;
  doc?: string;
  imports?: string[];
  measures?: V1MeasureDoc[];
  conversions?: V1ConversionDoc[];
  concepts?: V1ConceptDoc[];
}

/** Node entry in `ogmr-graph/1.0.0` matching `spec/schemas/graph.schema.json`. */
export interface V1NodeDoc {
  name?: string;
  measure?: string | null;
  concept?: string | null;
  threshold?: number;
  leak?: number;
  params?: number[] | Record<string, number>;
}

/** Directed channel entry in `ogmr-graph/1.0.0` matching `spec/schemas/graph.schema.json`. */
export interface V1ChannelDoc {
  from: V1EndpointDoc;
  to: V1EndpointDoc;
  exit?: V1ExitKind;
  weight?: number;
  bandwidth?: number | null;
}

/** Child subgraph instance entry in `ogmr-graph/1.0.0` matching `spec/schemas/graph.schema.json`. */
export interface V1InstanceDoc {
  graph: string;
  name?: string;
}

/**
 * Inline reusable subgraph definition matching `#/$defs/subgraph` in
 * `spec/schemas/graph.schema.json` (`format` and `lexicon` optional;
 * recursive `subgraphs`, optional local `nodes`, `instances`, and `channels`).
 */
export interface V1SubgraphDoc {
  format?: "ogmr-graph/1.0.0";
  id?: string;
  doc?: string;
  lexicon?: string;
  subgraphs?: Record<string, V1SubgraphDoc>;
  nodes?: V1NodeDoc[];
  instances?: V1InstanceDoc[];
  channels?: V1ChannelDoc[];
}

/** Canonical root `ogmr-graph/1.0.0` document matching `spec/schemas/graph.schema.json`. */
export type V1GraphDoc = V1SubgraphDoc & {
  format: "ogmr-graph/1.0.0";
};

/* ========================================================================= */
/* 2. Layered Lexicon Identities                                             */
/* ========================================================================= */

/** Canonical domain-native OGMR v1.0.0 lexicon identifiers composed via `LexiconBuilder.import()`. */
export type LexiconId =
  | "ogmr.core.v1"
  | "ogmr.physical.v1"
  | "ogmr.alchemy.v1"
  | "ogmr.social.v1"
  | "ogmr.occult.v1";

/* ========================================================================= */
/* 3. Sandbox Preset Library & Noita Catalog Metadata                        */
/* ========================================================================= */

/** Primary simulation domain of a Sandbox preset. */
export type PresetDomain = "spatial" | "social" | "occult" | "cross";

/** Noita wiki spell taxonomy label. */
export type NoitaType =
  | "Projectile"
  | "Static Projectile"
  | "Projectile Modifier"
  | "Material"
  | "Multicast"
  | "Utility"
  | "Passive"
  | "Other"
  | "God-Wand";

/** Noita catalog grouping slug. */
export type NoitaGroup =
  | "projectile"
  | "static"
  | "modifier"
  | "material"
  | "multicast"
  | "utility"
  | "passive"
  | "other"
  | "god-wand";

/** Unified Sandbox preset group covering spatial, 0D, composed, wand, fixture, and Noita categories. */
export type PresetGroup =
  | "spatial"
  | "spatial-v1"
  | "social"
  | "occult"
  | "cross"
  | "composed"
  | "wand"
  | "fixture"
  | NoitaGroup;

/** Top-level category filter kind displayed in the Sandbox Studio & Overview. */
export type PresetKind =
  | `noita:${NoitaGroup}`
  | "use case"
  | "gallery"
  | "social"
  | "occult"
  | "social & occult (0D)"
  | "composed"
  | "wand"
  | "fixture";

/** Executable Sandbox preset entry backed by a canonical `ogmr-graph/1.0.0` document. */
export interface PresetEntry {
  id: string;
  kind: PresetKind;
  title: string;
  what: string;
  domain: PresetDomain;
  group: PresetGroup;
  lexicon?: LexiconId;
  noitaType?: NoitaType;
  technique?: string;
  featured?: boolean;
  noita?: string[];
  cards?: string[];
  preset?: string;
  budget?: number;
  graph: () => V1GraphDoc;
}
