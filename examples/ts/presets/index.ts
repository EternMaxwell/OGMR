/**
 * Unified OGMR v1.0.0 Preset Library & Noita Arsenal Index (`examples/ts/presets/index.ts`).
 *
 * Exports:
 * - `ALL_PRESETS`: all 489 executable `ogmr-graph/1.0.0` presets across
 *   Noita Arsenal (389), Spell Gallery (38), High-Order Composed Graphs (25),
 *   Named Noita Wands (28), and v1.0 Canonical Fixtures (9);
 * - `PRESET_BY_ID`: O(1) lookup map across all presets;
 * - `PRESET_COUNTS`: structured count summary;
 * - `CARDS`, `CARD_GROUPS`, `CARD_NAMES`, `compileWand`, `WANDS`, `WAND_PRESETS`;
 * - Suite slices (`GALLERY_PRESETS`, `COMPOSED_PRESETS`, `NOITA_PRESETS`,
 *   `FLAGSHIP_NOITA_PRESETS`, `GOD_WAND_PRESETS`, `EXTRA_NOITA_PRESETS`,
 *   `V1_FIXTURE_PRESETS`).
 */
import {
  chainSubgraphs,
  directGraph,
  dyadicBudgetPair,
  dyadicWeights,
  eff,
  harmEff,
  makeBoltSubgraph,
  makeCircleGraph,
  makeCoincidenceGraph,
  makeConceptNode,
  makeEntryNode,
  makeExplosionGraph,
  makeOccultGraph,
  makeRelayGraph,
  makeSocialGraph,
  makeSubgraph,
  makeTargetSenseGraph,
} from "./builders.ts";
import { COMPOSED_PRESETS } from "./composed.ts";
import { GALLERY_PRESETS } from "./gallery.ts";
import {
  MOD_KIND,
  SENSOR_KIND,
  SHAPE,
  THREAD_SCOPE,
  delayParams,
  emitParams,
  modulateParams,
  threadParams,
} from "./lexicon.ts";
import {
  FLAGSHIP_NOITA_PRESETS,
  GOD_WAND_PRESETS,
  NOITA_PRESETS,
} from "./noita.ts";
import { EXTRA_NOITA_PRESETS } from "./noita-catalog.ts";
import type { PresetEntry, V1GraphDoc } from "./types.ts";
import {
  CARDS,
  CARD_GROUPS,
  CARD_NAMES,
  compileWand,
  type Card,
  type CompileWandResult,
} from "./wand/compiler.ts";
import { WANDS, WAND_PRESETS, type ExampleWand } from "./wand/wands.ts";

/* ========================================================================= */
/* 1. Canonical OGMR v1.0.0 Fixtures (9)                                     */
/* ========================================================================= */

function buildPhasedFixture(): V1GraphDoc {
  const [wGrav, wDelay] = dyadicBudgetPair(0.3, 1);
  const [wHeat, wKin] = dyadicWeights([0.55, 0.45], 1);
  return directGraph(
    [
      makeEntryNode("mana", { name: "in" }),
      makeConceptNode(
        "low_g",
        "mana",
        "modulate",
        modulateParams({ kind: MOD_KIND.GRAVITY, radius: 3.5, strength: -0.5, upkeepRate: 18 }),
      ),
      makeConceptNode("timer", "mana", "delay", delayParams({ duration: 1.2, radius: 1.2 })),
      makeConceptNode("blast_heat", "heat", "emit", emitParams({ radius: 3.6, falloff: 1.1 })),
      makeConceptNode("blast_kin", "kinetic", "emit", emitParams({ radius: 3.6, falloff: 1.1 })),
    ],
    [
      { from: "in", to: "low_g", weight: wGrav },
      { from: "in", to: "timer", weight: wDelay },
      { from: "timer", to: "blast_heat", exit: "rest", weight: wHeat! },
      { from: "timer", to: "blast_kin", exit: "rest", weight: wKin! },
    ],
    { id: "fixture:phased", doc: "Stationary low-gravity anchor followed by delayed heat + kinetic blast" },
  );
}

function buildThreeWorldChainFixture(): V1GraphDoc {
  const [wPhys, wNext] = dyadicBudgetPair(0.3, 1);
  const physSub = makeBoltSubgraph({
    subgraphName: "fix_phys",
    carrierMeasure: "heat",
    speed: 14,
    duration: 0.6,
    gravity: 0.08,
    endBurst: { effects: [eff("heat", 0.6), eff("radiance", 0.4)], weight: wPhys, radius: 2.0 },
  });
  const [wOmen, wRes] = dyadicWeights([0.55, 0.45], 1);
  const occSub = makeSubgraph(
    [
      makeEntryNode("spirit", { name: "in" }),
      makeConceptNode(
        "rite",
        "omen",
        "thread",
        threadParams({ hops: 2, hopDelay: 0.35, minWeight: 0.2, scopeMode: THREAD_SCOPE.BLOODLINE }),
      ),
      makeConceptNode("o_emit", "omen", "emit", emitParams({ radius: 1.0, shape: SHAPE.POINT })),
      makeConceptNode("r_emit", "resonance", "emit", emitParams({ radius: 1.0, shape: SHAPE.POINT })),
    ],
    [
      { from: "in", to: "rite", weight: 1 },
      { from: "rite", to: "o_emit", exit: "match", weight: wOmen! },
      { from: "rite", to: "r_emit", exit: "match", weight: wRes! },
    ],
    { id: "fix_occult" },
  );
  const [wRumor, wFear] = dyadicWeights([0.6, 0.4], 1);
  const socSub = makeSubgraph(
    [
      makeEntryNode("rumor", { name: "in" }),
      makeConceptNode("s_rumor", "rumor", "emit", emitParams({ radius: 2.2 })),
      makeConceptNode("s_fear", "fear", "emit", emitParams({ radius: 2.2 })),
    ],
    [
      { from: "in", to: "s_rumor", weight: wRumor! },
      { from: "in", to: "s_fear", weight: wFear! },
    ],
    { id: "fix_social" },
  );
  return chainSubgraphs(
    [
      { subgraphName: "fix_phys", subgraph: physSub, instanceName: "physical", exit: "rest", weight: wNext },
      { subgraphName: "fix_occult", subgraph: occSub, instanceName: "occult", exitNode: "rite", exit: "rest", weight: 1 },
      { subgraphName: "fix_social", subgraph: socSub, instanceName: "social" },
    ],
    { id: "fixture:three-world-chain", doc: "3-domain APSP chain: physical -> occult -> social" },
  );
}

export const V1_FIXTURE_PRESETS: readonly PresetEntry[] = [
  {
    id: "fixture:firebolt",
    kind: "fixture",
    title: "firebolt",
    what: "hot bolt: continuous FLOW heat trail, contact explosion, and 12 radial fragments",
    domain: "spatial",
    group: "fixture",
    graph: () =>
      makeRelayGraph({
        id: "fixture:firebolt",
        triggerOn: "contact",
        carrierHitWeight: 0.3,
        carrier: {
          carrierMeasure: "heat",
          speed: 22,
          duration: 1.8,
          gravity: 0.25,
          radius: 0.14,
          upkeepRate: 12,
          trail: { effects: [eff("heat", 1)], weight: 0.25, radius: 0.8 },
          effects: [eff("heat", 0.6), eff("kinetic", 0.4)],
          burstRadius: 2.0,
        },
        payload: {
          carrierMeasure: "heat",
          speed: 14,
          duration: 0.5,
          count: 12,
          spread: Math.PI,
          gravity: 0.3,
          radius: 0.06,
          effects: [eff("heat", 0.55), harmEff(0.25), eff("kinetic", 0.2)],
          burstRadius: 1.1,
        },
      }),
  },
  {
    id: "fixture:ward",
    kind: "fixture",
    title: "ward",
    what: "sense-triggered proximity ward around the caster",
    domain: "spatial",
    group: "fixture",
    graph: () =>
      makeTargetSenseGraph({
        id: "fixture:ward",
        sensorKind: SENSOR_KIND.PROXIMITY,
        radius: 3.2,
        threshold: 1,
        holdMode: 1,
        critEffects: [eff("kinetic", 0.6), harmEff(0.4)],
        critRadius: 3.6,
      }),
  },
  {
    id: "fixture:phased",
    kind: "fixture",
    title: "phased",
    what: "stationary anchor: low gravity, then delayed heat & kinetic blast",
    domain: "spatial",
    group: "fixture",
    graph: buildPhasedFixture,
  },
  {
    id: "fixture:converge",
    kind: "fixture",
    title: "converge",
    what: "two bolts converging via a leaky LIF coincidence gate",
    domain: "spatial",
    group: "fixture",
    graph: () =>
      makeCoincidenceGraph({
        id: "fixture:converge",
        sources: [
          { name: "bolt_a", measure: "heat", carrier: { kind: "projectile", speed: 12, duration: 0.9, gravity: 0, homing: 3, yaw: 0.5 } },
          { name: "bolt_b", measure: "kinetic", carrier: { kind: "projectile", speed: 12, duration: 0.9, gravity: 0, homing: 3, yaw: -0.5 } },
        ],
        gateMeasure: "mana",
        threshold: 40,
        leak: 0.45,
        effects: [eff("kinetic", 0.55), eff("heat", 0.45)],
        burstRadius: 3.2,
      }),
  },
  {
    id: "fixture:frost-nova",
    kind: "fixture",
    title: "frost-nova",
    what: "wide frost AoE nova chilling everything in range",
    domain: "spatial",
    group: "fixture",
    graph: () =>
      makeCircleGraph({
        id: "fixture:frost-nova",
        entryMeasure: "frost",
        effects: [eff("frost", 0.8), eff("kinetic", 0.2)],
        radius: 4.2,
        upkeepRate: 0,
        falloff: 0.6,
      }),
  },
  {
    id: "fixture:voxel-blast",
    kind: "fixture",
    title: "voxel-blast",
    what: "structural rubble-breaking cohesion and kinetic blast",
    domain: "spatial",
    group: "fixture",
    graph: () =>
      makeExplosionGraph({
        id: "fixture:voxel-blast",
        effects: [harmEff(0.7), eff("kinetic", 0.3)],
        radius: 3.2,
        falloff: 1.0,
      }),
  },
  {
    id: "fixture:rumor-wave",
    kind: "fixture",
    title: "rumor-wave",
    what: "0D social rumor wave propagating across trust edges",
    domain: "social",
    group: "fixture",
    preset: "tavern",
    graph: () =>
      makeSocialGraph({
        id: "fixture:rumor-wave",
        hops: 4,
        hopDelay: 0.45,
        minWeight: 0.25,
        echo: 0.35,
      }),
  },
  {
    id: "fixture:bloodline-hex",
    kind: "fixture",
    title: "bloodline-hex",
    what: "0D occult bloodline hex propagating across sympathetic ties",
    domain: "occult",
    group: "fixture",
    preset: "chalice",
    graph: () =>
      makeOccultGraph({
        id: "fixture:bloodline-hex",
        hops: 4,
        hopDelay: 0.4,
        minWeight: 0.2,
        stealth: 0.55,
      }),
  },
  {
    id: "fixture:three-world-chain",
    kind: "fixture",
    title: "three-world-chain",
    what: "3-domain native APSP chain (physical -> occult -> social)",
    domain: "cross",
    group: "fixture",
    graph: buildThreeWorldChainFixture,
  },
];

/* ========================================================================= */
/* 2. Unified Preset Catalogue, Lookup Map & Counts Summary                  */
/* ========================================================================= */

export const ALL_PRESETS: readonly PresetEntry[] = [
  ...NOITA_PRESETS,
  ...GALLERY_PRESETS,
  ...COMPOSED_PRESETS,
  ...WAND_PRESETS,
  ...V1_FIXTURE_PRESETS,
];

export const PRESET_BY_ID: ReadonlyMap<string, PresetEntry> = new Map(
  ALL_PRESETS.map((entry) => [entry.id, entry] as const),
);

export const PRESET_COUNTS = {
  total: ALL_PRESETS.length,
  noita: NOITA_PRESETS.length,
  noitaFlagship: FLAGSHIP_NOITA_PRESETS.length,
  noitaGodWands: GOD_WAND_PRESETS.length,
  noitaCatalog: EXTRA_NOITA_PRESETS.length,
  gallery: GALLERY_PRESETS.length,
  galleryV1: GALLERY_PRESETS.filter((g) => g.group === "spatial-v1").length,
  composed: COMPOSED_PRESETS.length,
  composedV1: COMPOSED_PRESETS.filter((c) => c.featured === true).length,
  wands: WAND_PRESETS.length,
  fixtures: V1_FIXTURE_PRESETS.length,
  cards: CARD_NAMES.length,
} as const;

export {
  CARDS,
  CARD_GROUPS,
  CARD_NAMES,
  COMPOSED_PRESETS,
  EXTRA_NOITA_PRESETS,
  FLAGSHIP_NOITA_PRESETS,
  GALLERY_PRESETS,
  GOD_WAND_PRESETS,
  NOITA_PRESETS,
  WANDS,
  WAND_PRESETS,
  compileWand,
  type Card,
  type CompileWandResult,
  type ExampleWand,
};
export { SANDBOX_LEXICON_NAME, buildSandboxLexicon, compileGraphDoc } from "./lexicon.ts";
export type { PresetEntry, V1GraphDoc, V1SubgraphDoc } from "./types.ts";
