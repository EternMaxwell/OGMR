/**
 * Unified Multi-Domain OGMR v1.0.0 Preset Library Index (`examples/ts/presets/index.ts`).
 *
 * Aggregates every executable `ogmr-graph/1.0.0` preset across all 5 layered
 * domain-native lexicons (`ogmr.core.v1`, `ogmr.physical.v1`, `ogmr.alchemy.v1`,
 * `ogmr.social.v1`, `ogmr.occult.v1`):
 * - Noita Showcase, God-Wands, and Catalog (`NOITA_PRESETS`, `EXTRA_NOITA_PRESETS`);
 * - Spatial Gallery & High-Order Composed Suites (`GALLERY_PRESETS`, `COMPOSED_PRESETS`);
 * - Native 0D Social & Occult Suites (`SOCIAL_PRESETS`, `OCCULT_PRESETS`);
 * - Curated Named Wands & 106-Card Deck Compiler (`WAND_PRESETS`, `WANDS`, `CARDS`);
 * - 10 Canonical Multi-Domain v1.0.0 Fixtures (`V1_FIXTURE_PRESETS`).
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
} from "./builders.ts";
import { COMPOSED_PRESETS } from "./composed.ts";
import { GALLERY_PRESETS } from "./gallery.ts";
import {
  ALCHEMY_LEXICON_ID,
  CONCEPT_DEFAULTS,
  CORE_LEXICON_ID,
  DEFAULT_SPATIAL_LEXICON_ID,
  DISCRETE_FLOOR_PARAMS,
  LEXICON_DOCS,
  LEXICON_IDS,
  OCCULT_LEXICON_ID,
  PHYSICAL_LEXICON_ID,
  SOCIAL_LEXICON_ID,
  buildLexiconRegistry,
  compileGraphDoc,
  compileGraphWithRegistry,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
} from "./lexicon.ts";
import {
  FLAGSHIP_NOITA_PRESETS,
  GOD_WAND_PRESETS,
  NOITA_PRESETS,
} from "./noita.ts";
import { EXTRA_NOITA_PRESETS } from "./noita-catalog.ts";
import { OCCULT_PRESETS } from "./occult.ts";
import { SOCIAL_PRESETS } from "./social.ts";
import type {
  LexiconId,
  NoitaGroup,
  NoitaType,
  PresetDomain,
  PresetEntry,
  PresetGroup,
  PresetKind,
  V1ChannelDoc,
  V1ConceptDoc,
  V1ConversionDoc,
  V1EndpointDoc,
  V1ExitKind,
  V1GraphDoc,
  V1InstanceDoc,
  V1LexiconDoc,
  V1LocalRef,
  V1MeasureDoc,
  V1NodeDoc,
  V1ParamRangeDoc,
  V1SubgraphDoc,
} from "./types.ts";
import {
  CARDS,
  CARD_GROUPS,
  CARD_NAMES,
  compileWand,
  type Card,
  type CardGroup,
  type CompileWandOptions,
  type CompileWandResult,
} from "./wand/compiler.ts";
import {
  WANDS,
  WAND_PRESETS,
  type ExampleWand,
  type WandSpec,
} from "./wand/wands.ts";

/* ========================================================================= */
/* 1. Canonical Multi-Domain OGMR v1.0.0 Fixtures (10)                       */
/* ========================================================================= */

function buildFireboltFixture(): V1GraphDoc {
  const [wBlast, wShards] = dyadicBudgetPair(0.4, 1);
  const [wBlastHeat, wBlastKin] = dyadicWeights([0.6, 0.4], 1);
  const [wFragHeat, wFragDmg] = dyadicWeights([0.6, 0.4], 1);

  const carrierBolt = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeLifNode("lif", "mana", 50, 6.0),
      makeConceptNode(
        "proj",
        "projectile",
        { speed: 26, gravity: 1.2, bounce: 0, pierce: 0, homing: 0, radius: 0.14 },
        "mana",
      ),
      makeConceptNode("trail", "manifest", undefined, "heat"),
      makeConceptNode("blast", "area_polygon", { sides: 0, radius: 2.2 }, "mana"),
      makeConceptNode("hit_heat", "manifest", undefined, "heat"),
      makeConceptNode("hit_kin", "manifest", undefined, "kinetic"),
    ],
    [
      makeChannel("in", "lif", { weight: 1 }),
      makeChannel("lif", "proj", { weight: 1 }),
      makeChannel("proj", "trail", { exit: "flow", weight: dyadicShare(1, 5) }),
      makeChannel("proj", "blast", { exit: "match", weight: wBlast }),
      makeChannel("blast", "hit_heat", { exit: "flow", weight: wBlastHeat! }),
      makeChannel("blast", "hit_kin", { exit: "flow", weight: wBlastKin! }),
    ],
    { id: "fix_firebolt_carrier" },
  );

  const shardBurst = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeLifNode("shard_lif", "mana", 15, 6.0),
      makeConceptNode(
        "fan",
        "scatter",
        { count: 6, spreadAngle: 2 * Math.PI, forwardDist: 0 },
        "mana",
      ),
      makeConceptNode(
        "frag",
        "projectile",
        { speed: 16, gravity: 1.8, bounce: 0, pierce: 0, homing: 0, radius: 0.08 },
        "mana",
      ),
      makeConceptNode("f_heat", "manifest", undefined, "heat"),
      makeConceptNode("f_dmg", "manifest", undefined, "damage"),
    ],
    [
      makeChannel("in", "shard_lif", { weight: 1 }),
      makeChannel("shard_lif", "fan", { weight: 1 }),
      makeChannel("fan", "frag", { exit: "match", weight: 1 }),
      makeChannel("frag", "f_heat", { exit: "match", weight: wFragHeat! }),
      makeChannel("frag", "f_dmg", { exit: "match", weight: wFragDmg! }),
    ],
    { id: "fix_firebolt_shards" },
  );

  return composedGraph(
    PHYSICAL_LEXICON_ID,
    { carrier_bolt: carrierBolt, shard_burst: shardBurst },
    undefined,
    [
      { graph: "carrier_bolt", name: "bolt" },
      { graph: "shard_burst", name: "shards" },
    ],
    [
      makeChannel(instEnd("bolt", "proj"), instEnd("shards", "in"), {
        exit: "match",
        weight: wShards,
      }),
    ],
    "fixture:firebolt",
    "Pulsed firebolt with FLOW heat trail, MATCH impact blast, and 6-way radial scatter shards",
  );
}

function buildPhasedFixture(): V1GraphDoc {
  const [wLev, wHold] = dyadicBudgetPair(0.35, 1);
  const [wHeat, wKin] = dyadicWeights([0.55, 0.45], 1);
  return directGraph(
    PHYSICAL_LEXICON_ID,
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("aim", "raycast", { maxRange: 10 }, "mana"),
      makeEntryNode("focus", "mana"),
      makeConceptNode("zone_lev", "area_polygon", { sides: 0, radius: 3.5 }, "mana"),
      makeConceptNode("lev", "levitate", { lift: 18, upkeep: 10 }, "mana"),
      makeConceptNode("timer", "hold", { duration: 1.2 }, "mana"),
      makeConceptNode("zone_blast", "area_polygon", { sides: 0, radius: 3.6 }, "mana"),
      makeConceptNode("blast_heat", "manifest", undefined, "heat"),
      makeConceptNode("blast_kin", "manifest", undefined, "kinetic"),
    ],
    [
      makeChannel("in", "aim", { weight: 1 }),
      makeChannel("aim", "focus", { exit: "match", weight: 1 }),
      makeChannel("aim", "focus", { exit: "rest", weight: 1 }),
      makeChannel("focus", "zone_lev", { weight: wLev }),
      makeChannel("zone_lev", "lev", { exit: "flow", weight: 1 }),
      makeChannel("focus", "timer", { weight: wHold }),
      makeChannel("timer", "zone_blast", { exit: "rest", weight: 1 }),
      makeChannel("zone_blast", "blast_heat", { exit: "flow", weight: wHeat! }),
      makeChannel("zone_blast", "blast_kin", { exit: "flow", weight: wKin! }),
    ],
    "fixture:phased",
    "Raycast-aimed downrange levitation lift paired with a timed hold(1.2s) unsealing into heat and kinetic blast",
  );
}

function buildBeamVsBoltFixture(): V1GraphDoc {
  const [wBolt, wBeam] = dyadicBudgetPair(0.55, 1);
  return directGraph(
    PHYSICAL_LEXICON_ID,
    [
      makeEntryNode("in", "mana"),
      makeLifNode("lif", "mana", 18, 3.5),
      makeConceptNode(
        "bolt",
        "projectile",
        { speed: 32, gravity: 0.4, bounce: 0, pierce: 0, homing: 0, radius: 0.1 },
        "mana",
      ),
      makeConceptNode("bolt_hit", "manifest", undefined, "damage"),
      makeConceptNode(
        "beam",
        "projectile",
        { speed: 38, gravity: 0, bounce: 0, pierce: 2, homing: 0, radius: 0.16 },
        "mana",
      ),
      makeConceptNode("beam_hit", "manifest", undefined, "heat"),
    ],
    [
      makeChannel("in", "lif", { weight: wBolt }),
      makeChannel("lif", "bolt", { weight: 1 }),
      makeChannel("bolt", "bolt_hit", { exit: "match", weight: 1 }),
      makeChannel("in", "beam", { weight: wBeam }),
      makeChannel("beam", "beam_hit", { exit: "match", weight: 1 }),
    ],
    "fixture:beam-vs-bolt",
    "Side-by-side FlowKind.PULSE (LIF-gated bolt) versus FlowKind.CONTINUOUS (un-gated beam)",
  );
}

function buildShieldRecoilFixture(): V1GraphDoc {
  const [wShield, wWatch] = dyadicBudgetPair(0.6, 1);
  const [wLaunch, wRepel] = dyadicWeights([0.55, 0.45], 1);
  return directGraph(
    PHYSICAL_LEXICON_ID,
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("caster", "bind_caster", undefined, "mana"),
      makeConceptNode("dome", "area_polygon", { sides: 0, radius: 3.0 }, "mana"),
      makeConceptNode("shield", "barrier", { strength: 70, upkeep: 10 }, "mana"),
      makeConceptNode("watch", "sense_motion", { minSpeed: 2.8, timeout: 5 }, "mana"),
      makeConceptNode("cone", "area_cone", { angle: 1.1, range: 5.5 }, "mana"),
      makeConceptNode("kick", "launch", { impulseScale: 12 }, "kinetic"),
      makeConceptNode("push", "repel", { strength: 30, upkeep: 8 }, "kinetic"),
      makeConceptNode("glow", "manifest", undefined, "radiance"),
    ],
    [
      makeChannel("in", "caster", { weight: 1 }),
      makeChannel("caster", "dome", { exit: "flow", weight: 1 }),
      makeChannel("dome", "shield", { exit: "flow", weight: wShield }),
      makeChannel("dome", "watch", { exit: "flow", weight: wWatch }),
      makeChannel("watch", "cone", { exit: "match", weight: 1 }),
      makeChannel("cone", "kick", { exit: "flow", weight: wLaunch! }),
      makeChannel("cone", "push", { exit: "flow", weight: wRepel! }),
      makeChannel("watch", "glow", { exit: "rest", weight: 1 }),
    ],
    "fixture:shield-recoil",
    "Caster-bound barrier dome paired with motion-triggered forward kinetic recoil cone",
  );
}

function buildAlchemyTransmuteFixture(): V1GraphDoc {
  const [wPrep, wIgnite] = dyadicBudgetPair(0.55, 1);
  const [wTrans, wCoat] = dyadicWeights([0.6, 0.4], 1);
  const [wCat, wFlame] = dyadicWeights([0.55, 0.45], 1);
  return directGraph(
    ALCHEMY_LEXICON_ID,
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("aim", "raycast", { maxRange: 9 }, "mana"),
      makeEntryNode("focus", "mana"),
      makeConceptNode("prep_zone", "area_polygon", { sides: 0, radius: 3.2 }, "mana"),
      makeConceptNode("to_oil", "transmute", undefined, "oil"),
      makeConceptNode("coat_oil", "imbue", { duration: 8 }, "oil"),
      makeConceptNode("fuse", "hold", { duration: 0.8 }, "mana"),
      makeConceptNode("cat_zone", "area_polygon", { sides: 0, radius: 3.4 }, "mana"),
      makeConceptNode("ignite", "catalyze", { boost: 3.5 }, "heat"),
      makeConceptNode("flame", "manifest", undefined, "heat"),
    ],
    [
      makeChannel("in", "aim", { weight: 1 }),
      makeChannel("aim", "focus", { exit: "match", weight: 1 }),
      makeChannel("aim", "focus", { exit: "rest", weight: 1 }),
      makeChannel("focus", "prep_zone", { weight: wPrep }),
      makeChannel("prep_zone", "to_oil", { exit: "flow", weight: wTrans! }),
      makeChannel("prep_zone", "coat_oil", { exit: "flow", weight: wCoat! }),
      makeChannel("focus", "fuse", { weight: wIgnite }),
      makeChannel("fuse", "cat_zone", { exit: "rest", weight: 1 }),
      makeChannel("cat_zone", "ignite", { exit: "flow", weight: wCat! }),
      makeChannel("cat_zone", "flame", { exit: "flow", weight: wFlame! }),
    ],
    "fixture:alchemy-transmute",
    "Raycast-aimed two-stage alchemical transmutation to oil followed by delayed downrange thermal catalysis",
  );
}

function buildPolygonSealFixture(): V1GraphDoc {
  const [wAnchor, wBarrier, wRad] = dyadicWeights([0.4, 0.35, 0.25], 1);
  return directGraph(
    PHYSICAL_LEXICON_ID,
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("hex", "area_polygon", { sides: 6, radius: 3.4 }, "mana"),
      makeConceptNode("pin", "anchor", { strength: 40, upkeep: 10 }, "stone"),
      makeConceptNode("ward", "barrier", { strength: 60, upkeep: 10 }, "stone"),
      makeConceptNode("glyph", "manifest", undefined, "radiance"),
    ],
    [
      makeChannel("in", "hex", { weight: 1 }),
      makeChannel("hex", "pin", { exit: "flow", weight: wAnchor! }),
      makeChannel("hex", "ward", { exit: "flow", weight: wBarrier! }),
      makeChannel("hex", "glyph", { exit: "flow", weight: wRad! }),
    ],
    "fixture:polygon-seal",
    "Regular 6-sided polygon seal combining stone anchoring, barrier defense, and radiant ward glow",
  );
}

function buildScatterBarrageFixture(): V1GraphDoc {
  const [wKin, wDmg] = dyadicWeights([0.5, 0.5], 1);
  return directGraph(
    PHYSICAL_LEXICON_ID,
    [
      makeEntryNode("in", "mana"),
      makeLifNode("lif", "mana", 60, 6.0),
      makeConceptNode(
        "fan",
        "scatter",
        { count: 5, spreadAngle: 1.2, forwardDist: 0 },
        "mana",
      ),
      makeConceptNode(
        "proj",
        "projectile",
        { speed: 34, gravity: 0.6, bounce: 1, pierce: 0, homing: 0, radius: 0.1 },
        "mana",
      ),
      makeConceptNode("hit_kin", "manifest", undefined, "kinetic"),
      makeConceptNode("hit_dmg", "manifest", undefined, "damage"),
    ],
    [
      makeChannel("in", "lif", { weight: 1 }),
      makeChannel("lif", "fan", { weight: 1 }),
      makeChannel("fan", "proj", { exit: "match", weight: 1 }),
      makeChannel("proj", "hit_kin", { exit: "match", weight: wKin! }),
      makeChannel("proj", "hit_dmg", { exit: "match", weight: wDmg! }),
    ],
    "fixture:scatter-barrage",
    "LIF-pulsed 5-ray scatter fan launching bouncing kinetic-damage projectiles",
  );
}

function buildNestedSubgraphsFixture(): V1GraphDoc {
  const [wCat, wFlame] = dyadicWeights([0.55, 0.45], 1);
  const [wCoat, wCore] = dyadicBudgetPair(0.35, 1);
  const [wPayA, wPayB] = dyadicBudgetPair(0.5, 1);

  const catalystCore = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("zone", "area_polygon", { sides: 0, radius: 2.4 }, "mana"),
      makeConceptNode("cat", "catalyze", { boost: 3.0 }, "heat"),
      makeConceptNode("flame", "manifest", undefined, "heat"),
    ],
    [
      makeChannel("in", "zone", { weight: 1 }),
      makeChannel("zone", "cat", { exit: "flow", weight: wCat! }),
      makeChannel("zone", "flame", { exit: "flow", weight: wFlame! }),
    ],
    { id: "catalyst_core" },
  );

  const warhead = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeConceptNode("oil_coat", "imbue", { duration: 6 }, "oil"),
    ],
    [
      makeChannel("in", "oil_coat", { weight: wCoat }),
      makeChannel("in", instEnd("core", "in"), { weight: wCore }),
    ],
    {
      id: "warhead",
      subgraphs: { catalyst_core: catalystCore },
      instances: [{ graph: "catalyst_core", name: "core" }],
    },
  );

  const launcher = makeSubgraph(
    [
      makeEntryNode("in", "mana"),
      makeLifNode("lif", "mana", 40, 6.0),
      makeConceptNode(
        "bolt",
        "projectile",
        { speed: 28, gravity: 0.8, bounce: 0, pierce: 0, homing: 0, radius: 0.14 },
        "mana",
      ),
    ],
    [
      makeChannel("in", "lif", { weight: 1 }),
      makeChannel("lif", "bolt", { weight: 1 }),
    ],
    { id: "launcher" },
  );

  return composedGraph(
    ALCHEMY_LEXICON_ID,
    { launcher, warhead },
    undefined,
    [
      { graph: "launcher", name: "launch" },
      { graph: "warhead", name: "payload_a" },
      { graph: "warhead", name: "payload_b" },
    ],
    [
      makeChannel(instEnd("launch", "bolt"), instEnd("payload_a", "in"), {
        exit: "match",
        weight: wPayA,
      }),
      makeChannel(instEnd("launch", "bolt"), instEnd("payload_b", "in"), {
        exit: "match",
        weight: wPayB,
      }),
    ],
    "fixture:nested-subgraphs",
    "Recursive 2-level nested subgraphs reusing a shared oil-catalyst warhead across twin instances",
  );
}

function buildSocialRumorDebateFixture(): V1GraphDoc {
  const [wRumor, wDebate] = dyadicBudgetPair(0.55, 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "attention"),
      makeConceptNode(
        "spread",
        "propagate",
        { maxHops: 4, minTrust: 0.2, hopDelay: 0.35 },
        "rumor",
      ),
      makeConceptNode("expose", "leak", { virality: 2.2 }, "scandal"),
      makeConceptNode("murmur", "express", undefined, "rumor"),
      makeConceptNode("bloc", "scope_faction", undefined, "reputation"),
      makeConceptNode("floor", "debate", { pressure: 18 }, "legitimacy"),
    ],
    [
      makeChannel("in", "spread", { weight: wRumor }),
      makeChannel("spread", "expose", { exit: "match", weight: 1 }),
      makeChannel("spread", "murmur", { exit: "rest", weight: 1 }),
      makeChannel("in", "bloc", { weight: wDebate }),
      makeChannel("bloc", "floor", { exit: "flow", weight: 1 }),
    ],
    "fixture:social-rumor-debate",
    "0D civic graph splitting public attention between multi-hop rumor scandal leaks and faction debate",
  );
}

function buildOccultBloodlineWardFixture(): V1GraphDoc {
  const [wLine, wSanctum] = dyadicBudgetPair(0.65, 1);
  const [wWard, wCons, wBless] = dyadicWeights([0.45, 0.35, 0.2], 1);
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "vitality"),
      makeConceptNode(
        "walk",
        "walk_bloodline",
        { maxHops: 4, hopDelay: 0.35 },
        "blood",
      ),
      makeConceptNode("scry", "divine_tie", { timeout: 0 }, "blood"),
      makeConceptNode("curse", "channel", undefined, "hex"),
      makeConceptNode("echo", "channel", undefined, "resonance"),
      makeConceptNode("hall", "scope_sanctum", undefined, "spirit"),
      makeConceptNode("aegis", "ward", { strength: 7, upkeep: 16 }, "faith"),
      makeConceptNode("retaliate", "channel", undefined, "spirit"),
      makeConceptNode("altar", "consecrate", { strength: 2.0, upkeep: 8 }, "faith"),
      makeConceptNode("bless", "channel", undefined, "faith"),
    ],
    [
      makeChannel("in", "walk", { weight: wLine }),
      makeChannel("walk", "scry", { exit: "match", weight: 1 }),
      makeChannel("walk", "echo", { exit: "rest", weight: 1 }),
      makeChannel("scry", "curse", { exit: "match", weight: 1 }),
      makeChannel("scry", "echo", { exit: "rest", weight: 1 }),
      makeChannel("in", "hall", { weight: wSanctum }),
      makeChannel("hall", "aegis", { exit: "flow", weight: wWard! }),
      makeChannel("aegis", "retaliate", { exit: "rest", weight: 1 }),
      makeChannel("hall", "altar", { exit: "flow", weight: wCons! }),
      makeChannel("hall", "bless", { exit: "flow", weight: wBless! }),
    ],
    "fixture:occult-bloodline-ward",
    "0D occult rite traversing bloodline ties to test a consecrated sanctum ward to shatter and backlash",
  );
}

export const V1_FIXTURE_PRESETS: readonly PresetEntry[] = [
  {
    id: "fixture:firebolt",
    kind: "fixture",
    title: "Firebolt (Physical)",
    what: "Pulsed firebolt with FLOW heat trail, MATCH impact disk, and 6-way radial scatter shards",
    domain: "spatial",
    group: "fixture",
    lexicon: PHYSICAL_LEXICON_ID,
    graph: buildFireboltFixture,
  },
  {
    id: "fixture:phased",
    kind: "fixture",
    title: "Phased Levitation Seal",
    what: "Raycast(10)-aimed downrange levitation anchor paired with timed hold(1.2s) unsealing into heat and kinetic blast",
    domain: "spatial",
    group: "fixture",
    lexicon: PHYSICAL_LEXICON_ID,
    graph: buildPhasedFixture,
  },
  {
    id: "fixture:beam-vs-bolt",
    kind: "fixture",
    title: "Beam vs Bolt Duality",
    what: "Direct comparison of FlowKind.PULSE (LIF-gated bolt) and FlowKind.CONTINUOUS (un-gated beam)",
    domain: "spatial",
    group: "fixture",
    lexicon: PHYSICAL_LEXICON_ID,
    budget: 300,
    graph: buildBeamVsBoltFixture,
  },
  {
    id: "fixture:shield-recoil",
    kind: "fixture",
    title: "Shield & Motion Recoil",
    what: "Caster-bound barrier dome paired with motion-triggered forward kinetic launch and repulsion cone",
    domain: "spatial",
    group: "fixture",
    lexicon: PHYSICAL_LEXICON_ID,
    graph: buildShieldRecoilFixture,
  },
  {
    id: "fixture:alchemy-transmute",
    kind: "fixture",
    title: "Alchemical Oil Catalysis",
    what: "Raycast(9)-aimed matter transmutation and oil coating followed by delayed thermal catalysis in ogmr.alchemy.v1",
    domain: "spatial",
    group: "fixture",
    lexicon: ALCHEMY_LEXICON_ID,
    graph: buildAlchemyTransmuteFixture,
  },
  {
    id: "fixture:polygon-seal",
    kind: "fixture",
    title: "Hexagonal Polygon Seal",
    what: "6-sided regular area_polygon binding stone anchoring, barrier defense, and radiant ward glow",
    domain: "spatial",
    group: "fixture",
    lexicon: PHYSICAL_LEXICON_ID,
    graph: buildPolygonSealFixture,
  },
  {
    id: "fixture:scatter-barrage",
    kind: "fixture",
    title: "Scatter Fan Barrage",
    what: "LIF-pulsed 5-ray scatter fan launching bouncing kinetic-damage projectiles",
    domain: "spatial",
    group: "fixture",
    lexicon: PHYSICAL_LEXICON_ID,
    graph: buildScatterBarrageFixture,
  },
  {
    id: "fixture:nested-subgraphs",
    kind: "fixture",
    title: "Nested Subgraphs Warhead",
    what: "Recursive 2-level nested subgraphs reusing a shared oil-catalyst warhead across twin instances",
    domain: "spatial",
    group: "fixture",
    lexicon: ALCHEMY_LEXICON_ID,
    graph: buildNestedSubgraphsFixture,
  },
  {
    id: "fixture:social-rumor-debate",
    kind: "fixture",
    title: "Social Rumor & Debate (0D)",
    what: "0D civic graph propagating rumors into scandal leaks alongside a faction legitimacy debate",
    domain: "social",
    group: "fixture",
    lexicon: SOCIAL_LEXICON_ID,
    preset: "tavern",
    graph: buildSocialRumorDebateFixture,
  },
  {
    id: "fixture:occult-bloodline-ward",
    kind: "fixture",
    title: "Occult Bloodline & Ward (0D)",
    what: "0D occult rite walking bloodline ties to divined hex targets while consecrating a faith ward",
    domain: "occult",
    group: "fixture",
    lexicon: OCCULT_LEXICON_ID,
    preset: "chalice",
    graph: buildOccultBloodlineWardFixture,
  },
];

/* ========================================================================= */
/* 2. Unified Preset Catalogue, Deduplication, Lookup Map & Counts           */
/* ========================================================================= */

function mergeUniquePresets(
  ...slices: readonly (readonly PresetEntry[])[]
): readonly PresetEntry[] {
  const seen = new Set<string>();
  const merged: PresetEntry[] = [];
  for (const slice of slices) {
    for (const entry of slice) {
      if (seen.has(entry.id)) continue;
      seen.add(entry.id);
      merged.push(entry);
    }
  }
  return merged;
}

export const ALL_PRESETS: readonly PresetEntry[] = mergeUniquePresets(
  NOITA_PRESETS,
  EXTRA_NOITA_PRESETS,
  GALLERY_PRESETS,
  COMPOSED_PRESETS,
  SOCIAL_PRESETS,
  OCCULT_PRESETS,
  WAND_PRESETS,
  V1_FIXTURE_PRESETS,
);

export const PRESET_BY_ID: ReadonlyMap<string, PresetEntry> = new Map(
  ALL_PRESETS.map((entry) => [entry.id, entry] as const),
);

if (PRESET_BY_ID.size !== ALL_PRESETS.length) {
  throw new Error(
    `Duplicate preset ID detected: ALL_PRESETS=${ALL_PRESETS.length}, unique=${PRESET_BY_ID.size}`,
  );
}

export const PRESET_COUNTS = {
  total: ALL_PRESETS.length,
  noita: NOITA_PRESETS.length,
  flagshipNoita: FLAGSHIP_NOITA_PRESETS.length,
  godWands: GOD_WAND_PRESETS.length,
  extraNoita: EXTRA_NOITA_PRESETS.length,
  gallery: GALLERY_PRESETS.length,
  composed: COMPOSED_PRESETS.length,
  social: SOCIAL_PRESETS.length,
  occult: OCCULT_PRESETS.length,
  wands: WAND_PRESETS.length,
  fixtures: V1_FIXTURE_PRESETS.length,
  cards: CARD_NAMES.length,
} as const;

/* ========================================================================= */
/* 3. Re-Exports                                                             */
/* ========================================================================= */

export {
  ALCHEMY_LEXICON_ID,
  CARDS,
  CARD_GROUPS,
  CARD_NAMES,
  COMPOSED_PRESETS,
  CONCEPT_DEFAULTS,
  CORE_LEXICON_ID,
  DEFAULT_SPATIAL_LEXICON_ID,
  DISCRETE_FLOOR_PARAMS,
  EXTRA_NOITA_PRESETS,
  FLAGSHIP_NOITA_PRESETS,
  GALLERY_PRESETS,
  GOD_WAND_PRESETS,
  LEXICON_DOCS,
  LEXICON_IDS,
  NOITA_PRESETS,
  OCCULT_LEXICON_ID,
  OCCULT_PRESETS,
  PHYSICAL_LEXICON_ID,
  SOCIAL_LEXICON_ID,
  SOCIAL_PRESETS,
  WANDS,
  WAND_PRESETS,
  buildLexiconRegistry,
  compileGraphDoc,
  compileGraphWithRegistry,
  compileWand,
  type Card,
  type CardGroup,
  type CompileWandOptions,
  type CompileWandResult,
  type CompiledLexicon,
  type CompiledLexiconRegistry,
  type ExampleWand,
  type WandSpec,
};

export type {
  LexiconId,
  NoitaGroup,
  NoitaType,
  PresetDomain,
  PresetEntry,
  PresetGroup,
  PresetKind,
  V1ChannelDoc,
  V1ConceptDoc,
  V1ConversionDoc,
  V1EndpointDoc,
  V1ExitKind,
  V1GraphDoc,
  V1InstanceDoc,
  V1LexiconDoc,
  V1LocalRef,
  V1MeasureDoc,
  V1NodeDoc,
  V1ParamRangeDoc,
  V1SubgraphDoc,
};
