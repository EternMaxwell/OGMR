/**
 * Dedicated Native 0D Occult & Sympathetic Magic Preset Library (`examples/ts/presets/occult.ts`).
 *
 * All 38 presets target `ogmr.occult.v1` exclusively (`domain: "occult"`,
 * `group: "occult"`, `kind: "occult"`) with ZERO spatial concepts or measures.
 * Every graph exercises House Ashford & Vesper Circle rituals across all 12 native
 * occult measures (`spirit`, `vitality`, `blood`, `resonance`, `omen`, `corruption`,
 * `faith`, `aether`, `hex`, `dread`, `memory`, `vow`) and all 25 concepts (3 core
 * timing/echo + 22 occult conduits, wards, veils, summons, vows, consecration,
 * scopes, and divination), strictly respecting `ogmr.occult.v1` conversion
 * boundaries and exact binary64 dyadic sub-Markov channel weights.
 */
import {
  composedGraph,
  directGraph,
  dyadicBudgetPair,
  dyadicWeights,
  instEnd,
  makeChannel,
  makeConceptNode,
  makeEntryNode,
  makeLifNode,
  makeOccultGraph,
  makeSubgraph,
} from "./builders.ts";
import { OCCULT_LEXICON_ID } from "./lexicon.ts";
import type { PresetEntry, V1GraphDoc } from "./types.ts";

/* ========================================================================= */
/* Multi-Branch, LIF & Modular Composed Occult Graph Builders                */
/* ========================================================================= */

function buildTwinConduitRitualGraph(): V1GraphDoc {
  const subBlood = makeSubgraph(
    [
      makeEntryNode("in", "blood"),
      makeConceptNode("walk", "walk_bloodline", { maxHops: 3, hopDelay: 0.14 }, "blood"),
      makeConceptNode("echo", "channel", { rate: 0 }, "resonance"),
      makeConceptNode("flash", "channel", { rate: 0 }, "spirit"),
    ],
    [
      makeChannel("in", "walk", { weight: 1 }),
      makeChannel("walk", "echo", { exit: "match", weight: 1 }),
      makeChannel("walk", "flash", { exit: "rest", weight: 1 }),
    ],
    { id: "occult_sub_blood_conduit", doc: "Three-hop bloodline sympathetic conduit with spirit REST resonance" },
  );

  const subCovenant = makeSubgraph(
    [
      makeEntryNode("in", "faith"),
      makeConceptNode("walk", "walk_covenant", { maxHops: 3, hopDelay: 0.14 }, "faith"),
      makeConceptNode("bless", "channel", { rate: 0 }, "spirit"),
      makeConceptNode("seal", "channel", { rate: 0 }, "vow"),
    ],
    [
      makeChannel("in", "walk", { weight: 1 }),
      makeChannel("walk", "bless", { exit: "match", weight: 1 }),
      makeChannel("walk", "seal", { exit: "rest", weight: 1 }),
    ],
    { id: "occult_sub_covenant_conduit", doc: "Three-hop covenant sympathetic conduit with vow REST resonance" },
  );

  const [wBlood, wCov] = dyadicBudgetPair(0.5, 1);

  return composedGraph(
    OCCULT_LEXICON_ID,
    {
      occult_sub_blood_conduit: subBlood,
      occult_sub_covenant_conduit: subCovenant,
    },
    [makeEntryNode("in", "spirit")],
    [
      { graph: "occult_sub_blood_conduit", name: "blood_branch" },
      { graph: "occult_sub_covenant_conduit", name: "covenant_branch" },
    ],
    [
      makeChannel("in", instEnd("blood_branch", "in"), { weight: wBlood }),
      makeChannel("in", instEnd("covenant_branch", "in"), { weight: wCov }),
    ],
    "occult:twin-conduit-ritual",
    "Synchronized dual-conduit ritual splitting spirit simultaneously down bloodline and covenant ties.",
  );
}

function buildSympatheticPoppetStrikeGraph(): V1GraphDoc {
  const [wMark, wStrike] = dyadicBudgetPair(0.35, 1);
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "memory"),
      makeConceptNode("imprint", "mark_true_name", { strength: 22 }, "memory"),
      makeConceptNode("windup", "hold", { duration: 0.25 }, "memory"),
      makeConceptNode("walk", "walk_resonance", { maxHops: 3, hopDelay: 0.14 }, "hex"),
      makeConceptNode("strike", "channel", { rate: 0 }, "hex"),
      makeConceptNode("residue", "channel", { rate: 0 }, "dread"),
    ],
    [
      makeChannel("in", "imprint", { weight: wMark }),
      makeChannel("in", "windup", { weight: wStrike }),
      makeChannel("windup", "walk", { exit: "rest", weight: 1 }),
      makeChannel("walk", "strike", { exit: "match", weight: 1 }),
      makeChannel("walk", "residue", { exit: "rest", weight: 1 }),
    ],
    "occult:sympathetic-poppet-strike",
    "Inscribes a memory true-name mark first, then unseals a delayed hex strike across resonance ties.",
  );
}

function buildOathbreakerReboundGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "vow"),
      makeConceptNode("walk", "walk_covenant", { maxHops: 3, hopDelay: 0.14 }, "vow"),
      makeConceptNode("honor", "channel", { rate: 0 }, "vow"),
      makeConceptNode("self", "bind_ritualist", undefined, "vow"),
      makeConceptNode("recoil", "channel", { rate: 0 }, "dread"),
    ],
    [
      makeChannel("in", "walk", { weight: 1 }),
      makeChannel("walk", "honor", { exit: "match", weight: 1 }),
      makeChannel("walk", "self", { exit: "rest", weight: 1 }),
      makeChannel("self", "recoil", { exit: "flow", weight: 1 }),
    ],
    "occult:oathbreaker-rebound",
    "Walks covenant ties to reinforce sworn vows while rebounding unspent REST energy onto the ritualist as dread.",
  );
}

function buildSanctumFaithWardGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "faith"),
      makeConceptNode("sanctum", "scope_sanctum", undefined, "faith"),
      makeConceptNode("aegis", "ward", { strength: 80, upkeep: 12 }, "faith"),
      makeConceptNode("self", "bind_ritualist", undefined, "faith"),
      makeConceptNode("restored", "scope_sanctum", undefined, "faith"),
      makeConceptNode("shatter_echo", "channel", { rate: 0 }, "spirit"),
    ],
    [
      makeChannel("in", "sanctum", { weight: 1 }),
      makeChannel("sanctum", "aegis", { exit: "flow", weight: 1 }),
      makeChannel("aegis", "self", { exit: "rest", weight: 1 }),
      makeChannel("self", "restored", { exit: "flow", weight: 1 }),
      makeChannel("restored", "shatter_echo", { exit: "flow", weight: 1 }),
    ],
    "occult:sanctum-faith-ward",
    "Raises a reversible sanctum-wide faith ward that restores the defended sanctum with spirit on REST.",
  );
}

function buildBloodThornWardGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "blood"),
      makeConceptNode("thorn", "ward", { strength: 70, upkeep: 14 }, "blood"),
      makeConceptNode("retaliate", "channel", { rate: 0 }, "hex"),
    ],
    [
      makeChannel("in", "thorn", { weight: 1 }),
      makeChannel("thorn", "retaliate", { exit: "rest", weight: 1 }),
    ],
    "occult:blood-thorn-ward",
    "Orthogonal blood-measure ward that shatters out REST into retaliatory hex flux against the attacker when broken.",
  );
}

function buildWardShatterBacklashGraph(): V1GraphDoc {
  const [wDirect, wWalk] = dyadicBudgetPair(0.5, 1);
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "spirit"),
      makeConceptNode("shell", "ward", { strength: 45, upkeep: 10 }, "spirit"),
      makeConceptNode("recoil", "channel", { rate: 0 }, "dread"),
      makeConceptNode("backlash", "walk_curse", { maxHops: 2, hopDelay: 0.14 }, "dread"),
      makeConceptNode("strike", "channel", { rate: 0 }, "dread"),
      makeConceptNode("tail", "channel", { rate: 0 }, "hex"),
    ],
    [
      makeChannel("in", "shell", { weight: 1 }),
      makeChannel("shell", "recoil", { exit: "rest", weight: wDirect }),
      makeChannel("shell", "backlash", { exit: "rest", weight: wWalk }),
      makeChannel("backlash", "strike", { exit: "match", weight: 1 }),
      makeChannel("backlash", "tail", { exit: "rest", weight: 1 }),
    ],
    "occult:ward-shatter-backlash",
    "Fragile spirit ward designed to test BY_WORLD shatter backlash hitting the attacker directly and walking curse ties with dread.",
  );
}

function buildSpiritWispSummonGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "spirit"),
      makeConceptNode("wisp", "summon", { power: 60, upkeep: 12 }, "spirit"),
      makeConceptNode("aura", "channel", { rate: 0 }, "resonance"),
      makeConceptNode("dismiss", "channel", { rate: 0 }, "spirit"),
    ],
    [
      makeChannel("in", "wisp", { weight: 1 }),
      makeChannel("wisp", "aura", { exit: "flow", weight: 0.75 }),
      makeChannel("wisp", "dismiss", { exit: "rest", weight: 1 }),
    ],
    "occult:spirit-wisp-summon",
    "Manifests a live reversible spirit node channeling resonance through FLOW while sustained and releasing spirit on REST banishment.",
  );
}

function buildBloodFamiliarSummonGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "blood"),
      makeConceptNode("familiar", "summon", { power: 75, upkeep: 14 }, "blood"),
      makeConceptNode("siphon", "channel", { rate: 0 }, "blood"),
      makeConceptNode("spill", "channel", { rate: 0 }, "hex"),
    ],
    [
      makeChannel("in", "familiar", { weight: 1 }),
      makeChannel("familiar", "siphon", { exit: "flow", weight: 0.75 }),
      makeChannel("familiar", "spill", { exit: "rest", weight: 1 }),
    ],
    "occult:blood-familiar-summon",
    "Binds a sanguine familiar feeding blood along FLOW and spilling hex on banishment.",
  );
}

function buildNightmareShadeSummonGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "dread"),
      makeConceptNode("shade", "summon", { power: 80, upkeep: 15 }, "dread"),
      makeConceptNode("terror_aura", "channel", { rate: 0 }, "dread"),
      makeConceptNode("malediction", "channel", { rate: 0 }, "hex"),
    ],
    [
      makeChannel("in", "shade", { weight: 1 }),
      makeChannel("shade", "terror_aura", { exit: "flow", weight: 0.75 }),
      makeChannel("shade", "malediction", { exit: "rest", weight: 1 }),
    ],
    "occult:nightmare-shade-summon",
    "Summons an abyssal dread shade radiating a continuous FLOW terror aura and REST hex release.",
  );
}

function buildBloodSacrificeTransfuseGraph(): V1GraphDoc {
  const [wTransfuse, wInfuse] = dyadicBudgetPair(0.6, 1);
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "vitality"),
      makeConceptNode("kin", "scope_bloodline", undefined, "vitality"),
      makeConceptNode("draw", "transfuse", { ratio: 0.6 }, "vitality"),
      makeConceptNode("self", "bind_ritualist", undefined, "vitality"),
      makeConceptNode("infuse", "channel", { rate: 0 }, "spirit"),
    ],
    [
      makeChannel("in", "kin", { weight: wTransfuse }),
      makeChannel("kin", "draw", { exit: "flow", weight: 1 }),
      makeChannel("in", "self", { weight: wInfuse }),
      makeChannel("self", "infuse", { exit: "flow", weight: 1 }),
    ],
    "occult:blood-sacrifice-transfuse",
    "Transfers vitality across bloodline kin at 0.6 ratio while channeling converted spirit into the presiding ritualist.",
  );
}

function buildCorruptionOmenWatchGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "corruption"),
      makeConceptNode("sanc", "scope_sanctum", undefined, "corruption"),
      makeConceptNode("watch", "divine_measure", { threshold: 22, timeout: 8 }, "corruption"),
      makeConceptNode("sever", "sever_tie", { strength: 26 }, "hex"),
      makeConceptNode("aegis", "ward", { strength: 60, upkeep: 10 }, "hex"),
      makeConceptNode("fallback", "channel", { rate: 0 }, "dread"),
    ],
    [
      makeChannel("in", "sanc", { weight: 1 }),
      makeChannel("sanc", "watch", { exit: "flow", weight: 1 }),
      makeChannel("watch", "sever", { exit: "match", weight: 1 }),
      makeChannel("sever", "aegis", { exit: "match", weight: 1 }),
      makeChannel("sever", "aegis", { exit: "rest", weight: 1 }),
      makeChannel("watch", "fallback", { exit: "rest", weight: 1 }),
    ],
    "occult:corruption-omen-watch",
    "Corruption sentinel severing tainted links and chaining remaining hex flux into a containment ward.",
  );
}

function buildCurseTieExorcismGraph(): V1GraphDoc {
  const [wWard, wBless] = dyadicBudgetPair(0.5, 1);
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "faith"),
      makeConceptNode("divine", "divine_tie", { timeout: 4 }, "faith"),
      makeConceptNode("sever", "sever_tie", { strength: 24 }, "faith"),
      makeConceptNode("cleanse", "purge", { strength: 20 }, "spirit"),
      makeConceptNode("aegis", "ward", { strength: 65, upkeep: 10 }, "faith"),
      makeConceptNode("bless", "channel", { rate: 0 }, "faith"),
      makeConceptNode("rest_self", "bind_ritualist", undefined, "faith"),
      makeConceptNode("rest_sanc", "scope_sanctum", undefined, "faith"),
      makeConceptNode("fallback_ward", "ward", { strength: 65, upkeep: 10 }, "faith"),
      makeConceptNode("fallback", "channel", { rate: 0 }, "faith"),
    ],
    [
      makeChannel("in", "divine", { weight: 1 }),
      makeChannel("divine", "sever", { exit: "match", weight: 1 }),
      makeChannel("sever", "cleanse", { exit: "match", weight: 1 }),
      makeChannel("sever", "rest_self", { exit: "rest", weight: 1 }),
      makeChannel("cleanse", "aegis", { exit: "match", weight: wWard }),
      makeChannel("cleanse", "bless", { exit: "match", weight: wBless }),
      makeChannel("cleanse", "rest_self", { exit: "rest", weight: 1 }),
      makeChannel("divine", "rest_self", { exit: "rest", weight: 1 }),
      makeChannel("rest_self", "rest_sanc", { exit: "flow", weight: 1 }),
      makeChannel("rest_sanc", "fallback_ward", { exit: "flow", weight: wWard }),
      makeChannel("rest_sanc", "fallback", { exit: "flow", weight: wBless }),
    ],
    "occult:curse-tie-exorcism",
    "Detects active curse ties, severs the curse tie first with faith, purges lingering taint on the freed entity, and seals them with a faith ward and blessing (or sanctifies and wards the ritualist's sanctum on REST).",
  );
}

function buildOmenPendulumSealGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "omen"),
      makeConceptNode("seal", "hold", { duration: 1.4 }, "omen"),
      makeConceptNode("walk", "walk_resonance", { maxHops: 4, hopDelay: 0.14 }, "omen"),
      makeConceptNode("toll", "channel", { rate: 0 }, "omen"),
      makeConceptNode("echo", "channel", { rate: 0 }, "dread"),
    ],
    [
      makeChannel("in", "seal", { weight: 1 }),
      makeChannel("seal", "walk", { exit: "rest", weight: 1 }),
      makeChannel("walk", "toll", { exit: "match", weight: 1 }),
      makeChannel("walk", "echo", { exit: "rest", weight: 1 }),
    ],
    "occult:omen-pendulum-seal",
    "Seals portentous omen for 1.4s before swinging down 4 resonance ties on REST expiry.",
  );
}

function buildHexSentinelTrapGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "hex"),
      makeConceptNode("cov", "scope_covenant", undefined, "hex"),
      makeConceptNode("watch", "divine_measure", { threshold: 17, timeout: 8 }, "hex"),
      makeConceptNode("retaliate", "walk_curse", { maxHops: 3, hopDelay: 0.14 }, "hex"),
      makeConceptNode("bite", "channel", { rate: 0 }, "hex"),
      makeConceptNode("simmer", "channel", { rate: 0 }, "dread"),
    ],
    [
      makeChannel("in", "cov", { weight: 1 }),
      makeChannel("cov", "watch", { exit: "flow", weight: 1 }),
      makeChannel("watch", "retaliate", { exit: "match", weight: 1 }),
      makeChannel("retaliate", "bite", { exit: "match", weight: 1 }),
      makeChannel("retaliate", "simmer", { exit: "rest", weight: 1 }),
      makeChannel("watch", "simmer", { exit: "rest", weight: 1 }),
    ],
    "occult:hex-sentinel-trap",
    "Monitors covenant members for hex residue above 17 and springs a 3-hop curse counterwalk on MATCH.",
  );
}

function buildRelicAttunementLoopGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "aether"),
      makeConceptNode("relics", "scope_relic", undefined, "aether"),
      makeConceptNode("echoes", "split_echo", { count: 4, decay: 0.72 }, "aether"),
      makeConceptNode("walk", "walk_resonance", { maxHops: 3, hopDelay: 0.14 }, "aether"),
      makeConceptNode("chime", "channel", { rate: 0 }, "resonance"),
      makeConceptNode("spark", "channel", { rate: 0 }, "omen"),
    ],
    [
      makeChannel("in", "relics", { weight: 1 }),
      makeChannel("relics", "echoes", { exit: "flow", weight: 1 }),
      makeChannel("echoes", "walk", { exit: "match", weight: 1 }),
      makeChannel("walk", "chime", { exit: "match", weight: 1 }),
      makeChannel("walk", "spark", { exit: "rest", weight: 1 }),
      makeChannel("echoes", "spark", { exit: "rest", weight: 1 }),
    ],
    "occult:relic-attunement-loop",
    "Splits relic aether into 4 decaying echoes walking resonance ties and venting terminal REST into omen.",
  );
}

function buildBloodTitheLifAltarGraph(): V1GraphDoc {
  const [wSummon, wWard] = dyadicBudgetPair(0.5, 1);
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "blood"),
      makeLifNode("lif", "blood", 45, 7.5),
      makeConceptNode("beats", "pulse_repeat", { count: 3, interval: 0.25 }, "blood"),
      makeConceptNode("fam", "summon", { power: 55, upkeep: 11 }, "blood"),
      makeConceptNode("aegis", "ward", { strength: 55, upkeep: 10 }, "blood"),
      makeConceptNode("tithe", "channel", { rate: 0 }, "spirit"),
    ],
    [
      makeChannel("in", "lif", { weight: 1, bandwidth: 680 }),
      makeChannel("lif", "beats", { weight: 1 }),
      makeChannel("beats", "fam", { exit: "match", weight: wSummon }),
      makeChannel("beats", "aegis", { exit: "match", weight: wWard }),
      makeChannel("beats", "tithe", { exit: "rest", weight: 1 }),
    ],
    "occult:blood-tithe-lif-altar",
    "Finite-bandwidth blood tithe charging a LIF altar before pulsing triple blood summon and ward bursts.",
  );
}

function buildCrimsonCovenantCeremonyGraph(): V1GraphDoc {
  const subBrand = makeSubgraph(
    [
      makeEntryNode("in", "blood"),
      makeConceptNode("brand", "mark_true_name", { strength: 25 }, "blood"),
    ],
    [makeChannel("in", "brand", { weight: 1 })],
    { id: "ceremony_brand", doc: "True-name blood inscription" },
  );

  const subVow = makeSubgraph(
    [
      makeEntryNode("in", "blood"),
      makeConceptNode("cov", "scope_covenant", undefined, "blood"),
      makeConceptNode("oath", "bind_vow", { strength: 0.75, upkeep: 9 }, "blood"),
    ],
    [
      makeChannel("in", "cov", { weight: 1 }),
      makeChannel("cov", "oath", { exit: "flow", weight: 1 }),
    ],
    { id: "ceremony_vow", doc: "Reversible covenant vow binding" },
  );

  const subWalk = makeSubgraph(
    [
      makeEntryNode("in", "blood"),
      makeConceptNode("walk", "walk_covenant", { maxHops: 3, hopDelay: 0.14 }, "blood"),
      makeConceptNode("share", "channel", { rate: 0 }, "resonance"),
      makeConceptNode("tail", "channel", { rate: 0 }, "spirit"),
    ],
    [
      makeChannel("in", "walk", { weight: 1 }),
      makeChannel("walk", "share", { exit: "match", weight: 1 }),
      makeChannel("walk", "tail", { exit: "rest", weight: 1 }),
    ],
    { id: "ceremony_walk", doc: "Covenant sympathetic broadcast with spirit REST flash" },
  );

  const subSummon = makeSubgraph(
    [
      makeEntryNode("in", "blood"),
      makeConceptNode("manifest", "summon", { power: 65, upkeep: 12 }, "blood"),
      makeConceptNode("pulse", "channel", { rate: 0 }, "spirit"),
    ],
    [
      makeChannel("in", "manifest", { weight: 1 }),
      makeChannel("manifest", "pulse", { exit: "flow", weight: 1 }),
    ],
    { id: "ceremony_summon", doc: "Bound blood witness manifestation" },
  );

  const [wBrand, wVow, wWalk, wSummon] = dyadicWeights([0.2, 0.25, 0.25, 0.3], 1);

  return composedGraph(
    OCCULT_LEXICON_ID,
    {
      ceremony_brand: subBrand,
      ceremony_vow: subVow,
      ceremony_walk: subWalk,
      ceremony_summon: subSummon,
    },
    [makeEntryNode("in", "blood")],
    [
      { graph: "ceremony_brand", name: "brand_unit" },
      { graph: "ceremony_vow", name: "vow_unit" },
      { graph: "ceremony_walk", name: "walk_unit" },
      { graph: "ceremony_summon", name: "summon_unit" },
    ],
    [
      makeChannel("in", instEnd("brand_unit", "in"), { weight: wBrand! }),
      makeChannel("in", instEnd("vow_unit", "in"), { weight: wVow! }),
      makeChannel("in", instEnd("walk_unit", "in"), { weight: wWalk! }),
      makeChannel("in", instEnd("summon_unit", "in"), { weight: wSummon! }),
    ],
    "occult:crimson-covenant-ceremony",
    "Four-subgraph grand blood ritual combining true-name marking, reversible vows, covenant walking, and summoning.",
  );
}

function buildVesperWardAndScryGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in_faith", "faith"),
      makeConceptNode("sanc_f", "scope_sanctum", undefined, "faith"),
      makeConceptNode("aegis", "ward", { strength: 75, upkeep: 11 }, "faith"),
      makeEntryNode("in_omen", "omen"),
      makeConceptNode("sanc_o", "scope_sanctum", undefined, "omen"),
      makeConceptNode("scry", "divine_entity", { pierce: 95, timeout: 5 }, "omen"),
      makeConceptNode("mark", "mark_true_name", { strength: 22 }, "omen"),
      makeConceptNode("dread_echo", "channel", { rate: 0 }, "dread"),
    ],
    [
      makeChannel("in_faith", "sanc_f", { weight: 1 }),
      makeChannel("sanc_f", "aegis", { exit: "flow", weight: 1 }),
      makeChannel("in_omen", "sanc_o", { weight: 1 }),
      makeChannel("sanc_o", "scry", { exit: "flow", weight: 1 }),
      makeChannel("scry", "mark", { exit: "match", weight: 1 }),
      makeChannel("scry", "dread_echo", { exit: "rest", weight: 1 }),
    ],
    "occult:vesper-ward-and-scry",
    "Dual-entry Vesper Circle defense raising a sanctum faith ward while scrying intruders with omen true-name marks.",
  );
}

function buildBloodlineExorcismChainGraph(): V1GraphDoc {
  const stageCut = makeSubgraph(
    [
      makeEntryNode("in", "faith"),
      makeConceptNode("scan", "divine_tie", { timeout: 4 }, "faith"),
      makeConceptNode("cut", "sever_tie", { strength: 24 }, "faith"),
      makeConceptNode("seal", "channel", { rate: 0 }, "faith"),
      makeConceptNode("rest_self", "bind_ritualist", undefined, "faith"),
      makeConceptNode("rest_sanc", "scope_sanctum", undefined, "faith"),
      makeConceptNode("rest_seal", "channel", { rate: 0 }, "faith"),
    ],
    [
      makeChannel("in", "scan", { weight: 1 }),
      makeChannel("scan", "cut", { exit: "match", weight: 1 }),
      makeChannel("cut", "seal", { exit: "match", weight: 1 }),
      makeChannel("cut", "rest_self", { exit: "rest", weight: 1 }),
      makeChannel("scan", "rest_self", { exit: "rest", weight: 1 }),
      makeChannel("rest_self", "rest_sanc", { exit: "flow", weight: 1 }),
      makeChannel("rest_sanc", "rest_seal", { exit: "flow", weight: 1 }),
    ],
    { id: "exorcism_stage_cut", doc: "Phase 1: divine and sever curse ties, sealing residual faith" },
  );

  const stagePurge = makeSubgraph(
    [
      makeEntryNode("in", "faith"),
      makeConceptNode("wait", "hold", { duration: 0.25 }, "faith"),
      makeConceptNode("kin", "scope_bloodline", undefined, "faith"),
      makeConceptNode("cleanse", "purge", { strength: 20 }, "faith"),
      makeConceptNode("bless", "channel", { rate: 0 }, "faith"),
    ],
    [
      makeChannel("in", "wait", { weight: 1 }),
      makeChannel("wait", "kin", { exit: "rest", weight: 1 }),
      makeChannel("kin", "cleanse", { exit: "flow", weight: 1 }),
      makeChannel("cleanse", "bless", { exit: "match", weight: 1 }),
      makeChannel("cleanse", "bless", { exit: "rest", weight: 1 }),
    ],
    { id: "exorcism_stage_purge", doc: "Phase 2: bloodline purification sweep with faith blessing" },
  );

  const stageWard = makeSubgraph(
    [
      makeEntryNode("in", "faith"),
      makeConceptNode("wait", "hold", { duration: 0.5 }, "faith"),
      makeConceptNode("kin", "scope_bloodline", undefined, "faith"),
      makeConceptNode("protect", "ward", { strength: 65, upkeep: 10 }, "faith"),
    ],
    [
      makeChannel("in", "wait", { weight: 1 }),
      makeChannel("wait", "kin", { exit: "rest", weight: 1 }),
      makeChannel("kin", "protect", { exit: "flow", weight: 1 }),
    ],
    { id: "exorcism_stage_ward", doc: "Phase 3: post-purge protective ward" },
  );

  const [wCut, wPurge, wWard] = dyadicWeights([0.35, 0.35, 0.3], 1);

  return composedGraph(
    OCCULT_LEXICON_ID,
    {
      exorcism_stage_cut: stageCut,
      exorcism_stage_purge: stagePurge,
      exorcism_stage_ward: stageWard,
    },
    [makeEntryNode("in", "faith")],
    [
      { graph: "exorcism_stage_cut", name: "cut_phase" },
      { graph: "exorcism_stage_purge", name: "purge_phase" },
      { graph: "exorcism_stage_ward", name: "ward_phase" },
    ],
    [
      makeChannel("in", instEnd("cut_phase", "in"), { weight: wCut! }),
      makeChannel("in", instEnd("purge_phase", "in"), { weight: wPurge! }),
      makeChannel("in", instEnd("ward_phase", "in"), { weight: wWard! }),
    ],
    "occult:bloodline-exorcism-chain",
    "Three-phase timed exorcism chain: divine and sever curse ties, purge the bloodline, then raise protective wards.",
  );
}

function buildAstralSummonRelayGraph(): V1GraphDoc {
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "spirit"),
      makeConceptNode("conjure", "summon", { power: 70, upkeep: 12 }, "spirit"),
      makeConceptNode("relay", "walk_resonance", { maxHops: 3, hopDelay: 0.14 }, "aether"),
      makeConceptNode("shine", "channel", { rate: 0 }, "aether"),
      makeConceptNode("collapse", "channel", { rate: 0 }, "resonance"),
    ],
    [
      makeChannel("in", "conjure", { weight: 1 }),
      makeChannel("conjure", "relay", { exit: "flow", weight: 0.75 }),
      makeChannel("relay", "shine", { exit: "match", weight: 1 }),
      makeChannel("relay", "collapse", { exit: "rest", weight: 1 }),
      makeChannel("conjure", "collapse", { exit: "rest", weight: 1 }),
    ],
    "occult:astral-summon-relay",
    "Summons a spirit anchor whose FLOW exit relays aether across newly bound resonance ties and releases resonance on REST banishment.",
  );
}

function buildVitalitySanctuaryLifWellGraph(): V1GraphDoc {
  const [wGuardian, wRestore] = dyadicBudgetPair(0.5, 1);
  return directGraph(
    OCCULT_LEXICON_ID,
    [
      makeEntryNode("in", "vitality"),
      makeLifNode("lif", "vitality", 40, 7.5),
      makeConceptNode("guardian", "summon", { power: 65, upkeep: 11 }, "vitality"),
      makeConceptNode("kin", "scope_bloodline", undefined, "vitality"),
      makeConceptNode("restore", "channel", { rate: 0 }, "vitality"),
    ],
    [
      makeChannel("in", "lif", { weight: 1, bandwidth: 600 }),
      makeChannel("lif", "guardian", { weight: wGuardian }),
      makeChannel("lif", "kin", { weight: wRestore }),
      makeChannel("kin", "restore", { exit: "flow", weight: 1 }),
    ],
    "occult:vitality-sanctuary-lif-well",
    "Bandwidth-throttled vitality reservoir crossing a LIF threshold to manifest a living guardian and heal bloodline kin.",
  );
}

function buildTwinMirrorScryNetworkGraph(): V1GraphDoc {
  const scryUnit = makeSubgraph(
    [
      makeEntryNode("in", "aether"),
      makeConceptNode("scry", "divine_entity", { pierce: 105, timeout: 4 }, "aether"),
      makeConceptNode("brand", "mark_true_name", { strength: 20 }, "aether"),
      makeConceptNode("shroud", "veil", { strength: 55, upkeep: 8 }, "aether"),
    ],
    [
      makeChannel("in", "scry", { weight: 1 }),
      makeChannel("scry", "brand", { exit: "match", weight: 1 }),
      makeChannel("scry", "shroud", { exit: "rest", weight: 1 }),
    ],
    { id: "vesper_scry_unit", doc: "Reusable veil-piercing scry, true-name mark, and counter-veil unit" },
  );

  return composedGraph(
    OCCULT_LEXICON_ID,
    { vesper_scry_unit: scryUnit },
    [
      makeEntryNode("in", "aether"),
      makeConceptNode("echoes", "split_echo", { count: 2, decay: 0.75 }, "aether"),
      makeConceptNode("sanc", "scope_sanctum", undefined, "aether"),
      makeConceptNode("rel", "scope_relic", undefined, "aether"),
    ],
    [
      { graph: "vesper_scry_unit", name: "sanctum_mirror" },
      { graph: "vesper_scry_unit", name: "relic_mirror" },
    ],
    [
      makeChannel("in", "echoes", { weight: 1 }),
      makeChannel("echoes", "sanc", { exit: "match", weight: 1 }),
      makeChannel("sanc", instEnd("sanctum_mirror", "in"), { exit: "flow", weight: 1 }),
      makeChannel("echoes", "rel", { exit: "rest", weight: 1 }),
      makeChannel("rel", instEnd("relic_mirror", "in"), { exit: "flow", weight: 1 }),
    ],
    "occult:twin-mirror-scry-network",
    "Multi-instance reuse of a scrying subgraph across sanctum and relic scopes via split_echo.",
  );
}

function buildAshfordGrandSeanceGraph(): V1GraphDoc {
  const [wWard, wVeil] = dyadicBudgetPair(0.55, 1);
  const subWardCircle = makeSubgraph(
    [
      makeEntryNode("in", "aether"),
      makeConceptNode("sanc", "scope_sanctum", undefined, "aether"),
      makeConceptNode("aegis", "ward", { strength: 60, upkeep: 10 }, "aether"),
      makeConceptNode("shroud", "veil", { strength: 50, upkeep: 8 }, "aether"),
    ],
    [
      makeChannel("in", "sanc", { weight: 1 }),
      makeChannel("sanc", "aegis", { exit: "flow", weight: wWard }),
      makeChannel("sanc", "shroud", { exit: "flow", weight: wVeil }),
    ],
    { id: "seance_ward_circle", doc: "Sanctum aether ward and concealment veil" },
  );

  const [wConsecrate, wVow] = dyadicBudgetPair(0.5, 1);
  const subCovenantCircle = makeSubgraph(
    [
      makeEntryNode("in", "faith"),
      makeConceptNode("cov", "scope_covenant", undefined, "faith"),
      makeConceptNode("hallow", "consecrate", { strength: 1.8, upkeep: 9 }, "faith"),
      makeConceptNode("oath", "bind_vow", { strength: 0.7, upkeep: 8 }, "vow"),
    ],
    [
      makeChannel("in", "cov", { weight: 1 }),
      makeChannel("cov", "hallow", { exit: "flow", weight: wConsecrate }),
      makeChannel("cov", "oath", { exit: "flow", weight: wVow }),
    ],
    { id: "seance_covenant_circle", doc: "Covenant consecration and reversible oath binding" },
  );

  const [wInnerWard, wInnerCov] = dyadicBudgetPair(0.5, 1);
  const outerSeance = makeSubgraph(
    [makeEntryNode("in", "spirit")],
    [
      makeChannel("in", instEnd("ward_ring", "in"), { weight: wInnerWard }),
      makeChannel("in", instEnd("cov_ring", "in"), { weight: wInnerCov }),
    ],
    {
      id: "seance_outer_rite",
      doc: "Two-level nested ritual combining ward/veil protection with covenant consecration",
      subgraphs: {
        seance_ward_circle: subWardCircle,
        seance_covenant_circle: subCovenantCircle,
      },
      instances: [
        { graph: "seance_ward_circle", name: "ward_ring" },
        { graph: "seance_covenant_circle", name: "cov_ring" },
      ],
    },
  );

  return composedGraph(
    OCCULT_LEXICON_ID,
    { seance_outer_rite: outerSeance },
    [
      makeEntryNode("in", "spirit"),
      makeConceptNode("beats", "pulse_repeat", { count: 3, interval: 0.5 }, "spirit"),
      makeConceptNode("self", "bind_ritualist", undefined, "spirit"),
      makeConceptNode("avatar", "summon", { power: 60, upkeep: 11 }, "faith"),
    ],
    [{ graph: "seance_outer_rite", name: "seance" }],
    [
      makeChannel("in", "beats", { weight: 1 }),
      makeChannel("beats", instEnd("seance", "in"), { exit: "match", weight: 1 }),
      makeChannel("beats", "self", { exit: "rest", weight: 1 }),
      makeChannel("self", "avatar", { exit: "flow", weight: 1 }),
    ],
    "occult:ashford-grand-seance",
    "Two-level nested high ceremony pulsing sanctum wards, veils, consecration, vows, and a ritualist-bound faith summon.",
  );
}

/* ========================================================================= */
/* Exported Native 0D Occult Preset Catalog (38 Presets)                     */
/* ========================================================================= */

export const OCCULT_PRESETS: readonly PresetEntry[] = [
  /* --- Pillar 1: Four Classical Sympathetic Conduits (8) --- */
  {
    id: "occult:bloodline-wither-curse",
    kind: "occult",
    title: "Bloodline Wither Curse",
    what: "Walks 4 hops exclusively along bloodline ties from the Blood Chalice, channeling corruption at every reached kin.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "walk_bloodline(4) --MATCH--> channel(corruption) / --REST--> dread",
    featured: true,
    cards: ["walk_bloodline", "channel", "hex", "corruption", "dread"],
    preset: "chalice",
    budget: 240,
    graph: () =>
      makeOccultGraph({
        id: "occult:bloodline-wither-curse",
        doc: "Four-hop bloodline malediction channeling corruption across House Ashford kin.",
        entryMeasure: "hex",
        walk: {
          concept: "walk_bloodline",
          params: { maxHops: 4, hopDelay: 0.14 },
          measure: "hex",
          exit: "match",
        },
        rite: { concept: "channel", measure: "corruption" },
        fallback: { concept: "channel", measure: "dread" },
      }),
  },
  {
    id: "occult:covenant-oath-blessing",
    kind: "occult",
    title: "Covenant Oath Blessing",
    what: "Traverses 4 hops across sworn covenant links from the Covenant Altar, infusing spirit and sealing vows on REST.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "walk_covenant(4) --MATCH--> channel(spirit) / --REST--> vow",
    featured: true,
    cards: ["walk_covenant", "channel", "faith", "spirit", "vow"],
    preset: "altar",
    budget: 240,
    graph: () =>
      makeOccultGraph({
        id: "occult:covenant-oath-blessing",
        doc: "Four-hop covenant sanctification pouring spirit across sworn signatories.",
        entryMeasure: "faith",
        walk: {
          concept: "walk_covenant",
          params: { maxHops: 4, hopDelay: 0.14 },
          measure: "faith",
          exit: "match",
        },
        rite: { concept: "channel", measure: "spirit" },
        fallback: { concept: "channel", measure: "vow" },
      }),
  },
  {
    id: "occult:relic-resonance-echo",
    kind: "occult",
    title: "Relic Resonance Echo",
    what: "Scopes consecrated relics and walks 5 sympathetic resonance hops, channeling both omens and harmonic resonance.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_relic -> walk_resonance(5) --MATCH--> channel(omen + resonance)",
    featured: true,
    cards: ["scope_relic", "walk_resonance", "channel", "aether", "omen", "resonance"],
    preset: "mirror",
    budget: 240,
    graph: () =>
      makeOccultGraph({
        id: "occult:relic-resonance-echo",
        doc: "Five-hop relic resonance walk broadcasting prophetic omens.",
        entryMeasure: "aether",
        scope: { concept: "scope_relic", measure: "aether" },
        walk: {
          concept: "walk_resonance",
          params: { maxHops: 5, hopDelay: 0.13 },
          measure: "aether",
          exit: "match",
        },
        rites: [
          { concept: "channel", measure: "omen", weight: 0.6 },
          { concept: "channel", measure: "resonance", weight: 0.4 },
        ],
        fallback: { concept: "channel", measure: "resonance" },
      }),
  },
  {
    id: "occult:plague-curse-contagion",
    kind: "occult",
    title: "Plague Curse Contagion",
    what: "Spreads corruption exclusively along active curse ties from the Ossuary Reliquary, amplifying numinal dread.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "walk_curse(4) --MATCH--> channel(dread)",
    cards: ["walk_curse", "channel", "corruption", "dread"],
    preset: "reliquary",
    budget: 250,
    graph: () =>
      makeOccultGraph({
        id: "occult:plague-curse-contagion",
        doc: "Four-hop curse contagion carrying corruption into collective dread.",
        entryMeasure: "corruption",
        walk: {
          concept: "walk_curse",
          params: { maxHops: 4, hopDelay: 0.14 },
          measure: "corruption",
          exit: "match",
        },
        rite: { concept: "channel", measure: "dread" },
        fallback: { concept: "channel", measure: "corruption" },
      }),
  },
  {
    id: "occult:ancestral-blood-boon",
    kind: "occult",
    title: "Ancestral Blood Boon",
    what: "Transmutes blood along 3 bloodline hops (`blood -> spirit -> faith -> vitality`) to mend living House Ashford kin.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "walk_bloodline(3) --MATCH--> channel(vitality)",
    cards: ["walk_bloodline", "channel", "blood", "vitality", "spirit"],
    preset: "matriarch",
    budget: 250,
    graph: () =>
      makeOccultGraph({
        id: "occult:ancestral-blood-boon",
        doc: "Three-hop bloodline blessing converting sanguine energy into living vitality.",
        entryMeasure: "blood",
        walk: {
          concept: "walk_bloodline",
          params: { maxHops: 3, hopDelay: 0.14 },
          measure: "blood",
          exit: "match",
        },
        rite: { concept: "channel", measure: "vitality" },
        fallback: { concept: "channel", measure: "spirit" },
      }),
  },
  {
    id: "occult:twin-conduit-ritual",
    kind: "occult",
    title: "Twin Conduit Ritual",
    what: "Composed dual-subgraph ceremony launching synchronized bloodline and covenant walks from the Blood Chalice.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "composed(walk_bloodline + walk_covenant)",
    featured: true,
    cards: ["walk_bloodline", "walk_covenant", "channel", "spirit", "blood", "faith", "resonance", "vow"],
    preset: "chalice",
    budget: 320,
    graph: buildTwinConduitRitualGraph,
  },
  {
    id: "occult:sympathetic-poppet-strike",
    kind: "occult",
    title: "Sympathetic Poppet Strike",
    what: "Marks the target's true name in memory first, then unseals a delayed hex strike across resonance ties.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "mark_true_name(memory) + hold(0.25s) --REST--> walk_resonance(3) -> hex",
    featured: true,
    cards: ["mark_true_name", "hold", "walk_resonance", "channel", "memory", "hex", "dread"],
    preset: "portrait",
    budget: 270,
    graph: buildSympatheticPoppetStrikeGraph,
  },
  {
    id: "occult:oathbreaker-rebound",
    kind: "occult",
    title: "Oathbreaker Rebound",
    what: "Walks covenant ties to strengthen sworn vows while rebounding unspent REST energy onto the ritualist as dread.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "walk_covenant(3) --REST--> bind_ritualist -> channel(dread)",
    cards: ["walk_covenant", "bind_ritualist", "channel", "vow", "dread"],
    preset: "warden",
    budget: 240,
    graph: buildOathbreakerReboundGraph,
  },

  /* --- Pillar 2: Wards, Veils, Summons & Reversible Bindings (10) --- */
  {
    id: "occult:sanctum-faith-ward",
    kind: "occult",
    title: "Sanctum Faith Ward",
    what: "Erects a reversible sanctum-wide faith ward (HP 80) that intercepts hostile corruption/hexes and restores the defended sanctum with spirit on REST.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_sanctum -> ward(faith, 80, 12) --REST--> bind_ritualist -> scope_sanctum -> channel(spirit)",
    featured: true,
    cards: ["scope_sanctum", "bind_ritualist", "ward", "channel", "faith", "spirit"],
    preset: "altar",
    budget: 280,
    graph: buildSanctumFaithWardGraph,
  },
  {
    id: "occult:blood-thorn-ward",
    kind: "occult",
    title: "Blood Thorn Ward",
    what: "Orthogonal blood-measure ward (HP 70) that shatters out REST into retaliatory hex flux against the attacker when broken.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "ward(blood, 70, 14) --REST--> channel(hex)",
    featured: true,
    cards: ["ward", "channel", "blood", "hex"],
    preset: "matriarch",
    budget: 280,
    graph: buildBloodThornWardGraph,
  },
  {
    id: "occult:ward-shatter-backlash",
    kind: "occult",
    title: "Ward Shatter Backlash",
    what: "Fragile spirit ward (HP 45) engineered to test BY_WORLD shatter backlash striking the attacker directly and walking 2 curse hops with dread.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "ward(spirit, 45, 10) --REST--> channel(dread) + walk_curse(2) -> channel(dread)",
    featured: true,
    cards: ["ward", "walk_curse", "channel", "spirit", "dread", "hex"],
    preset: "heir",
    budget: 260,
    graph: buildWardShatterBacklashGraph,
  },
  {
    id: "occult:ash-shroud-veil",
    kind: "occult",
    title: "Ash Shroud Veil",
    what: "Wraps the entire Ashford bloodline in a reversible omen concealment veil (strength 75) blocking low-pierce divination.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_bloodline -> veil(omen, 75, 10) [reversible]",
    featured: true,
    cards: ["scope_bloodline", "veil", "omen"],
    preset: "chalice",
    budget: 260,
    graph: () =>
      makeOccultGraph({
        id: "occult:ash-shroud-veil",
        doc: "Reversible bloodline veil concealing Ashford kin from divination.",
        entryMeasure: "omen",
        scope: { concept: "scope_bloodline", measure: "omen" },
        rite: { concept: "veil", measure: "omen", params: { strength: 75, upkeep: 10 } },
      }),
  },
  {
    id: "occult:spirit-wisp-summon",
    kind: "occult",
    title: "Spirit Wisp Summon",
    what: "Manifests a live reversible spirit node linked by temporary covenant and resonance ties, radiating resonance via FLOW.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "summon(spirit, 60, 12) --FLOW--> channel(resonance) [reversible]",
    featured: true,
    cards: ["summon", "channel", "spirit", "resonance"],
    preset: "altar",
    budget: 270,
    graph: buildSpiritWispSummonGraph,
  },
  {
    id: "occult:blood-familiar-summon",
    kind: "occult",
    title: "Blood Familiar Summon",
    what: "Summons a sanguine familiar (power 75) channeling blood on FLOW and spilling hex on REST banishment.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "summon(blood, 75, 14) --FLOW--> channel(blood) / --REST--> hex",
    cards: ["summon", "channel", "blood", "hex"],
    preset: "chalice",
    budget: 290,
    graph: buildBloodFamiliarSummonGraph,
  },
  {
    id: "occult:nightmare-shade-summon",
    kind: "occult",
    title: "Nightmare Shade Summon",
    what: "Binds an abyssal dread manifestation (power 80) projecting a sustained FLOW terror aura.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "summon(dread, 80, 15) --FLOW--> channel(dread) / --REST--> hex",
    cards: ["summon", "channel", "dread", "hex"],
    preset: "reliquary",
    budget: 300,
    graph: buildNightmareShadeSummonGraph,
  },
  {
    id: "occult:sworn-covenant-vow",
    kind: "occult",
    title: "Sworn Covenant Vow",
    what: "Divines an unveiled signatory (pierce 50) and forges a live reversible covenant tie via bind_vow.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "divine_entity(50) --MATCH--> bind_vow(0.8, 10) [reversible]",
    featured: true,
    cards: ["divine_entity", "bind_vow", "channel", "vow"],
    preset: "warden",
    budget: 270,
    graph: () =>
      makeOccultGraph({
        id: "occult:sworn-covenant-vow",
        doc: "Scrys an unmasked entity and binds a reversible covenant vow tie.",
        entryMeasure: "vow",
        divination: { concept: "divine_entity", params: { pierce: 50, timeout: 4 }, measure: "vow" },
        rite: { concept: "bind_vow", measure: "vow", params: { strength: 0.8, upkeep: 10 } },
        fallback: { concept: "channel", measure: "vow" },
      }),
  },
  {
    id: "occult:consecrated-altar-circle",
    kind: "occult",
    title: "Consecrated Altar Circle",
    what: "Reversibly consecrates the inner sanctum (2.0x multiplier) while channeling aligned faith through the hallowed ground.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_sanctum -> consecrate(faith, 2.0, 12) + channel(faith)",
    cards: ["scope_sanctum", "consecrate", "channel", "faith"],
    preset: "altar",
    budget: 290,
    graph: () =>
      makeOccultGraph({
        id: "occult:consecrated-altar-circle",
        doc: "Reversible faith consecration amplifying sanctum channeling.",
        entryMeasure: "faith",
        scope: { concept: "scope_sanctum", measure: "faith" },
        rites: [
          { concept: "consecrate", measure: "faith", params: { strength: 2.0, upkeep: 12 }, weight: 0.55 },
          { concept: "channel", measure: "faith", weight: 0.45 },
        ],
      }),
  },
  {
    id: "occult:profaned-blood-altar",
    kind: "occult",
    title: "Profaned Blood Altar",
    what: "Corrupts a sanctum with an inverted consecration (1.8x) while radiating dread through the Ossuary crypt.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_sanctum -> consecrate(corruption, 1.8, 12) + channel(dread)",
    cards: ["scope_sanctum", "consecrate", "channel", "corruption", "dread"],
    preset: "reliquary",
    budget: 290,
    graph: () =>
      makeOccultGraph({
        id: "occult:profaned-blood-altar",
        doc: "Profane sanctum consecration paired with dread channeling.",
        entryMeasure: "corruption",
        scope: { concept: "scope_sanctum", measure: "corruption" },
        rites: [
          { concept: "consecrate", measure: "corruption", params: { strength: 1.8, upkeep: 12 }, weight: 0.55 },
          { concept: "channel", measure: "dread", weight: 0.45 },
        ],
      }),
  },

  /* --- Pillar 3: Divination, True Names, Transfusion & Exorcism (10) --- */
  {
    id: "occult:mirror-true-name-scry",
    kind: "occult",
    title: "Mirror True-Name Scry",
    what: "Peers through the Mirror of Ash at pierce 90 to locate sanctum presences and inscribe omen true-name marks.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_sanctum -> divine_entity(90) --MATCH--> mark_true_name(omen)",
    featured: true,
    cards: ["scope_sanctum", "divine_entity", "mark_true_name", "channel", "omen"],
    preset: "mirror",
    budget: 250,
    graph: () =>
      makeOccultGraph({
        id: "occult:mirror-true-name-scry",
        doc: "High-pierce sanctum scrying inscribing true-name marks on revealed entities.",
        entryMeasure: "omen",
        scope: { concept: "scope_sanctum", measure: "omen" },
        divination: { concept: "divine_entity", params: { pierce: 90, timeout: 4 }, measure: "omen" },
        rite: { concept: "mark_true_name", measure: "omen", params: { strength: 24 } },
        fallback: { concept: "channel", measure: "omen" },
      }),
  },
  {
    id: "occult:veil-piercing-inquisition",
    kind: "occult",
    title: "Veil-Piercing Inquisition",
    what: "Cuts through concealment veils up to strength 120 across the Ashford bloodline and executes an aetheric purge on MATCH.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_bloodline -> divine_entity(120) --MATCH--> purge(aether)",
    featured: true,
    cards: ["scope_bloodline", "divine_entity", "purge", "channel", "aether", "omen"],
    preset: "matriarch",
    budget: 270,
    graph: () =>
      makeOccultGraph({
        id: "occult:veil-piercing-inquisition",
        doc: "Maximum-acuity aetheric divination piercing bloodline veils to purge curses and corruption.",
        entryMeasure: "aether",
        scope: { concept: "scope_bloodline", measure: "aether" },
        divination: { concept: "divine_entity", params: { pierce: 120, timeout: 4 }, measure: "aether" },
        rite: { concept: "purge", measure: "aether", params: { strength: 12 } },
        fallback: { concept: "channel", measure: "omen" },
      }),
  },
  {
    id: "occult:corruption-omen-watch",
    kind: "occult",
    title: "Corruption Omen Watch",
    what: "Watches Ashford crypt corruption for 8s; crossing 22 severs tainted links and chains residual hex into a containment ward.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_sanctum -> divine_measure(corruption>=22, 8s) --MATCH--> sever_tie(hex) -> ward(hex)",
    cards: ["scope_sanctum", "divine_measure", "sever_tie", "ward", "corruption", "hex", "dread"],
    preset: "reliquary",
    budget: 260,
    graph: buildCorruptionOmenWatchGraph,
  },
  {
    id: "occult:blood-sacrifice-transfuse",
    kind: "occult",
    title: "Blood Sacrifice Transfuse",
    what: "Draws living vitality across bloodline kin via transfuse(0.6) while channeling converted spirit to the ritualist.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_bloodline -> transfuse(0.6) + bind_ritualist -> channel(spirit)",
    featured: true,
    cards: ["scope_bloodline", "transfuse", "bind_ritualist", "channel", "vitality", "spirit"],
    preset: "matriarch",
    budget: 270,
    graph: buildBloodSacrificeTransfuseGraph,
  },
  {
    id: "occult:curse-tie-exorcism",
    kind: "occult",
    title: "Curse Tie Exorcism",
    what: "Detects active curse ties via divine_tie, severs the curse tie first with faith, purges lingering taint on the freed entity, then seals them with a faith ward and blessing.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "divine_tie --MATCH--> sever_tie(faith) -> purge(spirit) -> ward(faith) + channel(faith)",
    featured: true,
    cards: ["divine_tie", "sever_tie", "purge", "ward", "channel", "faith", "spirit"],
    preset: "matriarch",
    budget: 270,
    graph: buildCurseTieExorcismGraph,
  },
  {
    id: "occult:grand-purification-rite",
    kind: "occult",
    title: "Grand Purification Rite",
    what: "Sweeps the Ashford crypt sanctum with faith purge, reversible consecration, and a direct faith blessing.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_sanctum -> purge(faith) + consecrate(faith) + channel(faith)",
    cards: ["scope_sanctum", "purge", "consecrate", "channel", "faith"],
    preset: "matriarch",
    budget: 310,
    graph: () =>
      makeOccultGraph({
        id: "occult:grand-purification-rite",
        doc: "Sanctum purification paired with lasting faith consecration and sanctification blessing.",
        entryMeasure: "faith",
        scope: { concept: "scope_sanctum", measure: "faith" },
        rites: [
          { concept: "purge", measure: "faith", params: { strength: 16 }, weight: 0.35 },
          { concept: "consecrate", measure: "faith", params: { strength: 2.2, upkeep: 11 }, weight: 0.35 },
          { concept: "channel", measure: "faith", weight: 0.3 },
        ],
      }),
  },
  {
    id: "occult:omen-pendulum-seal",
    kind: "occult",
    title: "Omen Pendulum Seal",
    what: "Holds prophetic omen in a 1.4s sealed pause before unsealing into a 4-hop resonance walk from the Bell Tower.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "hold(1.4s) --REST--> walk_resonance(4) --MATCH--> channel(omen)",
    cards: ["hold", "walk_resonance", "channel", "omen", "dread"],
    preset: "bell",
    budget: 250,
    graph: buildOmenPendulumSealGraph,
  },
  {
    id: "occult:hex-sentinel-trap",
    kind: "occult",
    title: "Hex Sentinel Trap",
    what: "Monitors covenant members for hex residue above 17 over 8s and counters with a 3-hop curse walk on MATCH.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_covenant -> divine_measure(hex>=17, 8s) --MATCH--> walk_curse(3)",
    cards: ["scope_covenant", "divine_measure", "walk_curse", "channel", "hex", "dread"],
    preset: "matriarch",
    budget: 260,
    graph: buildHexSentinelTrapGraph,
  },
  {
    id: "occult:relic-attunement-loop",
    kind: "occult",
    title: "Relic Attunement Loop",
    what: "Splits relic aether into 4 decaying harmonic echoes (decay 0.72), each walking 3 sympathetic resonance hops.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_relic -> split_echo(4, 0.72) --MATCH--> walk_resonance(3)",
    cards: ["scope_relic", "split_echo", "walk_resonance", "channel", "aether", "resonance", "omen"],
    preset: "mirror",
    budget: 280,
    graph: buildRelicAttunementLoopGraph,
  },
  {
    id: "occult:blood-tithe-lif-altar",
    kind: "occult",
    title: "Blood Tithe LIF Altar",
    what: "Finite-bandwidth blood offering (B=680) charges a leaky altar LIF threshold (45) before firing 3 summon and ward pulses.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "B=680 -> LIF(45, leak=7.5) -> pulse_repeat(3) -> summon + ward",
    featured: true,
    cards: ["LIF", "bandwidth", "pulse_repeat", "summon", "ward", "channel", "blood", "spirit"],
    preset: "chalice",
    budget: 340,
    graph: buildBloodTitheLifAltarGraph,
  },

  /* --- Pillar 4: High-Order Multi-Subgraph Occult Ceremonies (10) --- */
  {
    id: "occult:crimson-covenant-ceremony",
    kind: "occult",
    title: "Crimson Covenant Ceremony",
    what: "Four-subgraph blood rite uniting true-name inscription, reversible vows, covenant walking, and a blood witness summon.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "composed(mark_true_name + bind_vow + walk_covenant + summon)",
    featured: true,
    cards: ["mark_true_name", "bind_vow", "walk_covenant", "summon", "blood", "resonance", "spirit"],
    preset: "chalice",
    budget: 380,
    graph: buildCrimsonCovenantCeremonyGraph,
  },
  {
    id: "occult:vesper-ward-and-scry",
    kind: "occult",
    title: "Vesper Ward and Scry",
    what: "Dual-entry defense pairing a sanctum faith ward with parallel omen divination that brands unmasked intruders.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "dual-entry(faith -> ward + omen -> divine_entity -> mark_true_name)",
    featured: true,
    cards: ["scope_sanctum", "ward", "divine_entity", "mark_true_name", "faith", "omen", "dread"],
    preset: "mirror",
    budget: 320,
    graph: buildVesperWardAndScryGraph,
  },
  {
    id: "occult:bloodline-exorcism-chain",
    kind: "occult",
    title: "Bloodline Exorcism Chain",
    what: "Three staged subgraphs first sever active curse ties, then purge House Ashford kin, then seal the bloodline with wards.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "composed(divine_tie -> sever_tie -> hold -> purge -> hold -> ward)",
    featured: true,
    cards: ["divine_tie", "sever_tie", "hold", "scope_bloodline", "purge", "ward", "faith"],
    preset: "matriarch",
    budget: 360,
    graph: buildBloodlineExorcismChainGraph,
  },
  {
    id: "occult:astral-summon-relay",
    kind: "occult",
    title: "Astral Summon Relay",
    what: "Manifests a spirit entity and routes its live FLOW exit into an aetheric resonance walk across its freshly forged ties.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "summon(spirit) --FLOW--> walk_resonance(aether) -> channel(aether)",
    featured: true,
    cards: ["summon", "walk_resonance", "channel", "spirit", "aether", "resonance"],
    preset: "archivist",
    budget: 300,
    graph: buildAstralSummonRelayGraph,
  },
  {
    id: "occult:pure-resonance-tuning",
    kind: "occult",
    title: "Pure Resonance Tuning",
    what: "Exercises resonance directly as a terminal-sink entry measure across consecrated relics and 4 harmonic hops.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_relic -> walk_resonance(4) --MATCH--> channel(resonance)",
    cards: ["scope_relic", "walk_resonance", "channel", "resonance"],
    preset: "bell",
    budget: 220,
    graph: () =>
      makeOccultGraph({
        id: "occult:pure-resonance-tuning",
        doc: "Pure harmonic resonance walk across consecrated sanctum relics.",
        entryMeasure: "resonance",
        scope: { concept: "scope_relic", measure: "resonance" },
        walk: {
          concept: "walk_resonance",
          params: { maxHops: 4, hopDelay: 0.14 },
          measure: "resonance",
          exit: "match",
        },
        rite: { concept: "channel", measure: "resonance" },
        fallback: { concept: "channel", measure: "resonance" },
      }),
  },
  {
    id: "occult:archivist-memory-transfusion",
    kind: "occult",
    title: "Archivist Memory Transfusion",
    what: "Siphons inscribed psychic memory across covenant scholars while shrouding the archive behind a reversible memory veil.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_covenant -> transfuse(memory) + veil(memory)",
    cards: ["scope_covenant", "transfuse", "veil", "memory"],
    preset: "archivist",
    budget: 260,
    graph: () =>
      makeOccultGraph({
        id: "occult:archivist-memory-transfusion",
        doc: "Covenant memory transfusion protected by a reversible memory veil.",
        entryMeasure: "memory",
        scope: { concept: "scope_covenant", measure: "memory" },
        rites: [
          { concept: "transfuse", measure: "memory", params: { ratio: 0.65 }, weight: 0.55 },
          { concept: "veil", measure: "memory", params: { strength: 65, upkeep: 9 }, weight: 0.45 },
        ],
      }),
  },
  {
    id: "occult:sanctum-faith-sentinel",
    kind: "occult",
    title: "Sanctum Faith Sentinel",
    what: "Watches spirit saturation in the Ashford crypt for 4s; exceeding 45 triggers vow purification, an oath ward, and a faith blessing (or channels faith on REST).",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "scope_sanctum -> divine_measure(spirit>=45, 4s) --MATCH--> purge(vow) + ward(vow) + channel(faith)",
    cards: ["scope_sanctum", "divine_measure", "purge", "ward", "channel", "spirit", "vow", "faith"],
    preset: "chalice",
    budget: 270,
    graph: () =>
      makeOccultGraph({
        id: "occult:sanctum-faith-sentinel",
        doc: "Spirit-triggered sanctum watch activating vow purification, oath warding, and faith sanctification.",
        entryMeasure: "spirit",
        scope: { concept: "scope_sanctum", measure: "spirit" },
        divination: { concept: "divine_measure", params: { threshold: 45, timeout: 4 }, measure: "spirit" },
        rites: [
          { concept: "purge", measure: "vow", params: { strength: 16 }, weight: 0.35 },
          { concept: "ward", measure: "vow", params: { strength: 65, upkeep: 10 }, weight: 0.35 },
          { concept: "channel", measure: "faith", weight: 0.3 },
        ],
        fallback: { concept: "channel", measure: "faith" },
      }),
  },
  {
    id: "occult:vitality-sanctuary-lif-well",
    kind: "occult",
    title: "Vitality Sanctuary LIF Well",
    what: "Bandwidth-throttled vitality (B=600) fills a leaky LIF well (40) to summon a living guardian and heal bloodline kin.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "B=600 -> LIF(40, leak=7.5) -> summon(vitality) + scope_bloodline -> channel(vitality)",
    cards: ["LIF", "bandwidth", "summon", "scope_bloodline", "channel", "vitality"],
    preset: "heir",
    budget: 320,
    graph: buildVitalitySanctuaryLifWellGraph,
  },
  {
    id: "occult:twin-mirror-scry-network",
    kind: "occult",
    title: "Twin Mirror Scry Network",
    what: "Instantiates one veil-piercing scry/mark/veil subgraph twice across sanctum and relic scopes via split_echo.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "split_echo -> 2x composed(divine_entity -> mark_true_name / veil)",
    cards: ["split_echo", "scope_sanctum", "scope_relic", "divine_entity", "mark_true_name", "veil", "aether"],
    preset: "mirror",
    budget: 330,
    graph: buildTwinMirrorScryNetworkGraph,
  },
  {
    id: "occult:ashford-grand-seance",
    kind: "occult",
    title: "Ashford Grand Seance",
    what: "Two-level nested ceremony pulsing sanctum wards, veils, covenant consecration, vows, and a ritualist-bound faith summon.",
    domain: "occult",
    group: "occult",
    lexicon: OCCULT_LEXICON_ID,
    technique: "pulse_repeat -> nested(ward+veil, consecrate+bind_vow) / REST -> summon(faith)",
    featured: true,
    cards: [
      "pulse_repeat",
      "scope_sanctum",
      "scope_covenant",
      "ward",
      "veil",
      "consecrate",
      "bind_vow",
      "bind_ritualist",
      "summon",
      "spirit",
      "aether",
      "faith",
      "vow",
    ],
    preset: "altar",
    budget: 420,
    graph: buildAshfordGrandSeanceGraph,
  },
];
