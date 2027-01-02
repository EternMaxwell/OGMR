/**
 * Dedicated Native 0D Social Network Preset Library (`examples/ts/presets/social.ts`).
 *
 * All 38 presets target `ogmr.social.v1` exclusively (`domain: "social"`,
 * `group: "social"`, `kind: "social"`) with ZERO spatial concepts or measures.
 * Every graph exercises Harbour City civic dynamics across all 12 native social
 * measures (`attention`, `trust`, `distrust`, `rumor`, `reputation`, `scandal`,
 * `influence`, `fear`, `morale`, `legitimacy`, `solidarity`, `grievance`) and all
 * 22 concepts (3 core timing/echo + 19 social scopes, propagation, rhetoric,
 * institutions, and sensors), strictly respecting `ogmr.social.v1` conversion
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
  makeSocialGraph,
  makeSubgraph,
} from "./builders.ts";
import { SOCIAL_LEXICON_ID } from "./lexicon.ts";
import type { PresetEntry, V1GraphDoc } from "./types.ts";

/* ========================================================================= */
/* Multi-Branch, LIF & Modular Composed Social Graph Builders                */
/* ========================================================================= */

function buildStreisandBackfireGraph(): V1GraphDoc {
  const [wCensor, wSpread] = dyadicBudgetPair(0.4, 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "influence"),
      makeConceptNode("gag", "censor", { strength: 32, upkeep: 10 }, "influence"),
      makeConceptNode("spread", "propagate", { maxHops: 4, minTrust: 0.25, hopDelay: 0.14 }, "rumor"),
      makeConceptNode("whisper_out", "express", { rate: 0 }, "rumor"),
      makeConceptNode("backfire", "leak", { virality: 2.8 }, "scandal"),
    ],
    [
      makeChannel("in", "gag", { weight: wCensor }),
      makeChannel("in", "spread", { weight: wSpread }),
      makeChannel("spread", "whisper_out", { exit: "match", weight: 1 }),
      makeChannel("spread", "backfire", { exit: "rest", weight: 1 }),
    ],
    "social:streisand-censorship-backfire",
    "Active censorship suppresses outbound rumor propagation, forcing residual flux out REST into a covert scandal leak.",
  );
}

function buildWatchCurfewSuppressionGraph(): V1GraphDoc {
  const [wCensor, wLegitimacy] = dyadicBudgetPair(0.55, 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "influence"),
      makeConceptNode("rivals", "scope_rivals", undefined, "influence"),
      makeConceptNode("edict", "censor", { strength: 32, upkeep: 10 }, "influence"),
      makeConceptNode("watch", "scope_faction", undefined, "influence"),
      makeConceptNode("mandate", "express", { rate: 0 }, "legitimacy"),
    ],
    [
      makeChannel("in", "rivals", { weight: wCensor }),
      makeChannel("rivals", "edict", { exit: "flow", weight: 1 }),
      makeChannel("in", "watch", { weight: wLegitimacy }),
      makeChannel("watch", "mandate", { exit: "flow", weight: 1 }),
    ],
    "social:watch-curfew-suppression",
    "Imposes reversible Watch curfew censorship on rival factions while reinforcing Watch legitimacy across its own ranks.",
  );
}

function buildPublicApologyGraph(): V1GraphDoc {
  const [wSelf, wNbrs] = dyadicBudgetPair(0.45, 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "reputation"),
      makeConceptNode("self", "bind_speaker", undefined, "reputation"),
      makeConceptNode("restore", "express", { rate: 0 }, "reputation"),
      makeConceptNode("nbrs", "scope_neighbors", { depth: 1 }, "reputation"),
      makeConceptNode("mend", "debate", { pressure: 22 }, "trust"),
    ],
    [
      makeChannel("in", "self", { weight: wSelf }),
      makeChannel("self", "restore", { exit: "flow", weight: 1 }),
      makeChannel("in", "nbrs", { weight: wNbrs }),
      makeChannel("nbrs", "mend", { exit: "flow", weight: 1 }),
    ],
    "social:public-apology-restoration",
    "Rebinds speaker reputation directly while opening a 1-hop trust debate with immediate neighbors.",
  );
}

function buildCivicInstitutionAuditGraph(): V1GraphDoc {
  const subCensor = makeSubgraph(
    [
      makeEntryNode("in", "influence"),
      makeConceptNode("nbrs", "scope_neighbors", { depth: 1 }, "influence"),
      makeConceptNode("edict", "censor", { strength: 25, upkeep: 8 }, "influence"),
    ],
    [
      makeChannel("in", "nbrs", { weight: 1 }),
      makeChannel("nbrs", "edict", { exit: "flow", weight: 1 }),
    ],
    { id: "civic_sub_censor", doc: "Reversible neighborhood censorship ordinance" },
  );

  const subDebate = makeSubgraph(
    [
      makeEntryNode("in", "legitimacy"),
      makeConceptNode("city", "scope_city", undefined, "legitimacy"),
      makeConceptNode("hearing", "debate", { pressure: 20 }, "legitimacy"),
    ],
    [
      makeChannel("in", "city", { weight: 1 }),
      makeChannel("city", "hearing", { exit: "flow", weight: 1 }),
    ],
    { id: "civic_sub_debate", doc: "Citywide legitimacy tribunal debate" },
  );

  const subPact = makeSubgraph(
    [
      makeEntryNode("in", "trust"),
      makeConceptNode("bridge", "scope_bridge", undefined, "trust"),
      makeConceptNode("accord", "forge_pact", { strength: 0.6, upkeep: 8 }, "trust"),
    ],
    [
      makeChannel("in", "bridge", { weight: 1 }),
      makeChannel("bridge", "accord", { exit: "flow", weight: 1 }),
    ],
    { id: "civic_sub_pact", doc: "Reversible cross-faction trust pact" },
  );

  const [wCensor, wDebate, wPact] = dyadicWeights([0.3, 0.35, 0.35], 1);

  return composedGraph(
    SOCIAL_LEXICON_ID,
    {
      civic_sub_censor: subCensor,
      civic_sub_debate: subDebate,
      civic_sub_pact: subPact,
    },
    [makeEntryNode("in", "reputation")],
    [
      { graph: "civic_sub_censor", name: "censor_unit" },
      { graph: "civic_sub_debate", name: "debate_unit" },
      { graph: "civic_sub_pact", name: "pact_unit" },
    ],
    [
      makeChannel("in", instEnd("censor_unit", "in"), { weight: wCensor! }),
      makeChannel("in", instEnd("debate_unit", "in"), { weight: wDebate! }),
      makeChannel("in", instEnd("pact_unit", "in"), { weight: wPact! }),
    ],
    "social:civic-institution-audit",
    "Modular 3-subgraph civic package combining reversible censorship, public debate, and cross-faction pact.",
  );
}

function buildPopulistUprisingGraph(): V1GraphDoc {
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in_grievance", "grievance"),
      makeConceptNode("nbrs_g", "scope_neighbors", { depth: 2 }, "grievance"),
      makeConceptNode("march", "mobilize", { threshold: 24 }, "grievance"),
      makeEntryNode("in_attention", "attention"),
      makeConceptNode("nbrs_a", "scope_neighbors", { depth: 2 }, "attention"),
      makeConceptNode("megaphone", "amplify", { gain: 2.2, upkeep: 8 }, "attention"),
    ],
    [
      makeChannel("in_grievance", "nbrs_g", { weight: 1 }),
      makeChannel("nbrs_g", "march", { exit: "flow", weight: 1 }),
      makeChannel("in_attention", "nbrs_a", { weight: 1 }),
      makeChannel("nbrs_a", "megaphone", { exit: "flow", weight: 1 }),
    ],
    "social:populist-uprising",
    "Dual-entry street mobilization pairing amplified attention with 2-hop grievance mobilization.",
  );
}

function buildPalaceCoupMobilizeGraph(): V1GraphDoc {
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in_fear", "fear"),
      makeConceptNode("rivals_f", "scope_rivals", undefined, "fear"),
      makeConceptNode("leader", "sense_leader", { timeout: 0 }, "fear"),
      makeConceptNode("oust", "ostracize", { strength: 0.8, upkeep: 10 }, "fear"),
      makeConceptNode("dread_out", "express", { rate: 0 }, "fear"),
      makeEntryNode("in_solidarity", "solidarity"),
      makeConceptNode("rivals", "scope_rivals", undefined, "solidarity"),
      makeConceptNode("coup", "mobilize", { threshold: 30 }, "solidarity"),
    ],
    [
      makeChannel("in_fear", "rivals_f", { weight: 1 }),
      makeChannel("rivals_f", "leader", { exit: "flow", weight: 1 }),
      makeChannel("leader", "oust", { exit: "match", weight: 1 }),
      makeChannel("leader", "dread_out", { exit: "rest", weight: 1 }),
      makeChannel("in_solidarity", "rivals", { weight: 1 }),
      makeChannel("rivals", "coup", { exit: "flow", weight: 1 }),
    ],
    "social:palace-coup-mobilize",
    "Dual-entry palace coup isolating the rival civic leader via fear (or venting fear via REST when no rival leader stands) while mobilizing rival solidarity.",
  );
}

function buildExcommunicationSpiralGraph(): V1GraphDoc {
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "distrust"),
      makeConceptNode("prop", "propagate", { maxHops: 3, minTrust: 0.15, hopDelay: 0.14 }, "distrust"),
      makeConceptNode("shun", "ostracize", { strength: 0.65, upkeep: 9 }, "distrust"),
      makeConceptNode("self", "bind_speaker", undefined, "distrust"),
      makeConceptNode("backlash", "express", { rate: 0 }, "distrust"),
    ],
    [
      makeChannel("in", "prop", { weight: 1 }),
      makeChannel("prop", "shun", { exit: "match", weight: 1 }),
      makeChannel("prop", "self", { exit: "rest", weight: 1 }),
      makeChannel("self", "backlash", { exit: "flow", weight: 1 }),
    ],
    "social:excommunication-spiral",
    "Propagates distrust into rolling ostracism while routing unspent REST backlash onto the originating speaker.",
  );
}

function buildGrassrootsLifMovementGraph(): V1GraphDoc {
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "solidarity"),
      makeLifNode("lif", "solidarity", 45, 7.5),
      makeConceptNode("nbrs", "scope_neighbors", { depth: 2 }, "solidarity"),
      makeConceptNode("rally", "mobilize", { threshold: 22 }, "solidarity"),
    ],
    [
      makeChannel("in", "lif", { weight: 1, bandwidth: 680 }),
      makeChannel("lif", "nbrs", { weight: 1 }),
      makeChannel("nbrs", "rally", { exit: "flow", weight: 1 }),
    ],
    "social:grassroots-lif-movement",
    "Finite-bandwidth solidarity trickle charging a leaky integrate-and-fire threshold before bursting into 2-hop mobilization.",
  );
}

function buildMultiWaveGossipGraph(): V1GraphDoc {
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "rumor"),
      makeConceptNode("waves", "pulse_repeat", { count: 4, interval: 0.4 }, "rumor"),
      makeConceptNode("spread", "propagate", { maxHops: 3, minTrust: 0.2, hopDelay: 0.13 }, "rumor"),
      makeConceptNode("tell", "express", { rate: 0 }, "rumor"),
      makeConceptNode("sting", "leak", { virality: 1.5 }, "distrust"),
    ],
    [
      makeChannel("in", "waves", { weight: 1 }),
      makeChannel("waves", "spread", { exit: "match", weight: 1 }),
      makeChannel("spread", "tell", { exit: "match", weight: 1 }),
      makeChannel("spread", "sting", { exit: "rest", weight: 1 }),
      makeChannel("waves", "sting", { exit: "rest", weight: 1 }),
    ],
    "social:multi-wave-gossip",
    "Fires 4 staggered rumor propagation waves spaced 0.4s apart and vents residual flux into distrust.",
  );
}

function buildDelayedOctoberSurpriseGraph(): V1GraphDoc {
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "scandal"),
      makeConceptNode("seal", "hold", { duration: 1.5 }, "scandal"),
      makeConceptNode("city", "scope_city", undefined, "scandal"),
      makeConceptNode("drop", "leak", { virality: 2.8 }, "scandal"),
    ],
    [
      makeChannel("in", "seal", { weight: 1 }),
      makeChannel("seal", "city", { exit: "rest", weight: 1 }),
      makeChannel("city", "drop", { exit: "flow", weight: 1 }),
    ],
    "social:delayed-october-surprise",
    "Seals scandal dossier inside a pure B_eff = 0 timed hold for 1.5s before releasing a citywide leak via REST.",
  );
}

function buildEchoPropagandaLoopGraph(): V1GraphDoc {
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "attention"),
      makeConceptNode("echoes", "split_echo", { count: 4, decay: 0.7 }, "attention"),
      makeConceptNode("prop", "propagate", { maxHops: 3, minTrust: 0.2, hopDelay: 0.14 }, "rumor"),
      makeConceptNode("spread", "express", { rate: 0 }, "rumor"),
      makeConceptNode("tail", "express", { rate: 0 }, "rumor"),
      makeConceptNode("residual", "express", { rate: 0 }, "attention"),
    ],
    [
      makeChannel("in", "echoes", { weight: 1 }),
      makeChannel("echoes", "prop", { exit: "match", weight: 1 }),
      makeChannel("prop", "spread", { exit: "match", weight: 1 }),
      makeChannel("prop", "tail", { exit: "rest", weight: 1 }),
      makeChannel("echoes", "residual", { exit: "rest", weight: 1 }),
    ],
    "social:echo-propaganda-loop",
    "Splits attention into 4 decaying echoes driving cascading rumor propagation across Harbour City.",
  );
}

function buildDualEntryCoalitionSummitGraph(): V1GraphDoc {
  const [wPact, wRallyT] = dyadicBudgetPair(0.55, 1);
  const [wDebate, wRallyL] = dyadicBudgetPair(0.5, 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in_trust", "trust"),
      makeConceptNode("bridge", "scope_bridge", undefined, "trust"),
      makeConceptNode("pact", "forge_pact", { strength: 0.7, upkeep: 9 }, "trust"),
      makeEntryNode("in_legitimacy", "legitimacy"),
      makeConceptNode("city", "scope_city", undefined, "legitimacy"),
      makeConceptNode("tribunal", "debate", { pressure: 22 }, "legitimacy"),
      makeConceptNode("rally", "mobilize", { threshold: 25 }, "morale"),
    ],
    [
      makeChannel("in_trust", "bridge", { weight: 1 }),
      makeChannel("bridge", "pact", { exit: "flow", weight: wPact }),
      makeChannel("bridge", "rally", { exit: "flow", weight: wRallyT }),
      makeChannel("in_legitimacy", "city", { weight: 1 }),
      makeChannel("city", "tribunal", { exit: "flow", weight: wDebate }),
      makeChannel("city", "rally", { exit: "flow", weight: wRallyL }),
    ],
    "social:dual-entry-coalition-summit",
    "Dual-entry summit where trust bridges and civic legitimacy converge into shared morale mobilization.",
  );
}

function buildTriStageElectionCampaignGraph(): V1GraphDoc {
  const stageListen = makeSubgraph(
    [
      makeEntryNode("in", "reputation"),
      makeConceptNode("city", "scope_city", undefined, "reputation"),
      makeConceptNode("swing", "sense_swing", { timeout: 4 }, "reputation"),
    ],
    [
      makeChannel("in", "city", { weight: 1 }),
      makeChannel("city", "swing", { exit: "flow", weight: 1 }),
    ],
    { id: "campaign_listen", doc: "Stage 1: citywide swing-actor scouting" },
  );

  const [wAmp, wDeb] = dyadicBudgetPair(0.45, 1);
  const stagePersuade = makeSubgraph(
    [
      makeEntryNode("in", "reputation"),
      makeConceptNode("fac", "scope_faction", undefined, "reputation"),
      makeConceptNode("amp", "amplify", { gain: 2.0, upkeep: 8 }, "reputation"),
      makeConceptNode("deb", "debate", { pressure: 22 }, "legitimacy"),
    ],
    [
      makeChannel("in", "fac", { weight: 1 }),
      makeChannel("fac", "amp", { exit: "flow", weight: wAmp }),
      makeChannel("fac", "deb", { exit: "flow", weight: wDeb }),
    ],
    { id: "campaign_persuade", doc: "Stage 2: faction amplification and legitimacy debate" },
  );

  const stageTurnout = makeSubgraph(
    [
      makeEntryNode("in", "trust"),
      makeConceptNode("nbrs", "scope_neighbors", { depth: 2 }, "trust"),
      makeConceptNode("vote", "mobilize", { threshold: 22 }, "morale"),
    ],
    [
      makeChannel("in", "nbrs", { weight: 1 }),
      makeChannel("nbrs", "vote", { exit: "flow", weight: 1 }),
    ],
    { id: "campaign_turnout", doc: "Stage 3: 2-hop voter mobilization" },
  );

  const [wPersuade, wTurnout] = dyadicBudgetPair(0.55, 1);

  return composedGraph(
    SOCIAL_LEXICON_ID,
    {
      campaign_listen: stageListen,
      campaign_persuade: stagePersuade,
      campaign_turnout: stageTurnout,
    },
    undefined,
    [
      { graph: "campaign_listen", name: "listen" },
      { graph: "campaign_persuade", name: "persuade" },
      { graph: "campaign_turnout", name: "turnout" },
    ],
    [
      makeChannel(instEnd("listen", "swing"), instEnd("persuade", "in"), {
        exit: "match",
        weight: wPersuade,
      }),
      makeChannel(instEnd("listen", "swing"), instEnd("turnout", "in"), {
        exit: "match",
        weight: wTurnout,
      }),
      makeChannel(instEnd("listen", "swing"), instEnd("persuade", "in"), {
        exit: "rest",
        weight: 1,
      }),
    ],
    "social:tri-stage-election-campaign",
    "Three-subgraph political campaign chaining swing detection into parallel persuasion and turnout.",
  );
}

function buildPanicSentinelResponseGraph(): V1GraphDoc {
  const [wCensor, wMobilize] = dyadicBudgetPair(0.55, 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "fear"),
      makeConceptNode("city", "scope_city", undefined, "fear"),
      makeConceptNode("watch", "sense_measure", { threshold: 10, timeout: 8 }, "fear"),
      makeConceptNode("self", "bind_speaker", undefined, "fear"),
      makeConceptNode("rivals", "scope_rivals", undefined, "fear"),
      makeConceptNode("edict", "censor", { strength: 32, upkeep: 10 }, "fear"),
      makeConceptNode("allies", "scope_faction", undefined, "fear"),
      makeConceptNode("muster", "mobilize", { threshold: 20 }, "fear"),
      makeConceptNode("fallback", "express", { rate: 0 }, "fear"),
    ],
    [
      makeChannel("in", "city", { weight: 1 }),
      makeChannel("city", "watch", { exit: "flow", weight: 1 }),
      makeChannel("watch", "self", { exit: "match", weight: 1 }),
      makeChannel("self", "rivals", { exit: "flow", weight: wCensor }),
      makeChannel("rivals", "edict", { exit: "flow", weight: 1 }),
      makeChannel("self", "allies", { exit: "flow", weight: wMobilize }),
      makeChannel("allies", "muster", { exit: "flow", weight: 1 }),
      makeChannel("watch", "fallback", { exit: "rest", weight: 1 }),
    ],
    "social:panic-sentinel-response",
    "Monitors citywide fear (>= 10); on trigger, imposes emergency rival censorship while rallying the speaker's own faction.",
  );
}

function buildReputationRebuttalSentinelGraph(): V1GraphDoc {
  const [wDebate, wPact] = dyadicBudgetPair(0.55, 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "attention"),
      makeConceptNode("city", "scope_city", undefined, "attention"),
      makeConceptNode("watch", "sense_measure", { threshold: 40, timeout: 6 }, "attention"),
      makeConceptNode("rebut", "debate", { pressure: 24 }, "legitimacy"),
      makeConceptNode("bond", "forge_pact", { strength: 0.55, upkeep: 8 }, "trust"),
      makeConceptNode("self", "bind_speaker", undefined, "reputation"),
      makeConceptNode("repair", "express", { rate: 0 }, "reputation"),
    ],
    [
      makeChannel("in", "city", { weight: 1 }),
      makeChannel("city", "watch", { exit: "flow", weight: 1 }),
      makeChannel("watch", "rebut", { exit: "match", weight: wDebate }),
      makeChannel("watch", "bond", { exit: "match", weight: wPact }),
      makeChannel("watch", "self", { exit: "rest", weight: 1 }),
      makeChannel("self", "repair", { exit: "flow", weight: 1 }),
    ],
    "social:reputation-rebuttal-sentinel",
    "Watches citywide public attention spikes (>= 40), convening legitimacy debate and trust pacts on MATCH or rebuilding speaker reputation on REST.",
  );
}

function buildSmugglerDeadDropTimerGraph(): V1GraphDoc {
  const [wLeak, wPolarize] = dyadicBudgetPair(0.5, 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "rumor"),
      makeConceptNode("timer", "hold", { duration: 1.2 }, "rumor"),
      makeConceptNode("rivals", "scope_rivals", undefined, "rumor"),
      makeConceptNode("drop", "leak", { virality: 2.4 }, "rumor"),
      makeConceptNode("wedge", "polarize", { strength: 0.55, upkeep: 8 }, "rumor"),
    ],
    [
      makeChannel("in", "timer", { weight: 1 }),
      makeChannel("timer", "rivals", { exit: "rest", weight: 1 }),
      makeChannel("rivals", "drop", { exit: "flow", weight: wLeak }),
      makeChannel("rivals", "wedge", { exit: "flow", weight: wPolarize }),
    ],
    "social:smuggler-dead-drop-timer",
    "Timed 1.2s dead-drop hold that detonates rival rumor leaks and factional polarization upon expiry.",
  );
}

function buildDockPatrolLifCurfewGraph(): V1GraphDoc {
  const [wCensor, wMorale] = dyadicBudgetPair(0.55, 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "legitimacy"),
      makeLifNode("lif", "legitimacy", 40, 7.5),
      makeConceptNode("beats", "pulse_repeat", { count: 3, interval: 0.25 }, "legitimacy"),
      makeConceptNode("nbrs", "scope_neighbors", { depth: 1 }, "legitimacy"),
      makeConceptNode("edict", "censor", { strength: 28, upkeep: 9 }, "legitimacy"),
      makeConceptNode("resolve", "express", { rate: 0 }, "morale"),
      makeConceptNode("rally", "mobilize", { threshold: 25 }, "legitimacy"),
    ],
    [
      makeChannel("in", "lif", { weight: 1, bandwidth: 600 }),
      makeChannel("lif", "beats", { weight: 1 }),
      makeChannel("beats", "nbrs", { exit: "match", weight: 1 }),
      makeChannel("nbrs", "edict", { exit: "flow", weight: wCensor }),
      makeChannel("nbrs", "resolve", { exit: "flow", weight: wMorale }),
      makeChannel("beats", "rally", { exit: "rest", weight: 1 }),
    ],
    "social:dock-patrol-lif-curfew",
    "Bandwidth-throttled LIF mandate firing 3 timed legitimacy curfew pulses and residual Watch mobilization.",
  );
}

function buildBrokerDualMegaphoneRelayGraph(): V1GraphDoc {
  const [wAmp, wDeb] = dyadicBudgetPair(0.45, 1);
  const broadcastUnit = makeSubgraph(
    [
      makeEntryNode("in", "influence"),
      makeConceptNode("bridge", "scope_bridge", undefined, "influence"),
      makeConceptNode("amp", "amplify", { gain: 1.9, upkeep: 8 }, "influence"),
      makeConceptNode("deb", "debate", { pressure: 18 }, "influence"),
    ],
    [
      makeChannel("in", "bridge", { weight: 1 }),
      makeChannel("bridge", "amp", { exit: "flow", weight: wAmp }),
      makeChannel("bridge", "deb", { exit: "flow", weight: wDeb }),
    ],
    { id: "bridge_broadcast_unit", doc: "Reusable bridge amplifier and debate unit" },
  );

  return composedGraph(
    SOCIAL_LEXICON_ID,
    { bridge_broadcast_unit: broadcastUnit },
    [
      makeEntryNode("in", "influence"),
      makeConceptNode("echo", "split_echo", { count: 2, decay: 0.75 }, "influence"),
    ],
    [
      { graph: "bridge_broadcast_unit", name: "primary_relay" },
      { graph: "bridge_broadcast_unit", name: "backup_relay" },
    ],
    [
      makeChannel("in", "echo", { weight: 1 }),
      makeChannel("echo", instEnd("primary_relay", "in"), { exit: "match", weight: 1 }),
      makeChannel("echo", instEnd("backup_relay", "in"), { exit: "rest", weight: 1 }),
    ],
    "social:broker-dual-megaphone-relay",
    "Multi-instance reuse of a bridge broadcast subgraph across primary echo MATCH and backup REST relays.",
  );
}

function buildGrievanceLifPowderkegGraph(): V1GraphDoc {
  const [wPolarize, wMobilize, wLeak] = dyadicWeights([0.35, 0.35, 0.3], 1);
  return directGraph(
    SOCIAL_LEXICON_ID,
    [
      makeEntryNode("in", "grievance"),
      makeLifNode("lif", "grievance", 45, 7.5),
      makeConceptNode("city", "scope_city", undefined, "grievance"),
      makeConceptNode("schism", "polarize", { strength: 0.7, upkeep: 9 }, "grievance"),
      makeConceptNode("uprising", "mobilize", { threshold: 24 }, "grievance"),
      makeConceptNode("panic", "leak", { virality: 2.2 }, "fear"),
    ],
    [
      makeChannel("in", "lif", { weight: 1, bandwidth: 680 }),
      makeChannel("lif", "city", { weight: 1 }),
      makeChannel("city", "schism", { exit: "flow", weight: wPolarize! }),
      makeChannel("city", "uprising", { exit: "flow", weight: wMobilize! }),
      makeChannel("city", "panic", { exit: "flow", weight: wLeak! }),
    ],
    "social:grievance-lif-powderkeg",
    "Finite-bandwidth grievance accumulation crosses LIF ignition threshold into citywide schism, grievance mobilization, and fear leak.",
  );
}

function buildHarbourGrandAssemblyGraph(): V1GraphDoc {
  const [wDeb, wPact] = dyadicBudgetPair(0.5, 1);
  const subReconcile = makeSubgraph(
    [
      makeEntryNode("in", "reputation"),
      makeConceptNode("bridge", "scope_bridge", undefined, "reputation"),
      makeConceptNode("deb", "debate", { pressure: 20 }, "reputation"),
      makeConceptNode("pact", "forge_pact", { strength: 0.6, upkeep: 8 }, "trust"),
    ],
    [
      makeChannel("in", "bridge", { weight: 1 }),
      makeChannel("bridge", "deb", { exit: "flow", weight: wDeb }),
      makeChannel("bridge", "pact", { exit: "flow", weight: wPact }),
    ],
    { id: "assembly_reconcile", doc: "Bridge reputation debate and trust accord" },
  );

  const [wUnite, wCheer] = dyadicBudgetPair(0.55, 1);
  const subRally = makeSubgraph(
    [
      makeEntryNode("in", "trust"),
      makeConceptNode("fac", "scope_faction", undefined, "trust"),
      makeConceptNode("unite", "mobilize", { threshold: 24 }, "solidarity"),
      makeConceptNode("cheer", "express", { rate: 0 }, "morale"),
    ],
    [
      makeChannel("in", "fac", { weight: 1 }),
      makeChannel("fac", "unite", { exit: "flow", weight: wUnite }),
      makeChannel("fac", "cheer", { exit: "flow", weight: wCheer }),
    ],
    { id: "assembly_rally", doc: "Faction solidarity rally and morale lift" },
  );

  const [wRec, wRal] = dyadicBudgetPair(0.5, 1);
  const outerCaucus = makeSubgraph(
    [makeEntryNode("in", "reputation")],
    [
      makeChannel("in", instEnd("rec", "in"), { weight: wRec }),
      makeChannel("in", instEnd("ral", "in"), { weight: wRal }),
    ],
    {
      id: "assembly_caucus",
      doc: "Nested 2-level civic caucus orchestrating reconciliation and rally subgraphs",
      subgraphs: {
        assembly_reconcile: subReconcile,
        assembly_rally: subRally,
      },
      instances: [
        { graph: "assembly_reconcile", name: "rec" },
        { graph: "assembly_rally", name: "ral" },
      ],
    },
  );

  return composedGraph(
    SOCIAL_LEXICON_ID,
    { assembly_caucus: outerCaucus },
    [
      makeEntryNode("in", "attention"),
      makeConceptNode("waves", "pulse_repeat", { count: 3, interval: 0.5 }, "attention"),
      makeConceptNode("speaker", "bind_speaker", undefined, "attention"),
      makeConceptNode("spotlight", "amplify", { gain: 1.8, upkeep: 8 }, "attention"),
    ],
    [{ graph: "assembly_caucus", name: "caucus" }],
    [
      makeChannel("in", "waves", { weight: 1 }),
      makeChannel("waves", instEnd("caucus", "in"), { exit: "match", weight: 1 }),
      makeChannel("waves", "speaker", { exit: "rest", weight: 1 }),
      makeChannel("speaker", "spotlight", { exit: "flow", weight: 1 }),
    ],
    "social:harbour-grand-assembly",
    "Two-level nested civic assembly pulsing reputation debates, trust pacts, solidarity turnout, and speaker amplification.",
  );
}

/* ========================================================================= */
/* Exported Native 0D Social Preset Catalog (38 Presets)                     */
/* ========================================================================= */

export const SOCIAL_PRESETS: readonly PresetEntry[] = [
  /* --- Pillar 1: Rumor, Leak & Viral Propagation (8) --- */
  {
    id: "social:harbour-whisper-chain",
    kind: "social",
    title: "Harbour Whisper Chain",
    what: "Multi-hop rumor propagation across trusted dockside ties, expressing at every reached actor and leaking scandal on REST.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "propagate(4, 0.2) -> MATCH express / REST leak",
    featured: true,
    cards: ["propagate", "express", "leak", "rumor", "scandal"],
    preset: "tavern",
    budget: 220,
    graph: () =>
      makeSocialGraph({
        id: "social:harbour-whisper-chain",
        doc: "Four-hop rumor chain from the tavern with scandal residual leak.",
        entryMeasure: "rumor",
        carrier: {
          concept: "propagate",
          params: { maxHops: 4, minTrust: 0.2, hopDelay: 0.14 },
          measure: "rumor",
          exit: "match",
        },
        action: { concept: "express", measure: "rumor" },
        fallback: { concept: "leak", measure: "scandal", params: { virality: 1.6 } },
      }),
  },
  {
    id: "social:covert-scandal-leak",
    kind: "social",
    title: "Covert Scandal Leak",
    what: "Targets rival faction actors directly with a high-virality scandal leak that bypasses light censorship.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_rivals -> leak(scandal)",
    featured: true,
    cards: ["scope_rivals", "leak", "scandal"],
    preset: "whisper",
    budget: 240,
    graph: () =>
      makeSocialGraph({
        id: "social:covert-scandal-leak",
        doc: "Covert scandal release scoped exclusively to rival factions.",
        entryMeasure: "scandal",
        scope: { concept: "scope_rivals", measure: "scandal" },
        action: { concept: "leak", measure: "scandal", params: { virality: 2.4 } },
      }),
  },
  {
    id: "social:streisand-censorship-backfire",
    kind: "social",
    title: "Streisand Censorship Backfire",
    what: "Simultaneous censorship and rumor propagation: blocked speech exits propagate via REST and erupts as a covert scandal leak.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "censor + propagate --REST--> leak(scandal)",
    featured: true,
    cards: ["censor", "propagate", "express", "leak", "influence", "rumor", "scandal"],
    preset: "censor",
    budget: 280,
    graph: buildStreisandBackfireGraph,
  },
  {
    id: "social:echo-chamber-megaphone",
    kind: "social",
    title: "Echo Chamber Megaphone",
    what: "Amplifies intra-faction attention while injecting freshly spun rumor inside the same faction scope.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_faction -> amplify(attention) + express(rumor)",
    cards: ["scope_faction", "amplify", "express", "attention", "rumor"],
    preset: "herald",
    budget: 240,
    graph: () =>
      makeSocialGraph({
        id: "social:echo-chamber-megaphone",
        doc: "Reversible faction megaphone amplifying concurrent rumor expression.",
        entryMeasure: "attention",
        scope: { concept: "scope_faction", measure: "attention" },
        actions: [
          { concept: "amplify", measure: "attention", params: { gain: 2.2, upkeep: 9 }, weight: 0.45 },
          { concept: "express", measure: "rumor", weight: 0.55 },
        ],
      }),
  },
  {
    id: "social:multi-wave-gossip",
    kind: "social",
    title: "Multi-Wave Gossip",
    what: "Timed pulse_repeat fires 4 consecutive rumor propagation waves across Harbour City ties.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "pulse_repeat(4, 0.4) --MATCH--> propagate",
    cards: ["pulse_repeat", "propagate", "express", "leak", "rumor", "distrust"],
    preset: "tavern",
    budget: 260,
    graph: buildMultiWaveGossipGraph,
  },
  {
    id: "social:bridge-broker-infiltration",
    kind: "social",
    title: "Bridge Broker Infiltration",
    what: "Isolates cross-faction bridge brokers and leaks scandal straight across inter-faction choke points.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_bridge -> leak(scandal)",
    cards: ["scope_bridge", "leak", "rumor", "scandal"],
    preset: "broker",
    budget: 230,
    graph: () =>
      makeSocialGraph({
        id: "social:bridge-broker-infiltration",
        doc: "Targets cross-faction bridge brokers with a high-virality scandal leak.",
        entryMeasure: "rumor",
        scope: { concept: "scope_bridge", measure: "rumor" },
        action: { concept: "leak", measure: "scandal", params: { virality: 2.5 } },
      }),
  },
  {
    id: "social:citywide-panic-broadcast",
    kind: "social",
    title: "Citywide Panic Broadcast",
    what: "Floods the entire civic assembly with fear while leaking secondary grievance across every faction.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_city -> express(fear) + leak(grievance)",
    cards: ["scope_city", "express", "leak", "fear", "grievance"],
    preset: "oracle",
    budget: 280,
    graph: () =>
      makeSocialGraph({
        id: "social:citywide-panic-broadcast",
        doc: "Citywide fear broadcast coupled with grievance leakage.",
        entryMeasure: "fear",
        scope: { concept: "scope_city", measure: "fear" },
        actions: [
          { concept: "express", measure: "fear", weight: 0.7 },
          { concept: "leak", measure: "grievance", params: { virality: 1.8 }, weight: 0.3 },
        ],
      }),
  },
  {
    id: "social:shadow-distrust-cascade",
    kind: "social",
    title: "Shadow Distrust Cascade",
    what: "Low-trust-threshold propagation carries distrust up to 5 hops, applying reversible ostracism to each reached actor.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "propagate(5, 0.1) --MATCH--> ostracize(distrust)",
    cards: ["propagate", "ostracize", "express", "distrust"],
    preset: "whisper",
    budget: 270,
    graph: () =>
      makeSocialGraph({
        id: "social:shadow-distrust-cascade",
        doc: "Five-hop distrust wave erecting reversible ostracism on contacted actors.",
        entryMeasure: "distrust",
        carrier: {
          concept: "propagate",
          params: { maxHops: 5, minTrust: 0.1, hopDelay: 0.13 },
          measure: "distrust",
          exit: "match",
        },
        action: { concept: "ostracize", measure: "distrust", params: { strength: 0.55, upkeep: 9 } },
        fallback: { concept: "express", measure: "distrust" },
      }),
  },

  /* --- Pillar 2: Fact-Check, Legitimacy & Civic Institutions (8) --- */
  {
    id: "social:court-fact-check-debate",
    kind: "social",
    title: "Court Fact-Check Debate",
    what: "Convenes a citywide legitimacy debate that systematically debunks active rumors, scandals, and fear.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_city -> debate(legitimacy)",
    featured: true,
    cards: ["scope_city", "debate", "legitimacy"],
    preset: "magistrate",
    budget: 250,
    graph: () =>
      makeSocialGraph({
        id: "social:court-fact-check-debate",
        doc: "Citywide legitimacy rebuttal clearing hostile social measures.",
        entryMeasure: "legitimacy",
        scope: { concept: "scope_city", measure: "legitimacy" },
        action: { concept: "debate", measure: "legitimacy", params: { pressure: 24 } },
      }),
  },
  {
    id: "social:magistrate-reputation-shield",
    kind: "social",
    title: "Magistrate Reputation Shield",
    what: "Bolsters Court faction reputation while sustaining a reversible influence censorship shield.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_faction -> express(reputation) + censor(influence)",
    cards: ["scope_faction", "express", "censor", "reputation", "influence"],
    preset: "magistrate",
    budget: 260,
    graph: () =>
      makeSocialGraph({
        id: "social:magistrate-reputation-shield",
        doc: "Court reputation reinforcement paired with reversible censorship.",
        entryMeasure: "reputation",
        scope: { concept: "scope_faction", measure: "reputation" },
        actions: [
          { concept: "express", measure: "reputation", weight: 0.55 },
          { concept: "censor", measure: "influence", params: { strength: 28, upkeep: 9 }, weight: 0.45 },
        ],
      }),
  },
  {
    id: "social:civic-trust-coalition",
    kind: "social",
    title: "Civic Trust Coalition",
    what: "Forges reversible trust pacts across a 2-hop neighborhood, cleanly unwound when the run cancels.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_neighbors(2) -> forge_pact(trust) [reversible]",
    featured: true,
    cards: ["scope_neighbors", "forge_pact", "trust"],
    preset: "broker",
    budget: 260,
    graph: () =>
      makeSocialGraph({
        id: "social:civic-trust-coalition",
        doc: "Reversible 2-hop trust coalition reinforcing local civic edges.",
        entryMeasure: "trust",
        scope: { concept: "scope_neighbors", params: { depth: 2 }, measure: "trust" },
        action: { concept: "forge_pact", measure: "trust", params: { strength: 0.65, upkeep: 8 } },
      }),
  },
  {
    id: "social:cross-faction-peace-accord",
    kind: "social",
    title: "Cross-Faction Peace Accord",
    what: "Converts trust across bridge brokers into a reversible pact, solidarity uplift, and legitimacy debate.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_bridge -> forge_pact(trust) + express(solidarity) + debate(legitimacy)",
    featured: true,
    cards: ["scope_bridge", "forge_pact", "express", "debate", "trust", "solidarity", "legitimacy"],
    preset: "guildmaster",
    budget: 300,
    graph: () =>
      makeSocialGraph({
        id: "social:cross-faction-peace-accord",
        doc: "Cross-faction diplomatic accord over Harbour City bridges.",
        entryMeasure: "trust",
        scope: { concept: "scope_bridge", measure: "trust" },
        actions: [
          { concept: "forge_pact", measure: "trust", params: { strength: 0.75, upkeep: 9 }, weight: 0.45 },
          { concept: "express", measure: "solidarity", weight: 0.3 },
          { concept: "debate", measure: "legitimacy", params: { pressure: 18 }, weight: 0.25 },
        ],
      }),
  },
  {
    id: "social:watch-curfew-suppression",
    kind: "social",
    title: "Watch Curfew Suppression",
    what: "Imposes a reversible Watch curfew censorship zone on rival factions while reinforcing Watch legitimacy across its own ranks.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_rivals -> censor(influence) + scope_faction -> express(legitimacy)",
    cards: ["scope_rivals", "scope_faction", "censor", "express", "influence", "legitimacy"],
    preset: "captain",
    budget: 260,
    graph: buildWatchCurfewSuppressionGraph,
  },
  {
    id: "social:public-apology-restoration",
    kind: "social",
    title: "Public Apology Restoration",
    what: "Restores the speaker's own reputation via bind_speaker while debating immediate neighbors to rebuild trust.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "bind_speaker -> express(reputation) + scope_neighbors(1) -> debate(trust)",
    cards: ["bind_speaker", "scope_neighbors", "express", "debate", "reputation", "trust"],
    preset: "duchess",
    budget: 250,
    graph: buildPublicApologyGraph,
  },
  {
    id: "social:guild-solidarity-rally",
    kind: "social",
    title: "Guild Solidarity Rally",
    what: "Channels faction solidarity directly into elevated Guild morale across all allied merchants.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_faction -> express(morale)",
    cards: ["scope_faction", "express", "solidarity", "morale"],
    preset: "guildmaster",
    budget: 220,
    graph: () =>
      makeSocialGraph({
        id: "social:guild-solidarity-rally",
        doc: "Converts Guild solidarity directly into faction-wide morale.",
        entryMeasure: "solidarity",
        scope: { concept: "scope_faction", measure: "solidarity" },
        action: { concept: "express", measure: "morale" },
      }),
  },
  {
    id: "social:civic-institution-audit",
    kind: "social",
    title: "Civic Institution Audit",
    what: "Modular 3-subgraph civic package combining reversible censorship, citywide debate, and cross-faction pact for Cancel verification.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "composed(censor + debate + forge_pact) [reversible]",
    featured: true,
    cards: ["censor", "debate", "forge_pact", "reputation", "influence", "legitimacy", "trust"],
    preset: "magistrate",
    budget: 340,
    graph: buildCivicInstitutionAuditGraph,
  },

  /* --- Pillar 3: Polarization, Boycott & Mobilization (8) --- */
  {
    id: "social:faction-wedge-polarization",
    kind: "social",
    title: "Faction Wedge Polarization",
    what: "Drives a reversible citywide polarization field that hardens intra-faction ties while severing cross-faction bridges.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_city -> polarize(grievance) [reversible]",
    featured: true,
    cards: ["scope_city", "polarize", "grievance"],
    preset: "oracle",
    budget: 260,
    graph: () =>
      makeSocialGraph({
        id: "social:faction-wedge-polarization",
        doc: "Reversible citywide polarization driven by accumulated grievance.",
        entryMeasure: "grievance",
        scope: { concept: "scope_city", measure: "grievance" },
        action: { concept: "polarize", measure: "grievance", params: { strength: 0.75, upkeep: 9 } },
      }),
  },
  {
    id: "social:merchant-guild-boycott",
    kind: "social",
    title: "Merchant Guild Boycott",
    what: "Locates the highest-authority rival civic leader via sense_leader and imposes reversible scandal ostracism, or leaks scandal via REST if no rival leader stands.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_rivals -> sense_leader --MATCH--> ostracize(scandal) / --REST--> leak(scandal)",
    cards: ["scope_rivals", "sense_leader", "ostracize", "leak", "scandal"],
    preset: "guildmaster",
    budget: 250,
    graph: () =>
      makeSocialGraph({
        id: "social:merchant-guild-boycott",
        doc: "Targets rival civic authority leader for reversible scandal ostracism, with scandal leak REST fallback.",
        entryMeasure: "scandal",
        scope: { concept: "scope_rivals", measure: "scandal" },
        sensor: { concept: "sense_leader", params: { timeout: 0 }, measure: "scandal" },
        action: { concept: "ostracize", measure: "scandal", params: { strength: 0.7, upkeep: 9 } },
        fallback: { concept: "leak", measure: "scandal", params: { virality: 1.8 } },
      }),
  },
  {
    id: "social:swing-voter-conversion",
    kind: "social",
    title: "Swing Voter Conversion",
    what: "Scans Harbour City for low-conviction swing actors and mobilizes morale to flip their allegiance.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_city -> sense_swing --MATCH--> mobilize(morale)",
    featured: true,
    cards: ["scope_city", "sense_swing", "mobilize", "express", "morale"],
    preset: "herald",
    budget: 260,
    graph: () =>
      makeSocialGraph({
        id: "social:swing-voter-conversion",
        doc: "Detects volatile swing actors and mobilizes morale to recruit them.",
        entryMeasure: "morale",
        scope: { concept: "scope_city", measure: "morale" },
        sensor: { concept: "sense_swing", params: { timeout: 4 }, measure: "morale" },
        action: { concept: "mobilize", measure: "morale", params: { threshold: 28 } },
        fallback: { concept: "express", measure: "morale" },
      }),
  },
  {
    id: "social:populist-uprising",
    kind: "social",
    title: "Populist Uprising",
    what: "Dual-entry street campaign pairing 2-hop grievance mobilization with amplified public attention.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "dual-entry: mobilize(grievance) + amplify(attention)",
    cards: ["scope_neighbors", "mobilize", "amplify", "grievance", "attention"],
    preset: "tavern",
    budget: 300,
    graph: buildPopulistUprisingGraph,
  },
  {
    id: "social:palace-coup-mobilize",
    kind: "social",
    title: "Palace Coup Mobilize",
    what: "Dual-entry conspiracy: fear isolates the rival civic leader (or vents fear via REST if none stands) while rival solidarity mobilizes an opposing coalition.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "dual-entry: scope_rivals -> sense_leader -> ostracize(fear) + scope_rivals -> mobilize(solidarity)",
    cards: ["scope_rivals", "sense_leader", "ostracize", "mobilize", "fear", "solidarity"],
    preset: "captain",
    budget: 310,
    graph: buildPalaceCoupMobilizeGraph,
  },
  {
    id: "social:excommunication-spiral",
    kind: "social",
    title: "Excommunication Spiral",
    what: "Propagates distrust into rolling ostracism while routing unabsorbed REST backlash onto the speaker.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "propagate(3) --MATCH--> ostracize / --REST--> bind_speaker",
    cards: ["propagate", "ostracize", "bind_speaker", "express", "distrust"],
    preset: "censor",
    budget: 270,
    graph: buildExcommunicationSpiralGraph,
  },
  {
    id: "social:grassroots-lif-movement",
    kind: "social",
    title: "Grassroots LIF Movement",
    what: "Finite-bandwidth solidarity trickle charges a leaky integrate-and-fire threshold before bursting into a 2-hop rally.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "B=680 -> LIF(45, leak=7.5) -> scope_neighbors(2) -> mobilize(solidarity)",
    featured: true,
    cards: ["LIF", "bandwidth", "scope_neighbors", "mobilize", "solidarity"],
    preset: "tavern",
    budget: 260,
    graph: buildGrassrootsLifMovementGraph,
  },
  {
    id: "social:counter-boycott-shield",
    kind: "social",
    title: "Counter-Boycott Shield",
    what: "Converts faction trust into a defensive solidarity pact paired with legitimacy debate.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_faction -> forge_pact(solidarity) + debate(legitimacy)",
    cards: ["scope_faction", "forge_pact", "debate", "trust", "solidarity", "legitimacy"],
    preset: "guildmaster",
    budget: 270,
    graph: () =>
      makeSocialGraph({
        id: "social:counter-boycott-shield",
        doc: "Faction solidarity pact and legitimacy counter-debate.",
        entryMeasure: "trust",
        scope: { concept: "scope_faction", measure: "trust" },
        actions: [
          { concept: "forge_pact", measure: "solidarity", params: { strength: 0.65, upkeep: 9 }, weight: 0.55 },
          { concept: "debate", measure: "legitimacy", params: { pressure: 20 }, weight: 0.45 },
        ],
      }),
  },

  /* --- Pillar 4: Sentinels, Traps & Multi-Stage Political Campaigns (14) --- */
  {
    id: "social:panic-sentinel-response",
    kind: "social",
    title: "Panic Sentinel Response",
    what: "Monitors citywide fear for up to 8s; crossing threshold 10 triggers emergency rival censorship and faction muster without gagging allies.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_city -> sense_measure(fear>=10, 8s) --MATCH--> bind_speaker -> scope_rivals -> censor + scope_faction -> mobilize",
    featured: true,
    cards: ["scope_city", "sense_measure", "bind_speaker", "scope_rivals", "scope_faction", "censor", "mobilize", "fear"],
    preset: "captain",
    budget: 260,
    graph: buildPanicSentinelResponseGraph,
  },
  {
    id: "social:rumor-early-warning",
    kind: "social",
    title: "Rumor Early Warning",
    what: "Citywide rumor watch triggers preventive censorship when gossip rises above 22 within an 8s window.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_city -> sense_measure(rumor>=22, 8s) --MATCH--> censor(fear)",
    cards: ["scope_city", "sense_measure", "censor", "express", "rumor", "fear"],
    preset: "censor",
    budget: 240,
    graph: () =>
      makeSocialGraph({
        id: "social:rumor-early-warning",
        doc: "Detects citywide rumor spikes and converts alert flux into preventive censorship.",
        entryMeasure: "rumor",
        scope: { concept: "scope_city", measure: "rumor" },
        sensor: { concept: "sense_measure", params: { threshold: 22, timeout: 8 }, measure: "rumor" },
        action: { concept: "censor", measure: "fear", params: { strength: 30, upkeep: 9 } },
        fallback: { concept: "express", measure: "rumor" },
      }),
  },
  {
    id: "social:unrest-deescalation-net",
    kind: "social",
    title: "Unrest De-escalation Net",
    what: "Watches public attention spikes (>= 40) across Harbour City and responds with cross-faction trust pacts and legitimacy mediation.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_city -> sense_measure(attention>=40, 8s) --MATCH--> forge_pact(trust) + debate(legitimacy)",
    cards: ["scope_city", "sense_measure", "forge_pact", "debate", "attention", "trust", "legitimacy"],
    preset: "magistrate",
    budget: 280,
    graph: () =>
      makeSocialGraph({
        id: "social:unrest-deescalation-net",
        doc: "Attention-triggered de-escalation forging trust pacts and legitimacy debates.",
        entryMeasure: "attention",
        scope: { concept: "scope_city", measure: "attention" },
        sensor: { concept: "sense_measure", params: { threshold: 40, timeout: 8 }, measure: "attention" },
        actions: [
          { concept: "forge_pact", measure: "trust", params: { strength: 0.65, upkeep: 9 }, weight: 0.6 },
          { concept: "debate", measure: "legitimacy", params: { pressure: 18 }, weight: 0.4 },
        ],
        fallback: { concept: "express", measure: "trust" },
      }),
  },
  {
    id: "social:kingmaker-endorsement",
    kind: "social",
    title: "Kingmaker Endorsement",
    what: "Identifies the faction's recognized leader via sense_leader to amplify and surge their reputation, or expresses reputation via REST in leaderless blocs.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "scope_faction -> sense_leader --MATCH--> amplify(reputation) + express(reputation) / --REST--> express(reputation)",
    featured: true,
    cards: ["scope_faction", "sense_leader", "amplify", "express", "reputation"],
    preset: "duchess",
    budget: 250,
    graph: () =>
      makeSocialGraph({
        id: "social:kingmaker-endorsement",
        doc: "Endorses the faction's highest-standing civic leader with amplified reputation, falling back to direct reputation expression on REST.",
        entryMeasure: "reputation",
        scope: { concept: "scope_faction", measure: "reputation" },
        sensor: { concept: "sense_leader", params: { timeout: 0 }, measure: "reputation" },
        actions: [
          { concept: "amplify", measure: "reputation", params: { gain: 2.5, upkeep: 9 }, weight: 0.6 },
          { concept: "express", measure: "reputation", weight: 0.4 },
        ],
        fallback: { concept: "express", measure: "reputation" },
      }),
  },
  {
    id: "social:delayed-october-surprise",
    kind: "social",
    title: "Delayed October Surprise",
    what: "Holds a scandal dossier sealed at B_eff = 0 for 1.5s before unsealing into a citywide leak via REST.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "hold(1.5s) --REST--> scope_city -> leak(scandal)",
    cards: ["hold", "scope_city", "leak", "scandal"],
    preset: "whisper",
    budget: 250,
    graph: buildDelayedOctoberSurpriseGraph,
  },
  {
    id: "social:echo-propaganda-loop",
    kind: "social",
    title: "Echo Propaganda Loop",
    what: "Splits attention into 4 decaying echoes, each feeding a multi-hop rumor propagation cascade.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "split_echo(4, 0.7) --MATCH--> propagate(rumor)",
    cards: ["split_echo", "propagate", "express", "attention", "rumor"],
    preset: "herald",
    budget: 280,
    graph: buildEchoPropagandaLoopGraph,
  },
  {
    id: "social:dual-entry-coalition-summit",
    kind: "social",
    title: "Dual-Entry Coalition Summit",
    what: "Two independent IN entries (trust and legitimacy) forge bridge pacts, run civic debate, and converge into morale mobilization.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "dual-entry(trust + legitimacy) -> forge_pact + debate + mobilize(morale)",
    featured: true,
    cards: ["scope_bridge", "scope_city", "forge_pact", "debate", "mobilize", "trust", "legitimacy", "morale"],
    preset: "guildmaster",
    budget: 340,
    graph: buildDualEntryCoalitionSummitGraph,
  },
  {
    id: "social:tri-stage-election-campaign",
    kind: "social",
    title: "Tri-Stage Election Campaign",
    what: "Three composed subgraphs chain swing-actor scouting into faction persuasion and 2-hop voter turnout.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "composed(listen -> persuade + turnout)",
    featured: true,
    cards: ["sense_swing", "amplify", "debate", "mobilize", "reputation", "legitimacy", "trust", "morale"],
    preset: "herald",
    budget: 380,
    graph: buildTriStageElectionCampaignGraph,
  },
  {
    id: "social:reputation-rebuttal-sentinel",
    kind: "social",
    title: "Reputation Rebuttal Sentinel",
    what: "Waits for citywide public attention spikes above 40 to convene legitimacy debate and trust pacts, or repairs speaker reputation on REST.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "sense_measure(attention>=40, 6s) --MATCH--> debate + forge_pact / --REST--> bind_speaker -> reputation",
    cards: ["scope_city", "sense_measure", "debate", "forge_pact", "bind_speaker", "attention", "reputation", "legitimacy", "trust"],
    preset: "magistrate",
    budget: 260,
    graph: buildReputationRebuttalSentinelGraph,
  },
  {
    id: "social:smuggler-dead-drop-timer",
    kind: "social",
    title: "Smuggler Dead-Drop Timer",
    what: "Seals rumor payload for 1.2s before unleashing simultaneous rival leaks and factional polarization.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "hold(1.2s) --REST--> scope_rivals -> leak + polarize",
    cards: ["hold", "scope_rivals", "leak", "polarize", "rumor"],
    preset: "smuggler",
    budget: 240,
    graph: buildSmugglerDeadDropTimerGraph,
  },
  {
    id: "social:dock-patrol-lif-curfew",
    kind: "social",
    title: "Dock Patrol LIF Curfew",
    what: "Bandwidth-capped legitimacy charges a LIF gate into 3 timed neighborhood curfew pulses and Watch mobilization.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "B=600 -> LIF(40, leak=7.5) -> pulse_repeat(3) -> censor + express + mobilize",
    cards: ["LIF", "bandwidth", "pulse_repeat", "scope_neighbors", "censor", "mobilize", "legitimacy", "morale"],
    preset: "patrol",
    budget: 300,
    graph: buildDockPatrolLifCurfewGraph,
  },
  {
    id: "social:broker-dual-megaphone-relay",
    kind: "social",
    title: "Broker Dual Megaphone Relay",
    what: "Reuses a single bridge broadcast subgraph across two child instances driven by split_echo MATCH and REST exits.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "split_echo -> 2x composed(scope_bridge -> amplify + debate)",
    cards: ["split_echo", "scope_bridge", "amplify", "debate", "influence"],
    preset: "broker",
    budget: 310,
    graph: buildBrokerDualMegaphoneRelayGraph,
  },
  {
    id: "social:grievance-lif-powderkeg",
    kind: "social",
    title: "Grievance LIF Powderkeg",
    what: "Finite-bandwidth grievance charges an ignition LIF node that erupts into citywide polarization, grievance mobilization, and fear leaks.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "B=680 -> LIF(45, leak=7.5) -> scope_city -> polarize + mobilize + leak(fear)",
    cards: ["LIF", "bandwidth", "scope_city", "polarize", "mobilize", "leak", "grievance", "fear"],
    preset: "oracle",
    budget: 310,
    graph: buildGrievanceLifPowderkegGraph,
  },
  {
    id: "social:harbour-grand-assembly",
    kind: "social",
    title: "Harbour Grand Assembly",
    what: "Two-level nested civic ceremony pulsing bridge reconciliation and faction rallies while amplifying the presiding speaker.",
    domain: "social",
    group: "social",
    lexicon: SOCIAL_LEXICON_ID,
    technique: "pulse_repeat -> nested(reconcile + rally) / REST -> bind_speaker -> amplify",
    featured: true,
    cards: [
      "pulse_repeat",
      "scope_bridge",
      "scope_faction",
      "debate",
      "forge_pact",
      "mobilize",
      "bind_speaker",
      "amplify",
      "attention",
      "reputation",
      "trust",
      "solidarity",
      "morale",
    ],
    preset: "herald",
    budget: 400,
    graph: buildHarbourGrandAssemblyGraph,
  },
];
